"""Typed wrapper around the vendored ``libscro`` native library.

The GNS SCRO layer ships its own native shared object alongside the Python
primitives:

* ``libscro.dylib`` (macOS arm64 Mach-O)
* ``libscro.so``    (Linux aarch64 ELF)

This module wraps the library with a small, fail-closed ctypes binding. It
exposes a capability probe (ABI version, licence state, built-in self check,
handle lifecycle) and reports every failure instead of hiding it.

The library's arithmetic operators target discrete-geometry / constraint
residuals, not the GNS finite model. This wrapper therefore treats it as a
*backend capability* only: it never widens a claim to ``theorem_proved`` and
never feeds GR-specific residuals into the GNS certificate.
"""
from __future__ import annotations

import ctypes
import platform
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .typed import JsonObject, jsonable_object

#: Preferred load order per platform.
_DARWIN_EXT = ".dylib"
_OTHER_EXT = ".so"


class NativeError(RuntimeError):
    """Raised when a native libscro call fails."""


class NativeLibraryNotFound(NativeError):
    """Raised when no loadable libscro shared object exists."""


@dataclass(frozen=True)
class NativeInfo:
    path: str
    abi_version: int
    licence_expired: bool
    self_check_ok: bool
    engine_ok: bool
    error: str | None = None

    def to_dict(self) -> JsonObject:
        return jsonable_object({
            "path": self.path,
            "abi_version": self.abi_version,
            "licence_expired": self.licence_expired,
            "self_check_ok": self.self_check_ok,
            "engine_ok": self.engine_ok,
            "error": self.error,
        })


def library_filename() -> str:
    """Return the shared-object filename for the running platform."""
    if platform.system() == "Darwin":
        return f"libscro{_DARWIN_EXT}"
    return f"libscro{_OTHER_EXT}"


def default_library_path(base: str | Path | None = None) -> Path:
    """Locate the vendored native library next to this module."""
    root = Path(base) if base is not None else Path(__file__).resolve().parent
    return root / library_filename()


def _bind(lib: ctypes.CDLL) -> ctypes.CDLL:
    """Bind the exported ABI with explicit restype/argtypes."""
    lib.scro_abi_version.restype = ctypes.c_int
    lib.scro_abi_version.argtypes = []

    lib.scro_licence_is_expired.restype = ctypes.c_int
    lib.scro_licence_is_expired.argtypes = []

    lib.scro_run_self_check.restype = ctypes.c_int
    lib.scro_run_self_check.argtypes = [ctypes.c_void_p]

    lib.scro_last_error_code.restype = ctypes.c_int
    lib.scro_last_error_code.argtypes = []

    lib.scro_last_error_message.restype = ctypes.c_char_p
    lib.scro_last_error_message.argtypes = []

    lib.scro_free_string.restype = None
    lib.scro_free_string.argtypes = [ctypes.c_char_p]

    lib.scro_engine_new.restype = ctypes.c_void_p
    # (kind, dx, dim, registry_max, ...) -- the constructor takes six words;
    # the first is an internal kind enum, not a string.
    lib.scro_engine_new.argtypes = [
        ctypes.c_int,
        ctypes.c_double,
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_size_t,
    ]

    lib.scro_engine_free.restype = None
    lib.scro_engine_free.argtypes = [ctypes.c_void_p]

    lib.scro_engine_grid_spacing.restype = ctypes.c_double
    lib.scro_engine_grid_spacing.argtypes = [ctypes.c_void_p, ctypes.c_int]
    return lib


class ScroLibrary:
    """A loaded ``libscro`` handle with typed, fail-closed accessors."""

    def __init__(self, path: str | Path) -> None:
        self._path = Path(path)
        if not self._path.is_file():
            raise NativeLibraryNotFound(f"libscro not found: {self._path}")
        try:
            self._lib = ctypes.CDLL(str(self._path))
        except OSError as exc:  # wrong architecture / format
            raise NativeLibraryNotFound(f"cannot dlopen {self._path}: {exc}") from exc
        self._lib = _bind(self._lib)

    @property
    def path(self) -> Path:
        return self._path

    def abi_version(self) -> int:
        return int(self._lib.scro_abi_version())

    def licence_expired(self) -> bool:
        return bool(self._lib.scro_licence_is_expired())

    def self_check(self, handle: Any | None = None) -> bool:
        return bool(self._lib.scro_run_self_check(ctypes.c_void_p(handle)))

    def last_error(self) -> tuple[int, str]:
        code = int(self._lib.scro_last_error_code())
        msg = self._lib.scro_last_error_message()
        return code, (msg.decode("utf-8", "replace") if msg else "")

    def new_engine(
        self,
        kind: int = 1,
        dx: float = 0.1,
        dim: int = 4,
        registry_max: int = 4,
        extent: int = 4,
        extra: int = 4,
    ) -> Any:
        handle = self._lib.scro_engine_new(int(kind), float(dx), int(dim), int(registry_max), int(extent), int(extra))
        if not handle:
            code, msg = self.last_error()
            raise NativeError(f"scro_engine_new failed (code={code}): {msg}")
        return handle

    def free_engine(self, handle: Any) -> None:
        if handle:
            self._lib.scro_engine_free(handle)

    def grid_spacing(self, handle: Any, axis: int = 0) -> float:
        return float(self._lib.scro_engine_grid_spacing(handle, int(axis)))

    def info(self) -> NativeInfo:
        """Probe the library without raising: record every failure."""
        try:
            abi = self.abi_version()
            expired = self.licence_expired()
            engine_ok = False
            self_ok = False
            engine_error: str | None = None
            try:
                handle = self.new_engine()
                engine_ok = True
                self_ok = self.self_check(handle)
                self.free_engine(handle)
            except NativeError as exc:
                engine_error = str(exc)
            return NativeInfo(
                path=str(self._path),
                abi_version=abi,
                licence_expired=expired,
                self_check_ok=self_ok,
                engine_ok=engine_ok,
                error=engine_error,
            )
        except Exception as exc:  # noqa: BLE001 - probe reports, never hides
            return NativeInfo(str(self._path), -1, True, False, False, f"{type(exc).__name__}: {exc}")


def load_library(base: str | Path | None = None) -> ScroLibrary:
    """Load the vendored library for this platform, failing closed."""
    path = default_library_path(base)
    return ScroLibrary(path)


def probe(base: str | Path | None = None) -> NativeInfo:
    """Return a :class:`NativeInfo` capability report (never raises)."""
    try:
        return load_library(base).info()
    except Exception as exc:  # noqa: BLE001
        return NativeInfo(str(default_library_path(base)), -1, True, False, False, f"{type(exc).__name__}: {exc}")


def available(base: str | Path | None = None) -> bool:
    info = probe(base)
    return info.abi_version >= 1 and info.self_check_ok and not info.licence_expired


def engine_roundtrip(base: str | Path | None = None) -> tuple[bool, str]:
    """Create and free one engine; return ``(ok, detail)``."""
    try:
        lib = load_library(base)
        handle = lib.new_engine()
        lib.free_engine(handle)
        return True, "engine created and freed"
    except Exception as exc:  # noqa: BLE001
        return False, f"{type(exc).__name__}: {exc}"


__all__ = [
    "NativeError",
    "NativeInfo",
    "NativeLibraryNotFound",
    "ScroLibrary",
    "available",
    "default_library_path",
    "engine_roundtrip",
    "library_filename",
    "load_library",
    "probe",
]
