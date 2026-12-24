"""Fail-closed ("hardened") provenance layer for the self-contained GNS SCRO stack.

The GNS SCRO layer is **isolated**: it vendors the small typed/analysis/latent/
interface/ledger primitives under ``02_scro/lib/`` and imports nothing outside
this repository. This module keeps the qualitative properties of a hardened
layer:

* the GNS SCRO modules are imported under explicit dotted names and the exact
  module file plus its sha256 are captured, so a silent swap is detectable;
* the native acceleration backend is probed and reported, and under ``strict``
  the layer refuses to run when a required backend is absent;
* the repository's MIT scope is NOT silently widened: nothing here claims
  ``theorem_proved``.

No code here imports ``numpy`` at module import time.
"""
from __future__ import annotations

import hashlib
import importlib
import platform
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Mapping

from .typed import JsonObject, ScroTransportError, jsonable_object, sha256_json

#: SCRO modules of this project (imported, never copied from another project).
SCRO_MODULES = (
    "lib.typed",
    "lib.analysis",
    "lib.latent",
    "lib.interface",
    "lib.ledger",
)

#: Compatibility alias: the leaf module names.
UPSTREAM_MODULES = tuple(m.rsplit(".", 1)[-1] for m in SCRO_MODULES)


class HardeningError(RuntimeError):
    """Raised when a fail-closed condition is not satisfied."""


class BackendUnavailableError(HardeningError):
    """Raised under ``strict`` when a required native backend is missing."""


@dataclass(frozen=True)
class UpstreamModule:
    name: str
    path: str
    sha256: str
    imported: bool
    error: str | None = None


@dataclass(frozen=True)
class UpstreamProvenance:
    upstream_dir: str
    found: bool
    modules: tuple[UpstreamModule, ...]
    libscro_available: bool
    libscro_error: str | None
    harness_workspace_available: bool
    harness_workspace_error: str | None
    strict: bool = False
    extra: Mapping[str, Any] = field(default_factory=dict)

    def to_dict(self) -> JsonObject:
        return jsonable_object({
            "upstream_dir": self.upstream_dir,
            "found": self.found,
            "strict": self.strict,
            "modules": [
                {
                    "name": m.name,
                    "path": m.path,
                    "sha256": m.sha256,
                    "imported": m.imported,
                    "error": m.error,
                }
                for m in self.modules
            ],
            "libscro_available": self.libscro_available,
            "libscro_error": self.libscro_error,
            "harness_workspace_available": self.harness_workspace_available,
            "harness_workspace_error": self.harness_workspace_error,
            "hardened": True,
            "theorem_proved": False,
        })

    def digest(self) -> str:
        from .typed import sha256_json

        return sha256_json(self.to_dict())


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def default_scro_dir() -> Path:
    """Locate this project's ``02_scro/lib`` directory (no external paths)."""
    return Path(__file__).resolve().parent


#: Backwards-compatible alias.
default_upstream_dir = default_scro_dir


def _resolve_scro_dir(scro_dir: str | Path | None) -> Path:
    if scro_dir is None:
        return default_scro_dir()
    return Path(scro_dir).expanduser().resolve()


def _import_module(name: str, base: Path) -> tuple[Any | None, UpstreamModule]:
    leaf = name.rsplit(".", 1)[-1]
    path = base / f"{leaf}.py"
    if not path.is_file():
        return None, UpstreamModule(leaf, str(path), "", False, f"missing file: {path}")
    try:
        mod = importlib.import_module(name)
    except Exception as exc:  # noqa: BLE001 - provenance records the failure
        return None, UpstreamModule(leaf, str(path), _sha256_file(path), False, f"{type(exc).__name__}: {exc}")
    return mod, UpstreamModule(leaf, str(path), _sha256_file(path), True, None)


def probe_upstream(scro_dir: str | Path | None = None) -> tuple[dict[str, Any], UpstreamProvenance]:
    """Import the project SCRO modules and return ``(modules, provenance)``."""
    base = _resolve_scro_dir(scro_dir)
    found = base.is_dir()
    modules: dict[str, Any] = {}
    rows: list[UpstreamModule] = []
    for name in SCRO_MODULES:
        mod, row = _import_module(name, base)
        if mod is not None:
            modules[row.name] = mod
        rows.append(row)

    analysis = modules.get("analysis")
    libscro_ok = bool(getattr(analysis, "_HAS_LIBSCRO", False)) if analysis is not None else False
    libscro_err = getattr(analysis, "_LIBSCRO_ERROR", None) if analysis is not None else "module unavailable"
    ws_ok = bool(getattr(analysis, "_HAS_HARNESS_WS", False)) if analysis is not None else False
    ws_err = getattr(analysis, "_HARNESS_WS_ERROR", None) if analysis is not None else "module unavailable"

    provenance = UpstreamProvenance(
        upstream_dir=str(base),
        found=found,
        modules=tuple(rows),
        libscro_available=libscro_ok,
        libscro_error=libscro_err,
        harness_workspace_available=ws_ok,
        harness_workspace_error=ws_err,
        extra={
            "python": platform.python_version(),
            "platform": platform.platform(),
            "self_contained": True,
        },
    )
    return modules, provenance


def require_native_backends(provenance: UpstreamProvenance) -> None:
    """Fail closed when native backends are required but unavailable."""
    missing: list[str] = []
    if not provenance.libscro_available:
        missing.append(f"libscro: {provenance.libscro_error}")
    if not provenance.harness_workspace_available:
        missing.append(f"HsoWorkspaceClient: {provenance.harness_workspace_error}")
    if missing:
        raise BackendUnavailableError("native backend unavailable: " + "; ".join(missing))


def require_importable(provenance: UpstreamProvenance) -> None:
    """Fail closed if any SCRO module failed to import."""
    missing = [m.name for m in provenance.modules if not m.imported]
    if missing:
        raise HardeningError("SCRO modules unavailable: " + ", ".join(missing))


def harden(
    scro_dir: str | Path | None = None,
    *,
    strict: bool = False,
) -> tuple[dict[str, Any], UpstreamProvenance]:
    """Import the SCRO modules and enforce the fail-closed preconditions."""
    modules, provenance = probe_upstream(scro_dir)
    if not provenance.found:
        raise HardeningError(f"SCRO directory not found: {provenance.upstream_dir}")
    require_importable(provenance)
    if strict:
        require_native_backends(provenance)
    return modules, provenance


def guarded_call(label: str, fn: Any, *args: Any, **kwargs: Any) -> dict[str, Any]:
    """Call a SCRO function and convert any failure into a hard error."""
    try:
        out = fn(*args, **kwargs)
    except HardeningError:
        raise
    except Exception as exc:  # noqa: BLE001 - fail closed on any import-time failure
        raise ScroTransportError(f"call {label!r} failed: {type(exc).__name__}: {exc}") from exc
    return {"label": label, "ok": True, "result": out}


def native_backend(scro_dir: str | Path | None = None) -> dict[str, Any]:
    """Wrap the vendored ``libscro`` binary behind a hard, typed boundary.

    Returns the :mod:`lib.native` capability record plus a harness-level
    verdict. The harness never treats the native engine as GNS evidence: it
    reports capability only, so ``theorem_proved`` stays ``False``.
    """
    base = _resolve_scro_dir(scro_dir)
    try:
        native = importlib.import_module("lib.native")
    except Exception as exc:  # noqa: BLE001 - fail closed
        raise HardeningError(f"native wrapper unavailable: {type(exc).__name__}: {exc}") from exc
    info = native.probe()
    record = {
        "wrapper": "lib/native.py",
        "path": info.path,
        "abi_version": info.abi_version,
        "licence_expired": info.licence_expired,
        "self_check_ok": info.self_check_ok,
        "engine_ok": info.engine_ok,
        "error": info.error,
        "available": bool(
            info.abi_version >= 1 and info.self_check_ok and not info.licence_expired
        ),
        "theorem_proved": False,
    }
    record["digest"] = sha256_json(record)
    return record


def require_native_libscro(scro_dir: str | Path | None = None) -> dict[str, Any]:
    """Return the native record or raise :class:`BackendUnavailableError`."""
    record = native_backend(scro_dir)
    if not record["available"]:
        raise BackendUnavailableError(f"libscro unavailable: {record['error']}")
    return record


__all__ = [
    "BACKEND_AVAILABLE_STATUS",
    "SCRO_MODULES",
    "UPSTREAM_MODULES",
    "BackendUnavailableError",
    "HardeningError",
    "UpstreamModule",
    "UpstreamProvenance",
    "default_scro_dir",
    "default_upstream_dir",
    "guarded_call",
    "harden",
    "native_backend",
    "probe_upstream",
    "require_importable",
    "require_native_libscro",
    "require_native_backends",
]

#: Convenience booleans exposed to the GNS analytic layer.
BACKEND_AVAILABLE_STATUS = ("available", "unavailable")
