"""Evidence verdicts, digests and gate-bound claims."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping

from .typed import JsonObject, as_mapping, sha256_json


class ExactnessVerdict(str, Enum):
    EXACT = "EXACT"
    APPROXIMATE = "APPROXIMATE"
    FAILED = "FAILED"


class ConvergenceVerdict(str, Enum):
    CONVERGED = "CONVERGED"
    NOT_CONVERGED = "NOT_CONVERGED"
    NOT_RUN = "NOT_RUN"


class ValidationStatus(str, Enum):
    SCRO_CERTIFIED = "SCRO_CERTIFIED"
    FINITE_DIAGNOSTIC = "FINITE_DIAGNOSTIC"
    NOT_ESTABLISHED = "NOT_ESTABLISHED"
    FAILED = "FAILED"


@dataclass(frozen=True)
class Regime:
    name: str
    description: str
    claim: str


REGIMES = (
    Regime("finite", "Finite-dimensional GNS reconstruction", "FINITE_DIAGNOSTIC"),
    Regime("scro", "SCRO computational certificate", "SCRO_CERTIFIED"),
    Regime("infinite", "Infinite-dimensional completion", "NOT_ESTABLISHED"),
)


def digest(payload: Any) -> str:
    return sha256_json(payload)


def finite_or_none(value: Any) -> float | None:
    try:
        out = float(value)
    except (TypeError, ValueError):
        return None
    if out != out or out in (float("inf"), float("-inf")):
        return None
    return out


def fmt_sci(value: Any, digits: int = 3) -> str:
    v = finite_or_none(value)
    if v is None:
        return "n/a"
    return f"{v:.{digits}e}"


def summarize_gates(gates: Mapping[str, Any]) -> JsonObject:
    rows = {}
    for name, gate in sorted(gates.items()):
        g = as_mapping(gate)
        rows[name] = {
            "status": g.get("status", "NOT_RUN"),
            "detail": g.get("detail", ""),
            "evidence_count": len(g.get("evidence", []) or []),
        }
    return {
        "gate_count": len(rows),
        "passed": sum(1 for r in rows.values() if r["status"] == "PASS"),
        "failed": sum(1 for r in rows.values() if r["status"] == "FAIL"),
        "gates": rows,
    }


def claim_matrix(records: Mapping[str, Mapping[str, Any]]) -> JsonObject:
    """Map layered claim labels to their evidence digests."""
    return {
        name: {
            "label": as_mapping(rec).get("label", "NOT_ESTABLISHED"),
            "evidence_digest": digest(as_mapping(rec).get("evidence", {})),
            "theorem_proved": bool(as_mapping(rec).get("theorem_proved", False)),
        }
        for name, rec in sorted(records.items())
    }


def verdict_from_gates(gates: Mapping[str, Any]) -> ValidationStatus:
    statuses = [as_mapping(g).get("status") for g in gates.values()]
    if not statuses:
        return ValidationStatus.NOT_ESTABLISHED
    if all(s == "PASS" for s in statuses):
        return ValidationStatus.SCRO_CERTIFIED
    return ValidationStatus.FAILED


# --------------------------------------------------------------------------
# Native libscro capability layer
# --------------------------------------------------------------------------
# The vendored shared object is a *backend capability*: it proves the native
# engine loads, reports its ABI and passes its own self check. It supplies no
# GNS form arithmetic, so it can never lift the evidence label.

try:  # pragma: no cover - import wiring
    from . import native as _native
except Exception as exc:  # noqa: BLE001
    _native = None  # type: ignore[assignment]
    _NATIVE_IMPORT_ERROR = f"{type(exc).__name__}: {exc}"
else:
    _NATIVE_IMPORT_ERROR = None

_NATIVE_INFO = None
_LIBSCRO_ERROR: str | None = None
_HAS_LIBSCRO = False

if _native is not None:
    try:
        _NATIVE_INFO = _native.probe()
        _HAS_LIBSCRO = bool(
            _NATIVE_INFO.abi_version >= 1
            and _NATIVE_INFO.self_check_ok
            and not _NATIVE_INFO.licence_expired
        )
        if not _HAS_LIBSCRO:
            _LIBSCRO_ERROR = _NATIVE_INFO.error or "native probe failed"
    except Exception as exc:  # noqa: BLE001
        _NATIVE_INFO = None
        _HAS_LIBSCRO = False
        _LIBSCRO_ERROR = f"{type(exc).__name__}: {exc}"
else:
    _LIBSCRO_ERROR = _NATIVE_IMPORT_ERROR or "native module unavailable"

#: The harness exposes no workspace backend; the flag stays false so the
#: fail-closed requirement chain never permits a native-only claim.
_HAS_HARNESS_WS = False
_HARNESS_WS_ERROR = "no external harness workspace backend bundled"


def native_capabilities() -> JsonObject:
    """Report the native libscro backend state as a JSON-safe record."""
    info = _NATIVE_INFO
    if info is None:
        return {
            "libscro_available": False,
            "libscro_error": _LIBSCRO_ERROR,
            "native": None,
            "harness_workspace_available": _HAS_HARNESS_WS,
            "harness_workspace_error": _HARNESS_WS_ERROR,
        }
    return {
        "libscro_available": _HAS_LIBSCRO,
        "libscro_error": _LIBSCRO_ERROR,
        "native": info.to_dict(),
        "harness_workspace_available": _HAS_HARNESS_WS,
        "harness_workspace_error": _HARNESS_WS_ERROR,
    }
