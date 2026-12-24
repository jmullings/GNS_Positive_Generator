"""Singleton loading and flat-call transport for the GNS SCRO stack.

The reference project aliases the interface module under a canonical name so a
single pool is shared across import paths. We keep the same pattern and expose
``scro_flat_call`` over an op registry so the CLI, validators and tests all use
one transport.
"""
from __future__ import annotations

import re
import sys
import threading
from pathlib import Path
from typing import Any, Mapping

from . import gns_ops
from . import analysis as _analysis
from .ledger import OpRegistry, OpSpec, RequirementLedger
from .typed import JsonObject, ScroClient, ScroTransportError, jsonable_object

_CANONICAL_NAME = "_scro_file_" + re.sub(r"\W", "_", str(Path(__file__).resolve()))
_POOL_LOCK = threading.Lock()
_REGISTRY = OpRegistry()
_LEDGER = RequirementLedger()


def _op_version() -> dict[str, Any]:
    import platform

    return {
        "engine": "gns-scro-lib",
        "version": "1.0.0",
        "python": platform.python_version(),
        "scope": "FINITE_DIMENSIONAL_ONLY",
        "theorem_proved": False,
    }


def _op_ledger() -> dict[str, Any]:
    return {"requirements": _LEDGER.to_dict()}


_REGISTRY.register(
    OpSpec(
        code="scro.version",
        description="Report the SCRO transport/engine version and scope.",
        required_kwargs=(),
        handler=_op_version,
    ),
    aliases=("version",),
)
_REGISTRY.register(
    OpSpec(
        code="scro.ledger",
        description="Return the requirement ledger snapshot.",
        required_kwargs=(),
        handler=_op_ledger,
    ),
    aliases=("ledger",),
)


def _op_native_capabilities() -> dict[str, Any]:
    """Report the vendored ``libscro`` backend capability (no claim widening)."""
    out = _analysis.native_capabilities()
    out["scope"] = "FINITE_DIMENSIONAL_ONLY"
    out["theorem_proved"] = False
    return out


_REGISTRY.register(
    OpSpec(
        code="gns.native_capabilities",
        description="Report native libscro backend capability and probe state.",
        required_kwargs=(),
        handler=_op_native_capabilities,
    ),
    aliases=("native_capabilities",),
)

def _register_gns_ops() -> None:
    """Register the GNS analytic ops (closed set, see ``gns_ops.GNS_OP_CODES``)."""
    for code in gns_ops.GNS_OP_CODES:
        handler = gns_ops.registered_ops()[code]
        _REGISTRY.register(
            OpSpec(
                code=code,
                description=f"GNS analytic op {code}",
                required_kwargs=(),
                handler=handler,
            )
        )



_register_gns_ops()


def canonical_module_name() -> str:
    return _CANONICAL_NAME


def adopt_loaded_module(module: Any) -> Any:
    """Register ``module`` under the canonical name (singleton pool protocol)."""
    sys.modules.setdefault(_CANONICAL_NAME, module)
    return sys.modules[_CANONICAL_NAME]


def registry() -> OpRegistry:
    return _REGISTRY


def ledger() -> RequirementLedger:
    return _LEDGER


def validate_flat_request(request: Mapping[str, Any]) -> dict[str, Any]:
    """Validate the flat request envelope before dispatch."""
    if not isinstance(request, Mapping):
        raise TypeError("flat request must be a mapping")
    op = request.get("op")
    payload = request.get("payload", {})
    if not isinstance(op, str) or not op:
        raise ScroTransportError("flat request requires a non-empty 'op'")
    if not isinstance(payload, Mapping):
        raise ScroTransportError("flat request 'payload' must be a mapping")
    return {"op": op, "payload": dict(payload)}


def scro_flat_call(request: Mapping[str, Any]) -> JsonObject:
    """Dispatch a flat request against the pool registry (thread-safe)."""
    envelope = validate_flat_request(request)
    with _POOL_LOCK:
        try:
            out = _REGISTRY.dispatch(envelope["op"], envelope["payload"])
        except (KeyError, ValueError, TypeError) as exc:
            raise ScroTransportError(str(exc)) from exc
    return jsonable_object({"ok": True, **out})


def open_client() -> ScroClient:
    return ScroClient.open(scro_flat_call, name="gns-scro-lib", version="1.0.0")
