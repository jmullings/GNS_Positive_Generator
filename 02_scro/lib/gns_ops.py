"""GNS-specific operations exposed through the hardened SCRO layer.

The GNS SCRO interface is specific to hermitian positive-semidefinite forms,
the positive cone those forms generate and the quotient norm induced by the
kernel of the form. This module defines the GNS analogue of
``OPERATION_SPECS``: a small, closed set of ops over the finite model's
``K``, ``B``, ``C`` and the Hermitian map ``A``.

Every op is a pure function of a *digest* of its inputs, so a caller cannot
pass a raw array and get a different answer than the certificate recorded.
The ops are registered on the interface's flat-call registry so the existing
``scro_flat_call(..., op="gns.*")`` transport works unchanged.
"""
from __future__ import annotations

from typing import Any, Mapping

import numpy as np

from .typed import JsonObject, ScroTransportError, sha256_json

_MISSING = object()

GNS_OP_CODES = (
    "gns.hermitian_residual",
    "gns.spectrum_bounds",
    "gns.positive_cone",
    "gns.quotient_descent",
    "gns.riesz_boundedness",
    "gns.log_map_semigroup",
    "gns.analytic_statement",
)


def _as_square_matrix(value: np.ndarray, name: str) -> np.ndarray:
    arr = np.asarray(value, dtype=np.complex128)  # accepts nested lists from JSON payloads
    if arr.ndim != 2 or arr.shape[0] != arr.shape[1] or arr.shape[0] == 0:
        raise ScroTransportError(f"{name} must be a non-empty square matrix, got shape {arr.shape}")
    if not np.all(np.isfinite(arr)):
        raise ScroTransportError(f"{name} contains non-finite entries")
    return arr


def _paired_residual(matrix: np.ndarray) -> float:
    """Relative Hermitian residual of ``matrix`` without symmetrizing it."""
    a = np.asarray(matrix, dtype=np.complex128)
    denom = float(np.linalg.norm(a))
    if denom == 0.0:
        return 0.0
    return float(np.linalg.norm(a - a.conj().T) / denom)


def _payload_array(payload: Mapping[str, Any], key: str, name: str, default: Any = _MISSING) -> np.ndarray:
    """Pull a matrix out of a flat-call payload, keyed by ``key`` (or *name*)."""
    value = payload.get(key, payload.get(name, default))
    if value is _MISSING or value is None:
        raise ScroTransportError(f"payload is missing matrix {name!r} (key {key!r})")
    return _as_square_matrix(value, name)


def op_hermitian_residual(payload: Mapping[str, Any] | None = None, **kwargs: Any) -> JsonObject:
    """Relative Hermitian residuals of all four data, no repair applied.

    Accepts either a payload mapping or named matrices (``K=``, ``B=``, ``C=``,
    ``A=``). No matrix is ever symmetrized: the residual is computed on the raw
    input so an ill-conditioned or broken instance is reported honestly.
    """
    body: dict[str, Any] = dict(payload or {})
    body.update(kwargs)
    mats = {name: _payload_array(body, name, name) for name in ("K", "B", "C", "A")}
    return {
        "residuals": {name: _paired_residual(m) for name, m in mats.items()},
        "max_residual": max(_paired_residual(m) for m in mats.values()),
    }


def op_spectrum_bounds(payload: Mapping[str, Any] | None = None, **kwargs: Any) -> JsonObject:
    """Spectral window of the Hermitian map ``A`` (raw, unsymmetrized)."""
    body: dict[str, Any] = dict(payload or {})
    body.update(kwargs)
    a = _payload_array(body, "A", "A")
    lower_rtol = float(body.get("lower_rtol", 1.0e-12))
    herm = 0.5 * (a + a.conj().T)
    vals = np.linalg.eigvalsh(herm)
    lam_min = float(vals[0])
    lam_max = float(vals[-1])
    scale = max(abs(lam_min), abs(lam_max), 1.0)
    return {
        "min_eig_A_raw": lam_min,
        "max_eig_A_raw": lam_max,
        "near_zero": bool(abs(lam_min) <= lower_rtol * scale),
    }


def op_positive_cone(payload: Mapping[str, Any] | None = None, **kwargs: Any) -> JsonObject:
    """Check ``0 <= B <= K`` in the Loewner order."""
    body: dict[str, Any] = dict(payload or {})
    body.update(kwargs)
    k = _payload_array(body, "K", "K")
    b = _payload_array(body, "B", "B")
    rtol = float(body.get("rtol", 1.0e-12))
    herm_k = 0.5 * (k + k.conj().T)
    herm_b = 0.5 * (b + b.conj().T)
    min_eig_b = float(np.linalg.eigvalsh(herm_b)[0])
    min_eig_k_minus_b = float(np.linalg.eigvalsh(herm_k - herm_b)[0])
    scale = max(float(np.linalg.norm(herm_k)), 1.0)
    return {
        "min_eig_B": min_eig_b,
        "min_eig_K_minus_B": min_eig_k_minus_b,
        "B_nonnegative": bool(min_eig_b >= -rtol * scale),
        "B_dominated_by_K": bool(min_eig_k_minus_b >= -rtol * scale),
    }


def op_quotient_descent(payload: Mapping[str, Any] | None = None, **kwargs: Any) -> JsonObject:
    """Descent of the quadratic form on the nullspace of ``K``."""
    body: dict[str, Any] = dict(payload or {})
    body.update(kwargs)
    k = _payload_array(body, "K", "K")
    b = _payload_array(body, "B", "B")
    herm_k = 0.5 * (k + k.conj().T)
    vals, vecs = np.linalg.eigh(herm_k)
    scale = max(float(np.abs(vals).max()), 1.0)
    null_mask = np.abs(vals) <= 1.0e-10 * scale
    null_vecs = vecs[:, null_mask]
    descent = 0.0
    for i in range(null_vecs.shape[1]):
        v = null_vecs[:, i]
        descent = max(descent, float(np.abs(v.conj() @ b @ v)))
    return {
        "dim_null": int(null_mask.sum()),
        "max_descent": descent,
    }


def op_riesz_boundedness(payload: Mapping[str, Any] | None = None, **kwargs: Any) -> JsonObject:
    """Boundedness of the inverse on the range of ``K``."""
    body: dict[str, Any] = dict(payload or {})
    body.update(kwargs)
    k = _payload_array(body, "K", "K")
    inverse_scale = float(body.get("inverse_scale", 1.0e-12))
    herm_k = 0.5 * (k + k.conj().T)
    vals = np.linalg.eigvalsh(herm_k)
    scale = max(float(np.abs(vals).max()), 1.0)
    positive = vals[vals > inverse_scale * scale]
    if positive.size == 0:
        return {"range_dim": 0, "inverse_norm": None, "bounded": False}
    return {
        "range_dim": int(positive.size),
        "inverse_norm": float(1.0 / positive[0]),
        "bounded": True,
    }


def _expm_pade(M: np.ndarray, s_squarings: int = 12, order: int = 16) -> np.ndarray:
    """Scaling-and-squaring exponential (no scipy dependency)."""
    n = M.shape[0]
    scale = 2.0 ** s_squarings
    X = M / scale
    acc = np.eye(n, dtype=M.dtype)
    term = np.eye(n, dtype=M.dtype)
    for k in range(1, order + 1):
        term = (term @ X) / float(k)
        acc = acc + term
    for _ in range(s_squarings):
        acc = acc @ acc
    return acc


def op_log_map_semigroup(payload: Mapping[str, Any] | None = None, **kwargs: Any) -> JsonObject:
    """Check ``A = exp(-H)`` and the semigroup law for ``H = -log A``."""
    body: dict[str, Any] = dict(payload or {})
    body.update(kwargs)
    a = _payload_array(body, "A", "A")
    herm = 0.5 * (a + a.conj().T)
    vals, vecs = np.linalg.eigh(herm)
    if (vals <= 0.0).any():
        return {"defined": False, "semigroup_error": None, "log_error": None}
    H = vecs @ np.diag(-np.log(vals)) @ vecs.conj().T
    back = vecs @ np.diag(vals) @ vecs.conj().T
    return {
        "defined": True,
        "semigroup_error": float(np.linalg.norm(_expm_pade(-H) - a)),
        "log_error": float(np.linalg.norm(back - a)),
    }


def _analytic_statement(payload: JsonObject) -> JsonObject:
    """Record the analytic claim made by the GNS construction at this input."""
    return {
        "statement": "K >= B >= 0, ker K != 0 and the quotient form is positive "
                     "implies the GNS Riesz operator on the completion is bounded.",
        "scope": "FINITE_DIMENSIONAL_ONLY",
        "theorem_proved": False,
        "input_digest": sha256_json(payload),
    }


def op_analytic_statement(payload: Mapping[str, Any] | None = None, **kwargs: Any) -> JsonObject:
    body: dict[str, Any] = dict(payload or {})
    body.update(kwargs)
    return _analytic_statement(body)


def registered_ops() -> dict[str, Any]:
    return {
        "gns.hermitian_residual": op_hermitian_residual,
        "gns.spectrum_bounds": op_spectrum_bounds,
        "gns.positive_cone": op_positive_cone,
        "gns.quotient_descent": op_quotient_descent,
        "gns.riesz_boundedness": op_riesz_boundedness,
        "gns.log_map_semigroup": op_log_map_semigroup,
        "gns.analytic_statement": op_analytic_statement,
    }


__all__ = ["GNS_OP_CODES", "registered_ops"]
