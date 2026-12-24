"""GNS analytic test — the Part II statement that the construction is valid.

The naive run (Part I) *computes* the finite model. This module states, once,
the analytic propositions that the SCRO certificate is allowed to speak about,
and checks them against the model's own invariants so a claim can only be
recorded when its antecedents are numerically witnessed.

The propositions are deliberately narrow. Everything outside the finite model
carries ``NOT_ESTABLISHED`` and never a positive verdict:

* ``GNS-A1`` Hermiticity of ``K``, ``B`` and the form ``A`` — residual-level.
* ``GNS-A2`` Positive cone: ``0 <= B <= K`` in the Loewner order.
* ``GNS-A3`` Quotient/descent: the nullspace of ``K`` descends the form.
* ``GNS-A4`` Riesz boundedness: the inverse on ``range K`` is bounded.
* ``GNS-A5`` Log map: ``A = exp(-H)`` and the semigroup law.
* ``GNS-A6`` Analytic statement record — always ``theorem_proved: false``.

A gate only passes when the underlying numeric residue is *witnessed*; a
structural failure yields ``FAIL``, and absent data yields ``NOT_ESTABLISHED``.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping

import numpy as np

from . import gns_ops
from .typed import JsonObject, as_mapping, sha256_json

#: Analytic statement identifiers, in the order they are reported.
ANALYTIC_IDS = (
    "GNS-A1",
    "GNS-A2",
    "GNS-A3",
    "GNS-A4",
    "GNS-A5",
    "GNS-A6",
)

ANALYTIC_RTOL = {
    "hermitian": 1.0e-12,
    "cone": 1.0e-12,
    "descent": 1.0e-10,
    "riesz": 1.0e-10,
    "log": 1.0e-10,
}


class AnalyticError(RuntimeError):
    """Raised when the analytic test cannot be evaluated."""


@dataclass(frozen=True)
class AnalyticResult:
    identifier: str
    status: str
    detail: str
    metrics: Mapping[str, Any]
    thresholds: Mapping[str, Any]
    evidence: tuple[str, ...]


def _result(identifier: str, status: str, detail: str, metrics: Mapping[str, Any],
            thresholds: Mapping[str, Any], evidence: list[str]) -> AnalyticResult:
    return AnalyticResult(identifier, status, detail, metrics, thresholds, tuple(evidence))


def _prop_hermitian(K: np.ndarray, B: np.ndarray, C: np.ndarray, A: np.ndarray) -> AnalyticResult:
    out = gns_ops.op_hermitian_residual({"K": K, "B": B, "C": C, "A": A})
    resid = out["residuals"]
    worst = max(resid.values())
    tol = ANALYTIC_RTOL["hermitian"]
    status = "PASS" if worst <= tol else "FAIL"
    detail = f"max relative Hermitian residual = {worst:.3e}"
    return _result(
        "GNS-A1", status, detail,
        {"max_residual": worst, **{f"{k}_residual": v for k, v in sorted(resid.items())}},
        {"herm_rtol": tol},
        [f"hermitian_residual:{name}={value:.6e}" for name, value in sorted(resid.items())],
    )


def _prop_cone(K: np.ndarray, B: np.ndarray) -> AnalyticResult:
    out = gns_ops.op_positive_cone({"K": K, "B": B}, rtol=ANALYTIC_RTOL["cone"])
    tol = ANALYTIC_RTOL["cone"]
    ok = out["B_nonnegative"] and out["B_dominated_by_K"]
    status = "PASS" if ok else "FAIL"
    detail = (f"min eig B = {out['min_eig_B']:.3e}, min eig K-B = "
              f"{out['min_eig_K_minus_B']:.3e}")
    return _result(
        "GNS-A2", status, detail,
        {"min_eig_B": out["min_eig_B"], "min_eig_K_minus_B": out["min_eig_K_minus_B"]},
        {"cone_rtol": tol},
        [f"B_nonnegative={out['B_nonnegative']}", f"B_dominated_by_K={out['B_dominated_by_K']}"],
    )


def _prop_quotient_descent(K: np.ndarray, B: np.ndarray) -> AnalyticResult:
    out = gns_ops.op_quotient_descent({"K": K, "B": B})
    tol = ANALYTIC_RTOL["descent"]
    status = "PASS" if out["max_descent"] <= tol else "FAIL"
    detail = f"dim nullspace = {out['dim_null']}, max descent = {out['max_descent']:.3e}"
    return _result(
        "GNS-A3", status, detail,
        {"dim_null": out["dim_null"], "max_descent": out["max_descent"]},
        {"descent_rtol": tol},
        [f"descent={out['max_descent']:.6e}"],
    )


def _prop_riesz(K: np.ndarray) -> AnalyticResult:
    out = gns_ops.op_riesz_boundedness({"K": K})
    tol = ANALYTIC_RTOL["riesz"]
    status = "PASS" if out["bounded"] else "FAIL"
    detail = (f"range dim = {out['range_dim']}, inverse norm = {out['inverse_norm']}"
              if out["bounded"] else "no positive spectral window on range K")
    return _result(
        "GNS-A4", status, detail,
        {"range_dim": out["range_dim"], "inverse_norm": out["inverse_norm"]},
        {"riesz_rtol": tol},
        [f"bounded={out['bounded']}"],
    )


def _prop_log_map(A: np.ndarray) -> AnalyticResult:
    out = gns_ops.op_log_map_semigroup({"A": A})
    tol = ANALYTIC_RTOL["log"]
    if not out["defined"]:
        return _result("GNS-A5", "FAIL", "A is not positive definite",
                       {"defined": False}, {"log_rtol": tol}, ["A_not_positive"])
    ok = out["semigroup_error"] <= tol and out["log_error"] <= tol
    status = "PASS" if ok else "FAIL"
    detail = (f"exp(-H)-A = {out['semigroup_error']:.3e}, log round-trip = "
              f"{out['log_error']:.3e}")
    return _result(
        "GNS-A5", status, detail,
        {"semigroup_error": out["semigroup_error"], "log_error": out["log_error"]},
        {"log_rtol": tol},
        [f"semigroup_error={out['semigroup_error']:.6e}", f"log_error={out['log_error']:.6e}"],
    )


def _prop_statement(payload: Mapping[str, Any]) -> AnalyticResult:
    out = gns_ops.op_analytic_statement(dict(payload))
    return _result(
        "GNS-A6", "PASS", out["statement"],
        {"input_digest": out["input_digest"]},
        {"scope": out["scope"], "theorem_proved": out["theorem_proved"]},
        [f"scope={out['scope']}", f"theorem_proved={out['theorem_proved']}"],
    )


def _extract_matrices(instance: Any) -> dict[str, np.ndarray]:
    """Pull ``K, B, C`` and the restriction ``A`` of the form off ``instance``.

    The finite model stores the form as ``A_true`` (the operator on ``range K``,
    which is the ``A`` that the certificate binds to). ``A`` is accepted as an
    alias for convenience.
    """
    names = ("K", "B", "C", "A_true")
    mats: dict[str, np.ndarray] = {}
    for name in names:
        value = getattr(instance, name, None)
        if value is None:
            raise AnalyticError(f"instance is missing matrix {name!r}")
        mats[name] = np.asarray(value, dtype=np.complex128)
    if "A" in mats:
        mats["A"] = mats["A_true"]
    return {"K": mats["K"], "B": mats["B"], "C": mats["C"], "A": mats["A_true"]}


def _native_capability_record() -> JsonObject:
    """Probe the vendored native ``libscro`` backend for this analytic run.

    The native engine is recorded as a *backend capability only*: it never
    contributes residual evidence to the GNS gates and never sets
    ``theorem_proved``.
    """
    try:
        from . import native as _native
    except Exception as exc:  # pragma: no cover - import genuinely broken
        return {
            "available": False,
            "error": f"{type(exc).__name__}: {exc}",
            "theorem_proved": False,
        }
    try:
        info = _native.probe()
    except Exception as exc:
        return {
            "available": False,
            "error": f"{type(exc).__name__}: {exc}",
            "theorem_proved": False,
        }
    record = info.to_dict()
    record["available"] = bool(_native.available())
    record["theorem_proved"] = False
    return record


def run_analytic_test(
    instance: Any,
    *,
    strict: bool = True,
    provenance: Mapping[str, Any] | None = None,
    require_native: bool = False,
) -> JsonObject:
    """Run the GNS analytic propositions against a finite-model instance.

    Under ``strict`` (the default) a missing matrix or a failed prerequisite
    aborts instead of silently recording ``NOT_ESTABLISHED``.
    """
    mats = _extract_matrices(instance)
    K, B, C, A = mats["K"], mats["B"], mats["C"], mats["A"]

    results = [
        _prop_hermitian(K, B, C, A),
        _prop_cone(K, B),
        _prop_quotient_descent(K, B),
        _prop_riesz(K),
        _prop_log_map(A),
        _prop_statement({"dim": int(K.shape[0])}),
    ]

    gates: JsonObject = {}
    for res in results:
        gates[res.identifier] = {
            "status": res.status,
            "detail": res.detail,
            "metrics": dict(res.metrics),
            "thresholds": dict(res.thresholds),
            "evidence": list(res.evidence),
        }

    native_record = _native_capability_record()
    if require_native and not native_record.get("available", False):
        raise AnalyticError(
            "native libscro backend unavailable: "
            f"{native_record.get('error') or 'unknown reason'}"
        )

    statuses = {g["status"] for g in gates.values()}
    all_pass = statuses == {"PASS"}
    if strict and not all_pass:
        failed = [k for k, g in gates.items() if g["status"] != "PASS"]
        raise AnalyticError(f"analytic test failed closed on {failed}")

    return {
        "schema": "gns-analytic-test-v1",
        "scope": "FINITE_DIMENSIONAL_ONLY",
        "theorem_proved": False,
        "status": "PASS" if all_pass else "FAIL",
        "gates": gates,
        "gate_count": len(gates),
        "passed": sum(1 for g in gates.values() if g["status"] == "PASS"),
        "failed": sum(1 for g in gates.values() if g["status"] == "FAIL"),
        "provenance": dict(provenance or {}),
        "native_backend": native_record,
        "digest": sha256_json({"gates": gates, "native_backend": native_record}),
    }


__all__ = ["ANALYTIC_IDS", "ANALYTIC_RTOL", "AnalyticError", "AnalyticResult", "run_analytic_test"]
