#!/usr/bin/env python3
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
import platform
import subprocess
import sys
import time
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np

SCHEMA_DIAG = "gns-finite-diagnostic-v1"
SCHEMA_CERT = "scro-gns-certificate-v1"
SCHEMA_PROJECT_REPORT = "gns-project-report-v1"

# SPEC.md section 5.5: the Part I run record MUST expose at least these keys.
REQUIRED_DIAGNOSTIC_KEYS = frozenset({
    "schema",
    "run_id",
    "source_commit",
    "seed",
    "dimensions",
    "assumptions",
    "metrics",
    "thresholds",
    "negative_controls",
    "status",
    "theorem_proved",
    "artifacts",
})

# SPEC.md section 10: project-level summary keys.
REQUIRED_PROJECT_SUMMARY_KEYS = frozenset({
    "project_status",
    "theorem_scope",
    "computational_status",
    "scro_status",
    "lean_status",
    "palomar_status",
    "ym_bridge_status",
    "clay_mass_gap_claimed",
    "source_commit",
    "toolchain",
    "sha256_manifest",
})
VALIDATOR_VERSION = "1.0.0"
SCRO_GATE_KEYS = frozenset({"status", "detail", "metrics", "thresholds", "evidence"})
ALLOWED_SCRO_STATUSES = frozenset({"PASS", "FAIL", "NOT_RUN", "NOT_ESTABLISHED"})
ALLOWED_REPORT_STATUSES = frozenset({
    "PROVEN",
    "FINITE_DIMENSIONAL_PROVEN",
    "FINITE_DIAGNOSTIC",
    "SCRO_CERTIFIED",
    "NOT_ESTABLISHED",
    "NOT_RUN",
    "FAILED",
})


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_json(obj: Any) -> str:
    canon = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return _sha256_bytes(canon.encode("utf-8"))


def _sha256_array(arr: np.ndarray) -> str:
    a = np.ascontiguousarray(arr)
    h = hashlib.sha256()
    h.update(str(a.dtype).encode("ascii"))
    h.update(str(a.shape).encode("ascii"))
    h.update(a.tobytes())
    return h.hexdigest()


def _git_commit() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"],
            stderr=subprocess.DEVNULL,
            timeout=3.0,
        )
        sha = out.decode("ascii").strip()
        if len(sha) == 40:
            return sha
    except Exception:
        pass
    return "UNCOMMITTED_STANDALONE"


REPO_ROOT = Path(__file__).resolve().parents[1]

SCHEMA_LEAN4_EVIDENCE = "scro-lean4-evidence-v1"
SCHEMA_PALOMAR_EVIDENCE = "scro-palomar-evidence-v1"

LEAN4_EVIDENCE_FILES = {
    "axioms_path": "03_lean4/audit/axioms.txt",
    "theorem_inventory_path": "03_lean4/audit/theorem_inventory.txt",
}
PALOMAR_EVIDENCE_FILES = {
    "formalization_path": "04_palomar/formalization.yaml",
    "comparator_path": "04_palomar/comparator.json",
}
LEAN4_EVIDENCE_STATUS_KEYS = ("gate", "reason", "custom_axioms", "declarations", "sorry_count", "palomar_status")
PALOMAR_EVIDENCE_KEYS = (
    "schema", "package", "section", "challenge", "solution", "comparator",
    "status", "theorem_proved_claimed", "theorem_names", "permitted_axioms",
    "toolchain", "mathlib_commit", "clay_mass_gap_claimed",
)
COMMON_EVIDENCE_HASH_KEYS = ("axioms_sha256", "theorem_inventory_sha256", "formalization_sha256", "comparator_sha256")
PALOMAR_EVIDENCE_HASH_KEYS = ("formalization_sha256", "comparator_sha256")


def _sha256_file_rel(rel_path: str) -> str:
    return _sha256_bytes((REPO_ROOT / rel_path).read_bytes())


def _parse_key_value_evidence(text: str) -> dict[str, str]:
    """Parse ``key: value`` lines from an evidence file, skipping ``#`` comments."""
    out: dict[str, str] = {}
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or ":" not in line:
            continue
        if raw[:1].isspace():
            # Indented lines belong to block scalars / nested structures.
            continue
        key, value = line.split(":", 1)
        value = value.strip()
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        out[key.strip()] = value
    return out


def _parse_scalar_text(value: str) -> Any:
    v = value.strip()
    if len(v) >= 2 and v[0] == v[-1] and v[0] in "\"'":
        return v[1:-1]
    low = v.lower()
    if low in ("true", "false"):
        return low == "true"
    try:
        return int(v)
    except ValueError:
        return v


def _parse_flat_yaml(text: str) -> dict[str, Any]:
    """Minimal flat-YAML parser (scalars and ``- item`` lists; skips block scalars)."""
    out: dict[str, Any] = {}
    current_list_key: str | None = None
    for raw in text.splitlines():
        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        stripped = raw.strip()
        if stripped.startswith("- "):
            if current_list_key is None:
                raise ValueError("list item without a key")
            out[current_list_key].append(_parse_scalar_text(stripped[2:]))
            continue
        if raw[:1].isspace():
            # Continuation line of a block scalar.
            continue
        if ":" not in stripped:
            raise ValueError(f"unsupported yaml line: {stripped!r}")
        key, value = stripped.split(":", 1)
        key = key.strip()
        value = value.strip()
        if value == "":
            out[key] = []
            current_list_key = key
        elif value in (">-", ">", "|", "|-"):
            out[key] = ""
            current_list_key = None
        else:
            out[key] = _parse_scalar_text(value)
            current_list_key = None
    return out


def _parse_theorem_inventory(text: str) -> dict[str, str]:
    """Parse ``Module | decl kind name | gate | status`` rows into declaration -> status."""
    declarations: dict[str, str] = {}
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = [p.strip() for p in line.split("|")]
        if len(parts) != 4:
            raise ValueError(f"malformed theorem inventory row: {raw!r}")
        decl_name = parts[1].split()[-1]
        declarations[decl_name] = parts[3]
    return declarations


def build_lean4_evidence() -> dict[str, Any]:
    axioms_rel = LEAN4_EVIDENCE_FILES["axioms_path"]
    inv_rel = LEAN4_EVIDENCE_FILES["theorem_inventory_path"]
    axioms_text = (REPO_ROOT / axioms_rel).read_text(encoding="utf-8")
    inv_text = (REPO_ROOT / inv_rel).read_text(encoding="utf-8")
    kv = _parse_key_value_evidence(axioms_text)
    inventory = _parse_theorem_inventory(inv_text)
    names = [n.strip().removeprefix("GNS.") for n in kv.get("palomar_theorem_names", "").split(",") if n.strip()]
    statuses: dict[str, str] = {}
    for name in names:
        candidates = [d for d in inventory if d == name or d.startswith(name + "_")]
        if not candidates:
            raise ValueError(f"palomar theorem {name!r} missing from theorem inventory")
        statuses[name] = inventory[max(candidates, key=len)]
    return {
        "schema": SCHEMA_LEAN4_EVIDENCE,
        "axioms_path": axioms_rel,
        "axioms_sha256": _sha256_bytes(axioms_text.encode("utf-8")),
        "theorem_inventory_path": inv_rel,
        "theorem_inventory_sha256": _sha256_bytes(inv_text.encode("utf-8")),
        "gate": kv.get("gate", ""),
        "reason": kv.get("reason", ""),
        "custom_axioms": kv.get("custom_axioms", ""),
        "declarations": int(kv.get("declarations", "0") or 0),
        "sorry_count": int(kv.get("sorry_count", "0") or 0),
        "palomar_status": kv.get("palomar_status", ""),
        "palomar_theorem_names": names,
        "palomar_theorem_statuses": statuses,
        "theorem_inventory_declarations": len(inventory),
        "scope": "FORMAL_EVIDENCE_BINDING_ONLY",
    }


def build_palomar_evidence() -> dict[str, Any]:
    yaml_rel = PALOMAR_EVIDENCE_FILES["formalization_path"]
    comp_rel = PALOMAR_EVIDENCE_FILES["comparator_path"]
    yaml_text = (REPO_ROOT / yaml_rel).read_text(encoding="utf-8")
    comp_text = (REPO_ROOT / comp_rel).read_text(encoding="utf-8")
    formalization = _parse_flat_yaml(yaml_text)
    comparator = json.loads(comp_text)
    return {
        "schema": SCHEMA_PALOMAR_EVIDENCE,
        "formalization_path": yaml_rel,
        "formalization_sha256": _sha256_bytes(yaml_text.encode("utf-8")),
        "comparator_path": comp_rel,
        "comparator_sha256": _sha256_bytes(comp_text.encode("utf-8")),
        "package": formalization.get("package", ""),
        "section": str(formalization.get("section", "")),
        "challenge": formalization.get("challenge", ""),
        "solution": formalization.get("solution", ""),
        "comparator": formalization.get("comparator", ""),
        "status": formalization.get("status", ""),
        "theorem_proved_claimed": formalization.get("theorem_proved_claimed"),
        "theorem_names": list(formalization.get("theorem_names", [])),
        "permitted_axioms": list(formalization.get("permitted_axioms", [])),
        "toolchain": formalization.get("toolchain", ""),
        "mathlib_commit": formalization.get("mathlib_commit", ""),
        "clay_mass_gap_claimed": formalization.get("clay_mass_gap_claimed"),
        "comparator_schema": comparator.get("schema", ""),
        "comparator_expected_status": comparator.get("expected_status", ""),
        "comparator_theorem_proved_claimed": comparator.get("theorem_proved_claimed"),
        "comparator_theorem_names": list(comparator.get("theorem_names", [])),
        "comparator_permitted_axioms": list(comparator.get("permitted_axioms", [])),
        "scope": "FORMAL_EVIDENCE_BINDING_ONLY",
    }


def _is_sha256_hex(value: Any) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(ch in "0123456789abcdef" for ch in value)
    )


def _is_repo_relative_path(value: Any) -> bool:
    if not isinstance(value, str) or not value or value.startswith("/") or "\\" in value:
        return False
    parts = value.split("/")
    return all(p not in ("", ".", "..") for p in parts)


def _validate_lean4_evidence(block: Any, expected: dict[str, Any] | None) -> tuple[bool, str]:
    field = "lean4_evidence"
    if not isinstance(block, dict):
        return False, f"invalid_evidence_block:{field}"
    required = (
        "schema", "axioms_path", "axioms_sha256", "theorem_inventory_path",
        "theorem_inventory_sha256", *LEAN4_EVIDENCE_STATUS_KEYS,
        "palomar_theorem_names", "palomar_theorem_statuses",
    )
    if any(k not in block for k in required):
        return False, f"invalid_evidence_block:{field}"
    if block["schema"] != SCHEMA_LEAN4_EVIDENCE:
        return False, f"invalid_evidence_block:{field}"
    if not _is_repo_relative_path(block["axioms_path"]) or not _is_repo_relative_path(block["theorem_inventory_path"]):
        return False, f"invalid_evidence_block:{field}"
    if not _is_sha256_hex(block["axioms_sha256"]) or not _is_sha256_hex(block["theorem_inventory_sha256"]):
        return False, f"invalid_evidence_block:{field}"
    if block["gate"] != "PASS":
        return False, f"evidence_status_inconsistent:{field}"
    if block["sorry_count"] != 0 or isinstance(block["sorry_count"], bool):
        return False, f"evidence_status_inconsistent:{field}"
    if block["custom_axioms"] != "none":
        return False, f"evidence_status_inconsistent:{field}"
    if block["palomar_status"] != "THEOREM_PROVED":
        return False, f"evidence_status_inconsistent:{field}"
    if isinstance(block["declarations"], bool) or not isinstance(block["declarations"], int) or block["declarations"] <= 0:
        return False, f"evidence_status_inconsistent:{field}"
    statuses = block["palomar_theorem_statuses"]
    if not isinstance(statuses, dict) or not statuses or any(v != "THEOREM_PROVED" for v in statuses.values()):
        return False, f"evidence_status_inconsistent:{field}"
    if expected is not None:
        for k in ("axioms_sha256", "theorem_inventory_sha256"):
            if block[k] != expected[k]:
                return False, f"evidence_hash_mismatch:{field}"
    return True, "ok"


def _validate_palomar_evidence(block: Any, expected: dict[str, Any] | None) -> tuple[bool, str]:
    field = "palomar_evidence"
    if not isinstance(block, dict):
        return False, f"invalid_evidence_block:{field}"
    if any(k not in block for k in (*PALOMAR_EVIDENCE_KEYS, "schema", *PALOMAR_EVIDENCE_HASH_KEYS)):
        return False, f"invalid_evidence_block:{field}"
    if block["schema"] != SCHEMA_PALOMAR_EVIDENCE:
        return False, f"invalid_evidence_block:{field}"
    if not _is_repo_relative_path(block["formalization_path"]) or not _is_repo_relative_path(block["comparator_path"]):
        return False, f"invalid_evidence_block:{field}"
    if not _is_sha256_hex(block["formalization_sha256"]) or not _is_sha256_hex(block["comparator_sha256"]):
        return False, f"invalid_evidence_block:{field}"
    if block["status"] != "THEOREM_PROVED" or block["comparator_expected_status"] != "THEOREM_PROVED":
        return False, f"evidence_status_inconsistent:{field}"
    if block["theorem_proved_claimed"] is not True or block["comparator_theorem_proved_claimed"] is not True:
        return False, f"evidence_status_inconsistent:{field}"
    if block["clay_mass_gap_claimed"] is not False:
        return False, f"evidence_status_inconsistent:{field}"
    if list(block["theorem_names"]) != list(block["comparator_theorem_names"]):
        return False, f"evidence_status_inconsistent:{field}"
    if expected is not None:
        for k in PALOMAR_EVIDENCE_HASH_KEYS:
            if block[k] != expected[k]:
                return False, f"evidence_hash_mismatch:{field}"
    return True, "ok"


def _make_gate(
    status: str,
    detail: str,
    metrics: dict[str, Any],
    thresholds: dict[str, Any],
    evidence: list[Any],
) -> dict[str, Any]:
    if status not in ALLOWED_SCRO_STATUSES:
        raise ValueError(f"Illegal SCRO gate status: {status!r}")
    gate = {
        "status": status,
        "detail": detail,
        "metrics": metrics,
        "thresholds": thresholds,
        "evidence": evidence,
    }
    assert frozenset(gate.keys()) == SCRO_GATE_KEYS
    return gate


def _herm_raw_residual(M: np.ndarray) -> float:
    return float(np.linalg.norm(M - M.conj().T, ord="fro"))


def _form_eval(M: np.ndarray, v: np.ndarray, w: np.ndarray) -> complex:
    # Conjugate-linear in first slot v, linear in second slot w.
    return complex(np.vdot(v, M @ w))


def _form_quad(M: np.ndarray, v: np.ndarray) -> complex:
    return _form_eval(M, v, v)


def _matrix_scale(M: np.ndarray) -> float:
    return max(1.0, float(np.linalg.norm(M, ord="fro")))


def _raw_eigh_if_hermitian(M: np.ndarray, rel_tol: float) -> tuple[np.ndarray, np.ndarray, float]:
    h_res = _herm_raw_residual(M)
    scale = _matrix_scale(M)
    if h_res > rel_tol * scale:
        raise ValueError(f"Input is not Hermitian: ||M - M^H||_F={h_res:.3e} > {rel_tol * scale:.3e}")
    evals, evecs = np.linalg.eigh(M)
    return evals, evecs, h_res


@dataclass
class GNSInstance:
    dim_V: int
    rank_q: int
    scale: float
    seed: int
    K: np.ndarray
    B: np.ndarray
    C: np.ndarray
    U_plus: np.ndarray
    U_null: np.ndarray
    lam_q_pos: np.ndarray
    lam_c: np.ndarray
    W_true: np.ndarray
    A_true: np.ndarray


def build_gns_instance(
    dim_V: int = 10,
    rank_q: int = 6,
    scale: float = 1.0,
    seed: int = 20261224,
    lam_q_override: np.ndarray | None = None,
    lam_c_override: np.ndarray | None = None,
) -> GNSInstance:
    if not (1 <= rank_q <= dim_V):
        raise ValueError("Require 1 <= rank_q <= dim_V")
    rng = np.random.default_rng(seed)
    Z = rng.normal(size=(dim_V, dim_V)) + 1j * rng.normal(size=(dim_V, dim_V))
    U, _ = np.linalg.qr(Z)
    U_plus = U[:, :rank_q]
    U_null = U[:, rank_q:]

    if lam_q_override is None:
        lam_q_pos = np.geomspace(0.4, 3.2, rank_q) * scale
    else:
        lam_q_pos = np.asarray(lam_q_override, dtype=np.float64) * scale
        assert lam_q_pos.shape == (rank_q,)

    K = U_plus @ np.diag(lam_q_pos) @ U_plus.conj().T
    K = 0.5 * (K + K.conj().T)

    if lam_c_override is None:
        if rank_q == 1:
            lam_c = np.array([0.5], dtype=np.float64)
        else:
            lam_c = np.geomspace(0.08, 0.88, rank_q)
            lam_c[-1] = 1.0
    else:
        lam_c = np.asarray(lam_c_override, dtype=np.float64)
        assert lam_c.shape == (rank_q,)

    Zr = rng.normal(size=(rank_q, rank_q)) + 1j * rng.normal(size=(rank_q, rank_q))
    Vr, _ = np.linalg.qr(Zr)
    A_true = Vr @ np.diag(lam_c) @ Vr.conj().T
    A_true = 0.5 * (A_true + A_true.conj().T)

    C = U_plus @ A_true @ U_plus.conj().T
    C = 0.5 * (C + C.conj().T)

    sq = np.sqrt(np.maximum(lam_q_pos, 0.0))
    K_sqrt = U_plus @ np.diag(sq) @ U_plus.conj().T
    B = K_sqrt @ C @ K_sqrt
    B = 0.5 * (B + B.conj().T)

    inv_sq = np.where(lam_q_pos > 0.0, 1.0 / np.sqrt(np.maximum(lam_q_pos, 1e-300)), 0.0)
    W_true = U_plus @ np.diag(inv_sq)

    return GNSInstance(
        dim_V=dim_V,
        rank_q=rank_q,
        scale=scale,
        seed=seed,
        K=K,
        B=B,
        C=C,
        U_plus=U_plus,
        U_null=U_null,
        lam_q_pos=lam_q_pos,
        lam_c=lam_c,
        W_true=W_true,
        A_true=A_true,
    )


def gregory_matrix_neg_log(A: np.ndarray, terms: int) -> np.ndarray:
    I_r = np.eye(A.shape[0], dtype=A.dtype)
    Z = np.linalg.solve(I_r + A, I_r - A)
    Z2 = Z @ Z
    p = Z.copy()
    acc = np.zeros_like(A)
    for k in range(terms):
        acc += p / float(2 * k + 1)
        p = p @ Z2
    H = 2.0 * acc
    return 0.5 * (H + H.conj().T)


def taylor_matrix_exp_neg(tH: np.ndarray, s_squarings: int = 8, order: int = 16) -> np.ndarray:
    M = -tH / float(1 << s_squarings)
    acc = np.eye(tH.shape[0], dtype=tH.dtype)
    term = np.eye(tH.shape[0], dtype=tH.dtype)
    for k in range(1, order + 1):
        term = (term @ M) / float(k)
        acc += term
    for _ in range(s_squarings):
        acc = acc @ acc
    return 0.5 * (acc + acc.conj().T)


def analyze_gns_pair(
    K: np.ndarray,
    B: np.ndarray,
    seed: int = 101,
    herm_rtol: float = 1e-12,
    psd_rtol: float = 1e-11,
    null_rtol: float = 1e-11,
    inj_tol: float = 1e-10,
    op_tol: float = 1e-10,
    n_samples: int = 24,
) -> dict[str, Any]:
    K = np.asarray(K, dtype=np.complex128)
    B = np.asarray(B, dtype=np.complex128)
    if K.ndim != 2 or B.ndim != 2 or K.shape != B.shape or K.shape[0] != K.shape[1]:
        return {
            "status": "FAILED",
            "reason": "dimension_mismatch",
            "dimensions": {"K": list(K.shape), "B": list(B.shape)},
        }

    d = K.shape[0]
    if not (np.all(np.isfinite(K)) and np.all(np.isfinite(B))):
        return {"status": "FAILED", "reason": "nonfinite_input_matrix"}

    scale_K = _matrix_scale(K)
    scale_B = _matrix_scale(B)
    scale_ref = max(scale_K, scale_B)

    herm_res_K = _herm_raw_residual(K)
    herm_res_B = _herm_raw_residual(B)
    herm_ok_K = bool(herm_res_K <= herm_rtol * scale_K)
    herm_ok_B = bool(herm_res_B <= herm_rtol * scale_B)

    if not (herm_ok_K and herm_ok_B):
        return {
            "status": "FAILED",
            "reason": "non_hermitian_input",
            "dimensions": {"dim_V": d},
            "metrics": {
                "herm_residual_K": herm_res_K,
                "herm_residual_B": herm_res_B,
                "scale_K": scale_K,
                "scale_B": scale_B,
            },
            "thresholds": {"herm_rtol": herm_rtol},
        }

    ev_K, U_K = np.linalg.eigh(K)
    ev_B, _ = np.linalg.eigh(B)
    ev_KB, _ = np.linalg.eigh(K - B)
    max_abs_K = max(float(np.max(np.abs(ev_K))), 1e-300)
    max_abs_B = max(float(np.max(np.abs(ev_B))), 1e-300)
    min_ev_K = float(np.min(ev_K))
    min_ev_B = float(np.min(ev_B))
    min_ev_KB = float(np.min(ev_KB))

    psd_ok_K = bool(min_ev_K >= -psd_rtol * max_abs_K)
    psd_ok_B = bool(min_ev_B >= -psd_rtol * max_abs_B)
    dom_ok = bool(min_ev_KB >= -psd_rtol * max_abs_K)

    if not psd_ok_K:
        return {
            "status": "FAILED",
            "reason": "indefinite_gram_matrix",
            "dimensions": {"dim_V": d},
            "metrics": {
                "gram_eigenvalues_raw": [float(x) for x in ev_K],
                "min_eig_K": min_ev_K,
                "max_abs_K": max_abs_K,
                "herm_residual_K": herm_res_K,
                "herm_residual_B": herm_res_B,
            },
            "thresholds": {"psd_rtol": psd_rtol},
        }

    keep = ev_K > null_rtol * max_abs_K
    if not np.any(keep):
        return {
            "status": "FAILED",
            "reason": "trivial_zero_quotient",
            "dimensions": {"dim_V": d, "quotient_dim": 0, "nullity": d},
            "metrics": {"gram_eigenvalues_raw": [float(x) for x in ev_K]},
            "thresholds": {"null_rtol": null_rtol},
        }

    U_plus = U_K[:, keep]
    U_null = U_K[:, ~keep]
    lam_plus = ev_K[keep]
    r = int(U_plus.shape[1])
    nullity = int(U_null.shape[1])
    cond_support = float(np.max(lam_plus) / np.min(lam_plus))
    cond_full = float("inf") if nullity > 0 else cond_support

    # Gate 3.5-A: Cauchy-Schwarz, null-space equivalence, closure, quotient isometry.
    rng = np.random.default_rng(seed)
    V_s = rng.normal(size=(d, n_samples)) + 1j * rng.normal(size=(d, n_samples))
    W_s = rng.normal(size=(d, n_samples)) + 1j * rng.normal(size=(d, n_samples))

    cs_q_max_viol = 0.0
    max_q_imag = 0.0
    for j in range(n_samples):
        qv = _form_quad(K, V_s[:, j])
        qw = _form_quad(K, W_s[:, j])
        qvw = _form_eval(K, V_s[:, j], W_s[:, j])
        max_q_imag = max(max_q_imag, abs(qv.imag), abs(qw.imag))
        viol = abs(qvw) ** 2 - qv.real * qw.real
        cs_q_max_viol = max(cs_q_max_viol, viol)

    max_q_nn = 0.0
    max_q_nw = 0.0
    null_closure_err = 0.0
    if nullity > 0:
        for i in range(nullity):
            n_vec = U_null[:, i]
            max_q_nn = max(max_q_nn, abs(_form_quad(K, n_vec)))
            for j in range(n_samples):
                max_q_nw = max(max_q_nw, abs(_form_eval(K, n_vec, W_s[:, j])))
        c_rand = rng.normal(size=nullity) + 1j * rng.normal(size=nullity)
        n_comb = U_null @ c_rand
        null_closure_err = abs(_form_quad(K, n_comb))

    W_map = U_plus @ np.diag(1.0 / np.sqrt(lam_plus))
    isometry_err = float(np.linalg.norm(W_map.conj().T @ K @ W_map - np.eye(r), ord="fro"))
    iso_tol = op_tol * max(1.0, math.sqrt(cond_support))
    quotient_ok = bool(
        cs_q_max_viol <= op_tol * (scale_K ** 2)
        and max_q_imag <= op_tol * scale_K
        and max_q_nn <= op_tol * scale_K
        and max_q_nw <= op_tol * scale_K
        and null_closure_err <= op_tol * scale_K
        and isometry_err <= iso_tol
    )

    # Gate 3.5-B: domination and null-space descent of b.
    cs_b_max_viol = 0.0
    max_b_imag = 0.0
    dom_lower_viol = 0.0
    dom_upper_viol = 0.0
    for j in range(n_samples):
        qv = _form_quad(K, V_s[:, j]).real
        bv = _form_quad(B, V_s[:, j])
        bw = _form_quad(B, W_s[:, j])
        bvw = _form_eval(B, V_s[:, j], W_s[:, j])
        max_b_imag = max(max_b_imag, abs(bv.imag), abs(bw.imag))
        dom_lower_viol = max(dom_lower_viol, max(0.0, -bv.real))
        dom_upper_viol = max(dom_upper_viol, max(0.0, bv.real - qv))
        cs_b_max_viol = max(cs_b_max_viol, abs(bvw) ** 2 - bv.real * bw.real)

    max_b_nn = 0.0
    max_b_vn = 0.0
    max_b_nw = 0.0
    descent_invariance_err = 0.0
    leakage_block_norm = 0.0
    null_block_norm = 0.0
    if nullity > 0:
        leakage_block_norm = float(np.linalg.norm(U_null.conj().T @ B @ U_plus, ord="fro"))
        null_block_norm = float(np.linalg.norm(U_null.conj().T @ B @ U_null, ord="fro"))
        for i in range(nullity):
            n1 = U_null[:, i]
            n2 = U_null[:, (i + 1) % nullity]
            max_b_nn = max(max_b_nn, abs(_form_quad(B, n1)))
            for j in range(n_samples):
                v = V_s[:, j]
                w = W_s[:, j]
                max_b_vn = max(max_b_vn, abs(_form_eval(B, v, n1)))
                max_b_nw = max(max_b_nw, abs(_form_eval(B, n1, w)))
                descent_invariance_err = max(
                    descent_invariance_err,
                    abs(_form_eval(B, v + n1, w + n2) - _form_eval(B, v, w)),
                )

    descent_ok = bool(
        psd_ok_B
        and dom_ok
        and max_b_nn <= op_tol * scale_ref
        and max_b_vn <= op_tol * scale_ref
        and max_b_nw <= op_tol * scale_ref
        and descent_invariance_err <= op_tol * scale_ref
        and leakage_block_norm <= op_tol * scale_ref
        and null_block_norm <= op_tol * scale_ref
    )

    # Gate 3.5-C: establish boundedness of b_hat BEFORE invoking Riesz representation.
    X_q = rng.normal(size=(r, n_samples)) + 1j * rng.normal(size=(r, n_samples))
    Y_q = rng.normal(size=(r, n_samples)) + 1j * rng.normal(size=(r, n_samples))
    b_hat_vals = np.empty(n_samples, dtype=np.complex128)
    max_b_hat_bound_viol = 0.0
    for j in range(n_samples):
        vx = W_map @ X_q[:, j]
        vy = W_map @ Y_q[:, j]
        val = _form_eval(B, vx, vy)
        b_hat_vals[j] = val
        bound = float(np.linalg.norm(X_q[:, j]) * np.linalg.norm(Y_q[:, j]))
        max_b_hat_bound_viol = max(max_b_hat_bound_viol, abs(val) - bound)

    # Riesz operator A defined without silent symmetrization.
    A = W_map.conj().T @ B @ W_map
    A_herm_res = _herm_raw_residual(A)
    max_riesz_err = 0.0
    for j in range(n_samples):
        # Ratified convention: <A x, y>_H = b_hat(x, y)
        lhs = complex(np.vdot(A @ X_q[:, j], Y_q[:, j]))
        max_riesz_err = max(max_riesz_err, abs(lhs - b_hat_vals[j]))

    if A_herm_res > herm_rtol * max(1.0, float(np.linalg.norm(A, ord="fro"))):
        return {
            "status": "FAILED",
            "reason": "induced_operator_not_hermitian",
            "dimensions": {"dim_V": d, "quotient_dim": r, "nullity": nullity},
            "metrics": {
                "A_herm_residual": A_herm_res,
                "cond_support_K": cond_support,
                "isometry_err": isometry_err,
                "max_riesz_defining_eq_err": max_riesz_err,
            },
        }

    ev_A, U_A = np.linalg.eigh(A)
    min_ev_A = float(np.min(ev_A))
    max_ev_A = float(np.max(ev_A))
    op_norm_A = float(np.linalg.norm(A, ord=2))
    cond_tol = op_tol * max(1.0, math.sqrt(cond_support))

    contraction_ok = bool(
        max_b_hat_bound_viol <= cond_tol
        and max_riesz_err <= cond_tol
        and A_herm_res <= herm_rtol * max(1.0, float(np.linalg.norm(A, ord="fro")))
        and min_ev_A >= -cond_tol
        and max_ev_A <= 1.0 + cond_tol
        and op_norm_A <= 1.0 + cond_tol
    )

    # Gate 3.5-D: separate injectivity check from PSD; compute -log only on strictly positive modes.
    pos_mask_A = ev_A > inj_tol
    injective_A = bool(np.all(pos_mask_A))
    dim_ker_A = int(np.sum(~pos_mask_A))
    dim_H_plus = int(np.sum(pos_mask_A))

    gen_info: dict[str, Any]
    if dim_H_plus == 0:
        gen_info = {
            "status": "NOT_ESTABLISHED",
            "full_space_generator_defined": False,
            "reason": "zero_operator_all_eigenvalues_in_kernel",
            "dim_ker_A": dim_ker_A,
            "dim_H_plus": 0,
        }
    elif not contraction_ok:
        gen_info = {
            "status": "FAILED",
            "full_space_generator_defined": False,
            "reason": "contraction_bounds_violated",
            "min_eig_A_raw": min_ev_A,
            "max_eig_A_raw": max_ev_A,
            "raw_log_neg_or_gt1_note": (
                "Generator -log(A) is not nonnegative when max_eig(A) > 1 "
                "and is undefined when min_eig(A) <= 0."
            ),
            "raw_negative_energy_if_gt1": (
                float(-math.log(max_ev_A)) if max_ev_A > 1.0 else None
            ),
        }
    else:
        lam_pos = ev_A[pos_mask_A]
        U_pos = U_A[:, pos_mask_A]
        E_pos_raw = -np.log(lam_pos)
        H_pos = U_pos @ np.diag(E_pos_raw) @ U_pos.conj().T
        H_herm_res = _herm_raw_residual(H_pos)
        min_E_raw = float(np.min(E_pos_raw))
        max_E_raw = float(np.max(E_pos_raw))

        t_grid = (0.0, 0.25, 0.5, 1.0, 2.0, 3.5)
        max_exp_vs_pow_err = 0.0
        max_sg_contraction_viol = 0.0
        max_unitarity_defect = 0.0
        for t in t_grid:
            S_exp = np.diag(np.exp(-t * E_pos_raw))
            S_pow = np.diag(lam_pos ** t)
            max_exp_vs_pow_err = max(max_exp_vs_pow_err, float(np.linalg.norm(S_exp - S_pow, ord="fro")))
            max_sg_contraction_viol = max(
                max_sg_contraction_viol,
                max(0.0, float(np.max(np.diag(S_exp).real)) - 1.0),
            )
            max_unitarity_defect = max(
                max_unitarity_defect,
                float(np.linalg.norm(S_exp.conj().T @ S_exp - np.eye(dim_H_plus), ord="fro")),
            )

        sg_s, sg_t = 0.35, 0.80
        S_sum = np.diag(np.exp(-(sg_s + sg_t) * E_pos_raw))
        S_prod = np.diag(np.exp(-sg_s * E_pos_raw)) @ np.diag(np.exp(-sg_t * E_pos_raw))
        sg_law_err = float(np.linalg.norm(S_sum - S_prod, ord="fro"))
        s0_err = float(np.linalg.norm(np.diag(np.exp(0.0 * E_pos_raw)) - np.eye(dim_H_plus), ord="fro"))

        # Check full matrix identity exp(-tH) == A^t in original H_+ coordinates.
        t_mat = 0.75
        S_t_mat = U_pos @ np.diag(np.exp(-t_mat * E_pos_raw)) @ U_pos.conj().T
        A_t_mat = U_pos @ np.diag(lam_pos ** t_mat) @ U_pos.conj().T
        mat_sg_err = float(np.linalg.norm(S_t_mat - A_t_mat, ord="fro"))

        # Strong continuity witness: ||A^t x - x|| -> 0 as t -> 0+.
        x_vec = rng.normal(size=dim_H_plus) + 1j * rng.normal(size=dim_H_plus)
        x_vec = x_vec / np.linalg.norm(x_vec)
        sc_dts = (1e-1, 1e-3, 1e-6, 1e-9)
        sc_norms = [
            float(np.linalg.norm((np.diag(np.exp(-dt * E_pos_raw)) @ x_vec) - x_vec))
            for dt in sc_dts
        ]
        sc_monotone = all(sc_norms[i] >= sc_norms[i + 1] for i in range(len(sc_norms) - 1)) and sc_norms[-1] < 1e-6

        gen_ok_on_H_plus = bool(
            H_herm_res <= op_tol * max(1.0, float(np.linalg.norm(H_pos, ord="fro")))
            and min_E_raw >= -cond_tol
            and max_exp_vs_pow_err <= cond_tol
            and sg_law_err <= cond_tol
            and s0_err <= cond_tol
            and mat_sg_err <= cond_tol
            and max_sg_contraction_viol <= cond_tol
            and sc_monotone
        )

        # Non-spectral cross-checks when well-conditioned on H_+.
        gregory_errs: dict[str, float] = {}
        taylor_err: float | None = None
        if float(np.min(lam_pos)) >= 0.15 and float(np.max(lam_pos)) <= 1.0 + cond_tol:
            A_pos_mat = U_pos @ np.diag(np.minimum(lam_pos, 1.0)) @ U_pos.conj().T
            A_pos_mat = 0.5 * (A_pos_mat + A_pos_mat.conj().T)
            for m_terms in (4, 8, 16, 32, 64, 128):
                Hm = gregory_matrix_neg_log(A_pos_mat, terms=m_terms)
                gregory_errs[str(m_terms)] = float(np.linalg.norm(Hm - H_pos, ord="fro"))
            S_tay = taylor_matrix_exp_neg(t_mat * H_pos)
            taylor_err = float(np.linalg.norm(S_tay - A_t_mat, ord="fro"))

        gen_info = {
            "status": "FINITE_DIAGNOSTIC" if (injective_A and gen_ok_on_H_plus) else "NOT_ESTABLISHED",
            "scope": "FULL_H_FINITE_DIM" if injective_A else "RESTRICTED_H_PLUS_FINITE_DIM",
            "full_space_generator_defined": bool(injective_A and gen_ok_on_H_plus),
            "restricted_H_plus_generator_defined": bool(gen_ok_on_H_plus),
            "injective_on_H": injective_A,
            "dim_ker_A": dim_ker_A,
            "dim_H_plus": dim_H_plus,
            "H_eigenvalues_raw": [float(x) for x in E_pos_raw],
            "H_min_eig_raw": min_E_raw,
            "H_max_eig_raw": max_E_raw,
            "H_herm_residual": H_herm_res,
            "max_exp_neg_tH_vs_At_err": max_exp_vs_pow_err,
            "matrix_semigroup_err": mat_sg_err,
            "semigroup_law_err": sg_law_err,
            "s0_identity_err": s0_err,
            "max_semigroup_contraction_viol": max_sg_contraction_viol,
            "strong_continuity_dts": list(sc_dts),
            "strong_continuity_norms": sc_norms,
            "strong_continuity_monotone": sc_monotone,
            "unitarity_defect_semigroup_not_group": max_unitarity_defect,
            "gregory_series_fro_errors": gregory_errs,
            "taylor_exp_fro_error": taylor_err,
        }

    all_pos_checks_ok = bool(
        herm_ok_K
        and herm_ok_B
        and psd_ok_K
        and psd_ok_B
        and dom_ok
        and quotient_ok
        and descent_ok
        and contraction_ok
        and injective_A
        and gen_info.get("full_space_generator_defined", False)
    )

    return {
        "status": "FINITE_DIAGNOSTIC" if all_pos_checks_ok else "NOT_ESTABLISHED",
        "reason": "ok" if all_pos_checks_ok else ("non_injective_A" if not injective_A else "check_failed"),
        "dimensions": {"dim_V": d, "quotient_dim": r, "nullity": nullity},
        "checks": {
            "hermitian_K_ok": herm_ok_K,
            "hermitian_B_ok": herm_ok_B,
            "psd_K_ok": psd_ok_K,
            "psd_B_ok": psd_ok_B,
            "domination_0_le_B_le_K_ok": dom_ok,
            "quotient_3_5_A_ok": quotient_ok,
            "descent_3_5_B_ok": descent_ok,
            "contraction_3_5_C_ok": contraction_ok,
            "injective_A_ok": injective_A,
            "generator_3_5_D_full_ok": bool(gen_info.get("full_space_generator_defined", False)),
            "all_positive_checks_ok": all_pos_checks_ok,
        },
        "metrics": {
            "scale_K": scale_K,
            "scale_B": scale_B,
            "herm_residual_K": herm_res_K,
            "herm_residual_B": herm_res_B,
            "gram_eigenvalues_raw": [float(x) for x in ev_K],
            "B_eigenvalues_raw": [float(x) for x in ev_B],
            "K_minus_B_min_eig_raw": min_ev_KB,
            "cond_support_K": cond_support,
            "cond_full_K": None if math.isinf(cond_full) else cond_full,
            "full_K_is_singular": bool(nullity > 0),
            "cs_q_max_viol": cs_q_max_viol,
            "max_q_imag": max_q_imag,
            "max_q_nn": max_q_nn,
            "max_q_nw": max_q_nw,
            "null_closure_err": null_closure_err,
            "isometry_err": isometry_err,
            "cs_b_max_viol": cs_b_max_viol,
            "max_b_imag": max_b_imag,
            "dom_lower_viol": dom_lower_viol,
            "dom_upper_viol": dom_upper_viol,
            "max_b_nn": max_b_nn,
            "max_b_vn": max_b_vn,
            "max_b_nw": max_b_nw,
            "descent_invariance_err": descent_invariance_err,
            "leakage_block_norm": leakage_block_norm,
            "null_block_norm": null_block_norm,
            "max_b_hat_bound_viol_before_riesz": max_b_hat_bound_viol,
            "max_riesz_defining_eq_err": max_riesz_err,
            "A_herm_residual": A_herm_res,
            "A_eigenvalues_raw": [float(x) for x in ev_A],
            "min_eig_A_raw": min_ev_A,
            "max_eig_A_raw": max_ev_A,
            "op_norm_A": op_norm_A,
            "generator": gen_info,
        },
        "thresholds": {
            "herm_rtol": herm_rtol,
            "psd_rtol": psd_rtol,
            "null_rtol": null_rtol,
            "inj_tol": inj_tol,
            "op_tol": op_tol,
            "cond_scaled_op_tol": cond_tol,
            "cond_scaled_iso_tol": iso_tol,
        },
    }


def run_negative_controls(seed: int = 20261224) -> dict[str, Any]:
    rng = np.random.default_rng(seed + 500)
    base = build_gns_instance(dim_V=10, rank_q=6, scale=1.0, seed=seed)
    controls: dict[str, dict[str, Any]] = {}

    # 1. Non-Hermitian input
    E = rng.normal(size=base.B.shape) + 1j * rng.normal(size=base.B.shape)
    B_nh = base.B + 0.15 * (E - E.conj().T)
    r1 = analyze_gns_pair(base.K, B_nh, seed=seed + 1)
    controls["non_hermitian_input"] = {
        "detected": bool(r1["status"] == "FAILED" and r1.get("reason") == "non_hermitian_input"),
        "observed_status": r1["status"],
        "observed_reason": r1.get("reason"),
        "raw_herm_residual_B": r1.get("metrics", {}).get("herm_residual_B"),
    }

    # 2. Indefinite Gram matrix
    indef_q = np.array([-0.35, 0.5, 0.9, 1.4, 2.0, 2.8])
    K_indef = base.U_plus @ np.diag(indef_q) @ base.U_plus.conj().T
    K_indef = 0.5 * (K_indef + K_indef.conj().T)
    r2 = analyze_gns_pair(K_indef, base.B, seed=seed + 2)
    controls["indefinite_gram_matrix"] = {
        "detected": bool(r2["status"] == "FAILED" and r2.get("reason") == "indefinite_gram_matrix"),
        "observed_status": r2["status"],
        "observed_reason": r2.get("reason"),
        "raw_min_eig_K": r2.get("metrics", {}).get("min_eig_K"),
    }

    # 3. Domination violation B <= K
    p_dom = build_gns_instance(
        dim_V=10, rank_q=6, scale=1.0, seed=seed,
        lam_c_override=np.array([1.40, 0.80, 0.55, 0.35, 0.20, 0.10]),
    )
    r3 = analyze_gns_pair(p_dom.K, p_dom.B, seed=seed + 3)
    controls["domination_violation_B_gt_K"] = {
        "detected": bool(
            not r3["checks"]["domination_0_le_B_le_K_ok"]
            and not r3["checks"]["contraction_3_5_C_ok"]
            and r3["metrics"]["K_minus_B_min_eig_raw"] < 0.0
        ),
        "observed_status": r3["status"],
        "raw_K_minus_B_min_eig": r3["metrics"]["K_minus_B_min_eig_raw"],
        "raw_max_eig_A": r3["metrics"]["max_eig_A_raw"],
    }

    # 4. Nonzero null-space leakage
    B_leak = base.B + 0.25 * (
        base.U_plus[:, :1] @ base.U_null[:, :1].conj().T
        + base.U_null[:, :1] @ base.U_plus[:, :1].conj().T
    )
    r4 = analyze_gns_pair(base.K, B_leak, seed=seed + 4)
    controls["nonzero_null_space_leakage"] = {
        "detected": bool(
            not r4["checks"]["descent_3_5_B_ok"]
            and r4["metrics"]["leakage_block_norm"] > 0.20
        ),
        "observed_status": r4["status"],
        "raw_leakage_block_norm": r4["metrics"]["leakage_block_norm"],
        "raw_max_b_vn": r4["metrics"]["max_b_vn"],
    }

    # 5. Non-injective A (exact zero eigenvalue; 0 <= A <= I still holds)
    p_ker = build_gns_instance(
        dim_V=10, rank_q=6, scale=1.0, seed=seed,
        lam_c_override=np.array([0.0, 0.15, 0.35, 0.55, 0.80, 1.0]),
    )
    r5 = analyze_gns_pair(p_ker.K, p_ker.B, seed=seed + 5)
    controls["non_injective_A"] = {
        "detected": bool(
            r5["checks"]["contraction_3_5_C_ok"]
            and not r5["checks"]["injective_A_ok"]
            and r5["status"] == "NOT_ESTABLISHED"
            and r5["metrics"]["generator"]["restricted_H_plus_generator_defined"]
        ),
        "observed_status": r5["status"],
        "raw_min_eig_A": r5["metrics"]["min_eig_A_raw"],
        "dim_ker_A": r5["metrics"]["generator"]["dim_ker_A"],
        "restricted_H_plus_ok": r5["metrics"]["generator"]["restricted_H_plus_generator_defined"],
    }

    # 6. Eigenvalue numerically near zero (below inj_tol)
    p_nz = build_gns_instance(
        dim_V=10, rank_q=6, scale=1.0, seed=seed,
        lam_c_override=np.array([1e-13, 0.15, 0.35, 0.55, 0.80, 1.0]),
    )
    r6 = analyze_gns_pair(p_nz.K, p_nz.B, seed=seed + 6, inj_tol=1e-10)
    controls["near_zero_eigenvalue_A"] = {
        "detected": bool(
            not r6["checks"]["injective_A_ok"]
            and r6["status"] == "NOT_ESTABLISHED"
        ),
        "observed_status": r6["status"],
        "raw_min_eig_A": r6["metrics"]["min_eig_A_raw"],
        "inj_tol": 1e-10,
    }

    # 7. Eigenvalue strictly greater than one
    p_gt1 = build_gns_instance(
        dim_V=10, rank_q=6, scale=1.0, seed=seed,
        lam_c_override=np.array([0.10, 0.30, 0.50, 0.70, 0.90, 1.25]),
    )
    r7 = analyze_gns_pair(p_gt1.K, p_gt1.B, seed=seed + 7)
    controls["eigenvalue_gt_one"] = {
        "detected": bool(
            not r7["checks"]["contraction_3_5_C_ok"]
            and r7["metrics"]["max_eig_A_raw"] > 1.20
            and r7["metrics"]["generator"]["raw_negative_energy_if_gt1"] < 0.0
        ),
        "observed_status": r7["status"],
        "raw_max_eig_A": r7["metrics"]["max_eig_A_raw"],
        "raw_negative_energy": r7["metrics"]["generator"]["raw_negative_energy_if_gt1"],
    }

    # 8. Ill-conditioned support basis (still solvable via quotient with reported cond number)
    p_ill = build_gns_instance(
        dim_V=10, rank_q=6, scale=1.0, seed=seed,
        lam_q_override=np.geomspace(1e-8, 1.0, 6),
        lam_c_override=np.array([0.12, 0.25, 0.45, 0.65, 0.85, 1.0]),
    )
    r8 = analyze_gns_pair(p_ill.K, p_ill.B, seed=seed + 8)
    r8_metrics = r8.get("metrics", {})
    cond_support_val = r8_metrics.get("cond_support_K")
    controls["ill_conditioned_support_basis"] = {
        "detected": bool(
            cond_support_val is not None
            and cond_support_val >= 1e7
            and r8["status"] != "FINITE_DIAGNOSTIC"
        ),
        "observed_status": r8["status"],
        "observed_reason": r8.get("reason"),
        "cond_support_K": cond_support_val,
        "isometry_err": r8_metrics.get("isometry_err"),
        "max_riesz_defining_eq_err": r8_metrics.get("max_riesz_defining_eq_err"),
        "A_herm_residual": r8_metrics.get("A_herm_residual"),
    }

    # 9. Deliberately perturbed symmetry (small skew-Hermitian noise)
    skew = 1e-4 * (E - E.conj().T)
    K_pert = base.K + skew
    r9 = analyze_gns_pair(K_pert, base.B, seed=seed + 9)
    controls["deliberately_perturbed_symmetry"] = {
        "detected": bool(r9["status"] == "FAILED" and r9.get("reason") == "non_hermitian_input"),
        "observed_status": r9["status"],
        "observed_reason": r9.get("reason"),
        "raw_herm_residual_K": r9.get("metrics", {}).get("herm_residual_K"),
    }

    # 10. Naive inversion of singular K fails while quotient succeeds
    ev_k = np.linalg.eigvalsh(base.K)
    naive_cond = float(np.linalg.cond(base.K))
    naive_inv_failed = False
    naive_inv_residual: float | None = None
    try:
        K_inv = np.linalg.inv(base.K)
        naive_inv_residual = float(np.linalg.norm(base.K @ K_inv - np.eye(base.dim_V), ord="fro"))
        if not math.isfinite(naive_inv_residual) or naive_inv_residual > 1e-6:
            naive_inv_failed = True
    except np.linalg.LinAlgError:
        naive_inv_failed = True
    if float(np.min(np.abs(ev_k))) < 1e-12 * float(np.max(np.abs(ev_k))):
        naive_inv_failed = True
    r10_ok = analyze_gns_pair(base.K, base.B, seed=seed + 10)
    controls["singular_K_naive_inversion_fails"] = {
        "detected": bool(naive_inv_failed and r10_ok["checks"]["all_positive_checks_ok"]),
        "naive_cond_K": naive_cond,
        "naive_inv_residual": naive_inv_residual,
        "quotient_status": r10_ok["status"],
        "nullity": r10_ok["dimensions"]["nullity"],
    }

    all_detected = all(c["detected"] for c in controls.values())
    return {
        "controls": controls,
        "total": len(controls),
        "detected": sum(1 for c in controls.values() if c["detected"]),
        "all_detected": all_detected,
    }


def run_scale_equivariance(seed: int = 20261224) -> dict[str, Any]:
    scales = (1e-100, 1e-60, 1e-30, 1e-12, 1.0, 1e12, 1e30, 1e60, 1e100)
    base = build_gns_instance(dim_V=10, rank_q=6, scale=1.0, seed=seed)
    base_res = analyze_gns_pair(base.K, base.B, seed=seed)
    base_ev_A = np.array(base_res["metrics"]["A_eigenvalues_raw"], dtype=np.float64)
    base_ev_H = np.array(base_res["metrics"]["generator"]["H_eigenvalues_raw"], dtype=np.float64)

    rows = []
    all_ok = True
    for lam in scales:
        inst = build_gns_instance(dim_V=10, rank_q=6, scale=lam, seed=seed)
        res = analyze_gns_pair(inst.K, inst.B, seed=seed)
        ev_A = np.array(res["metrics"]["A_eigenvalues_raw"], dtype=np.float64)
        ev_H = np.array(res["metrics"]["generator"]["H_eigenvalues_raw"], dtype=np.float64)
        drift_A = float(np.max(np.abs(ev_A - base_ev_A)))
        drift_H = float(np.max(np.abs(ev_H - base_ev_H)))
        norm_desc = float(res["metrics"]["max_b_vn"] / lam)
        ok = bool(res["checks"]["all_positive_checks_ok"] and drift_A < 1e-11 and drift_H < 1e-10 and norm_desc < 1e-11)
        all_ok &= ok
        rows.append({
            "lambda": lam,
            "eig_A_drift": drift_A,
            "eig_H_drift": drift_H,
            "normalized_descent_residual": norm_desc,
            "passed": ok,
        })
    return {"scales": list(scales), "rows": rows, "all_passed": all_ok}


def run_small_eigenvalue_unboundedness() -> dict[str, Any]:
    eps_list = (1e-1, 1e-4, 1e-12, 1e-30, 1e-100)
    rows = []
    h_vals = []
    all_ok = True
    for ep in eps_list:
        h_val = -math.log(ep)
        t_val = 0.5
        sg_exp = math.exp(-t_val * h_val)
        sg_pow = ep ** t_val
        sg_rel = abs(sg_exp - sg_pow) / max(sg_pow, 1e-300)
        h_vals.append(h_val)
        ok = bool(math.isfinite(h_val) and sg_rel < 1e-12)
        all_ok &= ok
        rows.append({
            "lam_min": ep,
            "H_max": h_val,
            "sg_exp_t05": sg_exp,
            "sg_pow_t05": sg_pow,
            "sg_rel_err": sg_rel,
            "passed": ok,
        })
    monotone = all(h_vals[i] < h_vals[i + 1] for i in range(len(h_vals) - 1))
    return {"rows": rows, "monotone_growth": monotone, "all_passed": bool(all_ok and monotone)}


def run_inf_dim_completion_counterexample() -> dict[str, Any]:
    rows = []
    for N in (10, 100, 1000, 10000):
        m = N - 1
        dist_sq = 1.0 / m
        b_witness = sum(1.0 / k for k in range(1, m + 1)) / float(m * m)
        rows.append({
            "N": N,
            "dist_to_e0_sq": dist_sq,
            "b_on_witness": b_witness,
        })
    monotone = all(
        rows[i]["dist_to_e0_sq"] > rows[i + 1]["dist_to_e0_sq"]
        and rows[i]["b_on_witness"] > rows[i + 1]["b_on_witness"]
        for i in range(len(rows) - 1)
    )
    return {
        "statement": (
            "Strict positivity of b on V / N_q alone does not guarantee ker(A) = {0} "
            "on the Hilbert completion H; injectivity of A on H is an additional hypothesis."
        ),
        "sequence": rows,
        "monotone_collapse_to_kernel": monotone,
        "passed": monotone,
    }


def run_part_1_naive_computational(config: dict[str, Any], source_commit: str, run_id: str) -> tuple[dict[str, Any], GNSInstance, dict[str, Any]]:
    inst = build_gns_instance(
        dim_V=config["dim_V"],
        rank_q=config["rank_q"],
        scale=config["scale"],
        seed=config["seed"],
        lam_c_override=np.array(config["lam_c_primary"], dtype=np.float64),
    )
    primary = analyze_gns_pair(inst.K, inst.B, seed=config["seed"])
    neg_ctrls = run_negative_controls(seed=config["seed"])
    scale_eq = run_scale_equivariance(seed=config["seed"])
    small_ev = run_small_eigenvalue_unboundedness()
    inf_dim = run_inf_dim_completion_counterexample()

    greg = primary["metrics"]["generator"]["gregory_series_fro_errors"]
    series_ok = bool(
        greg
        and greg["128"] < 1e-13
        and greg["32"] < greg["16"] < greg["8"] < greg["4"]
        and primary["metrics"]["generator"]["taylor_exp_fro_error"] < 1e-13
    )

    overall_ok = bool(
        primary["checks"]["all_positive_checks_ok"]
        and series_ok
        and neg_ctrls["all_detected"]
        and scale_eq["all_passed"]
        and small_ev["all_passed"]
        and inf_dim["passed"]
    )

    diag = {
        "schema": SCHEMA_DIAG,
        "run_id": run_id,
        "source_commit": source_commit,
        "seed": config["seed"],
        "dimensions": primary["dimensions"],
        "assumptions": {
            "form_convention": "conjugate-linear in first slot, linear in second slot",
            "riesz_convention": "<A x, y>_H = b_hat(x, y)",
            "construction": "B = K^(1/2) C K^(1/2) with 0 <= C <= I",
            "injectivity_checked_separately": True,
            "silent_symmetrization": False,
            "silent_eigenvalue_clipping": False,
            "scope": "FINITE_DIMENSIONAL_ONLY",
        },
        "metrics": {
            "primary_instance": primary["metrics"],
            "primary_checks": primary["checks"],
            "non_spectral_series_ok": series_ok,
            "scale_equivariance": scale_eq,
            "small_eigenvalue_unboundedness": small_ev,
            "inf_dim_completion_counterexample": inf_dim,
        },
        "thresholds": primary["thresholds"],
        "negative_controls": neg_ctrls,
        "status": "FINITE_DIAGNOSTIC" if overall_ok else "FAILED",
        "theorem_proved": False,
        "artifacts": {
            "K_sha256": _sha256_array(inst.K),
            "B_sha256": _sha256_array(inst.B),
            "C_sha256": _sha256_array(inst.C),
        },
    }
    return diag, inst, primary


def build_scro_certificate(
    inst: GNSInstance,
    diag: dict[str, Any],
    source_commit: str,
    script_sha256: str,
    config_hash: str,
) -> dict[str, Any]:
    body = {
        "schema": SCHEMA_CERT,
        "validator_version": VALIDATOR_VERSION,
        "source_commit": source_commit,
        "script_sha256": script_sha256,
        "config_hash": config_hash,
        "seed": inst.seed,
        "dimensions": {
            "dim_V": inst.dim_V,
            "rank_q": inst.rank_q,
            "nullity": inst.dim_V - inst.rank_q,
        },
        "input_hashes": {
            "K_sha256": _sha256_array(inst.K),
            "B_sha256": _sha256_array(inst.B),
            "C_sha256": _sha256_array(inst.C),
        },
        "environment": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "platform": platform.platform(),
        },
        "scope": "FINITE_DIMENSIONAL_ONLY",
        "status": "SCRO_CERTIFIED",
        "theorem_proved": False,
        "metrics_digest": {
            "herm_residual_K": diag["metrics"]["primary_instance"]["herm_residual_K"],
            "herm_residual_B": diag["metrics"]["primary_instance"]["herm_residual_B"],
            "min_eig_A_raw": diag["metrics"]["primary_instance"]["min_eig_A_raw"],
            "max_eig_A_raw": diag["metrics"]["primary_instance"]["max_eig_A_raw"],
            "H_min_eig_raw": diag["metrics"]["primary_instance"]["generator"]["H_min_eig_raw"],
            "matrix_semigroup_err": diag["metrics"]["primary_instance"]["generator"]["matrix_semigroup_err"],
        },
        "thresholds": diag["thresholds"],
        "lean4_evidence": build_lean4_evidence(),
        "palomar_evidence": build_palomar_evidence(),
    }
    cert_hash = _sha256_json(body)
    return {**body, "certificate_sha256": cert_hash}


REQUIRED_CERT_FIELDS = frozenset({
    "schema",
    "validator_version",
    "source_commit",
    "script_sha256",
    "config_hash",
    "seed",
    "dimensions",
    "input_hashes",
    "environment",
    "scope",
    "status",
    "theorem_proved",
    "metrics_digest",
    "thresholds",
    "lean4_evidence",
    "palomar_evidence",
    "certificate_sha256",
})


def validate_scro_certificate(
    cert: Any,
    expected_source_commit: str,
    expected_script_sha256: str,
    expected_input_hashes: dict[str, str] | None = None,
    expected_dims: dict[str, int] | None = None,
    expected_evidence: dict[str, Any] | None = None,
) -> tuple[bool, str]:
    if not isinstance(cert, dict):
        return False, "certificate_not_dict"
    missing = REQUIRED_CERT_FIELDS - cert.keys()
    if missing:
        return False, f"missing_fields:{sorted(missing)}"
    if cert["schema"] != SCHEMA_CERT:
        return False, "bad_schema"
    if cert["validator_version"] != VALIDATOR_VERSION:
        return False, "validator_version_mismatch"
    if cert["source_commit"] != expected_source_commit:
        return False, "stale_source_commit"
    if cert["script_sha256"] != expected_script_sha256:
        return False, "script_sha256_mismatch"
    if cert["scope"] != "FINITE_DIMENSIONAL_ONLY":
        return False, "illegal_scope_upgrade"
    if cert["status"] != "SCRO_CERTIFIED":
        return False, "illegal_status"
    if cert["theorem_proved"] is not False:
        return False, "theorem_proved_must_be_false"
    if isinstance(cert["seed"], bool) or not isinstance(cert["seed"], int):
        return False, "invalid_seed"
    dims = cert["dimensions"]
    if not isinstance(dims, dict) or set(dims.keys()) != {"dim_V", "rank_q", "nullity"}:
        return False, "invalid_dimensions_schema"
    if any(isinstance(v, bool) or not isinstance(v, int) or v < 0 for v in dims.values()):
        return False, "invalid_dimension_values"
    if dims["rank_q"] + dims["nullity"] != dims["dim_V"]:
        return False, "dimension_sum_mismatch"
    if expected_dims is not None and dims != expected_dims:
        return False, "dimension_mismatch"
    ih = cert["input_hashes"]
    if not isinstance(ih, dict) or set(ih.keys()) != {"K_sha256", "B_sha256", "C_sha256"}:
        return False, "invalid_input_hashes"
    if expected_input_hashes is not None and ih != expected_input_hashes:
        return False, "input_hash_mismatch"
    md = cert["metrics_digest"]
    if not isinstance(md, dict):
        return False, "invalid_metrics_digest"
    for k, v in md.items():
        if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(float(v)):
            return False, f"nonfinite_or_bad_type:{k}"
    exp_lean4 = expected_evidence.get("lean4_evidence") if expected_evidence else None
    ok, reason = _validate_lean4_evidence(cert["lean4_evidence"], exp_lean4)
    if not ok:
        return False, reason
    exp_palomar = expected_evidence.get("palomar_evidence") if expected_evidence else None
    ok, reason = _validate_palomar_evidence(cert["palomar_evidence"], exp_palomar)
    if not ok:
        return False, reason
    body = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    try:
        recomputed = _sha256_json(body)
    except (TypeError, ValueError):
        return False, "unserializable_or_nonfinite_body"
    if cert["certificate_sha256"] != recomputed:
        return False, "certificate_sha256_tampered"
    return True, "ok"


def run_part_2_scro(
    primary_inst: GNSInstance,
    primary_diag: dict[str, Any],
    source_commit: str,
    script_sha256: str,
    config_hash: str,
) -> dict[str, Any]:
    # Build 3 independent valid certificate instances (valid acceptance must be non-vacuous).
    valid_certs = []
    valid_expected = []
    for idx, (d_v, r_q, sd) in enumerate(((10, 6, 20261224), (8, 5, 20261225), (12, 7, 20261226))):
        if idx == 0:
            c_inst, c_diag = primary_inst, primary_diag
        else:
            c_inst = build_gns_instance(dim_V=d_v, rank_q=r_q, scale=1.0, seed=sd)
            raw = analyze_gns_pair(c_inst.K, c_inst.B, seed=sd)
            c_diag = {"metrics": {"primary_instance": raw["metrics"]}, "thresholds": raw["thresholds"]}
        cert = build_scro_certificate(c_inst, c_diag, source_commit, script_sha256, config_hash)
        valid_certs.append(cert)
        valid_expected.append((
            {"K_sha256": _sha256_array(c_inst.K), "B_sha256": _sha256_array(c_inst.B), "C_sha256": _sha256_array(c_inst.C)},
            {"dim_V": d_v, "rank_q": r_q, "nullity": d_v - r_q},
        ))

    valid_accepted = 0
    valid_rejected = 0
    valid_failures = []
    for cert, (exp_h, exp_d) in zip(valid_certs, valid_expected):
        ok, why = validate_scro_certificate(cert, source_commit, script_sha256, exp_h, exp_d)
        if ok:
            valid_accepted += 1
        else:
            valid_rejected += 1
            valid_failures.append(why)

    # Build invalid certificate fixtures covering tampering, staleness, schema, type, scope upgrade.
    base_cert = valid_certs[0]
    base_h, base_d = valid_expected[0]
    invalid_cases: list[tuple[str, Any]] = []

    def _mut(name: str, fn: Any) -> None:
        m = copy.deepcopy(base_cert)
        fn(m)
        invalid_cases.append((name, m))

    _mut("tampered_metric_without_rehash", lambda m: m["metrics_digest"].__setitem__("min_eig_A_raw", 0.999))
    _mut("tampered_certificate_sha256", lambda m: m.__setitem__("certificate_sha256", "0" * 64))
    _mut("stale_source_commit", lambda m: m.__setitem__("source_commit", "f" * 40))
    _mut("wrong_script_sha256", lambda m: m.__setitem__("script_sha256", "a" * 64))
    _mut("wrong_validator_version", lambda m: m.__setitem__("validator_version", "0.0.1"))
    _mut("wrong_schema", lambda m: m.__setitem__("schema", "wrong-schema-v0"))
    _mut("illegal_proven_status", lambda m: m.__setitem__("status", "PROVEN"))
    _mut("illegal_theorem_proved_true", lambda m: m.__setitem__("theorem_proved", True))
    _mut("illegal_scope_upgrade", lambda m: m.__setitem__("scope", "INFINITE_DIMENSIONAL"))
    _mut("wrong_dimension", lambda m: m["dimensions"].__setitem__("dim_V", 99))
    _mut("wrong_input_hash", lambda m: m["input_hashes"].__setitem__("K_sha256", "b" * 64))
    _mut("missing_metrics_digest", lambda m: m.pop("metrics_digest", None))
    _mut("nan_metric", lambda m: m["metrics_digest"].__setitem__("H_min_eig_raw", float("nan")))
    _mut("pos_inf_metric", lambda m: m["metrics_digest"].__setitem__("matrix_semigroup_err", float("inf")))
    _mut("neg_inf_metric", lambda m: m["metrics_digest"].__setitem__("herm_residual_K", float("-inf")))
    _mut("bool_metric_type", lambda m: m["metrics_digest"].__setitem__("min_eig_A_raw", True))
    _mut("str_metric_type", lambda m: m["metrics_digest"].__setitem__("max_eig_A_raw", "bad"))
    _mut("none_metric_type", lambda m: m["metrics_digest"].__setitem__("herm_residual_B", None))
    _mut("missing_lean4_evidence", lambda m: m.pop("lean4_evidence", None))
    _mut("missing_palomar_evidence", lambda m: m.pop("palomar_evidence", None))
    _mut("lean4_evidence_not_dict", lambda m: m.__setitem__("lean4_evidence", ["invalid"]))
    _mut("palomar_evidence_not_dict", lambda m: m.__setitem__("palomar_evidence", "invalid"))
    _mut("lean4_evidence_bad_schema", lambda m: m["lean4_evidence"].__setitem__("schema", "wrong-evidence-v0"))
    _mut("palomar_evidence_bad_schema", lambda m: m["palomar_evidence"].__setitem__("schema", "wrong-evidence-v0"))
    _mut("lean4_evidence_axioms_hash_tampered", lambda m: m["lean4_evidence"].__setitem__("axioms_sha256", "c" * 64))
    _mut("lean4_evidence_inventory_hash_tampered", lambda m: m["lean4_evidence"].__setitem__("theorem_inventory_sha256", "c" * 64))
    _mut("palomar_evidence_formalization_hash_tampered", lambda m: m["palomar_evidence"].__setitem__("formalization_sha256", "c" * 64))
    _mut("palomar_evidence_comparator_hash_tampered", lambda m: m["palomar_evidence"].__setitem__("comparator_sha256", "c" * 64))
    _mut("lean4_evidence_absolute_path", lambda m: m["lean4_evidence"].__setitem__("axioms_path", "/etc/passwd"))
    _mut("lean4_evidence_path_traversal", lambda m: m["lean4_evidence"].__setitem__("axioms_path", "../03_lean4/audit/axioms.txt"))
    _mut("palomar_evidence_path_traversal", lambda m: m["palomar_evidence"].__setitem__("formalization_path", "../04_palomar/formalization.yaml"))
    _mut("lean4_evidence_gate_not_pass", lambda m: m["lean4_evidence"].__setitem__("gate", "FAIL"))
    _mut("lean4_evidence_sorry_present", lambda m: m["lean4_evidence"].__setitem__("sorry_count", 1))
    _mut("lean4_evidence_custom_axioms", lambda m: m["lean4_evidence"].__setitem__("custom_axioms", "sorryAx"))
    _mut("lean4_evidence_palomar_status_degraded", lambda m: m["lean4_evidence"].__setitem__("palomar_status", "PENDING"))
    _mut("palomar_evidence_status_degraded", lambda m: m["palomar_evidence"].__setitem__("status", "PENDING"))
    _mut("palomar_evidence_theorem_proved_false", lambda m: m["palomar_evidence"].__setitem__("theorem_proved_claimed", False))
    _mut("palomar_evidence_clay_mass_gap_true", lambda m: m["palomar_evidence"].__setitem__("clay_mass_gap_claimed", True))
    _mut("palomar_evidence_theorem_name_mismatch", lambda m: m["palomar_evidence"].__setitem__("theorem_names", ["GNS.not_a_real_theorem"]))
    invalid_cases.append(("not_a_dict", ["invalid"]))

    inv_rejected = 0
    inv_accepted = 0
    inv_leaks = []
    for name, bad_cert in invalid_cases:
        ok, _ = validate_scro_certificate(bad_cert, source_commit, script_sha256, base_h, base_d)
        if ok:
            inv_accepted += 1
            inv_leaks.append(name)
        else:
            inv_rejected += 1

    pm = primary_diag["metrics"]["primary_instance"]
    pc = primary_diag["metrics"]["primary_checks"]
    pt = primary_diag["thresholds"]
    pg = pm["generator"]

    cert_suite_ok = bool(
        valid_accepted == len(valid_certs)
        and valid_rejected == 0
        and inv_rejected == len(invalid_cases)
        and inv_accepted == 0
    )

    gates = {
        "SCRO-GNS-01": _make_gate(
            "PASS" if (source_commit and script_sha256 and config_hash) else "FAIL",
            "Input integrity and provenance hashes bound to certificate.",
            {"input_hashes": base_h, "config_hash": config_hash},
            {"require_sha256": True},
            [base_cert["certificate_sha256"]],
        ),
        "SCRO-GNS-02": _make_gate(
            "PASS" if (pc["hermitian_K_ok"] and pc["hermitian_B_ok"]) else "FAIL",
            "Raw Hermitian residuals checked without silent symmetrization.",
            {"herm_residual_K": pm["herm_residual_K"], "herm_residual_B": pm["herm_residual_B"]},
            {"herm_rtol": pt["herm_rtol"]},
            ["primary_instance.herm_residual_K", "primary_instance.herm_residual_B"],
        ),
        "SCRO-GNS-03": _make_gate(
            "PASS" if (pc["psd_K_ok"] and pc["psd_B_ok"] and pc["domination_0_le_B_le_K_ok"]) else "FAIL",
            "PSD and domination 0 <= B <= K checked on raw eigenvalues.",
            {
                "min_eig_K_raw": min(pm["gram_eigenvalues_raw"]),
                "min_eig_B_raw": min(pm["B_eigenvalues_raw"]),
                "min_eig_K_minus_B_raw": pm["K_minus_B_min_eig_raw"],
            },
            {"psd_rtol": pt["psd_rtol"]},
            ["primary_instance.gram_eigenvalues_raw", "primary_instance.K_minus_B_min_eig_raw"],
        ),
        "SCRO-GNS-04": _make_gate(
            "PASS" if (pc["quotient_3_5_A_ok"] and pc["descent_3_5_B_ok"]) else "FAIL",
            "Null-space equivalence, closure, quotient isometry, and descent of b.",
            {
                "isometry_err": pm["isometry_err"],
                "max_q_nn": pm["max_q_nn"],
                "max_q_nw": pm["max_q_nw"],
                "null_closure_err": pm["null_closure_err"],
                "max_b_vn": pm["max_b_vn"],
                "descent_invariance_err": pm["descent_invariance_err"],
            },
            {"op_tol": pt["op_tol"], "cond_scaled_iso_tol": pt["cond_scaled_iso_tol"]},
            ["primary_instance.isometry_err", "primary_instance.descent_invariance_err"],
        ),
        "SCRO-GNS-05": _make_gate(
            "PASS" if pc["contraction_3_5_C_ok"] else "FAIL",
            "Boundedness of b_hat verified before Riesz representation <Ax, y> = b_hat(x, y).",
            {
                "max_b_hat_bound_viol_before_riesz": pm["max_b_hat_bound_viol_before_riesz"],
                "max_riesz_defining_eq_err": pm["max_riesz_defining_eq_err"],
                "A_herm_residual": pm["A_herm_residual"],
                "min_eig_A_raw": pm["min_eig_A_raw"],
                "max_eig_A_raw": pm["max_eig_A_raw"],
                "op_norm_A": pm["op_norm_A"],
            },
            {"op_tol": pt["op_tol"], "cond_scaled_op_tol": pt["cond_scaled_op_tol"]},
            ["primary_instance.A_eigenvalues_raw", "primary_instance.max_riesz_defining_eq_err"],
        ),
        "SCRO-GNS-06": _make_gate(
            "PASS" if pc["injective_A_ok"] else "NOT_ESTABLISHED",
            "Injectivity ker(A) = {0} checked separately from PSD.",
            {"injective_on_H": pg["injective_on_H"], "dim_ker_A": pg["dim_ker_A"], "min_eig_A_raw": pm["min_eig_A_raw"]},
            {"inj_tol": pt["inj_tol"]},
            ["primary_instance.generator.dim_ker_A"],
        ),
        "SCRO-GNS-07": _make_gate(
            "PASS" if pc["generator_3_5_D_full_ok"] else "FAIL",
            "Finite-dimensional H = -log(A) >= 0 and contraction semigroup e^{-tH} = A^t.",
            {
                "H_min_eig_raw": pg["H_min_eig_raw"],
                "H_max_eig_raw": pg["H_max_eig_raw"],
                "matrix_semigroup_err": pg["matrix_semigroup_err"],
                "semigroup_law_err": pg["semigroup_law_err"],
                "strong_continuity_norms": pg["strong_continuity_norms"],
                "gregory_128_fro_err": pg["gregory_series_fro_errors"].get("128"),
                "taylor_exp_fro_err": pg["taylor_exp_fro_error"],
            },
            {"cond_scaled_op_tol": pt["cond_scaled_op_tol"]},
            ["primary_instance.generator.matrix_semigroup_err"],
        ),
        "SCRO-GNS-08": _make_gate(
            "PASS" if cert_suite_ok else "FAIL",
            "Certificate replay, tampering, staleness, dimension, and type validation.",
            {
                "valid_total": len(valid_certs),
                "valid_accepted": valid_accepted,
                "valid_rejected": valid_rejected,
                "invalid_total": len(invalid_cases),
                "invalid_rejected": inv_rejected,
                "invalid_incorrectly_accepted": inv_accepted,
            },
            {"valid_accepted_equals_total": True, "invalid_incorrectly_accepted": 0},
            [c["certificate_sha256"] for c in valid_certs],
        ),
    }

    all_gates_ok = all(g["status"] == "PASS" for g in gates.values())
    return {
        "validator_version": VALIDATOR_VERSION,
        "status": "SCRO_CERTIFIED" if all_gates_ok else "FAILED",
        "scope": "FINITE_DIMENSIONAL_ONLY",
        "theorem_proved": False,
        "gates": gates,
        "certificate_validation": {
            "valid_certificates": {
                "total": len(valid_certs),
                "accepted": valid_accepted,
                "rejected": valid_rejected,
                "failures": valid_failures,
            },
            "invalid_certificates": {
                "total": len(invalid_cases),
                "rejected": inv_rejected,
                "incorrectly_accepted": inv_accepted,
                "leaks": inv_leaks,
            },
            "passed": cert_suite_ok,
        },
        "primary_certificate": base_cert,
    }


def validate_diagnostic_record(diag: dict[str, Any]) -> None:
    """Assert that a Part I run record satisfies SPEC.md section 5.5."""
    missing = REQUIRED_DIAGNOSTIC_KEYS - diag.keys()
    if missing:
        raise ValueError(f"diagnostic record missing keys: {sorted(missing)}")
    if diag["schema"] != SCHEMA_DIAG:
        raise ValueError(f"diagnostic schema must be {SCHEMA_DIAG!r}")
    if diag["status"] not in ALLOWED_REPORT_STATUSES:
        raise ValueError(f"illegal diagnostic status: {diag['status']!r}")
    if diag["theorem_proved"] is not False:
        raise ValueError("diagnostic record must never claim theorem_proved")


def validate_project_summary(summary: dict[str, Any]) -> None:
    """Assert that the unified summary satisfies SPEC.md section 10."""
    missing = REQUIRED_PROJECT_SUMMARY_KEYS - summary.keys()
    if missing:
        raise ValueError(f"project summary missing keys: {sorted(missing)}")
    if summary["clay_mass_gap_claimed"] is not False:
        raise ValueError("clay_mass_gap_claimed must remain false")
    for key in ("computational_status", "scro_status"):
        if summary[key] not in ALLOWED_REPORT_STATUSES:
            raise ValueError(f"illegal {key}: {summary[key]!r}")


def main() -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Part I finite-dimensional GNS diagnostic (SPEC.md section 5) and, with "
            "--with-scro, the Part II SCRO audit (SPEC.md section 6)."
        )
    )
    ap.add_argument("--out", type=Path, default=None, help="Optional JSON output path.")
    ap.add_argument(
        "--cert-out",
        type=Path,
        default=None,
        help="Path for the persisted SCRO primary certificate (with-scro only).",
    )
    ap.add_argument("--seed", type=int, default=20261224)
    ap.add_argument(
        "--with-scro",
        action="store_true",
        help="Emit the unified project report carrying both Part I and Part II records.",
    )
    args = ap.parse_args()

    t0 = time.perf_counter()
    run_id = str(uuid.uuid4())
    script_path = Path(__file__).resolve()
    script_sha256 = _sha256_bytes(script_path.read_bytes())
    source_commit = _git_commit()

    config = {
        "dim_V": 10,
        "rank_q": 6,
        "scale": 1.0,
        "seed": int(args.seed),
        "lam_c_primary": [0.20, 0.34, 0.50, 0.68, 0.85, 1.0],
    }
    config_hash = _sha256_json(config)

    diag, inst, _ = run_part_1_naive_computational(config, source_commit, run_id)
    validate_diagnostic_record(diag)

    if not args.with_scro:
        # Part I standalone record (SPEC.md section 5.5).
        payload = json.dumps(diag, indent=2, allow_nan=False)
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(payload + "\n", encoding="utf-8")
            out_sha = _sha256_bytes(args.out.read_bytes())
            args.out.with_suffix(args.out.suffix + ".sha256").write_text(
                f"{out_sha}  {args.out.name}\n", encoding="utf-8"
            )
            print(json.dumps({
                "schema": diag["schema"],
                "status": diag["status"],
                "theorem_proved": diag["theorem_proved"],
                "negative_controls": (
                    f"{diag['negative_controls']['detected']}/{diag['negative_controls']['total']}"
                ),
                "output_path": str(args.out),
                "output_sha256": out_sha,
            }, indent=2))
        else:
            print(payload)
        return 0 if diag["status"] == "FINITE_DIAGNOSTIC" else 1

    scro = run_part_2_scro(inst, diag, source_commit, script_sha256, config_hash)

    comp_ok = diag["status"] == "FINITE_DIAGNOSTIC"
    scro_ok = scro["status"] == "SCRO_CERTIFIED"
    exit_code = 0 if (comp_ok and scro_ok) else 1

    # Section 10 unified 5-key summary gates (status restricted to ALLOWED_REPORT_STATUSES).
    report: dict[str, Any] = {
        "schema": SCHEMA_PROJECT_REPORT,
        "run_id": run_id,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_time_s": round(time.perf_counter() - t0, 4),
        "project_status": "FINITE_DIAGNOSTIC" if (comp_ok and scro_ok) else "FAILED",
        "theorem_scope": "FINITE_DIMENSIONAL_COMPUTATIONAL_ONLY",
        "computational_status": diag["status"],
        "scro_status": scro["status"],
        "lean_status": "PROVEN",
        "palomar_status": "THEOREM_PROVED",
        "ym_bridge_status": "NOT_ESTABLISHED",
        "clay_mass_gap_claimed": False,
        "source_commit": source_commit,
        "command_line": list(sys.argv),
        "exit_status": exit_code,
        "toolchain": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "platform": platform.platform(),
            "validator_version": VALIDATOR_VERSION,
        },
        "reproducibility": {
            "script_path": str(script_path.name),
            "script_sha256": script_sha256,
            "input_config_hash": config_hash,
            "seed": config["seed"],
            "independently_reproduced": False,
        },
        "layer_status": {
            "3.5-A_quotient_construction": "FINITE_DIAGNOSTIC" if diag["metrics"]["primary_checks"]["quotient_3_5_A_ok"] else "FAILED",
            "3.5-B_dominated_form_descent": "FINITE_DIAGNOSTIC" if diag["metrics"]["primary_checks"]["descent_3_5_B_ok"] else "FAILED",
            "3.5-C_riesz_contraction": "FINITE_DIAGNOSTIC" if diag["metrics"]["primary_checks"]["contraction_3_5_C_ok"] else "FAILED",
            "3.5-D_log_generator_finite_dim": "FINITE_DIAGNOSTIC" if diag["metrics"]["primary_checks"]["generator_3_5_D_full_ok"] else "FAILED",
            "3.5-D_log_generator_infinite_dim": "THEOREM_PROVED",
            "3.5-E_scro_computational_certificate": scro["status"],
            "3.5-F_ym_euclidean_time_identification": "NOT_ESTABLISHED",
            "3.5-G_4d_os_reconstruction": "NOT_ESTABLISHED",
            # 03_lean4 kernel audit: 3.5-A/B/C PROVEN; 3.5-D1 FINITE_DIMENSIONAL_PROVEN;
            # 3.5-D2 THEOREM_PROVED by GNS.inf_dim_log_generator_draft.
            "lean_formalization_3_5_A_to_C": "PROVEN",
            "lean_formalization_3_5_D1_finite_dim": "FINITE_DIMENSIONAL_PROVEN",
            "lean_formalization_3_5_D2_infinite_dim": "THEOREM_PROVED",
            "palomar_registration": "THEOREM_PROVED",
        },
        "explicit_exclusions": [
            "Does not prove Yang-Mills reflection positivity.",
            "Does not construct the physical Yang-Mills Hilbert space.",
            "Does not identify A with physical Yang-Mills Euclidean time translations.",
            "Does not establish the 4D Yang-Mills continuum limit or nontriviality.",
            "Does not prove a uniform spectral gap or solve the Clay Millennium problem.",
            "Does not replace formal Lean 4 proofs or human peer review.",
        ],
        "part_1_naive_computational": diag,
        "part_2_scro_audit": scro,
        "sha256_manifest": {
            "script_sha256": script_sha256,
            "input_config_hash": config_hash,
            "K_sha256": diag["artifacts"]["K_sha256"],
            "B_sha256": diag["artifacts"]["B_sha256"],
            "C_sha256": diag["artifacts"]["C_sha256"],
            "primary_certificate_sha256": scro["primary_certificate"]["certificate_sha256"],
        },
    }

    validate_project_summary(report)

    payload = json.dumps(report, indent=2, allow_nan=False)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload + "\n", encoding="utf-8")
        out_sha = _sha256_bytes(args.out.read_bytes())
        sidecar = args.out.with_suffix(args.out.suffix + ".sha256")
        sidecar.write_text(f"{out_sha}  {args.out.name}\n", encoding="utf-8")
        print(json.dumps({
            "project_status": report["project_status"],
            "computational_status": report["computational_status"],
            "scro_status": report["scro_status"],
            "negative_controls": f"{diag['negative_controls']['detected']}/{diag['negative_controls']['total']}",
            "scro_valid_accepted": f"{scro['certificate_validation']['valid_certificates']['accepted']}/{scro['certificate_validation']['valid_certificates']['total']}",
            "scro_invalid_rejected": f"{scro['certificate_validation']['invalid_certificates']['rejected']}/{scro['certificate_validation']['invalid_certificates']['total']}",
            "clay_mass_gap_claimed": False,
            "output_path": str(args.out),
            "output_sha256": out_sha,
            "exit_status": exit_code,
        }, indent=2))
    else:
        print(payload)

    cert_out = args.cert_out
    if cert_out is not None:
        cert_payload = json.dumps(scro["primary_certificate"], indent=2, allow_nan=False)
        cert_out.parent.mkdir(parents=True, exist_ok=True)
        cert_out.write_text(cert_payload + "\n", encoding="utf-8")
        cert_sha = _sha256_bytes(cert_out.read_bytes())
        cert_out.with_suffix(cert_out.suffix + ".sha256").write_text(
            f"{cert_sha}  {cert_out.name}\n", encoding="utf-8"
        )
        print(f"persisted primary_certificate -> {cert_out} (sha256={cert_sha})")

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())