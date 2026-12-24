#!/usr/bin/env python3
"""Part II SCRO audit CLI (SPEC.md sections 6.2-6.5).

The audit consumes the Part I finite-diagnostic record and the SCRO certificate
suite produced by ``01_naive_computational/gns_finite_model.py --with-scro``,
re-checks every gate against the five-key gate schema, re-validates the primary
certificate against the Part I dimension/hash manifest, and asserts the recorded
valid/invalid fixture counters are fully consistent (re-running the fixture
suite itself is done by ``02_scro/lib/selftest.py`` and the test suite).

Exit status is 0 only when the audit reproduces SCRO_CERTIFIED.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
MODEL_DIR = REPO_ROOT / "01_naive_computational"
if str(MODEL_DIR) not in sys.path:
    sys.path.insert(0, str(MODEL_DIR))

from gns_finite_model import (  # noqa: E402
    ALLOWED_SCRO_STATUSES,
    SCRO_GATE_KEYS,
    validate_scro_certificate,
)


def check_gate_schema(gates: dict[str, Any]) -> list[str]:
    """Return a list of schema violations for the SCRO gate block."""
    problems: list[str] = []
    if not isinstance(gates, dict) or not gates:
        return ["gates block missing or empty"]
    for name, gate in gates.items():
        if not isinstance(gate, dict):
            problems.append(f"{name}: gate is not an object")
            continue
        if frozenset(gate.keys()) != SCRO_GATE_KEYS:
            problems.append(
                f"{name}: keys {sorted(gate.keys())} != {sorted(SCRO_GATE_KEYS)}"
            )
        if gate.get("status") not in ALLOWED_SCRO_STATUSES:
            problems.append(f"{name}: illegal status {gate.get('status')!r}")
        ev = gate.get("evidence")
        if not isinstance(ev, list) or not ev:
            problems.append(f"{name}: evidence must be a non-empty list")
        if gate.get("status") == "PROVEN":
            problems.append(f"{name}: numerical gate may not report PROVEN")
    return problems


def audit(report: dict[str, Any]) -> dict[str, Any]:
    scro = report.get("part_2_scro_audit")
    diag = report.get("part_1_naive_computational")
    if not isinstance(scro, dict) or not isinstance(diag, dict):
        raise SystemExit("report must contain part_1_naive_computational and part_2_scro_audit")

    gate_problems = check_gate_schema(scro.get("gates", {}))

    source_commit = diag["source_commit"]
    script_sha = report["sha256_manifest"]["script_sha256"]
    dims = diag["dimensions"]

    accepted = 0
    rejected = 0
    cert_problems: list[str] = []

    expected_dims = {
        "dim_V": dims["dim_V"],
        "rank_q": dims["quotient_dim"],
        "nullity": dims["nullity"],
    }
    expected_hashes = diag["artifacts"]

    primary = scro.get("primary_certificate")
    ok, reason = validate_scro_certificate(
        primary,
        source_commit,
        script_sha,
        expected_input_hashes=expected_hashes,
        expected_dims=expected_dims,
    )
    if ok:
        accepted += 1
    else:
        rejected += 1
        cert_problems.append(f"primary_certificate rejected: {reason}")

    validation = scro.get("certificate_validation", {})
    vc = validation.get("valid_certificates", {})
    ic = validation.get("invalid_certificates", {})
    if (
        vc.get("total", 0) == 0
        or vc.get("accepted") != vc.get("total")
        or vc.get("rejected", 1) != 0
    ):
        cert_problems.append(f"valid_certificates check failed: {vc}")
    if (
        ic.get("total", 0) == 0
        or ic.get("rejected") != ic.get("total")
        or ic.get("incorrectly_accepted", 1) != 0
    ):
        cert_problems.append(f"invalid_certificates check failed: {ic}")

    scro_ok = (
        scro.get("status") == "SCRO_CERTIFIED"
        and scro.get("scope") == "FINITE_DIMENSIONAL_ONLY"
        and scro.get("theorem_proved") is False
        and not gate_problems
        and not cert_problems
    )

    return {
        "schema": "scro-gns-audit-v1",
        "status": "SCRO_CERTIFIED" if scro_ok else "FAILED",
        "scope": "FINITE_DIMENSIONAL_ONLY",
        "theorem_proved": False,
        "gate_count": len(scro.get("gates", {})),
        "gate_schema_problems": gate_problems,
        "certificate_problems": cert_problems,
        "primary_certificate_accepted": accepted == 1,
        "certificate_validation": {
            "valid_certificates": validation.get("valid_certificates", {}),
            "invalid_certificates": validation.get("invalid_certificates", {}),
        },
        "gates": scro.get("gates", {}),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit the SCRO gate block of a Part I/II run report.")
    ap.add_argument(
        "--report",
        type=Path,
        default=REPO_ROOT / "artifacts" / "gns_project_report.json",
        help="Unified project report produced by gns_finite_model.py --with-scro.",
    )
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    report = json.loads(args.report.read_text(encoding="utf-8"))
    result = audit(report)
    payload = json.dumps(result, indent=2, allow_nan=False)

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload + "\n", encoding="utf-8")
        print(json.dumps({
            "status": result["status"],
            "gate_count": result["gate_count"],
            "gate_schema_problems": len(result["gate_schema_problems"]),
            "certificate_problems": len(result["certificate_problems"]),
            "output_path": str(args.out),
        }, indent=2))
    else:
        print(payload)

    return 0 if result["status"] == "SCRO_CERTIFIED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
