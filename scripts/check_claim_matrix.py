#!/usr/bin/env python3
"""Check docs/claim_evidence_matrix.md against artifacts/gns_project_report.json."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {
    "THEOREM_PROVED", "FINITE_DIAGNOSTIC", "SCRO_CERTIFIED", "CONJECTURE",
    "NOT_ESTABLISHED", "NOT_RUN", "FAILED", "PROVEN",
    "FINITE_DIMENSIONAL_PROVEN", "DIAGNOSTIC_VALIDATED",
}


def main() -> int:
    matrix = ROOT / "docs/claim_evidence_matrix.md"
    report_path = ROOT / "artifacts/gns_project_report.json"
    if not matrix.exists():
        print("claim matrix missing")
        return 1
    rows = [ln for ln in matrix.read_text(encoding="utf-8").splitlines()
            if ln.startswith("| ") and re.match(r"^\|\s*\d+\s*\|", ln)]
    if len(rows) != 9:
        print(f"claim matrix: expected 9 rows, found {len(rows)}")
        return 1

    problems = 0
    if report_path.exists():
        report = json.loads(report_path.read_text(encoding="utf-8"))
        if report.get("clay_mass_gap_claimed") is not False:
            print("clay_mass_gap_claimed must be false")
            problems += 1
        for forbidden in ("THEOREM_PROVED", "PROVEN"):
            if report.get("project_status") == forbidden:
                print(f"project_status must not be {forbidden}")
                problems += 1
        if str(report.get("project_status", "")).startswith("THEOREM"):
            print("project_status must not claim a theorem")
            problems += 1

    for ln in rows:
        cells = [c.strip() for c in ln.strip().strip("|").split("|")]
        if len(cells) != 6:
            print("malformed row:", ln)
            problems += 1
            continue
        for status in cells[2:]:
            if status not in ALLOWED:
                print(f"row {cells[0]}: bad status {status!r}")
                problems += 1

    print("check_claim_matrix:", "OK" if problems == 0 else f"{problems} problem(s)")
    return 0 if problems == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
