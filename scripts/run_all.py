#!/usr/bin/env python3
"""Run the full reproducible pipeline for the GNS Positive Generator proof."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PY = sys.executable


def run(*args: str) -> None:
    print("+", " ".join(args), flush=True)
    subprocess.run([PY, *args], cwd=ROOT, check=True)


def main() -> int:
    run("01_naive_computational/gns_finite_model.py",
        "--out", "01_naive_computational/reports/gns_finite_diagnostic.json")
    run("01_naive_computational/gns_finite_model.py", "--with-scro",
        "--out", "artifacts/gns_project_report.json",
        "--cert-out", "02_scro/certificates/primary_certificate.json")
    run("02_scro/validators/validate_scro.py",
        "--out", "02_scro/reports/scro_audit.json")
    run("01_naive_computational/tests/test_gns_finite_model.py")
    run("scripts/make_charts.py", "--out", "reports/charts")
    run("scripts/make_dashboard.py", "--out", "reports/charts")
    print("run_all: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
