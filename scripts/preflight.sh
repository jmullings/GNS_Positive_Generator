#!/bin/sh
# Environment preflight: report which gates can run.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
echo "python: $(command -v python3 || echo MISSING)"
echo "lake:   $(command -v lake || echo MISSING)"
python3 - "$ROOT" <<'PY'
import os, sys
root = sys.argv[1]
checks = [
    ("diagnostic", "01_naive_computational/reports/gns_finite_diagnostic.json"),
    ("certificate", "02_scro/certificates/primary_certificate.json"),
    ("scro_audit", "02_scro/reports/scro_audit.json"),
    ("project_report", "artifacts/gns_project_report.json"),
    ("run_manifest", "artifacts/run-manifest.json"),
    ("lean_axioms", "03_lean4/audit/axioms.txt"),
]
for name, rel in checks:
    path = os.path.join(root, rel)
    print(f"{name}: {'present' if os.path.exists(path) else 'MISSING'}")
PY
