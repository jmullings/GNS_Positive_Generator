#!/bin/sh
# Environment preflight: report which gates can run.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
echo "python: $(command -v python3 || echo MISSING)"
echo "lake:   $(command -v lake || echo MISSING)"
python3 - "$ROOT" <<'PY'
import json, subprocess, sys, shutil
root=sys.argv[1]
for name,path in [("partial_1",f"{root}/artifacts/partial_report.json"),
                  ("scro",f"{root}/02_scro/reports/scro_audit.json")]:
    print(f"{name}: {'present' if __import__('os').path.exists(path) else 'MISSING'}")
PY
