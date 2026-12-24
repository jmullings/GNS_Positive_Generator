#!/bin/sh
# Build the Lean library and run the axiom audit.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT/03_lean4"
if ! command -v lake >/dev/null 2>&1; then
  echo "lake not available; Lean gate: NOT_RUN"
  exit 0
fi
lake build
echo "--- axiom audit ---"
lake env lean Audit.lean
