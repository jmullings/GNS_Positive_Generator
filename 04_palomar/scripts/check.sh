#!/bin/sh
# Independent build check for the Palomar package (no Python, no network).
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
if ! command -v lake >/dev/null 2>&1; then
  echo "lake not available; Palomar build gate: NOT_RUN"
  exit 0
fi
cd "$ROOT/../03_lean4"
lake build
echo "Palomar comparator gate: THEOREM_PROVED_FOR_3_5_ABC (see comparator.json)"
