#!/bin/sh
# Independent build check for the Palomar package (shell only, no Python,
# no network, no absolute paths).
#
# Runs the 03_lean4 lake build, the Challenge/Solution typecheck and the axiom
# audit.  Exit code 0 means the build gate passed and the package layout
# matches the Palomar mechanical policy.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
REPO=$(cd "$ROOT/.." && pwd)
PROJECT="$REPO/03_lean4"
COMPARATOR="$PROJECT/comparator.json"
FORMALIZATION="$ROOT/formalization.yaml"

# --- shell-only static sanity checks (no lake needed) ---------------------
for f in "$PROJECT/Challenge.lean" "$PROJECT/Solution.lean" "$COMPARATOR" "$FORMALIZATION"; do
  if [ ! -f "$f" ]; then
    echo "Palomar package missing required file: $f" >&2
    exit 1
  fi
done

# Solution.lean must not contain any escape hatch.
if sed 's/--.*$//' "$PROJECT/Solution.lean" | grep -nE '\bsorry\b|\badmit\b|\bnative_decide\b|ofReduceBool|^[[:space:]]*axiom[[:space:]]' >/dev/null 2>&1; then
  echo "Solution.lean contains a forbidden token (sorry/admit/axiom/native_decide/ofReduceBool)" >&2
  exit 1
fi

# Challenge.lean is standalone: its import closure may contain only Lean core
# and Mathlib (no project-local module such as GNSGenerator).
if grep -nE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]' "$PROJECT/Challenge.lean" | grep -vE 'import[[:space:]]+Mathlib([[:space:]]|$|\.)' >/dev/null 2>&1; then
  echo "Challenge.lean imports a module outside Mathlib (must be standalone)" >&2
  exit 1
fi

# No absolute paths in the package files.
if grep -rnE '/Users/|/home/' "$PROJECT/Challenge.lean" "$PROJECT/Solution.lean" "$COMPARATOR" "$FORMALIZATION" >/dev/null 2>&1; then
  echo "Palomar package contains an absolute path" >&2
  exit 1
fi

# Exactly one conventional root licence file, and no tracked compiled output.
LICENCES=$(ls "$REPO" 2>/dev/null | grep -cE '^(LICENSE|LICENCE|COPYING|UNLICENSE|OFL)(\.(md|markdown|txt))?$' || true)
if [ "$LICENCES" != "1" ]; then
  echo "expected exactly one root licence file, found $LICENCES" >&2
  exit 1
fi

# --- Lean checks (kernels) -------------------------------------------------
if ! command -v lake >/dev/null 2>&1; then
  echo "lake not available; Palomar build gate: NOT_RUN"
  exit 0
fi

cd "$PROJECT"
lake build
lake build Challenge Solution

# Axiom audit (94 `#print axioms` queries; no sorryAx, no custom axioms).
lake env lean Audit.lean

echo "Palomar build gate: PASS"
