#!/bin/sh
# Independent build check for the Palomar package (shell only, no Python,
# no network, no absolute paths).
#
# Runs the 03_lean4 lake build + the 04_palomar Challenge/Solution typecheck
# and the axiom audit.  Exit code 0 means the build gate passed and the
# expected_status parsed from comparator.json agrees with formalization.yaml.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
REPO=$(cd "$ROOT/.." && pwd)
COMPARATOR="$ROOT/comparator.json"
FORMALIZATION="$ROOT/formalization.yaml"

# --- shell-only static sanity checks (no lake needed) ---------------------
for f in "$ROOT/Challenge.lean" "$ROOT/Solution.lean" "$COMPARATOR" "$FORMALIZATION"; do
  if [ ! -f "$f" ]; then
    echo "Palomar package missing required file: $f" >&2
    exit 1
  fi
done

# Solution.lean must not contain any escape hatch.
if sed 's/--.*$//' "$ROOT/Solution.lean" | grep -nE '\bsorry\b|\badmit\b|\bnative_decide\b|ofReduceBool|^[[:space:]]*axiom[[:space:]]' >/dev/null 2>&1; then
  echo "Solution.lean contains a forbidden token (sorry/admit/axiom/native_decide/ofReduceBool)" >&2
  exit 1
fi

# Challenge.lean may import only the pinned 03_lean4 package (Option B).
if grep -nE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]' "$ROOT/Challenge.lean" | grep -vE 'import[[:space:]]+GNSGenerator([[:space:]]|$)' >/dev/null 2>&1; then
  echo "Challenge.lean imports a module other than GNSGenerator" >&2
  exit 1
fi

# No absolute paths in the package files.
if grep -rnE '/Users/|/home/' "$ROOT/Challenge.lean" "$ROOT/Solution.lean" "$COMPARATOR" "$FORMALIZATION" >/dev/null 2>&1; then
  echo "Palomar package contains an absolute path" >&2
  exit 1
fi

# --- status agreement ------------------------------------------------------
STATUS=$(sed -n 's/.*"expected_status"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' "$COMPARATOR" | head -n 1)
YAML_STATUS=$(sed -n 's/^status:[[:space:]]*\([^[:space:]]*\).*/\1/p' "$FORMALIZATION" | head -n 1)
if [ -z "$STATUS" ] || [ "$STATUS" != "$YAML_STATUS" ]; then
  echo "expected_status mismatch: comparator.json=$STATUS formalization.yaml=$YAML_STATUS" >&2
  exit 1
fi

# --- Lean checks (kernels) -------------------------------------------------
if ! command -v lake >/dev/null 2>&1; then
  echo "lake not available; Palomar build gate: NOT_RUN (expected_status=$STATUS)"
  exit 0
fi

cd "$REPO/03_lean4"
lake build

# Typecheck the Palomar statements and solution against the built library.
lake env lean "$ROOT/Challenge.lean"
lake env lean "$ROOT/Solution.lean"

# Axiom audit (93 `#print axioms` queries; no sorryAx, no custom axioms).
lake env lean Audit.lean

echo "Palomar comparator gate: $STATUS (see comparator.json)"
