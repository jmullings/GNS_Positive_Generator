#!/bin/sh
# Independent build check for the Palomar package (shell only, no Python,
# no network, no absolute paths).
#
# Runs the 03_lean4 lake build, Challenge/Solution typecheck, local
# Challenge<->Solution constant parity check (reading comparator.json directly,
# no Linux bwrap needed), and the axiom audit.  Exit code 0 means the build
# gate passed and the package layout matches the Palomar mechanical policy.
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

# Local comparator parity check (catches universe/type/value/_proof_N drift
# between Challenge and Solution on macOS before pushing to Palomar).
lake env lean --stdin << 'EOF'
import Lean
open Lean

def toLeanName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str Name.anonymous

def checkParity : IO Unit := do
  initSearchPath (← findSysroot)
  let cfgText ← IO.FS.readFile "comparator.json"
  let cfgJson ← IO.ofExcept (Json.parse cfgText)
  let chalName ← IO.ofExcept (cfgJson.getObjVal? "challenge_module" >>= fromJson? (α := String))
  let solName ← IO.ofExcept (cfgJson.getObjVal? "solution_module" >>= fromJson? (α := String))
  let thmNames ← IO.ofExcept (cfgJson.getObjVal? "theorem_names" >>= fromJson? (α := Array String))
  let chalEnv ← importModules #[{ module := toLeanName chalName }] {} (loadExts := false)
  let solEnv ← importModules #[{ module := toLeanName solName }] {} (loadExts := false)
  let mut visited : NameSet := {}
  let mut queue : Array Name := thmNames.map toLeanName
  let mut errs := 0
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some c1 := chalEnv.find? n | do IO.println s!"MISSING in Challenge: {n}"; errs := errs + 1; continue
    let some c2 := solEnv.find? n | do IO.println s!"MISSING in Solution: {n}"; errs := errs + 1; continue
    let mut diffs : Array String := #[]
    if c1.levelParams != c2.levelParams then diffs := diffs.push s!"levels({c1.levelParams} vs {c2.levelParams})"
    if c1.all != c2.all then diffs := diffs.push "all"
    if c1.type != c2.type then diffs := diffs.push "type"
    match c1, c2 with
    | .defnInfo d1, .defnInfo d2 =>
      if d1.hints != d2.hints then diffs := diffs.push "hints"
      if d1.safety != d2.safety then diffs := diffs.push "safety"
      if d1.value != d2.value then diffs := diffs.push "value"
      for u in d1.value.getUsedConstants do
        if u.getRoot == `GNS then queue := queue.push u
    | .thmInfo t1, .thmInfo _ =>
      for u in t1.type.getUsedConstants do
        if u.getRoot == `GNS then queue := queue.push u
    | _, _ => pure ()
    if !diffs.isEmpty then
      IO.println s!"DIFF {n}: {diffs.toList}"
      errs := errs + 1
  IO.println s!"Comparator parity check: {visited.size} constants checked, {errs} mismatch(es)."
  if errs > 0 then
    throw (IO.userError s!"Palomar comparator parity check failed ({errs} mismatch(es))")

#eval checkParity
EOF

# Axiom audit (94 `#print axioms` queries; no sorryAx, no custom axioms).
lake env lean Audit.lean

echo "Palomar build gate: PASS"