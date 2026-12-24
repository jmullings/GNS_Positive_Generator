# Part III — Lean 4 formalization (`03_lean4`)

Mathlib formalization of the Section 3.5 GNS reconstruction chain, split by
gate: `GNSGenerator.lean` (umbrella) imports the nine modules in `GNSGenerator/`
(Definitions, CauchySchwarz, NullSpace, Quotient, DominatedForm, Completion,
RieszOperator, FiniteDimensionalGenerator, InfiniteDimensionalGenerator).
`Audit.lean` runs `#print axioms` over all 57 declarations.

## Layers

| Layer | Declarations | Status |
|---|---|---|
| 3.5-A | `gns_cauchy_schwarz`, `nullSubspace`, `GNSQuotient`, `GNSHilbert` | `THEOREM_PROVED` (Lean, kernel-verified) |
| 3.5-B | `gns_dominated_form_vanishes_right/left`, `descendedForm` | `THEOREM_PROVED` (Lean, kernel-verified) |
| 3.5-C | `extendedForm`, `rieszContraction_*` (`0 ≤ A ≤ I`) | `THEOREM_PROVED` (Lean, kernel-verified) |
| 3.5-D1 | `FiniteDim.*` logarithmic generator and semigroup | `FINITE_DIMENSIONAL_PROVEN` (NOT 3.5-D2) |
| 3.5-D2 | `InfDimLogGeneratorStatement` | `NOT_ESTABLISHED` (Prop spec only) |
| 3.5-F/G | Yang–Mills identification, OS reconstruction, mass gap | `NOT_ESTABLISHED` (out of scope) |

No `sorry`, no custom `axiom`.

## Build and audit outcome

```
cd 03_lean4
lake build
lake env lean Audit.lean
```

- `lake build` → **`Build completed successfully (5589 jobs).`**
  Default targets `GNSGenerator` (umbrella re-exporting all nine modules) and
  `Audit`. Artifacts: `03_lean4/.lake/build/lib/lean/Audit.olean` plus the nine
  `GNSGenerator/*.olean`.
- `Audit.lean` lines 12–68: 57 `#print axioms` lines, one per declaration in
  `audit/theorem_inventory.txt`. Dependency sets:
  - `propext`, `Classical.choice`, `Quot.sound` (all 57 declarations);
  - `dist_nonneg'` (Mathlib-internal, declarations through the inner-product
    norm construction, `gnsQuotientCore` onward);
  - `ContinuousLinearMap.uniformity_eq_seminorm'` (Mathlib-internal,
    `extendedDualMap` onward).
  No `sorryAx`, no project-defined axiom. Recorded in `audit/axioms.txt`
  (`gate: PASS`).

## Files

| Path | Purpose |
|---|---|
| `GNSGenerator.lean` | Umbrella module: `public import` of all nine modules |
| `GNSGenerator/*.lean` | Claim-by-claim modules (3.5-A → 3.5-D2) |
| `Audit.lean` | 57 `#print axioms` queries (SPEC §7.4) |
| `audit/axioms.txt` | Build/axiom gate record (`gate: PASS`) |
| `audit/theorem_inventory.txt` | 57-declaration inventory with claim + status |

Toolchain pin: `leanprover/lean4:v4.38.0-rc2` (`lean-toolchain`), Mathlib
`lakefile.toml`/`lake-manifest.json`. Note the Lean 4.38 `module` system:
modules declare `public import` and wrap bodies in `@[expose] public section`.
Equivalent independent submission: `04_palomar/Challenge.lean` /
`Solution.lean`, checked by `04_palomar/scripts/check.sh`.
