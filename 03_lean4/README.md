# Part III — Lean 4 formalization (`03_lean4`)

Mathlib formalization of the Section 3.5 GNS reconstruction chain, split by
gate: `GNSGenerator.lean` (umbrella) imports the eleven modules in `GNSGenerator/`
(Definitions, CauchySchwarz, NullSpace, Quotient, DominatedForm, Completion,
RieszOperator, FiniteDimensionalGenerator, LogGeneratorEstimates,
InfiniteDimensionalGenerator, InfDimLogGeneratorDraft).
`Audit.lean` runs `#print axioms` over 93 declarations: the 68-declaration
base inventory (lines 12–79) plus the 25 Gate 3.5-D2 queries (lines 85–109).

## Layers

| Layer | Declarations | Status |
|---|---|---|
| 3.5-A | `gns_cauchy_schwarz`, `nullSubspace`, `GNSQuotient`, `GNSHilbert` | `THEOREM_PROVED` (Lean, kernel-verified) |
| 3.5-B | `gns_dominated_form_vanishes_right/left`, `descendedForm` | `THEOREM_PROVED` (Lean, kernel-verified) |
| 3.5-C | `extendedForm`, `rieszContraction_*` (`0 ≤ A ≤ I`) | `THEOREM_PROVED` (Lean, kernel-verified) |
| 3.5-D1 | `FiniteDim.*` logarithmic generator and semigroup | `FINITE_DIMENSIONAL_PROVEN` (finite-dimension only) |
| 3.5-D2 | `InfDimLogGeneratorStatement`, `inf_dim_log_generator_draft` | `THEOREM_PROVED` (Lean, kernel-verified) |
| 3.5-F/G | Yang–Mills identification, OS reconstruction, mass gap | `NOT_ESTABLISHED` (out of scope) |

No `sorry`, no custom `axiom`. Stage 3.5-D2 is established by
`GNS.inf_dim_log_generator_draft : GNS.InfDimLogGeneratorStatement`
(`InfDimLogGeneratorDraft.lean`, with the statement in
`InfiniteDimensionalGenerator.lean` and scalar/spectral bounds in
`LogGeneratorEstimates.lean`): functional calculus gives
$A^t = \operatorname{cfc}(r \mapsto r^t)(A)$, a self-adjoint contraction
semigroup with $S(0)=I$, $S(1)=A$, strong continuity at $0$, and the
logarithmic generator $-\log A$ represented on a dense core.

## Build and audit outcome

```
cd 03_lean4
lake build
lake env lean Audit.lean
```

- `lake build` → **`Build completed successfully (6451 jobs).`**
  Default targets `GNSGenerator` (umbrella re-exporting all eleven modules) and
  `Audit`. Artifacts: `03_lean4/.lake/build/lib/lean/Audit.olean` plus the eleven
  `GNSGenerator/*.olean`.
- `Audit.lean`: 93 `#print axioms` lines (68 declarations at lines 12–79 and 25
  Gate 3.5-D2 queries at lines 85–109). Dependency sets:
  - `propext`, `Classical.choice`, `Quot.sound` (all declarations);
  - `dist_nonneg'✝` (Mathlib-internal module-private proof constant, from the
    inner-product norm construction, `gnsQuotientCore` onward);
  - `ContinuousLinearMap.uniformity_eq_seminorm✝` (Mathlib-internal, from
    `extendedDualMap` onward).
  Final theorem `GNS.inf_dim_log_generator_draft`:
  `[propext, dist_nonneg'✝, Classical.choice, Quot.sound,
  ContinuousLinearMap.uniformity_eq_seminorm✝]`. No `sorryAx`, no project-defined
  axiom. Recorded in `audit/axioms.txt` (`gate: PASS`).

## Files

| Path | Purpose |
|---|---|
| `GNSGenerator.lean` | Umbrella module: `public import` of all eleven modules |
| `GNSGenerator/*.lean` | Claim-by-claim modules (3.5-A → 3.5-D2) |
| `Audit.lean` | 93 `#print axioms` queries (SPEC §7.4): base inventory lines 12–79 + Gate 3.5-D2 lines 85–109 |
| `audit/axioms.txt` | Build/axiom gate record (`gate: PASS`, 6451 jobs) |
| `audit/theorem_inventory.txt` | 68-declaration inventory with claim + status |

Toolchain pin: `leanprover/lean4:v4.38.0-rc2` (`lean-toolchain`), Mathlib
`lakefile.toml`/`lake-manifest.json`. Note the Lean 4.38 `module` system:
modules declare `public import` and wrap bodies in `@[expose] public section`.
Equivalent independent submission: `04_palomar/Challenge.lean` /
`Solution.lean`, checked by `04_palomar/scripts/check.sh`.
