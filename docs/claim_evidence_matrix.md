# Claim–evidence matrix (SPEC.md section 9)

| # | Claim | Part I (naive computational) | Part II (SCRO) | Part III (Lean 4) | Part IV (Palomar) |
|---|---|---|---|---|---|
| 1 | PSD-form Cauchy–Schwarz | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | THEOREM_PROVED | THEOREM_PROVED |
| 2 | Null-space quotient | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | THEOREM_PROVED | THEOREM_PROVED |
| 3 | Dominated-form descent | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | THEOREM_PROVED | THEOREM_PROVED |
| 4 | Riesz contraction | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | THEOREM_PROVED | THEOREM_PROVED |
| 5 | Logarithmic generator | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | THEOREM_PROVED | THEOREM_PROVED |
| 6 | Strong continuity | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | THEOREM_PROVED | THEOREM_PROVED |
| 7 | Yang–Mills reflection positivity | NOT_ESTABLISHED | NOT_ESTABLISHED | NOT_ESTABLISHED | NOT_ESTABLISHED |
| 8 | Identification with YM translations | NOT_ESTABLISHED | NOT_ESTABLISHED | NOT_ESTABLISHED | NOT_ESTABLISHED |
| 9 | YM continuum mass gap | NOT_ESTABLISHED | NOT_ESTABLISHED | NOT_ESTABLISHED | NOT_ESTABLISHED |

`clay_mass_gap_claimed = false` for every row.

Notes: rows 1–4 are `THEOREM_PROVED` in `03_lean4/GNSGenerator/*.lean`
(3.5-A/B/C), kernel-verified by `lake build` (6451 jobs) and `Audit.lean`
(`#print axioms` over 93 declarations; only `propext`, `Classical.choice`,
`Quot.sound` plus two Mathlib-internal constants — see `03_lean4/README.md`).
Rows 5–6 (`logarithmic generator`, `strong continuity`) are
**`THEOREM_PROVED`** in the infinite-dimensional form 3.5-D2 by
`GNS.inf_dim_log_generator_draft` (`InfDimLogGeneratorDraft.lean`,
`LogGeneratorEstimates.lean`), whose axiom footprint is `propext`,
`Classical.choice`, `Quot.sound` and the same two Mathlib-internal
constants — no `sorryAx`, no custom `axiom`. The finite-dimensional
3.5-D1 restriction remains `FINITE_DIMENSIONAL_PROVEN` and is included
in the Palomar surface as the eight `GNS.FiniteDim.*` theorems
(`FiniteDimensionalGenerator.lean`), alongside the 3.5-D2 theorem
`GNS.inf_dim_log_generator` (`THEOREM_PROVED`). Rows 7–9 remain
`NOT_ESTABLISHED` and `clay_mass_gap_claimed = false`.
