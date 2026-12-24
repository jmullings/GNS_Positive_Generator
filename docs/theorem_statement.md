# Theorem statement (Section 3.5, abstract)

Let `V` be a complex vector space, `q` a positive semidefinite sesquilinear form
on `V`, and `N_q = {v in V : q(v,v) = 0}`. Then:

1. (PSD Cauchy–Schwarz) `|q(u,v)|^2 <= q(u,u) q(v,v)`.
2. (Null-space quotient) `N_q` is a linear subspace and `q` induces a
   positive-definite inner product on `V / N_q`.
3. (Dominated form descent) if `0 <= b <= q` then `b` descends to
   `V / N_q` bounded by the induced inner product.
4. (Riesz contraction) the Riesz representative of `b` yields a bounded
   operator `A` with `0 <= A <= I`.
5. (Logarithmic generator) with the extra hypothesis `ker(A) = {0}` on the
   completion `H`, `H_gen = -log A` is nonnegative self-adjoint and
   `exp(-t H_gen) = A^t`.
6. (Strong continuity) `t -> A^t` is strongly continuous on `H`.

## Lean formalization status

`03_lean4/GNSGenerator.lean` (umbrella over the eleven `GNSGenerator/*.lean`
modules) contains the Mathlib formalization: 3.5-A/B/C are proved as Lean
theorems, 3.5-D1 (finite-dimensional logarithmic generator) is
`FINITE_DIMENSIONAL_PROVEN`, and 3.5-D2 (infinite-dimensional) is
`THEOREM_PROVED` by `GNS.inf_dim_log_generator_draft`
(`InfDimLogGeneratorDraft.lean`) with scalar/spectral inputs from
`LogGeneratorEstimates.lean`. Kernel check: `lake build` in `03_lean4`
completed successfully (6451 jobs) and `Audit.lean` reports the 93
declarations' axioms with no `sorryAx` and no custom `axiom`; the assembled
theorem depends only on `propext`, `Classical.choice`, `Quot.sound` and two
Mathlib-internal constants.

## Scope

Items 1–6 are established in infinite dimension (3.5-A/B/C and 3.5-D2).
The repository does **not** establish:

7. Yang–Mills reflection positivity,
8. identification of the constructed semigroup with Yang–Mills Euclidean
   translations,
9. the Yang–Mills continuum mass gap.

`clay_mass_gap_claimed = false`.
