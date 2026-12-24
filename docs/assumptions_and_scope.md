# Assumptions and scope

## Explicit assumptions

- `q` is positive semidefinite and sesquilinear on `V`.
- `0 <= b(v,v) <= q(v,v)` for all `v in V`.
- The logarithmic generator requires the **extra hypothesis** `ker(A) = {0}`
  on the Hilbert completion `H`; without it `-log A` is undefined on `ker(A)`.
  The Part I negative control `near_zero_eigenvalue_A` and the Part II walker
  exercise this failure mode.

## Explicit exclusions

- No claim that Yang–Mills Euclidean time translations equal the constructed
  semigroup (`ym_bridge_status: NOT_ESTABLISHED`).
- No 4D Osterwalder–Schrader reconstruction claim.
- No continuum mass gap, and therefore no Clay Millennium Problem claim.

## Evidence vocabulary

`THEOREM_PROVED | FINITE_DIAGNOSTIC | SCRO_CERTIFIED | CONJECTURE |
NOT_ESTABLISHED | NOT_RUN | FAILED` (report also uses `PROVEN`,
`FINITE_DIMENSIONAL_PROVEN`).

A numerical run may only produce `FINITE_DIAGNOSTIC`; it can never prove a
theorem. `theorem_proved` is hard-coded `false` in the diagnostic record.
