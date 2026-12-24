module

public import GNSGenerator.Definitions
public import GNSGenerator.CauchySchwarz
public import GNSGenerator.NullSpace
public import GNSGenerator.Quotient
public import GNSGenerator.DominatedForm
public import GNSGenerator.Completion
public import GNSGenerator.RieszOperator
public import GNSGenerator.FiniteDimensionalGenerator
public import GNSGenerator.LogGeneratorEstimates
public import GNSGenerator.InfiniteDimensionalGenerator
public import GNSGenerator.InfDimLogGeneratorDraft

/-!
# GNS Reconstruction and Positive-Generator Theorem (Section 3.5)

Umbrella module for the Lean 4 / Mathlib formalization aligned with `SPEC.md`.

* **Convention:** Complex sesquilinear forms are **conjugate-linear in the
  first slot and linear in the second slot**, matching Mathlib's `inner ℂ x y`.
* **Riesz convention:** `⟪A x, y⟫_ℂ = bHat x y`, established *after* proving
  boundedness `‖bHat x y‖ ≤ ‖x‖ * ‖y‖`.
* **Layer separation:**
  - `3.5-A` `GNS.GNSHilbert` (Definitions, CauchySchwarz, NullSpace, Quotient)
  - `3.5-B` `GNS.descendedForm` (DominatedForm)
  - `3.5-C` `GNS.rieszContraction` (Completion, RieszOperator)
  - `3.5-D1` `GNS.FiniteDim.*` — finite-dimensional generator (`FINITE_DIMENSIONAL_PROVEN`)
  - `3.5-D2` `GNS.InfDimLogGeneratorStatement` — infinite-dimensional `c⁰` contractive
    semigroup, `⁰√A = A`, strongly continuous at `0`, with a nonnegative symmetric
    log generator; proved by `GNS.inf_dim_log_generator_draft` (`InfDimLogGeneratorDraft`),
    audited in `Audit` (`THEOREM_PROVED`)
  - `3.5-F` / `3.5-G` — outside the scope of this development (`NOT_ESTABLISHED`)
-/
