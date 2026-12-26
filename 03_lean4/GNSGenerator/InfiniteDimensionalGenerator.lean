module

public import GNSGenerator.FiniteDimensionalGenerator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gate 3.5-D2: infinite-dimensional logarithmic generator specification

`GNS.InfDimLogGeneratorStatement` is an exact `Prop` specification. It is
proved by `GNS.inf_dim_log_generator` in `Solution` (aliasing
`GNS.inf_dim_log_generator_draft` in `GNSGenerator.InfDimLogGeneratorDraft`;
status `THEOREM_PROVED`; audited in the `Audit` target with no `sorryAx`
and no custom `axiom`).
-/

namespace GNS

open scoped ComplexOrder Topology
open Filter

@[expose] public section

universe u_1

set_option linter.unusedVariables false in
/-- Specification of the full infinite-dimensional Gate 3.5-D theorem.
    Notice the explicit extra hypothesis `LinearMap.ker A.toLinearMap = ⊥`
    on the **completed** Hilbert space `H` (not merely strict positivity on `V ⧸ N_q`). -/
def InfDimLogGeneratorStatement : Prop :=
  ∀ (H : Type u_1) [instNACGH : NormedAddCommGroup H] [instIPSH : InnerProductSpace ℂ H] [instCSH : CompleteSpace H]
    (A : H →L[ℂ] H),
    IsSelfAdjoint A →
    (∀ x : H, 0 ≤ (inner ℂ x (A x)).re ∧ (inner ℂ x (A x)).re ≤ ‖x‖ ^ 2) →
    LinearMap.ker A.toLinearMap = ⊥ →
    ∃ (S : ℝ → (H →L[ℂ] H)) (D : Submodule ℂ H) (Hgen : D →ₗ[ℂ] H),
      Dense (D : Set H) ∧
      (∀ x : D, 0 ≤ (inner ℂ (x : H) (Hgen x)).re) ∧
      (∀ x y : D, inner ℂ (Hgen x) (y : H) = inner ℂ (x : H) (Hgen y)) ∧
      S 0 = ContinuousLinearMap.id ℂ H ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
      (∀ t : ℝ, 0 ≤ t → IsSelfAdjoint (S t) ∧ ‖S t‖ ≤ 1) ∧
      S 1 = A ∧
      (∀ x : H, Tendsto (fun t : ℝ => ‖S t x - x‖) (𝓝[≥] 0) (𝓝 0)) ∧
      (∀ x : D, Tendsto (fun t : ℝ => ‖(t : ℂ)⁻¹ • ((x : H) - S t (x : H)) - Hgen x‖) (𝓝[>] 0) (𝓝 0))

end

end GNS
