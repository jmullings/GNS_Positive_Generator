module

import GNSGenerator

/-!
# Palomar solution

Each named theorem of `Challenge.lean` is restated here with its proof term
taken from `GNSGenerator` (proved without placeholders in `../03_lean4/GNSGenerator/`).
-/

namespace GNS

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem gns_cauchy_schwarz_sol (q : PSDHermitianForm V) (v w : V) :
    ‖q v w‖ ^ 2 ≤ (q v v).re * (q w w).re :=
  gns_cauchy_schwarz q v w

theorem gns_null_iff_orthogonal_sol (q : PSDHermitianForm V) (v : V) :
    q v v = 0 ↔ ∀ w, q v w = 0 :=
  gns_null_iff_orthogonal q v

theorem gns_dominated_form_vanishes_right_sol (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re)
    (v : V) {n : V} (hn : n ∈ nullSubspace q) :
    b v n = 0 :=
  gns_dominated_form_vanishes_right q b hdom v hn

theorem gns_dominated_form_bounded_sol (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSQuotient q) :
    ‖descendedForm q b hdom x y‖ ≤ ‖x‖ * ‖y‖ :=
  gns_dominated_form_bounded q b hdom x y

theorem rieszContraction_inner_sol (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSHilbert q) :
    inner ℂ (rieszContraction q b hdom x) y = extendedForm q b hdom x y :=
  rieszContraction_inner q b hdom x y

theorem rieszContraction_isSelfAdjoint_sol (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    IsSelfAdjoint (rieszContraction q b hdom) :=
  rieszContraction_isSelfAdjoint q b hdom

theorem rieszContraction_norm_le_one_sol (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    ‖rieszContraction q b hdom‖ ≤ 1 :=
  rieszContraction_norm_le_one q b hdom

theorem rieszContraction_bounds_sol (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSHilbert q) :
    0 ≤ (inner ℂ x (rieszContraction q b hdom x)).re ∧
    (inner ℂ x (rieszContraction q b hdom x)).re ≤ ‖x‖ ^ 2 :=
  rieszContraction_bounds q b hdom x

/-- Gate 3.5-D2 solution, delegating to `GNS.inf_dim_log_generator_draft`. -/
theorem inf_dim_log_generator_sol : InfDimLogGeneratorStatement :=
  inf_dim_log_generator_draft

/- Gate 3.5-D1 solutions, delegating to `GNS.FiniteDim.*`. -/
namespace FiniteDim

open scoped ComplexOrder Matrix Topology
open Filter

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem logGenerator_isHermitian_sol (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (logGenerator A hA).IsHermitian :=
  FiniteDim.logGenerator_isHermitian A hA

theorem logGenerator_eigenvalues_nonneg_sol
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (hle1 : ∀ i, hA.eigenvalues i ≤ 1) :
    ∀ i, 0 ≤ -Real.log (hA.eigenvalues i) :=
  FiniteDim.logGenerator_eigenvalues_nonneg A hA hpos hle1

theorem expSemigroup_eq_spectralPow_sol
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (t : ℝ) :
    expSemigroup A hA t = spectralPow A hA t :=
  FiniteDim.expSemigroup_eq_spectralPow A hA hpos t

theorem expSemigroup_zero_sol (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    expSemigroup A hA 0 = 1 :=
  FiniteDim.expSemigroup_zero A hA

theorem expSemigroup_add_sol (A : Matrix n n ℂ) (hA : A.IsHermitian) (s t : ℝ) :
    expSemigroup A hA (s + t) = expSemigroup A hA s * expSemigroup A hA t :=
  FiniteDim.expSemigroup_add A hA s t

theorem expSemigroup_isHermitian_sol (A : Matrix n n ℂ) (hA : A.IsHermitian) (t : ℝ) :
    (expSemigroup A hA t).IsHermitian :=
  FiniteDim.expSemigroup_isHermitian A hA t

theorem expSemigroup_contraction_eigenvalues_sol
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (hle1 : ∀ i, hA.eigenvalues i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i : n) :
    0 < Real.exp (-t * (-Real.log (hA.eigenvalues i))) ∧
    Real.exp (-t * (-Real.log (hA.eigenvalues i))) ≤ 1 :=
  FiniteDim.expSemigroup_contraction_eigenvalues A hA hpos hle1 ht i

theorem expSemigroup_strongly_continuous_zero_sol
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (x : n → ℂ) :
    Tendsto (fun t : ℝ => ‖expSemigroup A hA t *ᵥ x - x‖) (𝓝[≥] 0) (𝓝 0) :=
  FiniteDim.expSemigroup_strongly_continuous_zero A hA x

end FiniteDim

end GNS
