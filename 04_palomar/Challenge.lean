module

import GNSGenerator

/-!
# Palomar challenge statement (Section 3.5)

Declarations are stated with `sorry`; the proofs live in the library
`GNSGenerator` (see `../03_lean4/GNSGenerator/`).  Comparator: `comparator.json`.
-/

namespace GNS

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem gns_cauchy_schwarz (q : PSDHermitianForm V) (v w : V) :
    ‖q v w‖ ^ 2 ≤ (q v v).re * (q w w).re := by
  sorry

theorem gns_null_iff_orthogonal (q : PSDHermitianForm V) (v : V) :
    q v v = 0 ↔ ∀ w, q v w = 0 := by
  sorry

theorem gns_dominated_form_vanishes_right (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re)
    (v : V) {n : V} (hn : n ∈ nullSubspace q) :
    b v n = 0 := by
  sorry

theorem gns_dominated_form_bounded (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSQuotient q) :
    ‖descendedForm q b hdom x y‖ ≤ ‖x‖ * ‖y‖ := by
  sorry

theorem rieszContraction_inner (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSHilbert q) :
    inner ℂ (rieszContraction q b hdom x) y = extendedForm q b hdom x y := by
  sorry

theorem rieszContraction_isSelfAdjoint (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    IsSelfAdjoint (rieszContraction q b hdom) := by
  sorry

theorem rieszContraction_norm_le_one (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    ‖rieszContraction q b hdom‖ ≤ 1 := by
  sorry

theorem rieszContraction_bounds (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSHilbert q) :
    0 ≤ (inner ℂ x (rieszContraction q b hdom x)).re ∧
    (inner ℂ x (rieszContraction q b hdom x)).re ≤ ‖x‖ ^ 2 := by
  sorry

/-- Gate 3.5-D2: existence of the logarithmic generator semigroup on an
infinite-dimensional Hilbert space (statement only; `Prop` specification). -/
theorem inf_dim_log_generator : InfDimLogGeneratorStatement := by
  sorry

/- Gate 3.5-D1: finite-dimensional logarithmic generator and semigroup
(`FINITE_DIMENSIONAL_PROVEN`; statements copied verbatim from
`GNSGenerator.FiniteDimensionalGenerator`). -/
namespace FiniteDim

open scoped ComplexOrder Matrix Topology
open Filter

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem logGenerator_isHermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (logGenerator A hA).IsHermitian := by
  sorry

theorem logGenerator_eigenvalues_nonneg
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (hle1 : ∀ i, hA.eigenvalues i ≤ 1) :
    ∀ i, 0 ≤ -Real.log (hA.eigenvalues i) := by
  sorry

theorem expSemigroup_eq_spectralPow
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (t : ℝ) :
    expSemigroup A hA t = spectralPow A hA t := by
  sorry

theorem expSemigroup_zero (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    expSemigroup A hA 0 = 1 := by
  sorry

theorem expSemigroup_add (A : Matrix n n ℂ) (hA : A.IsHermitian) (s t : ℝ) :
    expSemigroup A hA (s + t) = expSemigroup A hA s * expSemigroup A hA t := by
  sorry

theorem expSemigroup_isHermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) (t : ℝ) :
    (expSemigroup A hA t).IsHermitian := by
  sorry

theorem expSemigroup_contraction_eigenvalues
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (hle1 : ∀ i, hA.eigenvalues i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i : n) :
    0 < Real.exp (-t * (-Real.log (hA.eigenvalues i))) ∧
    Real.exp (-t * (-Real.log (hA.eigenvalues i))) ≤ 1 := by
  sorry

theorem expSemigroup_strongly_continuous_zero
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (x : n → ℂ) :
    Tendsto (fun t : ℝ => ‖expSemigroup A hA t *ᵥ x - x‖) (𝓝[≥] 0) (𝓝 0) := by
  sorry

end FiniteDim

end GNS
