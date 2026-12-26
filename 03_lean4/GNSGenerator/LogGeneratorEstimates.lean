module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Real.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gate 3.5-D2: scalar and spectral prerequisites

Two independently checked layers for the infinite-dimensional logarithmic generator:

1. **Scalar estimates** for `λ - λ^(1+t)` on `[0, 1]`, which control the operator
   difference `A - A^(1+t)` through the continuous functional calculus.
2. **Positivity and spectral containment** for a bounded positive contraction:
   `0 ≤ A ≤ I` gives `σ(1-A) ⊆ [0,∞)`, hence `σ(A) ⊆ [0, 1]`.

Zero `sorry`, zero custom `axiom`.
-/

namespace GNS

open scoped ComplexOrder Topology InnerProductSpace ComplexConjugate
open Filter

@[expose] public section

/-! ## Layer 1: scalar estimates -/

lemma exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

lemma exp_two_ge_four : (4 : ℝ) ≤ Real.exp 2 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [h2]
  nlinarith [exp_one_ge_two, Real.exp_pos 1]

/-- `1 - exp(-u) ≤ u`, the elementary inequality `1 + x ≤ exp x` at `x = -u`. -/
lemma one_sub_exp_neg_le {u : ℝ} (_h : 0 ≤ u) : 1 - Real.exp (-u) ≤ u := by
  have he := Real.add_one_le_exp (-u)
  linarith

/-- The sharp logarithmic bound `-λ log λ ≤ 1/e` on `(0, 1]`. -/
lemma bound_lam_log {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    lam * (-Real.log lam) ≤ 1 / Real.exp 1 := by
  set y : ℝ := 1 / lam with hy
  have hy1 : 1 ≤ y := by rw [hy]; rw [le_div_iff₀ h0]; linarith
  have hlogy : Real.log y = -Real.log lam := by
    rw [hy, Real.log_div one_ne_zero (by linarith : lam ≠ 0), Real.log_one]; ring
  have hlameq : lam * (-Real.log lam) = Real.log y / y := by
    rw [hlogy, hy]; field_simp
  rw [hlameq]
  have hypos : 0 < y := by linarith
  have hlog_le : Real.log (y / Real.exp 1) ≤ y / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log y = Real.log (y / Real.exp 1) + 1 := by
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hlog_le' : Real.log y ≤ y / Real.exp 1 := by linarith
  calc Real.log y / y ≤ (y / Real.exp 1) / y := by gcongr
    _ = 1 / Real.exp 1 := by field_simp

/-- `0 ≤ λ - λ^(1+t) ≤ t/e` for `λ ∈ [0, 1]` and `t > 0`. -/
lemma bound_rpow_sub {lam t : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ht : 0 < t) :
    0 ≤ lam - lam ^ (t + 1) ∧ lam - lam ^ (t + 1) ≤ t / Real.exp 1 := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · have hz : (0 : ℝ) ^ (t + 1) = 0 := Real.zero_rpow (by linarith)
    simp only [hz, sub_zero]
    exact ⟨le_refl 0, by positivity⟩
  have hpow : lam ^ (t + 1) = lam * lam ^ t := by
    rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
  have hle : lam ^ (t + 1) ≤ lam := by
    rw [hpow]
    have h1' : lam ^ t ≤ 1 := Real.rpow_le_one h0 h1 (le_of_lt ht)
    nlinarith
  refine ⟨by linarith, ?_⟩
  have hsub : lam - lam ^ (t + 1) = lam * (1 - lam ^ t) := by rw [hpow]; ring
  rw [hsub]
  have hu0 : 0 ≤ t * (-Real.log lam) := by
    have hlog : Real.log lam ≤ 0 := Real.log_nonpos (le_of_lt hpos) h1
    exact mul_nonneg (le_of_lt ht) (by linarith)
  have hlam_t : lam ^ t = Real.exp (-(t * (-Real.log lam))) := by
    rw [Real.rpow_def_of_pos hpos]; congr 1; ring
  have h1e : 1 - Real.exp (-(t * (-Real.log lam))) ≤ t * (-Real.log lam) :=
    one_sub_exp_neg_le hu0
  have hmul : lam * (1 - lam ^ t) ≤ lam * (t * (-Real.log lam)) := by
    rw [hlam_t]; gcongr
  have hlame : lam * (t * (-Real.log lam)) ≤ 1 / Real.exp 1 * t := by
    have hbound : lam * (-Real.log lam) ≤ 1 / Real.exp 1 := bound_lam_log hpos h1
    calc lam * (t * (-Real.log lam)) = t * (lam * (-Real.log lam)) := by ring
      _ ≤ t * (1 / Real.exp 1) := by gcongr
      _ = 1 / Real.exp 1 * t := by ring
  rw [div_eq_mul_inv]
  rw [one_div] at hlame
  calc lam * (1 - lam ^ t) ≤ 1 * (Real.exp 1)⁻¹ * t := by linarith [hmul, hlame]
    _ = t * (Real.exp 1)⁻¹ := by ring

/-! ## Layer 2: positivity and spectral containment -/

universe u_1
variable {H : Type u_1} [instNACGH : NormedAddCommGroup H] [instIPSH : InnerProductSpace ℂ H] [instCSH : CompleteSpace H]

omit [CompleteSpace H] in
lemma conj_nonneg_iff (w : ℂ) : 0 ≤ (starRingEnd ℂ) w ↔ 0 ≤ w := by
  have hre : ((starRingEnd ℂ) w).re = w.re := Complex.conj_re w
  have him : ((starRingEnd ℂ) w).im = -w.im := Complex.conj_im w
  have hzr : (0 : ℂ).re = 0 := rfl
  have hzi : (0 : ℂ).im = 0 := rfl
  rw [Complex.le_def, Complex.le_def, hre, him, hzr, hzi]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

omit [CompleteSpace H] in
lemma re_inner_self (z : H) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
  have hpow : ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2 := by
    rw [sq]
    rw [show ((‖z‖ : ℂ) * (‖z‖ : ℂ)) = ((‖z‖ * ‖z‖ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.ofReal_re]
    ring
  rw [inner_self_eq_norm_sq_to_K]
  simpa using hpow

/-- A self-adjoint operator whose quadratic form is nonnegative is positive. -/
lemma isPositive_of (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hA2 : ∀ z, 0 ≤ (inner ℂ z (A z)).re) : A.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨hA, fun z => ?_⟩
  rw [← inner_conj_symm (A z) z]
  exact (conj_nonneg_iff (⟪z, A z⟫_ℂ)).mpr (by
    rw [Complex.le_def]
    refine ⟨by simpa using hA2 z, ?_⟩
    have hs : inner ℂ (A z) z = inner ℂ z (A z) := hA.isSymmetric z z
    have hc : (starRingEnd ℂ) ⟪z, A z⟫_ℂ = ⟪z, A z⟫_ℂ :=
      (inner_conj_symm (A z) z).trans hs
    have him := congrArg Complex.im hc
    rw [Complex.conj_im] at him
    have hzi : (0 : ℂ).im = 0 := rfl
    rw [hzi]; linarith)

/-- From the upper quadratic-form bound `⟨z, A z⟩ ≤ ‖z‖²`, `1 - A` is positive. -/
lemma one_sub_isPositive (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hle : ∀ z, (inner ℂ z (A z)).re ≤ ‖z‖ ^ 2) : (1 - A).IsPositive := by
  apply isPositive_of
  · exact (@IsSelfAdjoint.one (H →L[ℂ] H) _ _).sub hA
  · intro z
    have hb : (inner ℂ z (A z)).re ≤ ‖z‖ ^ 2 := hle z
    have h2 : ((1 : H →L[ℂ] H) - A) z = z - A z := rfl
    rw [h2, inner_sub_right]
    have hsum : (⟪z, z⟫_ℂ - ⟪z, A z⟫_ℂ).re = (⟪z, z⟫_ℂ).re - (⟪z, A z⟫_ℂ).re :=
      Complex.sub_re _ _
    rw [hsum, re_inner_self]
    linarith

omit [CompleteSpace H] in
/-- Spectral translation: `x ∈ σ(A) ⟹ 1 - x ∈ σ(1 - A)`. -/
lemma spectrum_one_sub_mem (A : H →L[ℂ] H) (x : ℝ)
    (hx : x ∈ spectrum ℝ A) : 1 - x ∈ spectrum ℝ (1 - A) := by
  rw [spectrum.mem_iff] at hx ⊢
  intro hunit
  apply hx
  have heq : algebraMap ℝ (H →L[ℂ] H) (1 - x) - (1 - A) =
      -(algebraMap ℝ (H →L[ℂ] H) x - A) := by
    rw [map_sub, map_one]; abel
  rw [heq] at hunit
  rwa [IsUnit.neg_iff] at hunit

/-- Spectral bound for a bounded positive contraction: `σ(A) ⊆ [0, 1]`. -/
lemma spectrum_subset_Icc_of_positive (A : H →L[ℂ] H)
    (hA : A.IsPositive) (hB : (1 - A).IsPositive) :
    ∀ x ∈ spectrum ℝ A, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  have hx0 : 0 ≤ x :=
    SpectrumRestricts.nnreal_iff.mp
      (ContinuousLinearMap.IsPositive.spectrumRestricts hA) x hx
  have hx' : 1 - x ∈ spectrum ℝ (1 - A) := spectrum_one_sub_mem A x hx
  have hx1 : 0 ≤ 1 - x :=
    SpectrumRestricts.nnreal_iff.mp
      (ContinuousLinearMap.IsPositive.spectrumRestricts hB) (1 - x) hx'
  exact ⟨hx0, by linarith⟩

end

end GNS
