module

public import GNSGenerator.InfiniteDimensionalGenerator
public import GNSGenerator.LogGeneratorEstimates
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Gate 3.5-D2: infinite-dimensional logarithmic generator (draft)

## Construction

For an injective bounded positive contraction `A`:

* `S t = cfc (fun r : ℝ => r ^ t) A` for `t ≥ 0`.
* The generator domain is the dense range of `A`.
* The generator is defined by
  `Hgen (A y) = cfc (fun r : ℝ => -(r * Real.log r)) A y`.
* The scalar function `-r log r`, extended by zero at zero,
  is continuous on `[0, 1]`.
* The generator is nonnegative and symmetric on its domain.
* The right derivative at zero is `-Hgen`.

The construction does not assume that `A` is bounded below by a
strictly positive multiple of the identity.

The scalar and spectral prerequisites are supplied by
`GNS.LogGeneratorEstimates`.

All obligations are kernel-checked by `lake build` (6451 jobs, targets `GNSGenerator` + `Audit`)
and audited by `Audit.lean` (93 `#print axioms` queries; no `sorryAx`, no custom axiom).
(zero `sorryAx`, standard axioms plus Mathlib module-private constants).
-/

namespace GNS

open scoped ComplexOrder Topology InnerProductSpace ComplexConjugate
open Filter

@[expose] public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## 1. CFC power identities -/

theorem cfc_rpow_one_eq (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    cfc (fun r : ℝ => r ^ (1 : ℝ)) A = A := by
  have heq :
      Set.EqOn
        (fun r : ℝ => r ^ (1 : ℝ))
        (fun r : ℝ => r)
        (spectrum ℝ A) := by
    intro r _
    simp
  rw [cfc_congr (R := ℝ) (p := IsSelfAdjoint) (a := A) heq]
  exact cfc_id' ℝ A (by cfc_tac)

theorem cfc_rpow_zero_eq (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    cfc (fun r : ℝ => r ^ (0 : ℝ)) A = 1 := by
  have heq :
      Set.EqOn
        (fun r : ℝ => r ^ (0 : ℝ))
        (fun _ : ℝ => (1 : ℝ))
        (spectrum ℝ A) := by
    intro r _
    simp
  rw [cfc_congr (R := ℝ) (p := IsSelfAdjoint) (a := A) heq]
  exact cfc_const_one ℝ A (by cfc_tac)

/-! ## 2. Scalar power addition -/

lemma rpow_add_of_nonneg {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    r ^ (s + t) = r ^ s * r ^ t := by
  exact Real.rpow_add_of_nonneg hr hs ht

/-! ## 3. Continuity of scalar powers on the spectrum -/

omit [CompleteSpace H] in
lemma continuousOn_rpow_spectrum
    (A : H →L[ℂ] H)
    (_h0 : ∀ r ∈ spectrum ℝ A, 0 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun r : ℝ => r ^ t) (spectrum ℝ A) := by
  exact (Real.continuous_rpow_const ht).continuousOn

/-! ## 4. Semigroup composition -/

theorem cfc_rpow_add_bounded
    (A : H →L[ℂ] H) (_hA : IsSelfAdjoint A)
    (h0 : ∀ r ∈ spectrum ℝ A, 0 ≤ r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cfc (fun r : ℝ => r ^ (s + t)) A =
      (cfc (fun r : ℝ => r ^ s) A).comp
        (cfc (fun r : ℝ => r ^ t) A) := by
  change
    cfc (fun r : ℝ => r ^ (s + t)) A =
      cfc (fun r : ℝ => r ^ s) A *
        cfc (fun r : ℝ => r ^ t) A
  have heq :
      Set.EqOn
        (fun r : ℝ => r ^ (s + t))
        (fun r : ℝ => r ^ s * r ^ t)
        (spectrum ℝ A) := by
    intro r hr
    exact rpow_add_of_nonneg (h0 r hr) hs ht
  rw [cfc_congr (R := ℝ) (p := IsSelfAdjoint) (a := A) heq]
  have hcs := continuousOn_rpow_spectrum A h0 hs
  have hct := continuousOn_rpow_spectrum A h0 ht
  exact cfc_mul
    (fun r : ℝ => r ^ s)
    (fun r : ℝ => r ^ t)
    A hcs hct

/-! ## 5. Self-adjointness and contractivity -/

theorem cfc_rpow_isSelfAdjoint
    (A : H →L[ℂ] H) (_hA : IsSelfAdjoint A) (t : ℝ) :
    IsSelfAdjoint (cfc (fun r : ℝ => r ^ t) A) := by
  cfc_tac

theorem cfc_rpow_norm_le_one
    (A : H →L[ℂ] H) (_hA : IsSelfAdjoint A)
    (hspec : ∀ r ∈ spectrum ℝ A, 0 ≤ r ∧ r ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cfc (fun r : ℝ => r ^ t) A‖ ≤ 1 := by
  have hcont :
      ContinuousOn (fun r : ℝ => r ^ t) (spectrum ℝ A) :=
    continuousOn_rpow_spectrum A
      (fun r hr => (hspec r hr).1) ht
  have hbound :
      ∀ r ∈ spectrum ℝ A, ‖r ^ t‖ ≤ (1 : ℝ) := by
    intro r hr
    have hr0 := (hspec r hr).1
    have hr1 := (hspec r hr).2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0 t)]
    exact Real.rpow_le_one hr0 hr1 ht
  exact norm_cfc_le zero_le_one hbound

/-- `S t ∘ A = A ^ (t + 1)`. -/
theorem cfc_rpow_comp_self
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (h0 : ∀ r ∈ spectrum ℝ A, 0 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) :
    cfc (fun r : ℝ => r ^ (t + 1)) A =
      (cfc (fun r : ℝ => r ^ t) A).comp A := by
  rw [cfc_rpow_add_bounded A hA h0 ht zero_le_one, cfc_rpow_one_eq A hA]

/-! ## 6. Dense range -/

/-- A bounded self-adjoint injective operator has dense range. -/
theorem range_closure_eq_top_of_selfAdjoint_injective
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hker : LinearMap.ker A.toLinearMap = ⊥) :
    (LinearMap.range A.toLinearMap : Submodule ℂ H).topologicalClosure =
      ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  have h1 : inner ℂ (A (A z)) z = (0 : ℂ) :=
    (Submodule.mem_orthogonal _ z).mp hz (A (A z)) ⟨A z, rfl⟩
  have h2 : inner ℂ (A z) (A z) = (0 : ℂ) :=
    (hA.isSymmetric (A z) z).symm.trans h1
  have hAz : A z = 0 := inner_self_eq_zero.mp h2
  have hmem : z ∈ LinearMap.ker A.toLinearMap := LinearMap.mem_ker.mpr hAz
  rw [hker] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

theorem dense_range_of_selfAdjoint_injective
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hker : LinearMap.ker A.toLinearMap = ⊥) :
    Dense ((LinearMap.range A.toLinearMap : Submodule ℂ H) : Set H) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  rw [range_closure_eq_top_of_selfAdjoint_injective A hA hker]
  simp

/-! ## 7. Functional-calculus norm estimate -/

/--
The estimate needed for continuity at zero on the dense range of `A`.

This is an operator-norm estimate for `A - A^(1+t)`, not for
`1 - A^t`.
-/
theorem norm_sub_cfc_rpow_one_add_le
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hspec : ∀ r ∈ spectrum ℝ A, 0 ≤ r ∧ r ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ‖A - cfc (fun r : ℝ => r ^ (t + 1)) A‖ ≤ t / Real.exp 1 := by
  have _hcont :
      ContinuousOn
        (fun r : ℝ => r ^ (t + 1))
        (spectrum ℝ A) :=
    continuousOn_rpow_spectrum A
      (fun r hr => (hspec r hr).1) (by linarith)
  have _hbound :
      ∀ r ∈ spectrum ℝ A,
        0 ≤ r - r ^ (t + 1) ∧
        r - r ^ (t + 1) ≤ t / Real.exp 1 := by
    intro r hr
    exact bound_rpow_sub (hspec r hr).1 (hspec r hr).2 ht
  have hsub :
      cfc (fun r : ℝ => r - r ^ (t + 1)) A =
        cfc (fun r : ℝ => r) A - cfc (fun r : ℝ => r ^ (t + 1)) A :=
    cfc_sub (a := A) (f := fun r : ℝ => r) (g := fun r : ℝ => r ^ (t + 1))
      (hf := continuousOn_id) (hg := _hcont)
  rw [cfc_id' ℝ A hA] at hsub
  rw [← hsub]
  refine norm_cfc_le (by positivity) ?_
  intro r hr
  change ‖r - r ^ (t + 1)‖ ≤ t / Real.exp 1
  rw [Real.norm_eq_abs, abs_of_nonneg (_hbound r hr).1]
  exact (_hbound r hr).2

/-! ## 8. Strong continuity at zero -/

/--
Strong continuity follows from the dense range of `A`, the preceding
operator-norm estimate, and uniform contractivity of the powers.
-/
theorem cfc_rpow_strongly_continuous_zero
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hspec : ∀ r ∈ spectrum ℝ A, 0 ≤ r ∧ r ≤ 1)
    (hker : LinearMap.ker A.toLinearMap = ⊥)
    (x : H) :
    Tendsto
      (fun t : ℝ => cfc (fun r : ℝ => r ^ t) A x)
      (𝓝[≥] (0 : ℝ)) (𝓝 x) := by
  have hdense := dense_range_of_selfAdjoint_injective A hA hker
  have hzero := cfc_rpow_zero_eq A hA
  have hcontract :
      ∀ t : ℝ, 0 ≤ t →
        ‖cfc (fun r : ℝ => r ^ t) A‖ ≤ 1 :=
    fun t ht => cfc_rpow_norm_le_one A hA hspec ht
  have h0 : ∀ r ∈ spectrum ℝ A, 0 ≤ r := fun r hr => (hspec r hr).1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨z, hz, hxz⟩ :=
    Metric.mem_closure_iff.mp (hdense x) (ε / 3) (by positivity)
  obtain ⟨y, rfl⟩ := hz
  change dist x (A y) < ε / 3 at hxz
  rw [dist_eq_norm] at hxz
  refine ⟨ε / (3 * (‖y‖ + 1)), by positivity, ?_⟩
  intro t ht hdist
  have ht0 : (0 : ℝ) ≤ t := ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hdist
  change dist (cfc (fun r : ℝ => r ^ t) A x) x < ε
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [hzero]
    simpa using hε
  have hfirst :
      ‖cfc (fun r : ℝ => r ^ t) A (x - A y)‖ ≤ ‖x - A y‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ (hcontract t ht0) _).trans_eq
      (one_mul _)
  have hmid :
      ‖cfc (fun r : ℝ => r ^ t) A (A y) - A y‖ ≤
        t / Real.exp 1 * ‖y‖ := by
    have hrew :
        cfc (fun r : ℝ => r ^ t) A (A y) - A y =
          -((A - cfc (fun r : ℝ => r ^ (t + 1)) A) y) := by
      rw [cfc_rpow_comp_self A hA h0 ht0]
      simp
    rw [hrew, norm_neg]
    exact ContinuousLinearMap.le_of_opNorm_le _
      (norm_sub_cfc_rpow_one_add_le A hA hspec htpos) y
  have hsmall : t / Real.exp 1 * ‖y‖ < ε / 3 := by
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h1 : t / Real.exp 1 ≤ t := div_le_self ht0 he
    have h2 : t * (‖y‖ + 1) < ε / 3 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (‖y‖ + 1))] at hdist
      linarith
    calc t / Real.exp 1 * ‖y‖ ≤ t * (‖y‖ + 1) :=
          mul_le_mul h1 (by linarith) (norm_nonneg y) ht0
      _ < ε / 3 := h2
  have hsplit :
      cfc (fun r : ℝ => r ^ t) A x - x =
        cfc (fun r : ℝ => r ^ t) A (x - A y)
          + (cfc (fun r : ℝ => r ^ t) A (A y) - A y)
          + (A y - x) := by
    rw [map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  refine lt_of_le_of_lt norm_add₃_le ?_
  rw [norm_sub_rev (A y) x]
  linarith

/-! ## 9. Continuous logarithmic numerator -/

/--
The continuous extension of `-r log r` at zero.

`Real.log 0 = 0` in Mathlib, so the product already has the
desired value at zero.
-/
noncomputable def logNumerator (r : ℝ) : ℝ :=
  -(r * Real.log r)

lemma logNumerator_zero : logNumerator 0 = 0 := by
  simp [logNumerator]

lemma logNumerator_nonneg
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ logNumerator r := by
  unfold logNumerator
  have hl : Real.log r ≤ 0 := Real.log_nonpos hr0 hr1
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr0 hl)

lemma continuous_logNumerator : Continuous logNumerator := by
  unfold logNumerator
  exact (Real.continuous_mul_log).neg

/-! ## 10. Generator on the range of A -/

/--
The inverse of `A` onto its range is algebraic and need not be bounded.
-/
noncomputable def rangeEquiv
    (A : H →L[ℂ] H)
    (hker : LinearMap.ker A.toLinearMap = ⊥) :
    H ≃ₗ[ℂ] LinearMap.range A.toLinearMap :=
  LinearEquiv.ofInjective A.toLinearMap
    (LinearMap.ker_eq_bot.mp hker)

/--
On the dense domain `ran A`, define the logarithmic generator by
composing the bounded CFC numerator with the algebraic inverse.
-/
noncomputable def rangeLogGenerator
    (A : H →L[ℂ] H)
    (hker : LinearMap.ker A.toLinearMap = ⊥) :
    (LinearMap.range A.toLinearMap) →ₗ[ℂ] H :=
  (cfc logNumerator A).toLinearMap.comp
    (rangeEquiv A hker).symm.toLinearMap

theorem rangeLogGenerator_apply
    (A : H →L[ℂ] H)
    (hker : LinearMap.ker A.toLinearMap = ⊥)
    (y : H) :
    rangeLogGenerator A hker
      ⟨A y, ⟨y, rfl⟩⟩ =
        cfc logNumerator A y := by
  change
    cfc logNumerator A
      ((rangeEquiv A hker).symm
        ⟨A y, ⟨y, rfl⟩⟩) =
      cfc logNumerator A y
  have hy :
      (rangeEquiv A hker) y =
        ⟨A y, ⟨y, rfl⟩⟩ := by
    rfl
  rw [← hy, LinearEquiv.symm_apply_apply]

/--
The numerator commutes with `A` because both are functions of `A`.
-/
theorem logNumerator_commutes
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    cfc logNumerator A * A =
      A * cfc logNumerator A := by
  have h := cfc_commute_cfc logNumerator (fun r : ℝ => r) A
  rw [cfc_id' ℝ A hA] at h
  exact h.eq

theorem rangeLogGenerator_nonneg
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hspec : ∀ r ∈ spectrum ℝ A, 0 ≤ r ∧ r ≤ 1)
    (hker : LinearMap.ker A.toLinearMap = ⊥)
    (x : LinearMap.range A.toLinearMap) :
    0 ≤ (inner ℂ (x : H) (rangeLogGenerator A hker x)).re := by
  obtain ⟨y, hy⟩ := x.property
  have hx : x = ⟨A y, ⟨y, rfl⟩⟩ :=
    Subtype.ext hy.symm
  subst x
  rw [rangeLogGenerator_apply]
  have hmul :
      cfc (fun r : ℝ => r * logNumerator r) A =
        cfc (fun r : ℝ => r) A * cfc logNumerator A :=
    cfc_mul (fun r : ℝ => r) logNumerator A
      continuousOn_id continuous_logNumerator.continuousOn
  rw [cfc_id' ℝ A hA] at hmul
  have hpos :
      (0 : H →L[ℂ] H) ≤ cfc (fun r : ℝ => r * logNumerator r) A :=
    cfc_nonneg fun r hr =>
      mul_nonneg (hspec r hr).1
        (logNumerator_nonneg (hspec r hr).1 (hspec r hr).2)
  rw [hmul] at hpos
  have hpositive : ContinuousLinearMap.IsPositive (A * cfc logNumerator A) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp hpos
  have h := hpositive.re_inner_nonneg_right y
  have hs :
      inner ℂ (A y) (cfc logNumerator A y) =
        inner ℂ y (A (cfc logNumerator A y)) :=
    hA.isSymmetric y _
  change 0 ≤ (inner ℂ (A y) (cfc logNumerator A y)).re
  rw [hs]
  exact h

theorem rangeLogGenerator_symmetric
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hker : LinearMap.ker A.toLinearMap = ⊥)
    (x y : LinearMap.range A.toLinearMap) :
    inner ℂ (rangeLogGenerator A hker x) (y : H) =
      inner ℂ (x : H) (rangeLogGenerator A hker y) := by
  obtain ⟨u, hu⟩ := x.property
  obtain ⟨v, hv⟩ := y.property
  have hx : x = ⟨A u, ⟨u, rfl⟩⟩ :=
    Subtype.ext hu.symm
  have hy : y = ⟨A v, ⟨v, rfl⟩⟩ :=
    Subtype.ext hv.symm
  subst x
  subst y
  rw [rangeLogGenerator_apply, rangeLogGenerator_apply]
  change
    inner ℂ (cfc logNumerator A u) (A v) =
      inner ℂ (A u) (cfc logNumerator A v)
  have hK : IsSelfAdjoint (cfc logNumerator A) :=
    cfc_predicate logNumerator A
  have hcomm :
      cfc logNumerator A (A v) = A (cfc logNumerator A v) :=
    congrArg (fun T : H →L[ℂ] H => T v) (logNumerator_commutes A hA)
  calc inner ℂ (cfc logNumerator A u) (A v)
      = inner ℂ u (cfc logNumerator A (A v)) := hK.isSymmetric u (A v)
    _ = inner ℂ u (A (cfc logNumerator A v)) := by rw [hcomm]
    _ = inner ℂ (A u) (cfc logNumerator A v) := (hA.isSymmetric u _).symm

/-! ## 11. Right derivative on the generator domain -/

/-- Second-order upper bound for `exp (-u)` when `0 ≤ u`. -/
lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hq : 1 + u + u ^ 2 / 2 ≤ Real.exp u :=
    Real.quadratic_le_exp_of_nonneg hu
  have hpos : 0 ≤ 1 - u + u ^ 2 / 2 := by
    nlinarith [sq_nonneg (u - 1)]
  have h1 : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
    calc (1 : ℝ) ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) := by
          nlinarith [sq_nonneg (u ^ 2)]
      _ ≤ (1 - u + u ^ 2 / 2) * Real.exp u :=
          mul_le_mul_of_nonneg_left hq hpos
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos u)]
  exact h1

/-- `r (log r)² ≤ 4 / e²` on `(0, 1]`. -/
lemma mul_log_sq_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * (Real.log r) ^ 2 ≤ 4 / (Real.exp 1) ^ 2 := by
  set s : ℝ := -Real.log r with hs
  have hs0 : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
  have h1 : s / 2 ≤ Real.exp (s / 2 - 1) := by
    have := Real.add_one_le_exp (s / 2 - 1)
    linarith
  have h2 : (s / 2) ^ 2 ≤ (Real.exp (s / 2 - 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (Real.exp (s / 2 - 1)) ^ 2 = Real.exp s / (Real.exp 1) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have h4 : r * Real.exp s = 1 := by
    rw [hs, Real.exp_neg, Real.exp_log hr0, mul_inv_cancel₀ hr0.ne']
  have h5 : r * (s / 2) ^ 2 ≤ 1 / (Real.exp 1) ^ 2 := by
    calc r * (s / 2) ^ 2 ≤ r * (Real.exp s / (Real.exp 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (h2.trans_eq h3) hr0.le
      _ = 1 / (Real.exp 1) ^ 2 := by rw [← mul_div_assoc, h4]
  have hsq : (Real.log r) ^ 2 = 4 * (s / 2) ^ 2 := by
    rw [hs]
    ring
  rw [hsq]
  calc r * (4 * (s / 2) ^ 2) = 4 * (r * (s / 2) ^ 2) := by ring
    _ ≤ 4 * (1 / (Real.exp 1) ^ 2) := by linarith
    _ = 4 / (Real.exp 1) ^ 2 := by ring

/--
Uniform scalar remainder for the logarithmic derivative.

For `0 ≤ r ≤ 1` and `t > 0`:

    0 ≤ (r^(1+t) - r)/t - r log r ≤ 2t/e².

This is the estimate required for operator-norm convergence
of the difference quotient after multiplication by `A`.
-/
theorem rpow_log_uniform_remainder
    {r t : ℝ}
    (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1)
    (ht : 0 < t) :
    0 ≤ (r ^ (1 + t) - r) / t - r * Real.log r ∧
      (r ^ (1 + t) - r) / t - r * Real.log r ≤
        2 * t / (Real.exp 1) ^ (2 : ℕ) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr
  · have h : (0 : ℝ) ^ (1 + t) = 0 := Real.zero_rpow (by linarith)
    have e0 : ((0 : ℝ) - 0) / t - 0 * Real.log 0 = 0 := by simp
    rw [h, e0]
    exact ⟨le_rfl, by positivity⟩
  set u : ℝ := t * (-Real.log r) with hu
  have hu0 : 0 ≤ u :=
    mul_nonneg ht.le (neg_nonneg.mpr (Real.log_nonpos hr0 hr1))
  have hpow : r ^ (1 + t) = r * Real.exp (-u) := by
    rw [Real.rpow_add hr, Real.rpow_one, Real.rpow_def_of_pos hr]
    congr 2
    rw [hu]
    ring
  have hE :
      (r ^ (1 + t) - r) / t - r * Real.log r =
        r * (Real.exp (-u) - (1 - u)) / t := by
    rw [hpow, eq_div_iff ht.ne', sub_mul, div_mul_cancel₀ _ ht.ne', hu]
    ring
  have hlow : 0 ≤ Real.exp (-u) - (1 - u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have hup : Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
    have := exp_neg_le_quadratic hu0
    linarith
  rw [hE]
  refine ⟨div_nonneg (mul_nonneg hr.le hlow) ht.le, ?_⟩
  have h1 : r * (Real.exp (-u) - (1 - u)) ≤ r * (u ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hup hr.le
  have h2 : r * (u ^ 2 / 2) = t ^ 2 / 2 * (r * (Real.log r) ^ 2) := by
    rw [hu]
    ring
  rw [div_le_iff₀ ht]
  calc r * (Real.exp (-u) - (1 - u))
      ≤ t ^ 2 / 2 * (r * (Real.log r) ^ 2) := h1.trans_eq h2
    _ ≤ t ^ 2 / 2 * (4 / (Real.exp 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_log_sq_le hr hr1) (by positivity)
    _ = 2 * t / (Real.exp 1) ^ (2 : ℕ) * t := by ring

/--
Operator-norm derivative after restricting the input to `ran A`.
-/
theorem cfc_rpow_mul_right_derivative
    (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A)
    (hspec : ∀ r ∈ spectrum ℝ A, 0 ≤ r ∧ r ≤ 1) :
    HasDerivWithinAt
      (fun t : ℝ =>
        (cfc (fun r : ℝ => r ^ t) A).comp A)
      (-(cfc logNumerator A))
      (Set.Ici (0 : ℝ)) 0 := by
  have h0 : ∀ r ∈ spectrum ℝ A, 0 ≤ r := fun r hr => (hspec r hr).1
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)] with t ht htc
  have ht0 : (0 : ℝ) ≤ t := ht
  have htc' : t < c := htc
  change
    ‖(cfc (fun r : ℝ => r ^ t) A).comp A
        - (cfc (fun r : ℝ => r ^ (0 : ℝ)) A).comp A
        - (t - 0) • (-(cfc logNumerator A))‖ ≤ c * ‖t - 0‖
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp
  have hpowc :
      ContinuousOn (fun r : ℝ => r ^ (t + 1)) (spectrum ℝ A) :=
    continuousOn_rpow_spectrum A h0 (by linarith)
  have hval0 : (cfc (fun r : ℝ => r ^ (0 : ℝ)) A).comp A = A := by
    change cfc (fun r : ℝ => r ^ (0 : ℝ)) A * A = A
    rw [cfc_rpow_zero_eq A hA, one_mul]
  have h1 :
      cfc (fun r : ℝ => (r ^ (t + 1) - r) + t * logNumerator r) A =
        cfc (fun r : ℝ => r ^ (t + 1) - r) A
          + cfc (fun r : ℝ => t * logNumerator r) A :=
    cfc_add (a := A) (f := fun r : ℝ => r ^ (t + 1) - r)
      (g := fun r : ℝ => t * logNumerator r)
      (hf := hpowc.sub continuousOn_id)
      (hg := (continuous_const.mul continuous_logNumerator).continuousOn)
  have h2 :
      cfc (fun r : ℝ => r ^ (t + 1) - r) A =
        cfc (fun r : ℝ => r ^ (t + 1)) A - A := by
    have h :
        cfc (fun r : ℝ => r ^ (t + 1) - r) A =
          cfc (fun r : ℝ => r ^ (t + 1)) A - cfc (fun r : ℝ => r) A :=
      cfc_sub (a := A) (f := fun r : ℝ => r ^ (t + 1)) (g := fun r : ℝ => r)
        (hf := hpowc) (hg := continuousOn_id)
    rwa [cfc_id' ℝ A hA] at h
  have h3 :
      cfc (fun r : ℝ => t * logNumerator r) A = t • cfc logNumerator A :=
    cfc_const_mul t logNumerator A continuous_logNumerator.continuousOn
  have key :
      (cfc (fun r : ℝ => r ^ t) A).comp A
          - (cfc (fun r : ℝ => r ^ (0 : ℝ)) A).comp A
          - (t - 0) • (-(cfc logNumerator A)) =
        cfc (fun r : ℝ => (r ^ (t + 1) - r) + t * logNumerator r) A := by
    rw [hval0, sub_zero, smul_neg, sub_neg_eq_add, h1, h2, h3,
      cfc_rpow_comp_self A hA h0 ht0]
  have hb :
      ‖cfc (fun r : ℝ => (r ^ (t + 1) - r) + t * logNumerator r) A‖ ≤
        2 * t ^ 2 / (Real.exp 1) ^ 2 := by
    refine norm_cfc_le (by positivity) ?_
    intro r hr
    change ‖(r ^ (t + 1) - r) + t * logNumerator r‖ ≤
      2 * t ^ 2 / (Real.exp 1) ^ 2
    have hrem :=
      rpow_log_uniform_remainder (hspec r hr).1 (hspec r hr).2 htpos
    have hg :
        (r ^ (t + 1) - r) + t * logNumerator r =
          t * ((r ^ (1 + t) - r) / t - r * Real.log r) := by
      unfold logNumerator
      rw [add_comm t 1, mul_sub, mul_div_cancel₀ _ htpos.ne']
      ring
    rw [hg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htpos.le hrem.1)]
    calc t * ((r ^ (1 + t) - r) / t - r * Real.log r)
        ≤ t * (2 * t / (Real.exp 1) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hrem.2 htpos.le
      _ = 2 * t ^ 2 / (Real.exp 1) ^ 2 := by ring
  have he : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by
    nlinarith [exp_one_ge_two]
  have hq : 2 * t ^ 2 / (Real.exp 1) ^ 2 ≤ t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg t), sq_nonneg t]
  have hct : t ^ 2 ≤ c * t := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right htc'.le htpos.le
  rw [key, sub_zero, Real.norm_of_nonneg htpos.le]
  exact hb.trans (hq.trans hct)

theorem cfc_rpow_generator_right_derivative
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hspec : ∀ r ∈ spectrum ℝ A, 0 ≤ r ∧ r ≤ 1)
    (hker : LinearMap.ker A.toLinearMap = ⊥)
    (x : LinearMap.range A.toLinearMap) :
    HasDerivWithinAt
      (fun t : ℝ => cfc (fun r : ℝ => r ^ t) A (x : H))
      (-(rangeLogGenerator A hker x))
      (Set.Ici (0 : ℝ)) 0 := by
  obtain ⟨y, hy⟩ := x.property
  have hx : x = ⟨A y, ⟨y, rfl⟩⟩ :=
    Subtype.ext hy.symm
  subst x
  rw [rangeLogGenerator_apply]
  have hd := cfc_rpow_mul_right_derivative A hA hspec
  exact
    ((ContinuousLinearMap.apply ℂ H y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
      (0 : ℝ) hd

/-! ## 12. Gate 3.5-D2 assembly -/

theorem inf_dim_log_generator_draft :
    InfDimLogGeneratorStatement := by
  intro H _ _ _ A hA hquad hker
  have hposA : ContinuousLinearMap.IsPositive A :=
    isPositive_of A hA fun z => (hquad z).1
  have hposI : ContinuousLinearMap.IsPositive (1 - A) :=
    one_sub_isPositive A hA fun z => (hquad z).2
  have hspec :
      ∀ r ∈ spectrum ℝ A, 0 ≤ r ∧ r ≤ 1 :=
    spectrum_subset_Icc_of_positive A hposA hposI
  have hdense :
      Dense
        ((LinearMap.range A.toLinearMap : Submodule ℂ H) : Set H) :=
    dense_range_of_selfAdjoint_injective A hA hker
  -- Complete against the exact authoritative specification.
  have h0 : ∀ r ∈ spectrum ℝ A, 0 ≤ r := fun r hr => (hspec r hr).1
  refine ⟨fun t => cfc (fun r : ℝ => r ^ t) A,
    LinearMap.range A.toLinearMap, rangeLogGenerator A hker,
    hdense, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => rangeLogGenerator_nonneg A hA hspec hker x
  · exact fun x y => rangeLogGenerator_symmetric A hA hker x y
  · exact cfc_rpow_zero_eq A hA
  · exact fun s t hs ht => cfc_rpow_add_bounded A hA h0 hs ht
  · exact fun t ht =>
      ⟨cfc_rpow_isSelfAdjoint A hA t, cfc_rpow_norm_le_one A hA hspec ht⟩
  · exact cfc_rpow_one_eq A hA
  · intro x
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (cfc_rpow_strongly_continuous_zero A hA hspec hker x)
  · intro x
    have hd := cfc_rpow_generator_right_derivative A hA hspec hker x
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff,
        Set.mem_Ioi]
      exact ⟨fun ⟨ht, hne⟩ => lt_of_le_of_ne ht (Ne.symm hne),
        fun ht => ⟨ht.le, ne_of_gt ht⟩⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hd
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _ht
    have hS0 : cfc (fun r : ℝ => r ^ (0 : ℝ)) A (x : H) = (x : H) := by
      rw [cfc_rpow_zero_eq A hA]
      rfl
    have hsmul : ∀ v : H, (t : ℂ)⁻¹ • v = t⁻¹ • v := fun v => by
      rw [← Complex.ofReal_inv, Complex.coe_smul]
    rw [← norm_neg]
    congr 1
    rw [hsmul]
    simp only [slope, vsub_eq_sub, sub_zero, hS0]
    rw [smul_sub, smul_sub]
    abel

/-! ## 13. Canonical theorem name -/

/-- Canonical Palomar theorem name for Gate 3.5-D2: the proof of
`InfDimLogGeneratorStatement` (same term as `inf_dim_log_generator_draft`). -/
theorem inf_dim_log_generator : InfDimLogGeneratorStatement :=
  inf_dim_log_generator_draft

end

end GNS
