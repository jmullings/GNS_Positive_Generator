module

public import GNSGenerator.DominatedForm

/-!
# Gate 3.5-C (part 1): boundedness before Riesz, extension to the completion `H`

`GNS.gns_dominated_form_bounded`, `GNS.descendedFunctional`,
`GNS.extendedDualMap`, `GNS.extendedForm`, `GNS.extendedForm_bounded`.
-/

namespace GNS

open scoped ComplexOrder Matrix Topology
open Filter

@[expose] public section

variable {V : Type*} [instACV : AddCommGroup V] [instModV : Module ℂ V]


/-- **Theorem 3.5-C(1):** Boundedness of `b̃` on `V ⧸ N_q` (proved *before* Riesz). -/
theorem gns_dominated_form_bounded (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSQuotient q) :
    ‖descendedForm q b hdom x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hcs := gns_cauchy_schwarz (descendedForm q b hdom) x y
  have hx := (gns_dominated_form_dom_quotient q b hdom x).2
  have hy := (gns_dominated_form_dom_quotient q b hdom y).2
  have hbd : ‖descendedForm q b hdom x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    calc ‖descendedForm q b hdom x y‖ ^ 2
        ≤ (descendedForm q b hdom x x).re * (descendedForm q b hdom y y).re := hcs
      _ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
          mul_le_mul hx hy (descendedForm q b hdom |>.psd y) (sq_nonneg ‖x‖)
      _ = (‖x‖ * ‖y‖) ^ 2 := by ring
  nlinarith [norm_nonneg (descendedForm q b hdom x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- For each `x ∈ V ⧸ N_q`, `y ↦ b̃(x, y)` as a bounded linear functional of norm `≤ ‖x‖`. -/
noncomputable def descendedFunctional (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSQuotient q) :
    StrongDual ℂ (GNSQuotient q) :=
  LinearMap.mkContinuous ((descendedForm q b hdom).toFun x) ‖x‖
    (fun y => gns_dominated_form_bounded q b hdom x y)

lemma norm_descendedFunctional_le (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSQuotient q) :
    ‖descendedFunctional q b hdom x‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le ((descendedForm q b hdom).toFun x) (norm_nonneg x)
    (fun y => gns_dominated_form_bounded q b hdom x y)

lemma continuous_completion_extension_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℂ] ℂ) :
    Continuous (fun p : UniformSpace.Completion X × UniformSpace.Completion X =>
      UniformSpace.Completion.extension g (p.1 + p.2)) :=
  UniformSpace.Completion.continuous_extension.comp continuous_add

lemma continuous_completion_extension_fst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℂ] ℂ) :
    Continuous (fun p : UniformSpace.Completion X × UniformSpace.Completion X =>
      UniformSpace.Completion.extension g p.1) :=
  UniformSpace.Completion.continuous_extension.comp continuous_fst

lemma continuous_completion_extension_snd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℂ] ℂ) :
    Continuous (fun p : UniformSpace.Completion X × UniformSpace.Completion X =>
      UniformSpace.Completion.extension g p.2) :=
  UniformSpace.Completion.continuous_extension.comp continuous_snd

lemma continuous_completion_extension_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℂ] ℂ) (c : ℂ) :
    Continuous (fun x : UniformSpace.Completion X =>
      UniformSpace.Completion.extension g (c • x)) :=
  UniformSpace.Completion.continuous_extension.comp (continuous_const_smul c)

lemma continuous_completion_extension_csmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : X →L[ℂ] ℂ) (c : ℂ) :
    Continuous (fun x : UniformSpace.Completion X =>
      c • UniformSpace.Completion.extension g x) :=
  (continuous_const_smul c).comp UniformSpace.Completion.continuous_extension

noncomputable def extendedFunctionalQuot_lm (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSQuotient q) :
    GNSHilbert q →ₗ[ℂ] ℂ :=
  let f : GNSQuotient q →L[ℂ] ℂ := descendedFunctional q b hdom x
  { toFun := UniformSpace.Completion.extension f
    map_add' := fun y₁ y₂ => by
      refine UniformSpace.Completion.induction_on₂ y₁ y₂
        (isClosed_eq (continuous_completion_extension_add f)
          ((continuous_completion_extension_fst f).add (continuous_completion_extension_snd f)))
        fun a c => ?_
      rw [← UniformSpace.Completion.coe_add,
        UniformSpace.Completion.extension_coe f.uniformContinuous,
        UniformSpace.Completion.extension_coe f.uniformContinuous,
        UniformSpace.Completion.extension_coe f.uniformContinuous]
      exact map_add f a c
    map_smul' := fun c y => by
      refine UniformSpace.Completion.induction_on y
        (isClosed_eq (continuous_completion_extension_smul f c)
          (continuous_completion_extension_csmul f c))
        fun a => ?_
      rw [← UniformSpace.Completion.coe_smul,
        UniformSpace.Completion.extension_coe f.uniformContinuous,
        UniformSpace.Completion.extension_coe f.uniformContinuous]
      exact map_smul f c a }

lemma extendedFunctionalQuot_bound (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSQuotient q) (y : GNSHilbert q) :
    ‖extendedFunctionalQuot_lm q b hdom x y‖ ≤ ‖x‖ * ‖y‖ := by
  let f : GNSQuotient q →L[ℂ] ℂ := descendedFunctional q b hdom x
  change ‖UniformSpace.Completion.extension f y‖ ≤ ‖x‖ * ‖y‖
  have hcont : Continuous (fun z : GNSHilbert q => ‖UniformSpace.Completion.extension f z‖) :=
    continuous_norm.comp UniformSpace.Completion.continuous_extension
  refine UniformSpace.Completion.induction_on y
    (isClosed_le hcont (continuous_const.mul continuous_norm))
    fun a => ?_
  rw [UniformSpace.Completion.extension_coe f.uniformContinuous,
    UniformSpace.Completion.norm_coe]
  exact gns_dominated_form_bounded q b hdom x a

/-- Extension of `y ↦ b̃(x, y)` from `V ⧸ N_q` to `StrongDual ℂ (GNSHilbert q)`. -/
noncomputable def extendedFunctionalQuot (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSQuotient q) :
    StrongDual ℂ (GNSHilbert q) :=
  LinearMap.mkContinuous (extendedFunctionalQuot_lm q b hdom x) ‖x‖
    (extendedFunctionalQuot_bound q b hdom x)

lemma extendedFunctionalQuot_coe (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSQuotient q) :
    extendedFunctionalQuot q b hdom x (y : GNSHilbert q) = descendedForm q b hdom x y := by
  change UniformSpace.Completion.extension (descendedFunctional q b hdom x) (y : GNSHilbert q) =
    descendedFunctional q b hdom x y
  exact UniformSpace.Completion.extension_coe (descendedFunctional q b hdom x).uniformContinuous y

lemma norm_extendedFunctionalQuot_le (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSQuotient q) :
    ‖extendedFunctionalQuot q b hdom x‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le (extendedFunctionalQuot_lm q b hdom x) (norm_nonneg x)
    (extendedFunctionalQuot_bound q b hdom x)

/-- Conjugate-linear bounded map `GNSQuotient q →SL[starRingEnd ℂ] StrongDual ℂ (GNSHilbert q)`. -/
noncomputable def extendedDualMapQuot (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    GNSQuotient q →SL[starRingEnd ℂ] StrongDual ℂ (GNSHilbert q) :=
  LinearMap.mkContinuous
    { toFun := extendedFunctionalQuot q b hdom
      map_add' := fun x₁ x₂ => by
        ext y
        refine UniformSpace.Completion.induction_on y
          (isClosed_eq (extendedFunctionalQuot q b hdom (x₁ + x₂)).continuous
            ((extendedFunctionalQuot q b hdom x₁).continuous.add
             (extendedFunctionalQuot q b hdom x₂).continuous))
          fun a => ?_
        change extendedFunctionalQuot q b hdom (x₁ + x₂) (a : GNSHilbert q) =
          extendedFunctionalQuot q b hdom x₁ (a : GNSHilbert q) +
          extendedFunctionalQuot q b hdom x₂ (a : GNSHilbert q)
        rw [extendedFunctionalQuot_coe, extendedFunctionalQuot_coe, extendedFunctionalQuot_coe]
        exact (descendedForm q b hdom).map_add_left x₁ x₂ a
      map_smul' := fun c x => by
        ext y
        refine UniformSpace.Completion.induction_on y
          (isClosed_eq (extendedFunctionalQuot q b hdom (c • x)).continuous
            ((continuous_const_smul (starRingEnd ℂ c)).comp
             (extendedFunctionalQuot q b hdom x).continuous))
          fun a => ?_
        change extendedFunctionalQuot q b hdom (c • x) (a : GNSHilbert q) =
          starRingEnd ℂ c * extendedFunctionalQuot q b hdom x (a : GNSHilbert q)
        rw [extendedFunctionalQuot_coe, extendedFunctionalQuot_coe]
        exact (descendedForm q b hdom).map_smul_left c x a }
    1
    (fun x => by
      change ‖extendedFunctionalQuot q b hdom x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact norm_extendedFunctionalQuot_le q b hdom x)

noncomputable def extendedDualMap_lm (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    GNSHilbert q →ₛₗ[starRingEnd ℂ] StrongDual ℂ (GNSHilbert q) :=
  let g := extendedDualMapQuot q b hdom
  { toFun := UniformSpace.Completion.extension g
    map_add' := fun x₁ x₂ => by
      refine UniformSpace.Completion.induction_on₂ x₁ x₂
        (isClosed_eq
          (UniformSpace.Completion.continuous_extension.comp continuous_add)
          ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
           (UniformSpace.Completion.continuous_extension.comp continuous_snd)))
        fun a c => ?_
      rw [← UniformSpace.Completion.coe_add,
        UniformSpace.Completion.extension_coe g.uniformContinuous,
        UniformSpace.Completion.extension_coe g.uniformContinuous,
        UniformSpace.Completion.extension_coe g.uniformContinuous]
      exact map_add g a c
    map_smul' := fun c x => by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq
          (UniformSpace.Completion.continuous_extension.comp (continuous_const_smul c))
          ((continuous_const_smul (starRingEnd ℂ c)).comp
           UniformSpace.Completion.continuous_extension))
        fun a => ?_
      rw [← UniformSpace.Completion.coe_smul,
        UniformSpace.Completion.extension_coe g.uniformContinuous,
        UniformSpace.Completion.extension_coe g.uniformContinuous]
      exact g.map_smulₛₗ c a }

/-- **Theorem 3.5-C(2):** Unique continuous conjugate-linear dual map on the completion `H`. -/
noncomputable def extendedDualMap (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    GNSHilbert q →SL[starRingEnd ℂ] StrongDual ℂ (GNSHilbert q) where
  toLinearMap := extendedDualMap_lm q b hdom
  cont := UniformSpace.Completion.continuous_extension

/-- The continuously extended form `b̂ : H × H → ℂ`. -/
noncomputable def extendedForm (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSHilbert q) : ℂ :=
  extendedDualMap q b hdom x y

lemma extendedForm_coe (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSQuotient q) :
    extendedForm q b hdom (x : GNSHilbert q) (y : GNSHilbert q) = descendedForm q b hdom x y := by
  change UniformSpace.Completion.extension (extendedDualMapQuot q b hdom) (x : GNSHilbert q)
    (y : GNSHilbert q) = descendedForm q b hdom x y
  rw [UniformSpace.Completion.extension_coe (extendedDualMapQuot q b hdom).uniformContinuous]
  exact extendedFunctionalQuot_coe q b hdom x y

/-- Boundedness of `b̂` on the completion `H` (proved *before* invoking Riesz). -/
theorem extendedForm_bounded (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSHilbert q) :
    ‖extendedForm q b hdom x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hcont : Continuous (fun z : GNSHilbert q => ‖extendedDualMap q b hdom z y‖) :=
    ((extendedDualMap q b hdom).continuous.clm_apply continuous_const).norm
  refine UniformSpace.Completion.induction_on x
    (isClosed_le hcont (continuous_norm.mul continuous_const))
    fun a => ?_
  change ‖UniformSpace.Completion.extension (extendedDualMapQuot q b hdom) (a : GNSHilbert q) y‖ ≤
    ‖(a : GNSHilbert q)‖ * ‖y‖
  rw [UniformSpace.Completion.extension_coe (extendedDualMapQuot q b hdom).uniformContinuous,
    UniformSpace.Completion.norm_coe]
  change ‖extendedFunctionalQuot q b hdom a y‖ ≤ ‖a‖ * ‖y‖
  exact (extendedFunctionalQuot q b hdom a).le_opNorm y |>.trans
    (mul_le_mul_of_nonneg_right (norm_extendedFunctionalQuot_le q b hdom a) (norm_nonneg y))

lemma norm_extendedDualMap_le (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSHilbert q) :
    ‖extendedDualMap q b hdom x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
    (fun y => extendedForm_bounded q b hdom x y)

end

end GNS
