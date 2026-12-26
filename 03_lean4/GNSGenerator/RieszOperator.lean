module

public import GNSGenerator.Completion

/-!
# Gate 3.5-C (part 2): Riesz representation and the contraction `0 ≤ A ≤ I`

`GNS.rieszContraction` and `GNS.rieszContraction_*` (inner product identity,
self-adjointness, norm bound, bounds).
-/

namespace GNS

open scoped ComplexOrder Matrix Topology
open Filter

@[expose] public section

universe u_1

variable {V : Type u_1} [instACV : AddCommGroup V] [instModV : Module ℂ V]


lemma extendedForm_continuous (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    Continuous (fun p : GNSHilbert q × GNSHilbert q => extendedForm q b hdom p.1 p.2) := by
  exact isBoundedBilinearMap_apply.continuous.comp
    ((extendedDualMap q b hdom).continuous.prodMap continuous_id)

theorem extendedForm_herm (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSHilbert q) :
    starRingEnd ℂ (extendedForm q b hdom y x) = extendedForm q b hdom x y := by
  refine UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq
      (Complex.continuous_conj.comp
        ((extendedForm_continuous q b hdom).comp continuous_swap))
      (extendedForm_continuous q b hdom))
    fun a c => ?_
  simp only [extendedForm_coe]
  exact (descendedForm q b hdom).herm a c

theorem extendedForm_dom (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSHilbert q) :
    0 ≤ (extendedForm q b hdom x x).re ∧ (extendedForm q b hdom x x).re ≤ ‖x‖ ^ 2 := by
  have hcont : Continuous (fun z : GNSHilbert q => (extendedForm q b hdom z z).re) :=
    Complex.continuous_re.comp
      ((extendedForm_continuous q b hdom).comp (continuous_id.prodMk continuous_id))
  constructor
  · refine UniformSpace.Completion.induction_on x
      (isClosed_le continuous_const hcont) fun a => ?_
    simp only [extendedForm_coe]
    exact (gns_dominated_form_dom_quotient q b hdom a).1
  · refine UniformSpace.Completion.induction_on x
      (isClosed_le hcont (continuous_norm.pow 2)) fun a => ?_
    simp only [extendedForm_coe, UniformSpace.Completion.norm_coe]
    exact (gns_dominated_form_dom_quotient q b hdom a).2

/-- **Theorem 3.5-C(3):** The bounded linear Riesz operator `A : H →L[ℂ] H`
    defined by `⟪A x, y⟫_ℂ = b̂(x, y)`.
    Composing the conjugate-linear Riesz inverse `toDual.symm` with the
    conjugate-linear map `extendedDualMap` yields a genuinely `ℂ`-linear map. -/
noncomputable def rieszContraction (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    GNSHilbert q →L[ℂ] GNSHilbert q where
  toFun x := (InnerProductSpace.toDual ℂ (GNSHilbert q)).symm (extendedDualMap q b hdom x)
  map_add' x y := by simp [map_add]
  map_smul' c x := by
    change (InnerProductSpace.toDual ℂ (GNSHilbert q)).symm
        (extendedDualMap q b hdom (c • x)) =
      c • (InnerProductSpace.toDual ℂ (GNSHilbert q)).symm (extendedDualMap q b hdom x)
    rw [map_smulₛₗ, map_smulₛₗ, Complex.conj_conj]
  cont :=
    (InnerProductSpace.toDual ℂ (GNSHilbert q)).symm.continuous.comp
      (extendedDualMap q b hdom).continuous

/-- Defining Riesz identity: `⟪A x, y⟫_ℂ = b̂(x, y)`. -/
theorem rieszContraction_inner (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x y : GNSHilbert q) :
    inner ℂ (rieszContraction q b hdom x) y = extendedForm q b hdom x y := by
  change (InnerProductSpace.toDual ℂ (GNSHilbert q)
    ((InnerProductSpace.toDual ℂ (GNSHilbert q)).symm (extendedDualMap q b hdom x))) y =
    extendedDualMap q b hdom x y
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Self-adjointness: `A = A*`. -/
theorem rieszContraction_isSelfAdjoint (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    IsSelfAdjoint (rieszContraction q b hdom) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (rieszContraction q b hdom x) y = inner ℂ x (rieszContraction q b hdom y)
  rw [rieszContraction_inner, ← inner_conj_symm, rieszContraction_inner]
  exact (extendedForm_herm q b hdom x y).symm

/-- Contraction bound: `‖A‖ ≤ 1`. -/
theorem rieszContraction_norm_le_one (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    ‖rieszContraction q b hdom‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖(InnerProductSpace.toDual ℂ (GNSHilbert q)).symm (extendedDualMap q b hdom x)‖ ≤ ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  exact norm_extendedDualMap_le q b hdom x

/-- Order bounds: `0 ≤ re ⟪x, A x⟫_ℂ ≤ ‖x‖²` (i.e., `0 ≤ A ≤ I`). -/
theorem rieszContraction_bounds (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSHilbert q) :
    0 ≤ (inner ℂ x (rieszContraction q b hdom x)).re ∧
    (inner ℂ x (rieszContraction q b hdom x)).re ≤ ‖x‖ ^ 2 := by
  have hsym : inner ℂ x (rieszContraction q b hdom x) =
      inner ℂ (rieszContraction q b hdom x) x := by
    rw [← inner_conj_symm, rieszContraction_inner, extendedForm_herm, ← rieszContraction_inner]
  rw [hsym, rieszContraction_inner]
  exact extendedForm_dom q b hdom x

end

end GNS
