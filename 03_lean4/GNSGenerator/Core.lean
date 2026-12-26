module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.UniformField


/-! ## (module Definitions) -/


/-!
# GNS definitions (Section 3.5)

Hermitian positive-semidefinite sesquilinear forms, conjugate-linear
in the first slot and linear in the second.
-/

open scoped ComplexOrder Matrix Topology
open Filter

namespace GNS

@[expose] public section

structure PSDHermitianForm (V : Type*) [instACV : AddCommGroup V] [instModV : Module ℂ V] where
  toFun : V →ₛₗ[starRingEnd ℂ] (V →ₗ[ℂ] ℂ)
  herm : ∀ v w, starRingEnd ℂ (toFun w v) = toFun v w
  psd : ∀ v, 0 ≤ (toFun v v).re

instance {V : Type*} [instACV : AddCommGroup V] [instModV : Module ℂ V] :
    CoeFun (PSDHermitianForm V) (fun _ => V → V → ℂ) :=
  ⟨fun q v w => q.toFun v w⟩

namespace PSDHermitianForm

universe u_1
variable {V : Type u_1} [instACV : AddCommGroup V] [instModV : Module ℂ V]

lemma ext {q₁ q₂ : PSDHermitianForm V}
    (h : ∀ v w, q₁ v w = q₂ v w) : q₁ = q₂ := by
  cases q₁ with
  | mk f₁ h₁ p₁ =>
    cases q₂ with
    | mk f₂ h₂ p₂ =>
      have hf : f₁ = f₂ := by
        ext v w
        exact h v w
      subst f₂
      rfl

section lemmas

variable (q : PSDHermitianForm V)

lemma im_diag_eq_zero (v : V) : (q v v).im = 0 := by
  have h := q.herm v v
  exact Complex.conj_eq_iff_im.mp h

lemma diag_eq_ofReal_re (v : V) :
    q v v = ((q v v).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [q.im_diag_eq_zero v]

lemma map_zero_left (w : V) : q 0 w = 0 := by
  simp [q.toFun.map_zero]

lemma map_zero_right (v : V) : q v 0 = 0 := by
  simp

lemma map_add_left (v₁ v₂ w : V) :
    q (v₁ + v₂) w = q v₁ w + q v₂ w := by
  simp [q.toFun.map_add]

lemma map_add_right (v w₁ w₂ : V) :
    q v (w₁ + w₂) = q v w₁ + q v w₂ := by
  simp

lemma map_sub_left (v₁ v₂ w : V) :
    q (v₁ - v₂) w = q v₁ w - q v₂ w := by
  simp [q.toFun.map_sub]

lemma map_sub_right (v w₁ w₂ : V) :
    q v (w₁ - w₂) = q v w₁ - q v w₂ := by
  simp

lemma map_smul_left (c : ℂ) (v w : V) :
    q (c • v) w = starRingEnd ℂ c * q v w := by
  simp [q.toFun.map_smulₛₗ]

lemma map_smul_right (c : ℂ) (v w : V) :
    q v (c • w) = c * q v w := by
  simp

lemma quad_expansion_nonneg (t : ℂ) (v w : V) :
    0 ≤ Complex.normSq t * (q v v).re
      + 2 * (starRingEnd ℂ t * q v w).re
      + (q w w).re := by
  have hpsd : 0 ≤ (q (t • v + w) (t • v + w)).re :=
    q.psd (t • v + w)

  have hconj : starRingEnd ℂ (q w v) = q v w :=
    q.herm v w

  have hre : (q w v).re = (q v w).re := by
    have h := congrArg Complex.re hconj
    simpa only [Complex.conj_re] using h

  have him : (q w v).im = -(q v w).im := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith

  have hvim : (q v v).im = 0 :=
    q.im_diag_eq_zero v

  simp only [
    map_add_left,
    map_add_right,
    map_smul_left,
    map_smul_right
  ] at hpsd

  simp only [
    Complex.add_re,
    Complex.add_im,
    Complex.mul_re,
    Complex.mul_im,
    Complex.conj_re,
    Complex.conj_im
  ] at hpsd

  simp only [hre, him, hvim] at hpsd

  simp only [
    Complex.normSq_apply,
    Complex.mul_re,
    Complex.conj_re,
    Complex.conj_im
  ]

  nlinarith only [hpsd]

end lemmas

end PSDHermitianForm

end

end GNS


/-! ## (module CauchySchwarz) -/


/-!
# Gate 3.5-A (part 1): Cauchy–Schwarz and the null space

`GNS.gns_cauchy_schwarz`, `GNS.gns_null_iff_orthogonal`, `GNS.gns_null_right`.
-/

namespace GNS

open scoped ComplexOrder Matrix Topology
open Filter

@[expose] public section

variable {V : Type*} [instACV : AddCommGroup V] [instModV : Module ℂ V]


/-- **Theorem 3.5-A(1):** Cauchy–Schwarz inequality for a PSD Hermitian sesquilinear form. -/
theorem gns_cauchy_schwarz (q : PSDHermitianForm V) (v w : V) :
    ‖q v w‖ ^ 2 ≤ (q v v).re * (q w w).re := by
  by_cases hvw : q v w = 0
  · rw [hvw, norm_zero, zero_pow (by norm_num)]
    exact mul_nonneg (q.psd v) (q.psd w)
  · set c : ℂ := q v w
    set r : ℝ := ‖c‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hvw
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    set u : ℂ := c / (r : ℂ)
    have hu_normSq : Complex.normSq u = 1 := by
      rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
      change r ^ 2 / (r * r) = 1
      rw [sq]
      exact div_self (mul_ne_zero hr_pos.ne' hr_pos.ne')
    have hu_c : starRingEnd ℂ u * c = (r : ℂ) := by
      dsimp only [u]
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        mul_comm (starRingEnd ℂ c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rw [sq, mul_div_cancel_right₀ _ hr_ne]
    have hineq : ∀ s : ℝ, 0 ≤ (q v v).re * s ^ 2 - 2 * r * s + (q w w).re := by
      intro s
      have ht := q.quad_expansion_nonneg (-(s : ℂ) * u) v w
      have hnsq : Complex.normSq (-(s : ℂ) * u) = s ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, hu_normSq]
        ring
      have hre : (starRingEnd ℂ (-(s : ℂ) * u) * c).re = -(r * s) := by
        rw [map_mul, map_neg, Complex.conj_ofReal, mul_assoc, hu_c]
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, neg_mul]
        ring
      rw [hnsq] at ht
      change 0 ≤ s ^ 2 * (q v v).re + 2 * (starRingEnd ℂ (-(s : ℂ) * u) * c).re + (q w w).re at ht
      rw [hre] at ht
      linarith
    by_cases ha : (q v v).re = 0
    · have h := hineq (((q w w).re + 1) / (2 * r))
      rw [ha] at h
      have : 2 * r * (((q w w).re + 1) / (2 * r)) = (q w w).re + 1 := by
        field_simp [hr_pos.ne']
      linarith
    · have ha_pos : 0 < (q v v).re := lt_of_le_of_ne (q.psd v) (Ne.symm ha)
      have h := hineq (r / (q v v).re)
      have hsim : (q v v).re * (r / (q v v).re) ^ 2 - 2 * r * (r / (q v v).re) + (q w w).re =
          (q w w).re - r ^ 2 / (q v v).re := by
        field_simp [ha_pos.ne']
        ring
      rw [hsim] at h
      have hle : r ^ 2 / (q v v).re ≤ (q w w).re := by linarith
      exact ((div_le_iff₀ ha_pos).mp hle).trans_eq (mul_comm _ _)

/-- **Theorem 3.5-A(2):** Null-space equivalence `q(v,v) = 0 ↔ ∀ w, q(v,w) = 0`. -/
theorem gns_null_iff_orthogonal (q : PSDHermitianForm V) (v : V) :
    q v v = 0 ↔ ∀ w, q v w = 0 := by
  constructor
  · intro hv w
    have hcs := gns_cauchy_schwarz q v w
    rw [hv, Complex.zero_re, zero_mul] at hcs
    have hnorm : ‖q v w‖ = 0 := by
      nlinarith [norm_nonneg (q v w)]
    exact norm_eq_zero.mp hnorm
  · intro hall
    exact hall v

/-- Also vanishing in the second slot by Hermiticity. -/
theorem gns_null_right (q : PSDHermitianForm V) {n : V} (hn : q n n = 0) (v : V) :
    q v n = 0 := by
  change q.toFun v n = 0
  rw [← q.herm v n]
  have h0 : q.toFun n v = 0 := (gns_null_iff_orthogonal q n).mp hn v
  rw [h0, map_zero]

end

end GNS


/-! ## (module NullSpace) -/


/-!
# Gate 3.5-A (part 2): the null space `N_q`

`GNS.nullSubspace`.
-/

namespace GNS

@[expose] public section

variable {V : Type*} [instACV : AddCommGroup V] [instModV : Module ℂ V]


/-- **Theorem 3.5-A(3):** The null space `N_q = {v ∈ V : q(v,v) = 0}` is a `ℂ`-subspace. -/
def nullSubspace (q : PSDHermitianForm V) : Submodule ℂ V where
  carrier := {v | q v v = 0}
  zero_mem' := by
    change q 0 0 = 0
    exact q.map_zero_left 0
  add_mem' := by
    intro u v hu hv
    change q u u = 0 at hu
    change q v v = 0 at hv
    change q (u + v) (u + v) = 0
    rw [gns_null_iff_orthogonal] at hu hv ⊢
    intro w
    rw [q.map_add_left, hu w, hv w, add_zero]
  smul_mem' := by
    intro c v hv
    change q v v = 0 at hv
    change q (c • v) (c • v) = 0
    rw [gns_null_iff_orthogonal] at hv ⊢
    intro w
    rw [q.map_smul_left, hv w, mul_zero]

end

end GNS


/-! ## (module Quotient) -/


/-!
# Gate 3.5-A (part 3): the GNS quotient, its inner product, and the Hilbert completion

`GNS.GNSQuotient`, `GNS.gnsQuotientCore`, `GNS.GNSHilbert`.
-/

namespace GNS

open scoped ComplexOrder Matrix Topology
open Filter

@[expose] public section

variable {V : Type*} [instACV : AddCommGroup V] [instModV : Module ℂ V]


/-- The algebraic GNS quotient `H_0 = V ⧸ N_q`. -/
abbrev GNSQuotient (q : PSDHermitianForm V) := V ⧸ nullSubspace q

/-- Well-definedness of `q` on `V ⧸ N_q`. -/
lemma gns_form_congr (q : PSDHermitianForm V)
    {v₁ v₂ w₁ w₂ : V}
    (hv : v₁ - v₂ ∈ nullSubspace q) (hw : w₁ - w₂ ∈ nullSubspace q) :
    q v₁ w₁ = q v₂ w₂ := by
  have hv0 : q (v₁ - v₂) w₁ = 0 := (gns_null_iff_orthogonal q (v₁ - v₂)).mp hv w₁
  have hw0 : q v₂ (w₁ - w₂) = 0 := gns_null_right q hw v₂
  rw [q.map_sub_left] at hv0
  rw [q.map_sub_right] at hw0
  have h1 : q v₁ w₁ = q v₂ w₁ := sub_eq_zero.mp hv0
  have h2 : q v₂ w₁ = q v₂ w₂ := sub_eq_zero.mp hw0
  exact h1.trans h2

/-- The descended inner-product pairing on `V ⧸ N_q`. -/
def gnsQuotientPairing (q : PSDHermitianForm V) :
    GNSQuotient q → GNSQuotient q → ℂ :=
  Quotient.lift₂ (fun v w => q v w) <| by
    intro v₁ w₁ v₂ w₂ hv hw
    have hv' : v₁ - v₂ ∈ nullSubspace q :=
      (Submodule.Quotient.eq (nullSubspace q)).mp (Quotient.sound hv)
    have hw' : w₁ - w₂ ∈ nullSubspace q :=
      (Submodule.Quotient.eq (nullSubspace q)).mp (Quotient.sound hw)
    exact gns_form_congr q hv' hw'

@[simp]
lemma gnsQuotientPairing_mk (q : PSDHermitianForm V) (v w : V) :
    gnsQuotientPairing q (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = q v w :=
  rfl

/-- **Theorem 3.5-A(4):** Positive-definite Hermitian inner-product core on `V ⧸ N_q`. -/
@[instance_reducible]
def gnsQuotientCore (q : PSDHermitianForm V) :
    InnerProductSpace.Core ℂ (GNSQuotient q) where
  inner := gnsQuotientPairing q
  conj_inner_symm := by
    intro x y
    refine Quotient.inductionOn₂ x y fun v w => ?_
    exact q.herm v w
  re_inner_nonneg := by
    intro x
    refine Quotient.inductionOn x fun v => ?_
    exact q.psd v
  definite := by
    intro x hx
    refine Quotient.inductionOn x (fun v hv => ?_) hx
    exact (Submodule.Quotient.mk_eq_zero (nullSubspace q)).mpr hv
  add_left := by
    intro x y z
    refine Quotient.inductionOn₃ x y z fun v₁ v₂ w => ?_
    exact q.map_add_left v₁ v₂ w
  smul_left := by
    intro x y c
    refine Quotient.inductionOn₂ x y fun v w => ?_
    exact q.map_smul_left c v w

noncomputable instance gnsQuotientNormedAddCommGroup (q : PSDHermitianForm V) :
    NormedAddCommGroup (GNSQuotient q) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (GNSQuotient q) _ _ _ (gnsQuotientCore q)

noncomputable instance gnsQuotientInnerProductSpace (q : PSDHermitianForm V) :
    InnerProductSpace ℂ (GNSQuotient q) :=
  InnerProductSpace.ofCore (gnsQuotientCore q).toCore

lemma gnsQuotient_inner_mk (q : PSDHermitianForm V) (v w : V) :
    inner ℂ (Submodule.Quotient.mk v : GNSQuotient q) (Submodule.Quotient.mk w) = q v w :=
  rfl

lemma gnsQuotient_norm_sq_mk (q : PSDHermitianForm V) (v : V) :
    ‖(Submodule.Quotient.mk v : GNSQuotient q)‖ ^ 2 = (q v v).re := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Submodule.Quotient.mk v : GNSQuotient q)
  have hre := congr_arg Complex.re h
  rw [gnsQuotient_inner_mk] at hre
  simpa [sq] using hre.symm

/-- **Theorem 3.5-A(5):** The Hilbert completion `H = UniformSpace.Completion (V ⧸ N_q)`. -/
abbrev GNSHilbert (q : PSDHermitianForm V) := UniformSpace.Completion (GNSQuotient q)

end

end GNS


/-! ## (module DominatedForm) -/


/-!
# Gate 3.5-B: descent of a dominated form `0 ≤ b ≤ q`

`GNS.gns_dominated_form_vanishes_right`, `GNS.gns_dominated_form_vanishes_left`,
`GNS.descendedForm`, `GNS.gns_dominated_form_dom_quotient`.
-/

namespace GNS

open scoped ComplexOrder Matrix Topology
open Filter

@[expose] public section

variable {V : Type*} [instACV : AddCommGroup V] [instModV : Module ℂ V]


/-- **Theorem 3.5-B(1):** If `0 ≤ b(v,v) ≤ q(v,v)` and `n ∈ N_q`, then `b(n,n) = 0`. -/
lemma gns_dominated_diag_null (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re)
    {n : V} (hn : n ∈ nullSubspace q) :
    b n n = 0 := by
  have hle : (b n n).re ≤ 0 := by
    have := hdom n
    rw [hn, Complex.zero_re] at this
    exact this
  have hre : (b n n).re = 0 := le_antisymm hle (b.psd n)
  rw [b.diag_eq_ofReal_re n, hre, Complex.ofReal_zero]

/-- **Theorem 3.5-B(2):** `b(v, n) = 0` for all `v ∈ V` and `n ∈ N_q`. -/
theorem gns_dominated_form_vanishes_right (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re)
    (v : V) {n : V} (hn : n ∈ nullSubspace q) :
    b v n = 0 :=
  gns_null_right b (gns_dominated_diag_null q b hdom hn) v

/-- By Hermiticity, `b(n, w) = 0` for all `n ∈ N_q` and `w ∈ V`. -/
theorem gns_dominated_form_vanishes_left (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re)
    {n : V} (hn : n ∈ nullSubspace q) (w : V) :
    b n w = 0 :=
  (gns_null_iff_orthogonal b n).mp (gns_dominated_diag_null q b hdom hn) w

lemma gns_dominated_form_congr (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re)
    {v₁ v₂ w₁ w₂ : V}
    (hv : v₁ - v₂ ∈ nullSubspace q) (hw : w₁ - w₂ ∈ nullSubspace q) :
    b v₁ w₁ = b v₂ w₂ := by
  have hv0 : b (v₁ - v₂) w₁ = 0 := gns_dominated_form_vanishes_left q b hdom hv w₁
  have hw0 : b v₂ (w₁ - w₂) = 0 := gns_dominated_form_vanishes_right q b hdom v₂ hw
  rw [b.map_sub_left] at hv0
  rw [b.map_sub_right] at hw0
  exact (sub_eq_zero.mp hv0).trans (sub_eq_zero.mp hw0)

/-- **Theorem 3.5-B(3):** Well-defined descended PSD Hermitian sesquilinear form on `V ⧸ N_q`. -/
def descendedForm (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) :
    PSDHermitianForm (GNSQuotient q) where
  toFun :=
    { toFun := fun x =>
        Quotient.liftOn x
          (fun v =>
            { toFun := fun y =>
                Quotient.liftOn y (fun w => b v w) (by
                  intro w₁ w₂ hw
                  have hw' : w₁ - w₂ ∈ nullSubspace q :=
                    (Submodule.Quotient.eq (nullSubspace q)).mp (Quotient.sound hw)
                  exact gns_dominated_form_congr q b hdom (by simp) hw')
              map_add' := fun y₁ y₂ => Quotient.inductionOn₂ y₁ y₂ fun w₁ w₂ => by
                change b v (w₁ + w₂) = b v w₁ + b v w₂
                exact b.map_add_right v w₁ w₂
              map_smul' := fun c y => Quotient.inductionOn y fun w => by
                change b v (c • w) = c * b v w
                exact b.map_smul_right c v w })
          (by
            intro v₁ v₂ hv
            have hv' : v₁ - v₂ ∈ nullSubspace q :=
              (Submodule.Quotient.eq (nullSubspace q)).mp (Quotient.sound hv)
            ext w
            exact gns_dominated_form_congr q b hdom hv' (by simp))
      map_add' := fun x₁ x₂ => by
        refine Quotient.inductionOn₂ x₁ x₂ fun v₁ v₂ => ?_
        ext w
        change b (v₁ + v₂) w = b v₁ w + b v₂ w
        exact b.map_add_left v₁ v₂ w
      map_smul' := fun c x => by
        refine Quotient.inductionOn x fun v => ?_
        ext w
        change b (c • v) w = starRingEnd ℂ c * b v w
        exact b.map_smul_left c v w }
  herm := fun x y => Quotient.inductionOn₂ x y fun v w => b.herm v w
  psd := fun x => Quotient.inductionOn x fun v => b.psd v

@[simp]
lemma descendedForm_mk (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (v w : V) :
    descendedForm q b hdom (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = b v w :=
  rfl

/-- Domination on the quotient: `0 ≤ re b̃(x, x) ≤ ‖x‖²`. -/
theorem gns_dominated_form_dom_quotient (q b : PSDHermitianForm V)
    (hdom : ∀ v, (b v v).re ≤ (q v v).re) (x : GNSQuotient q) :
    0 ≤ (descendedForm q b hdom x x).re ∧ (descendedForm q b hdom x x).re ≤ ‖x‖ ^ 2 := by
  refine Quotient.inductionOn x fun v => ?_
  refine ⟨b.psd v, ?_⟩
  change (b v v).re ≤ ‖(Submodule.Quotient.mk v : GNSQuotient q)‖ ^ 2
  rw [gnsQuotient_norm_sq_mk]
  exact hdom v

end

end GNS


/-! ## (module Completion) -/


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


/-! ## (module RieszOperator) -/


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


/-! ## (module FiniteDimensionalGenerator) -/


/-!
# Gate 3.5-D1: finite-dimensional logarithmic generator (finite-dimensional only)

`GNS.FiniteDim.*` — explicit separation from the infinite-dimensional Gate 3.5-D2.
-/

namespace GNS

open scoped ComplexOrder Matrix Topology
open Filter

@[expose] public section

/-! ## Gate 3.5-D1: Finite-Dimensional Logarithmic Generator
    **Milestone label:** `FINITE_DIMENSIONAL_PROVEN` (NOT infinite-dim `3.5-D`!) -/

namespace FiniteDim


universe u_1
variable {n : Type u_1} [instFinn : Fintype n] [instDEqn : DecidableEq n]

/-- Local replacement for the removed `continuous_finset_sum` Mathlib lemma. -/
lemma cont_sum {ι α : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => s.sum (fun i => f i t)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : ℂ)))
  | @insert a s ha ih =>
    have hsum : (fun t => (insert a s).sum (fun i => f i t)) =
        (fun t => f a t + s.sum (fun i => f i t)) := by
      funext t
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Fintype n] in
lemma conjTranspose_diagonal_ofReal (d : n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- Finite-dimensional generator `H = -log(A)` built from the spectral theorem. -/
noncomputable def logGenerator (A : Matrix n n ℂ) (hA : A.IsHermitian) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hA.eigenvectorUnitary.val
  U * Matrix.diagonal (fun i => ((-Real.log (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ

/-- Finite-dimensional exponential semigroup `S(t) = e^{-tH}` for `t : ℝ`. -/
noncomputable def expSemigroup (A : Matrix n n ℂ) (hA : A.IsHermitian) (t : ℝ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hA.eigenvectorUnitary.val
  U * Matrix.diagonal
    (fun i => ((Real.exp (-t * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) * Uᴴ

/-- Finite-dimensional fractional power `A^t` via spectral calculus. -/
noncomputable def spectralPow (A : Matrix n n ℂ) (hA : A.IsHermitian) (t : ℝ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hA.eigenvectorUnitary.val
  U * Matrix.diagonal (fun i => ((Real.rpow (hA.eigenvalues i) t : ℝ) : ℂ)) * Uᴴ

/-- `H = -log(A)` is Hermitian. -/
theorem logGenerator_isHermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (logGenerator A hA).IsHermitian := by
  dsimp only [Matrix.IsHermitian, logGenerator]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_diagonal_ofReal, Matrix.mul_assoc]

/-- Nonnegativity of every eigenvalue of `H = -log(A)` when `0 < λ_i ≤ 1`. -/
theorem logGenerator_eigenvalues_nonneg
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (hle1 : ∀ i, hA.eigenvalues i ≤ 1) :
    ∀ i, 0 ≤ -Real.log (hA.eigenvalues i) := fun i =>
  neg_nonneg.mpr (Real.log_nonpos (hpos i).le (hle1 i))

/-- Exact identity `e^{-tH} = A^t` for all `t : ℝ` when `A` has strictly positive spectrum. -/
theorem expSemigroup_eq_spectralPow
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (t : ℝ) :
    expSemigroup A hA t = spectralPow A hA t := by
  dsimp only [expSemigroup, spectralPow]
  congr 2
  refine congrArg Matrix.diagonal (funext fun i => congrArg Complex.ofReal ?_)
  change Real.exp (-t * -Real.log (hA.eigenvalues i)) = hA.eigenvalues i ^ t
  rw [Real.rpow_def_of_pos (hpos i)]
  congr 1
  ring

/-- Identity at `t = 0`: `S(0) = I`. -/
theorem expSemigroup_zero (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    expSemigroup A hA 0 = 1 := by
  dsimp only [expSemigroup]
  simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one]
  change hA.eigenvectorUnitary.val * (1 : Matrix n n ℂ) *
    star hA.eigenvectorUnitary.val = 1
  simp [Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property]

/-- Semigroup law: `S(s + t) = S(s) * S(t)`. -/
theorem expSemigroup_add (A : Matrix n n ℂ) (hA : A.IsHermitian) (s t : ℝ) :
    expSemigroup A hA (s + t) = expSemigroup A hA s * expSemigroup A hA t := by
  dsimp only [expSemigroup]
  set U : Matrix n n ℂ := hA.eigenvectorUnitary.val
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hdiag :
      Matrix.diagonal (fun i =>
        ((Real.exp (-(s + t) * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i =>
        ((Real.exp (-s * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) *
      Matrix.diagonal (fun i =>
        ((Real.exp (-t * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    have hadd : -(s + t) * (-Real.log (hA.eigenvalues i)) =
        -s * (-Real.log (hA.eigenvalues i)) + -t * (-Real.log (hA.eigenvalues i)) := by ring
    rw [hadd, Real.exp_add, Complex.ofReal_mul]
  calc U * Matrix.diagonal (fun i =>
        ((Real.exp (-(s + t) * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) * Uᴴ
      = U * (Matrix.diagonal (fun i =>
          ((Real.exp (-s * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) *
        Matrix.diagonal (fun i =>
          ((Real.exp (-t * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ))) * Uᴴ := by
          rw [hdiag]
    _ = U * Matrix.diagonal (fun i =>
          ((Real.exp (-s * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) * (Uᴴ * U) *
        Matrix.diagonal (fun i =>
          ((Real.exp (-t * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) * Uᴴ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun i =>
          ((Real.exp (-s * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i =>
          ((Real.exp (-t * (-Real.log (hA.eigenvalues i))) : ℝ) : ℂ)) * Uᴴ) := by
          simp only [Matrix.mul_assoc]

/-- Self-adjointness of `S(t)` for every `t : ℝ`. -/
theorem expSemigroup_isHermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) (t : ℝ) :
    (expSemigroup A hA t).IsHermitian := by
  dsimp only [Matrix.IsHermitian, expSemigroup]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_diagonal_ofReal, Matrix.mul_assoc]

/-- Eigenvalue contraction bound: `0 < exp(-t * (-log λ_i)) ≤ 1` for `t ≥ 0` and `0 < λ_i ≤ 1`. -/
theorem expSemigroup_contraction_eigenvalues
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) (hle1 : ∀ i, hA.eigenvalues i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (i : n) :
    0 < Real.exp (-t * (-Real.log (hA.eigenvalues i))) ∧
    Real.exp (-t * (-Real.log (hA.eigenvalues i))) ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have hE : 0 ≤ -Real.log (hA.eigenvalues i) := logGenerator_eigenvalues_nonneg A hA hpos hle1 i
  nlinarith

/-- Strong continuity at `t = 0`: `‖S(t) *ᵥ x - x‖ → 0` as `t → 0+`. -/
theorem expSemigroup_strongly_continuous_zero
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (x : n → ℂ) :
    Tendsto (fun t : ℝ => ‖expSemigroup A hA t *ᵥ x - x‖) (𝓝[≥] 0) (𝓝 0) := by
  have hcont_S : Continuous (fun t : ℝ => expSemigroup A hA t) := by
    unfold expSemigroup
    refine (continuous_const.mul ?_).mul continuous_const
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  have hcont_norm : Continuous (fun t : ℝ => ‖expSemigroup A hA t *ᵥ x - x‖) := by
    refine continuous_norm.comp (Continuous.sub ?_ continuous_const)
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact cont_sum Finset.univ _ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hcont_S)).mul continuous_const
  have h0 : ‖expSemigroup A hA 0 *ᵥ x - x‖ = 0 := by
    rw [expSemigroup_zero, Matrix.one_mulVec, sub_self, norm_zero]
  have hlim : Tendsto (fun t : ℝ => ‖expSemigroup A hA t *ᵥ x - x‖)
      (𝓝[≥] 0) (𝓝 ‖expSemigroup A hA 0 *ᵥ x - x‖) :=
    (hcont_norm.tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [h0] at hlim

end FiniteDim

end

end GNS


/-! ## (module InfiniteDimensionalGenerator) -/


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
