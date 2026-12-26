module

public import GNSGenerator.Quotient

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
