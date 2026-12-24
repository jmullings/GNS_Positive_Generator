-- GNSGenerator/Quotient.lean
module

public import GNSGenerator.NullSpace
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Gate 3.5-A (part 3): the GNS quotient, its inner product, and the Hilbert completion

`GNS.GNSQuotient`, `GNS.gnsQuotientCore`, `GNS.GNSHilbert`.
-/

namespace GNS

open scoped ComplexOrder Matrix Topology
open Filter

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

@[expose] public section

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
