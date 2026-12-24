module

import GNSGenerator

/-!
# Palomar solution

Each named theorem of `Challenge.lean` is restated here with its proof term
taken from `GNSGenerator` (proved without `sorry` in `../03_lean4/GNSGenerator/`).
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

end GNS
