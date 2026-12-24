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

end GNS
