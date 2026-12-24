module

import GNSGenerator

/-!
# Axiom audit for `GNSGenerator`

Prints the axiom footprint of every inventoried declaration.  Expected output:
only `propext`, `Quot.sound`, `Classical.choice` (no `sorryAx`, no custom axiom).
-/

#print axioms GNS.PSDHermitianForm.im_diag_eq_zero
#print axioms GNS.PSDHermitianForm.diag_eq_ofReal_re
#print axioms GNS.PSDHermitianForm.map_zero_left
#print axioms GNS.PSDHermitianForm.map_zero_right
#print axioms GNS.PSDHermitianForm.map_add_left
#print axioms GNS.PSDHermitianForm.map_add_right
#print axioms GNS.PSDHermitianForm.map_sub_left
#print axioms GNS.PSDHermitianForm.map_sub_right
#print axioms GNS.PSDHermitianForm.map_smul_left
#print axioms GNS.PSDHermitianForm.map_smul_right
#print axioms GNS.PSDHermitianForm.quad_expansion_nonneg
#print axioms GNS.gns_cauchy_schwarz
#print axioms GNS.gns_null_iff_orthogonal
#print axioms GNS.gns_null_right
#print axioms GNS.nullSubspace
#print axioms GNS.GNSQuotient
#print axioms GNS.gns_form_congr
#print axioms GNS.gnsQuotientPairing
#print axioms GNS.gnsQuotientPairing_mk
#print axioms GNS.gnsQuotientCore
#print axioms GNS.gnsQuotient_inner_mk
#print axioms GNS.gnsQuotient_norm_sq_mk
#print axioms GNS.GNSHilbert
#print axioms GNS.gns_dominated_diag_null
#print axioms GNS.gns_dominated_form_vanishes_right
#print axioms GNS.gns_dominated_form_vanishes_left
#print axioms GNS.gns_dominated_form_congr
#print axioms GNS.descendedForm
#print axioms GNS.descendedForm_mk
#print axioms GNS.gns_dominated_form_dom_quotient
#print axioms GNS.gns_dominated_form_bounded
#print axioms GNS.descendedFunctional
#print axioms GNS.norm_descendedFunctional_le
#print axioms GNS.extendedFunctionalQuot
#print axioms GNS.extendedFunctionalQuot_coe
#print axioms GNS.extendedDualMapQuot
#print axioms GNS.extendedDualMap
#print axioms GNS.extendedForm
#print axioms GNS.extendedForm_coe
#print axioms GNS.extendedForm_bounded
#print axioms GNS.extendedForm_continuous
#print axioms GNS.extendedForm_herm
#print axioms GNS.extendedForm_dom
#print axioms GNS.rieszContraction
#print axioms GNS.rieszContraction_inner
#print axioms GNS.rieszContraction_isSelfAdjoint
#print axioms GNS.rieszContraction_norm_le_one
#print axioms GNS.rieszContraction_bounds
#print axioms GNS.FiniteDim.logGenerator_isHermitian
#print axioms GNS.FiniteDim.logGenerator_eigenvalues_nonneg
#print axioms GNS.FiniteDim.expSemigroup_eq_spectralPow
#print axioms GNS.FiniteDim.expSemigroup_zero
#print axioms GNS.FiniteDim.expSemigroup_add
#print axioms GNS.FiniteDim.expSemigroup_isHermitian
#print axioms GNS.FiniteDim.expSemigroup_contraction_eigenvalues
#print axioms GNS.FiniteDim.expSemigroup_strongly_continuous_zero
#print axioms GNS.InfDimLogGeneratorStatement
