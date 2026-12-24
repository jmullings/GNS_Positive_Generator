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
#print axioms GNS.exp_one_ge_two
#print axioms GNS.exp_two_ge_four
#print axioms GNS.one_sub_exp_neg_le
#print axioms GNS.bound_lam_log
#print axioms GNS.bound_rpow_sub
#print axioms GNS.conj_nonneg_iff
#print axioms GNS.re_inner_self
#print axioms GNS.isPositive_of
#print axioms GNS.one_sub_isPositive
#print axioms GNS.spectrum_one_sub_mem
#print axioms GNS.spectrum_subset_Icc_of_positive

/-! Gate 3.5-D2 (`GNSGenerator.InfDimLogGeneratorDraft`), assembled by
`GNS.inf_dim_log_generator` (the canonical name; `GNS.inf_dim_log_generator_draft`
is kept as the same-term alias). A successful `lake build` alone does not
establish the theorem: this block exposes transitive dependencies and confirms
the absence of `sorryAx` and custom axioms. -/

#print axioms GNS.cfc_rpow_one_eq
#print axioms GNS.cfc_rpow_zero_eq
#print axioms GNS.rpow_add_of_nonneg
#print axioms GNS.continuousOn_rpow_spectrum
#print axioms GNS.cfc_rpow_add_bounded
#print axioms GNS.cfc_rpow_isSelfAdjoint
#print axioms GNS.cfc_rpow_norm_le_one
#print axioms GNS.cfc_rpow_comp_self
#print axioms GNS.range_closure_eq_top_of_selfAdjoint_injective
#print axioms GNS.dense_range_of_selfAdjoint_injective
#print axioms GNS.norm_sub_cfc_rpow_one_add_le
#print axioms GNS.cfc_rpow_strongly_continuous_zero
#print axioms GNS.continuous_logNumerator
#print axioms GNS.rangeEquiv
#print axioms GNS.rangeLogGenerator
#print axioms GNS.rangeLogGenerator_apply
#print axioms GNS.logNumerator_commutes
#print axioms GNS.rangeLogGenerator_nonneg
#print axioms GNS.rangeLogGenerator_symmetric
#print axioms GNS.exp_neg_le_quadratic
#print axioms GNS.mul_log_sq_le
#print axioms GNS.rpow_log_uniform_remainder
#print axioms GNS.cfc_rpow_mul_right_derivative
#print axioms GNS.cfc_rpow_generator_right_derivative
#print axioms GNS.inf_dim_log_generator
#print axioms GNS.inf_dim_log_generator_draft
