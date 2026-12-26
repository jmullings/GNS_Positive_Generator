module

public import GNSGenerator.Definitions
public import Mathlib.Analysis.InnerProductSpace.Basic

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
