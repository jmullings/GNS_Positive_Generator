module

public import GNSGenerator.Definitions
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
