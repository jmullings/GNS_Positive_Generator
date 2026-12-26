module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.UniformField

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
