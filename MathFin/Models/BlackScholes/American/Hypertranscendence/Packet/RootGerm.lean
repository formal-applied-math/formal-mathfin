/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Subtract

/-!
# Rotating the square-root edge and removing two explicit Fourier models

An analytic germ in a square root, with nonzero derivative, differs from two explicit Fourier
transforms `𝓕 edgeModel`, `𝓕 edgeModel₂` by a function that is `C²` near the origin.

## Main results

* `root_germ`: for `H` analytic at `0` with `H' 0 ≠ 0`, there are `a ≠ 0` and `d` such that
  `H (√(-x)) - a 𝓕 edgeModel x - d 𝓕 edgeModel₂ x` is `C²` at `0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

square-root singularity, Fourier transform, analytic germ,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter MeasureTheory Set CauchyWindow
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

private def rotation := Complex.I / ((2:ℂ) * Real.pi)

private theorem rotation_ne : rotation ≠ 0 :=
  div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- The principal root is taken from the upper side of the negative real axis.
For positive x the sum of arguments is exactly π, not −π. -/
private theorem root_rotate (x : ℝ) :
    Complex.sqrt (-(x:ℂ)) = Complex.sqrt rotation * Complex.sqrt (edgeFreq x) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hr : rotation = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [rotation, div_eq_inv_mul]
    push_cast
    rfl
  have harg : Complex.arg rotation = Real.pi / 2 := by
    rw [Complex.arg_eq_pi_div_two_iff, hr]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, sub_zero, Complex.mul_im, mul_one, add_zero]
    exact ⟨trivial, inv_pos.mpr hp⟩
  have hmul : rotation * edgeFreq x = -(x:ℂ) := by
    have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold edgeFreq rotation
    field_simp
    ring_nf
    simp
  have hreal : (edgeFreq x).re = 0 := by simp [edgeFreq]
  have h₁ := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hreal.ge)
  have h₂ := Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl hreal.ge)
  rw [← hmul]
  by_cases hz : edgeFreq x = 0
  · simp [hz]
  have hlog := (Complex.log_mul_eq_add_log_iff rotation_ne hz).mpr
    (by constructor <;> linarith [Real.pi_pos])
  simp only [Complex.sqrt, Complex.cpow_def_of_ne_zero (mul_ne_zero rotation_ne hz),
    Complex.cpow_def_of_ne_zero rotation_ne, Complex.cpow_def_of_ne_zero hz, hlog,
    add_mul, Complex.exp_add]

/-- A simple analytic germ in the square root differs from two explicit
Fourier transforms by a function twice differentiable near the origin. -/
theorem root_germ {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (hd : deriv H 0 ≠ 0) :
    ∃ a d : ℂ, a ≠ 0 ∧ ContDiffAt ℝ 2 (fun x : ℝ =>
      H (Complex.sqrt (-(x:ℂ))) - a * 𝓕 edgeModel x - d * 𝓕 edgeModel₂ x) 0 := by
  let c := Complex.sqrt rotation
  have hcn : c ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl rotation_ne)
  let S := fun w => H (c*w)
  have hH' : AnalyticAt ℂ H (c*0) := by simpa using hH
  have hS : AnalyticAt ℂ S 0 := hH'.comp (analyticAt_const.mul analyticAt_id)
  have hdS : deriv S 0 ≠ 0 := by
    have hs := hH'.differentiableAt.hasDerivAt.comp (0:ℂ) ((hasDerivAt_id' 0).const_mul c)
    change deriv (H ∘ fun z => c*z) 0 ≠ 0
    rw [hs.deriv, mul_zero, mul_one]
    exact mul_ne_zero hd hcn
  obtain ⟨A,B,hA,hB,⟨_,h₁,_⟩,_,h₂,_⟩ := edge_models_fourier
  obtain ⟨b,e,hb,hc⟩ := edge_root_cancel hS
  subst b
  let a := edgeCoefficient S
  let d : ℂ := e / ((4:ℂ)/3 * Real.sqrt Real.pi)
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha : a * (2 * Real.sqrt Real.pi) = -deriv S 0 := div_mul_cancel₀ _ (by positivity)
  have hd' : d * ((4:ℂ)/3 * Real.sqrt Real.pi) = e := div_mul_cancel₀ _ (by positivity)
  refine ⟨a,d,div_ne_zero (neg_ne_zero.mpr hdS) (by positivity),?_⟩
  have hf : ContDiffAt ℝ 2 edgeFreq 0 := by
    have ho : ContDiffAt ℝ 2 (fun y : ℝ => (y : ℂ)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt
    exact (contDiffAt_const.mul ho).mul contDiffAt_const
  have hA' : ContDiffAt ℝ 2 (fun y => a * A (edgeFreq y)) 0 :=
    contDiffAt_const.mul (((hA _ trivial).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ hf)
  have hB' : ContDiffAt ℝ 2 (fun y => d * B (edgeFreq y)) 0 :=
    contDiffAt_const.mul (((hB _ trivial).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ hf)
  apply ((hc.sub hA').sub hB').congr_of_eventuallyEq
  filter_upwards [h₁,h₂] with u hu₁ hu₂
  have hs : Complex.sqrt (edgeFreq u) ^ 2 = edgeFreq u := by
    simp only [Complex.sqrt, Complex.cpow_ofNat_inv_pow]
  rw [root_rotate,hu₁,hu₂,hs]
  dsimp only [S,c]
  linear_combination (Complex.sqrt (edgeFreq u)) * ha - (Complex.sqrt (edgeFreq u))^3 * hd'

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
