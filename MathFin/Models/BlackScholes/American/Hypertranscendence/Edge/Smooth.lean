/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Data
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smoothing a signal with a `C²` Fourier transform

If `g` is integrable and its Fourier transform is `C²`, then convolving `g` with the Fourier
transform of a smooth compactly supported `χ` gives a function that is `o(t^(-3/2))`: after
multiplication by `(1 + t⁺)^(3/2)` it tends to `0` as `t → ∞`. Such a remainder therefore
contributes no leading term at the three-halves power scale.

## Main results

* `edge_smooth`: `(1 + t⁺)^(3/2) ∫ g (t - u) 𝓕χ u du → 0` as `t → ∞`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Tauberian theorem, Fourier transform, smoothing, American put, MSC 44A10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Filter MeasureTheory
open scoped Topology FourierTransform RealInnerProductSpace ContDiff

private theorem edge_reflect_fourier (g : ℝ → ℂ) (t y : ℝ) :
    𝓕 (fun u => g (t - u)) y =
      Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * 𝓕 g (-y) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul, ← integral_sub_left_eq_self _ volume t]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [sub_sub_cancel, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem edge_convolution_fourier {g χ : ℝ → ℂ} (hg : Integrable g)
    (hχ : Integrable χ) (t : ℝ) :
    (∫ u : ℝ, g (t-u) * (𝓕 χ) u) = 𝓕 (fun y => 𝓕 g (-y) * χ y) t := by
  have hf : (∫ u : ℝ, 𝓕 χ u • g (t-u)) =
      ∫ y : ℝ, χ y • 𝓕 (fun u => g (t-u)) y := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hχ (hg.comp_sub_left t)
  calc
    _ = ∫ u : ℝ, 𝓕 χ u • g (t-u) := by
      simp only [smul_eq_mul, mul_comm]
    _ = _ := by
      rw [hf, Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [edge_reflect_fourier, smul_eq_mul]
      ring

private theorem edge_weight_quotient :
    Tendsto (fun t : ℝ => edgeWeight t / t ^ 2) atTop (𝓝 0) := by
  have h := (rayWeight_ratio (3/2) 1).mul
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  unfold edgeWeight rayWeight
  rw [max_eq_left (sub_nonneg.mpr ht.le), show 1+(t-1) = t by ring,
    show -(1/2 : ℝ) = 3/2 - ((2:ℕ) : ℝ) by norm_num,
    Real.rpow_sub ht0, Real.rpow_natCast]
  have hn := (Real.rpow_pos_of_pos ht0 (3/2 : ℝ)).ne'
  field_simp

/-- If `g` is integrable with `C²` Fourier transform and `χ` is smooth with compact support, the
convolution of `g` with `𝓕 χ`, multiplied by `(1 + t⁺)^(3/2)`, tends to `0` as `t → ∞`. -/
theorem edge_smooth {g χ : ℝ → ℂ} (hg : Integrable g) (hc : ContDiff ℝ 2 (𝓕 g))
    (hs : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ) :
    Tendsto (fun t : ℝ => (edgeWeight t : ℂ) * ∫ u : ℝ, g (t-u) * (𝓕 χ) u)
      atTop (𝓝 0) := by
  let f := fun y : ℝ => 𝓕 g (-y) * χ y
  have hf : ContDiff ℝ 2 f :=
    (hc.comp (show ContDiff ℝ 2 (fun y : ℝ => -y) by fun_prop)).mul
      (hd.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  have hsf : HasCompactSupport f := hs.mul_left (f := fun y => 𝓕 g (-y))
  have hd1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hsf
  have hi1 : Integrable (deriv f) :=
    hd1.continuous.integrable_of_hasCompactSupport hsf.deriv
  have hi2 : Integrable (deriv (deriv f)) :=
    hd1.continuous_deriv_one.integrable_of_hasCompactSupport hsf.deriv.deriv
  have ht : Tendsto (𝓕 (deriv (deriv f))) atTop (𝓝 0) :=
    (Real.zero_at_infty_fourier _).mono_left atTop_le_cocompact
  rw [Real.fourier_deriv hi1 (hd1.differentiable one_ne_zero) hi2,
    Real.fourier_deriv hi (hf.differentiable (by norm_num)) hi1] at ht
  let a : ℂ := 2 * Real.pi * Complex.I
  have ha : a ≠ 0 := by
    unfold a
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h := edge_weight_quotient.ofReal.mul (ht.div_const (a ^ 2))
  rw [Complex.ofReal_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht0
  rw [edge_convolution_fourier hg (hd.continuous.integrable_of_hasCompactSupport hs)]
  simp only [Complex.ofReal_div, Complex.ofReal_pow, smul_eq_mul]
  change ↑(edgeWeight t) / (t:ℂ)^2 * (a * t * (a * t * 𝓕 f t) / a^2) =
    ↑(edgeWeight t) * 𝓕 f t
  have htne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  field_simp

end MathFin.BlackScholes.AmericanPut.Hyper
