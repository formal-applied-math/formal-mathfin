/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF

/-!
# Fourier inversion for exponentially smoothed CDF differences

For two laws with finite first moments, the difference of their CDFs is integrable and its
Fourier transform is given by the difference of their characteristic functions. Convolution
with the one-sided exponential kernel gives a continuous function. Inverting its transform
and using conjugate symmetry yields a bound by an integral over positive frequencies.

## Main definitions

* `putKernel` is the one-sided exponential density used to smooth the CDF.
* `smoothedPutDifference` convolves the CDF difference with the one-sided exponential density.
* `smoothedPutSpectrum` gives the angular-frequency transform of the smoothed CDF difference.

## Main results

* `integral_closed_steps` reduces a difference of two step integrals to an oriented interval.
* `centered_cdf_exp` integrates the exponential against the difference of two closed steps.
* `centered_cdf_zero` evaluates the centered step integral at zero frequency.
* `exponential_payoff_kernel` computes the multiplier of the one-sided exponential kernel.
* `cdf_difference_transform` transforms a CDF difference at nonzero imaginary frequency.
* `integrable_cdf_difference` gives absolute integrability under finite first moments.
* `cdf_difference_charFun` expresses the CDF transform using the two characteristic functions.
* `smoothedPutDifference_eq_integral` expresses the convolution as an integral below the log strike.
* `fourier_smoothedPutDifference` identifies the Fourier transform away from zero.
* `integrable_smoothedPutDifference` gives integrability after exponential smoothing.
* `norm_smoothedPutDifference_le_integral` bounds the smoothed difference by the spectral L¹ norm.
* `norm_smoothedPutSpectrum` computes the spectral norm from the characteristic-function difference.
* `integrable_smoothedPutSpectrum` gives integrability of the multiplier under finite first moments.
* `norm_smoothedPutDifference_le_integral_Ioi` uses symmetry to integrate over positive frequencies.
* `abs_integral_cdf_sub_le_integral_Ioi` bounds the weighted CDF integral by the spectral error.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §26, on characteristic functions.
* [W. Rudin, *Real and Complex Analysis*][Rudin1987], Chapter 9, on Fourier inversion.

## Tags

distribution functions, characteristic functions, Fourier inversion, convolution, MSC 60E10
-/

@[expose] public section

namespace CDFIndicatorTransform

open MeasureTheory Set ProbabilityTheory Filter FourierTransform

open scoped Convolution Topology

/-- Subtracting two closed CDF steps before integration gives the oriented finite interval.
This identity also applies to kernels that have no integral on a half-line. -/
theorem integral_closed_steps (f : ℝ → ℂ) (a b : ℝ) :
    (∫ y : ℝ, (if a ≤ y then f y else 0) - (if b ≤ y then f y else 0)) = ∫ y in a..b, f y := by
  have forward {l r : ℝ} (hlr : l ≤ r) :
      (∫ y : ℝ, (if l ≤ y then f y else 0) - (if r ≤ y then f y else 0)) =
        ∫ y in l..r, f y := by
    rw [intervalIntegral.integral_of_le hlr, ← integral_Ico_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hr : r ≤ y
    · simp [hr, hlr.trans hr, Set.indicator, not_lt.mpr hr]
    · by_cases hl : l ≤ y <;> simp [hl, hr, Set.indicator, lt_of_not_ge hr]
  rcases le_total a b with hab | hba
  · exact forward hab
  · rw [intervalIntegral.integral_symm b a, ← forward hba, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with y using (neg_sub _ _).symm

/-- Amplitude-frequency integral of the centered indicator at every nonzero frequency.
The order of the two closed steps fixes the sign, including negative `x`. -/
theorem centered_cdf_exp (x : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (∫ y : ℝ, (if x ≤ y then Complex.exp (z * y) else 0) -
      (if 0 ≤ y then Complex.exp (z * y) else 0)) = (1 - Complex.exp (z * x)) / z := by
  rw [integral_closed_steps (fun y : ℝ ↦ Complex.exp (z * y)) x 0,
    integral_exp_mul_complex hz]
  simp

/-- At zero frequency the signed interval records the negative first moment of an atom. -/
theorem centered_cdf_zero (x : ℝ) :
    (∫ y : ℝ, (if x ≤ y then (1 : ℂ) else 0) - (if 0 ≤ y then 1 else 0)) = -x := by
  rw [integral_closed_steps (fun _ : ℝ ↦ (1 : ℂ)) x 0]
  simp

/-- The one-sided exponential density in the discounted put has this Fourier multiplier. -/
theorem exponential_payoff_kernel (t : ℝ) :
    (∫ y : ℝ in Ioi 0, Complex.exp (-(1 + t * Complex.I) * y)) =
      (1 + t * Complex.I)⁻¹ := by
  rw [integral_exp_mul_complex_Ioi (a := -(1 + t * Complex.I)) (by simp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private noncomputable def steps (k : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (if x ≤ y then k y else 0) - (if 0 ≤ y then k y else 0)

private theorem measurable_steps {k : ℝ → ℂ} (hk : Measurable k) :
    Measurable (Function.uncurry (steps k)) :=
  (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (hk.comp measurable_snd) measurable_const).sub
    (Measurable.ite (measurableSet_le measurable_const measurable_snd)
      (hk.comp measurable_snd) measurable_const)

private theorem norm_steps (k : ℝ → ℂ) (hk : ∀ y, ‖k y‖ = 1) (x y : ℝ) :
    ‖steps k x y‖ = (Ico (min 0 x) (max 0 x)).indicator (fun _ ↦ (1 : ℝ)) y := by
  rcases le_total 0 x with hx | hx
  · simp only [steps, min_eq_left hx, max_eq_right hx, Set.indicator, Set.mem_Ico]
    by_cases hxy : x ≤ y
    · simp [hxy, hx.trans hxy, not_lt.mpr hxy]
    · by_cases hy : 0 ≤ y <;> simp [hxy, hy, lt_of_not_ge hxy, hk]
  · simp only [steps, min_eq_right hx, max_eq_left hx, Set.indicator, Set.mem_Ico]
    by_cases hy : 0 ≤ y
    · simp [hy, hx.trans hy, not_lt.mpr hy]
    · by_cases hxy : x ≤ y <;> simp [hxy, hy, lt_of_not_ge hy, hk]

private theorem integrable_steps {μ : Measure ℝ} {k : ℝ → ℂ} (hk : Measurable k)
    (hunit : ∀ x, ‖k x‖ = 1) (hfirst : Integrable (fun x : ℝ ↦ x) μ) :
    Integrable (Function.uncurry (steps k)) (μ.prod volume) := by
  have hm := measurable_steps hk
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro x
    have hs : Measurable (steps k x) := hm.comp (measurable_const.prodMk measurable_id)
    apply (integrable_norm_iff hs.aestronglyMeasurable).mp
    change Integrable (fun y ↦ ‖steps k x y‖) volume
    simp_rw [norm_steps k hunit]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp [Real.volume_Ico]))
  · change Integrable (fun x ↦ ∫ y : ℝ, ‖steps k x y‖) μ
    simp_rw [norm_steps k hunit, integral_indicator_const (1 : ℝ) measurableSet_Ico,
      smul_eq_mul, mul_one, Real.volume_real_Ico_of_le (min_le_max (a := 0) (b := _))]
    simpa [max_sub_min_eq_abs] using hfirst.abs

private theorem integral_steps_param (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℝ → ℂ)
    (y : ℝ) :
    (∫ x, steps k x y ∂μ) = cdf μ y • k y - (if 0 ≤ y then k y else 0) := by
  have h : Integrable (fun x : ℝ ↦ if x ≤ y then k y else 0) μ :=
    (integrable_const (k y)).indicator measurableSet_Iic
  change (∫ x : ℝ, (if x ≤ y then k y else 0) - (if 0 ≤ y then k y else 0) ∂μ) = _
  rw [integral_sub h (integrable_const _)]
  change (∫ x, (Iic y).indicator (fun _ : ℝ ↦ k y) x ∂μ) - _ = _
  rw [integral_indicator_const _ measurableSet_Iic, cdf_eq_real]
  simp

/-- For a law with finite first moment, the centered CDF has an integrable
purely imaginary exponential transform, given by the centered transform of the law
divided by the frequency. -/
theorem integrable_and_integral_centered_cdf_exp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hfirst : Integrable (fun x : ℝ ↦ x) μ) {z : ℂ} (hz : z ≠ 0) (hzre : z.re = 0) :
    Integrable (fun y : ℝ ↦ cdf μ y • Complex.exp (z * y) -
      (if 0 ≤ y then Complex.exp (z * y) else 0)) ∧
    (∫ y : ℝ, cdf μ y • Complex.exp (z * y) -
      (if 0 ≤ y then Complex.exp (z * y) else 0)) =
      (1 - ∫ x : ℝ, Complex.exp (z * x) ∂μ) / z := by
  let k := fun y : ℝ ↦ Complex.exp (z * y)
  have hm : Measurable k := by dsimp [k]; fun_prop
  have hu (y : ℝ) : ‖k y‖ = 1 := by simp [k, Complex.norm_exp, Complex.mul_re, hzre]
  have hprod := integrable_steps hm hu hfirst
  have hbound : Integrable k μ := (integrable_norm_iff hm.aestronglyMeasurable).mp
    (by simpa only [hu] using (integrable_const (μ := μ) (1 : ℝ)))
  have hc (x : ℝ) : (∫ y, steps k x y) = (1 - k x) / z := centered_cdf_exp x hz
  constructor
  · change Integrable (fun y ↦ cdf μ y • k y - (if 0 ≤ y then k y else 0))
    simpa only [Function.uncurry_apply_pair, integral_steps_param] using hprod.integral_prod_right
  · change (∫ y, cdf μ y • k y - (if 0 ≤ y then k y else 0)) = (1 - ∫ x, k x ∂μ) / z
    simp_rw [← integral_steps_param μ k]
    rw [← integral_integral_swap hprod]
    simp_rw [hc]
    rw [integral_div, integral_sub (integrable_const _) hbound]
    simp

/-- At a nonzero imaginary frequency the Fourier integral of the difference of two CDFs
is the difference of the characteristic integrals in the reverse order, divided by the
imaginary frequency. Finite first moments guarantee absolute integrability of the CDF difference. -/
theorem cdf_difference_transform (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν)
    {z : ℂ} (hz : z ≠ 0) (hzre : z.re = 0) :
    (∫ y : ℝ, (cdf μ y - cdf ν y) • Complex.exp (z * y)) =
      ((∫ x : ℝ, Complex.exp (z * x) ∂ν) - ∫ x : ℝ, Complex.exp (z * x) ∂μ) / z := by
  obtain ⟨hm, he⟩ := integrable_and_integral_centered_cdf_exp μ hμ hz hzre
  obtain ⟨hn, hf⟩ := integrable_and_integral_centered_cdf_exp ν hν hz hzre
  have hsub := integral_sub hm hn
  simp only [sub_sub_sub_cancel_right, ← sub_smul] at hsub
  rw [hsub, he, hf, ← sub_div, sub_sub_sub_cancel_left]

/-- The difference of the closed CDFs of two probability laws with first moments is
Lebesgue integrable, including when the laws have atoms. -/
theorem integrable_cdf_difference (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν) :
    Integrable (fun y ↦ ((cdf μ y - cdf ν y : ℝ) : ℂ)) := by
  let k : ℝ → ℂ := fun _ ↦ 1
  have hkm : Measurable k := measurable_const
  have hku (y : ℝ) : ‖k y‖ = 1 := by simp [k]
  have hm : Integrable (fun y ↦ ∫ x, steps k x y ∂μ) :=
    (integrable_steps hkm hku hμ).integral_prod_right
  have hn : Integrable (fun y ↦ ∫ x, steps k x y ∂ν) :=
    (integrable_steps hkm hku hν).integral_prod_right
  refine (hm.sub hn).congr ?_
  filter_upwards [] with y
  change ((∫ x, steps k x y ∂μ) - ∫ x, steps k x y ∂ν) = _
  rw [integral_steps_param, integral_steps_param, sub_sub_sub_cancel_right, ← sub_smul]
  simp [k, Complex.real_smul]

/-- The angular-frequency identity stated using Mathlib's characteristic functions.
The convention in `charFun` uses a positive imaginary exponent. -/
theorem cdf_difference_charFun (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν)
    {t : ℝ} (ht : t ≠ 0) :
    (∫ y : ℝ, (cdf μ y - cdf ν y) • Complex.exp (t * y * Complex.I)) =
      (charFun ν t - charFun μ t) / (t * Complex.I) := by
  have hz : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero
  have h := cdf_difference_transform μ ν hμ hν hz (by simp)
  have phase (x : ℝ) : (t : ℂ) * Complex.I * x = t * x * Complex.I := mul_right_comm _ _ _
  simpa only [charFun_apply_real, phase] using h

/-- The one-sided exponential density used to smooth a CDF difference. -/
noncomputable def putKernel : ℝ → ℂ :=
  (Ioi 0).indicator fun u ↦ Complex.exp (-(u : ℂ))

private theorem measurable_putKernel : Measurable putKernel :=
  (by fun_prop : Measurable (fun u : ℝ ↦ Complex.exp (-(u : ℂ)))).indicator measurableSet_Ioi

private theorem norm_putKernel_le_one (u : ℝ) : ‖putKernel u‖ ≤ 1 := by
  by_cases hu : 0 < u
  · simpa [putKernel, hu, Complex.norm_exp, Real.exp_le_one_iff] using hu.le
  · simp [putKernel, hu]

private theorem integrable_putKernel : Integrable putKernel := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  simpa only [neg_one_mul] using
    (integrableOn_exp_mul_complex_Ioi (a := -1) (by norm_num) 0)

private theorem continuousAt_putKernel {u : ℝ} (hu : u ≠ 0) : ContinuousAt putKernel u := by
  rcases lt_or_gt_of_ne hu with hu | hu
  · have h : putKernel =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds hu] with x hx
      simp [putKernel, not_lt.mpr hx.le]
    exact continuousAt_const.congr_of_eventuallyEq h
  · have h : putKernel =ᶠ[𝓝 u] fun x ↦ Complex.exp (-(x : ℂ)) := by
      filter_upwards [eventually_gt_nhds hu] with x hx
      simp [putKernel, hx]
    have hc : ContinuousAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) u := by fun_prop
    exact hc.congr_of_eventuallyEq h

/-- The difference between two CDFs after convolution with the one-sided exponential density. -/
noncomputable def smoothedPutDifference (μ ν : Measure ℝ) (L : ℝ) : ℂ :=
  ∫ y, ((cdf μ y - cdf ν y : ℝ) : ℂ) * putKernel (L - y)

/-- The smoothed CDF value is the exponentially weighted integral below the log strike. -/
theorem smoothedPutDifference_eq_integral (μ ν : Measure ℝ) (L : ℝ) :
    smoothedPutDifference μ ν L =
      ∫ y : ℝ in Iio L, ((cdf μ y - cdf ν y : ℝ) : ℂ) * Complex.exp ((y : ℂ) - L) := by
  rw [smoothedPutDifference, ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y < L
  · simp [putKernel, hy, sub_pos.mpr hy, neg_sub]
  · simp [putKernel, hy, not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hy))]

private theorem continuous_smoothedPutDifference (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν) :
    Continuous (smoothedPutDifference μ ν) := by
  rw [continuous_iff_continuousAt]
  intro L
  have h := integrable_cdf_difference μ ν hμ hν
  unfold smoothedPutDifference
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun x ↦ h.aestronglyMeasurable.mul
      (measurable_putKernel.comp (measurable_id.const_sub x)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    h.norm ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_putKernel_le_one _)
  · filter_upwards [volume.ae_ne L] with y hy
    have hL : ContinuousAt (fun x : ℝ ↦ x - y) L := by fun_prop
    have hk : ContinuousAt putKernel (L - y) := continuousAt_putKernel (sub_ne_zero.mpr hy.symm)
    have hc : ContinuousAt (fun x : ℝ ↦ putKernel (x - y)) L :=
      ContinuousAt.comp' (f := fun x : ℝ ↦ x - y) (x := L) hk hL
    exact continuousAt_const.mul hc

private theorem fourier_putKernel (ξ : ℝ) :
    𝓕 putKernel ξ = (1 + (↑(2 * Real.pi * ξ) : ℂ) * Complex.I)⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← exponential_payoff_kernel]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : 0 < u
  · simp only [putKernel, mem_Ioi, hu, indicator_of_mem, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [putKernel, hu]

/-- At nonzero frequency, the Fourier transform of a difference of CDFs is
the difference of their characteristic functions at the corresponding negative
angular frequency, divided by the imaginary angular frequency. -/
theorem fourier_cdf_difference (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun y ↦ ((cdf μ y - cdf ν y : ℝ) : ℂ)) ξ =
      (charFun μ (-(2 * Real.pi * ξ)) - charFun ν (-(2 * Real.pi * ξ))) /
        ((↑(2 * Real.pi * ξ) : ℂ) * Complex.I) := by
  have ht : -(2 * Real.pi * ξ) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ)
  have hchar := cdf_difference_charFun μ ν hμ hν ht
  simp only [Complex.ofReal_neg, neg_mul, div_neg, ← neg_div, neg_sub] at hchar
  rw [Real.fourier_real_eq_integral_exp_smul, ← hchar]
  apply integral_congr_ae
  filter_upwards [] with y
  have hphase : (↑(-2 * Real.pi * y * ξ) : ℂ) * Complex.I =
      -((↑(2 * Real.pi * ξ) : ℂ) * y * Complex.I) := by
    push_cast
    ring
  rw [hphase, smul_eq_mul, Complex.real_smul, mul_comm (Complex.exp _)]

/-- The complex quotient in angular frequency that gives the Fourier transform of the
exponentially smoothed CDF difference at `ξ = t / (2 * π)`. -/
noncomputable def smoothedPutSpectrum (μ ν : Measure ℝ) (t : ℝ) : ℂ :=
  (charFun μ (-t) - charFun ν (-t)) / ((t : ℂ) * Complex.I * (1 + t * Complex.I))

private theorem smoothedPutDifference_eq_convolution (μ ν : Measure ℝ) :
    smoothedPutDifference μ ν =
      (fun y ↦ ((cdf μ y - cdf ν y : ℝ) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] putKernel :=
  rfl

/-- Fourier transform of the exponentially smoothed CDF difference away from zero. -/
theorem fourier_smoothedPutDifference (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (smoothedPutDifference μ ν) ξ = smoothedPutSpectrum μ ν (2 * Real.pi * ξ) := by
  rw [smoothedPutDifference_eq_convolution,
    Real.fourier_mul_convolution_eq (integrable_cdf_difference μ ν hμ hν) integrable_putKernel,
    fourier_cdf_difference μ ν hμ hν hξ, fourier_putKernel, smoothedPutSpectrum,
    div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]

/-- The exponentially smoothed CDF difference is integrable for probability laws
with first moments. -/
theorem integrable_smoothedPutDifference (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν) :
    Integrable (smoothedPutDifference μ ν) := by
  rw [smoothedPutDifference_eq_convolution]
  exact (integrable_cdf_difference μ ν hμ hν).integrable_convolution _ integrable_putKernel

/-- If the characteristic-function quotient is integrable, its angular-frequency L¹ norm
divided by `2π` bounds the exponentially smoothed difference at every log strike. -/
theorem norm_smoothedPutDifference_le_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν)
    (hs : Integrable (smoothedPutSpectrum μ ν)) (L : ℝ) :
    ‖smoothedPutDifference μ ν L‖ ≤
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖smoothedPutSpectrum μ ν t‖ := by
  have hη := integrable_smoothedPutDifference μ ν hμ hν
  have hpos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have heq : (𝓕 (smoothedPutDifference μ ν)) =ᵐ[volume]
      fun ξ ↦ smoothedPutSpectrum μ ν (2 * Real.pi * ξ) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with ξ hξ
    exact fourier_smoothedPutDifference μ ν hμ hν hξ
  have hf : Integrable (𝓕 (smoothedPutDifference μ ν)) :=
    (hs.comp_mul_left' hpos.ne').congr heq.symm
  calc
    ‖smoothedPutDifference μ ν L‖ =
        ‖𝓕⁻ (𝓕 (smoothedPutDifference μ ν)) L‖ := by
      rw [hη.fourierInv_fourier_eq hf (continuous_smoothedPutDifference μ ν hμ hν).continuousAt]
    _ ≤ ∫ ξ : ℝ, ‖𝓕 (smoothedPutDifference μ ν) ξ‖ := by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _
    _ = (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖smoothedPutSpectrum μ ν t‖ := by
      have hn : (fun ξ ↦ ‖𝓕 (smoothedPutDifference μ ν) ξ‖) =ᵐ[volume]
          fun ξ ↦ ‖smoothedPutSpectrum μ ν (2 * Real.pi * ξ)‖ := by
        filter_upwards [heq] with ξ hξ using congrArg norm hξ
      rw [integral_congr_ae hn,
        Measure.integral_comp_mul_left (fun t ↦ ‖smoothedPutSpectrum μ ν t‖)]
      simp

/-- At every angular frequency the spectral norm equals the characteristic-function
difference weighted by the two denominator factors. The value at zero is immaterial
for the Lebesgue integral. -/
theorem norm_smoothedPutSpectrum (μ ν : Measure ℝ) (t : ℝ) :
    ‖smoothedPutSpectrum μ ν t‖ =
      ‖charFun μ t - charFun ν t‖ / (|t| * Real.sqrt (1 + t ^ 2)) := by
  have hden : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (1 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  rw [smoothedPutSpectrum, norm_div, norm_mul, norm_mul, hden, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, charFun_neg, charFun_neg,
    ← map_sub (starRingEnd ℂ), Complex.norm_conj]

/-- The multiplier is integrable for two probability laws with first moments.
The Fourier transform is bounded near zero, and the norm of the quotient is at most
`2 / t²` away from zero. -/
theorem integrable_smoothedPutSpectrum (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν) :
    Integrable (smoothedPutSpectrum μ ν) := by
  have hη := integrable_smoothedPutDifference μ ν hμ hν
  let A := ∫ x : ℝ, ‖smoothedPutDifference μ ν x‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hscaled {t : ℝ} (ht : t ≠ 0) :
      𝓕 (smoothedPutDifference μ ν) (t / (2 * Real.pi)) = smoothedPutSpectrum μ ν t := by
    rw [fourier_smoothedPutDifference μ ν hμ hν (div_ne_zero ht hpi),
      mul_div_cancel₀ _ hpi]
  have hC : Continuous (𝓕 (smoothedPutDifference μ ν)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hη
  have hc : Continuous (fun t : ℝ ↦ t / (2 * Real.pi)) := by fun_prop
  have hm : AEStronglyMeasurable (smoothedPutSpectrum μ ν) volume :=
    (hC.comp hc).aestronglyMeasurable.congr
      (by filter_upwards [volume.ae_ne (0 : ℝ)] with t ht using hscaled ht)
  refine (integrable_inv_one_add_sq.const_mul (2 * A + 4)).mono' hm ?_
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  change ‖smoothedPutSpectrum μ ν t‖ ≤ (2 * A + 4) * (1 + t ^ 2)⁻¹
  by_cases hs : t ^ 2 ≤ 1
  · rw [← hscaled ht, ← div_eq_mul_inv]
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    change A ≤ (2 * A + 4) / (1 + t ^ 2)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hs)]
  · have hs' : 1 < t ^ 2 := lt_of_not_ge hs
    have hsqrt : |t| ≤ Real.sqrt (1 + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs t]
      exact Real.sqrt_le_sqrt (by linarith)
    have hden : t ^ 2 ≤ |t| * Real.sqrt (1 + t ^ 2) := calc
      _ = |t| * |t| := by rw [← pow_two, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)
    have hpow : 0 < t ^ 2 := zero_lt_one.trans hs'
    have hchar : ‖charFun μ t - charFun ν t‖ ≤ 2 := calc
      _ ≤ ‖charFun μ t‖ + ‖charFun ν t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t)
      _ = 2 := by norm_num
    rw [norm_smoothedPutSpectrum, ← div_eq_mul_inv]
    calc
      _ ≤ 2 / (|t| * Real.sqrt (1 + t ^ 2)) :=
        div_le_div_of_nonneg_right hchar (hpow.le.trans hden)
      _ ≤ 2 / t ^ 2 := div_le_div_of_nonneg_left zero_le_two hpow hden
      _ ≤ _ := by
        apply (div_le_div_iff₀ hpow (by positivity)).mpr
        nlinarith [mul_nonneg hA hpow.le]

/-- The positive-frequency characteristic-function integral divided by `π` bounds
the exponentially smoothed CDF difference uniformly in the log strike. -/
theorem norm_smoothedPutDifference_le_integral_Ioi (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν) (L : ℝ) :
    ‖smoothedPutDifference μ ν L‖ ≤ Real.pi⁻¹ *
      ∫ t : ℝ in Ioi 0, ‖charFun μ t - charFun ν t‖ / (t * Real.sqrt (1 + t ^ 2)) := by
  have hs := integrable_smoothedPutSpectrum μ ν hμ hν
  let F := fun t : ℝ ↦ ‖smoothedPutSpectrum μ ν t‖
  have heven (t : ℝ) : F (-t) = F t := by
    dsimp only [F]
    rw [norm_smoothedPutSpectrum, norm_smoothedPutSpectrum, charFun_neg, charFun_neg,
      ← map_sub (starRingEnd ℂ), Complex.norm_conj, abs_neg, neg_sq]
  have hhalf : (∫ t in Iic (0 : ℝ), F t) = ∫ t in Ioi 0, F t := by
    calc
      _ = ∫ t in Ioi 0, F (-t) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 F).symm
      _ = _ := by simp only [heven]
  have hsplit : (∫ t : ℝ, F t) = 2 * ∫ t : ℝ in Ioi 0, F t := by
    calc
      _ = (∫ t in Ioi 0, F t) + ∫ t in Iic 0, F t := by
        simpa only [compl_Ioi] using (integral_add_compl measurableSet_Ioi hs.norm).symm
      _ = _ := by rw [hhalf, two_mul]
  refine (norm_smoothedPutDifference_le_integral μ ν hμ hν hs L).trans_eq ?_
  change (2 * Real.pi)⁻¹ * (∫ t : ℝ, F t) = _
  calc
    _ = Real.pi⁻¹ * ∫ t : ℝ in Ioi 0, F t := by rw [hsplit, mul_inv]; ring
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [F]
      rw [norm_smoothedPutSpectrum, abs_of_pos ht]

/-- For two probability laws with finite first moments, the absolute real weighted CDF
difference is bounded by the positive-frequency characteristic-function discrepancy. -/
theorem abs_integral_cdf_sub_le_integral_Ioi (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν) (L : ℝ) :
    |∫ y : ℝ in Iic L, (cdf μ y - cdf ν y) * Real.exp (y - L)| ≤ Real.pi⁻¹ *
      ∫ t : ℝ in Ioi 0, ‖charFun μ t - charFun ν t‖ / (t * Real.sqrt (1 + t ^ 2)) := by
  have η : smoothedPutDifference μ ν L =
      ((∫ y : ℝ in Iic L, (cdf μ y - cdf ν y) * Real.exp (y - L) : ℝ) : ℂ) := by
    rw [smoothedPutDifference_eq_integral, integral_Iic_eq_integral_Iio]
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  simpa only [η, Complex.norm_real, Real.norm_eq_abs] using
    norm_smoothedPutDifference_le_integral_Ioi μ ν hμ hν L

end CDFIndicatorTransform
