/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import MathFinLib.Probability.Fourier.SmoothedPutInversion

/-!
# A Fourier bound for put-price differences

Write the normalized put payoff as an exponential integral of indicators. At log strike
`log (K / S)`, the difference of expected payoffs is a smoothed CDF difference.
Fourier inversion bounds its absolute value by the characteristic-function discrepancy,
with the strike as the only price-dependent factor.

## Main results

* `integral_normalized_put_eq_cdf` writes the normalized put expectation as a weighted CDF integral.
* `abs_integral_normalized_put_sub_le_spectrum` bounds the normalized put gap by the spectrum.
* `abs_integral_put_sub_le_spectrum` restores the strike factor in the put expectation bound.

## References

* [P. Carr and D. Madan, *Option valuation using the fast Fourier transform*][CarrMadan1999],
  for option pricing from a log-return characteristic function.
* [W. Rudin, *Real and Complex Analysis*][Rudin1987], Chapter 9, on Fourier inversion.

## Tags

European put options, characteristic functions, Fourier inversion, MSC 91G20, MSC 60E10, JEL G13
-/

@[expose] public section

namespace CDFIndicatorTransform

open MeasureTheory ProbabilityTheory Set

/-- The normalized put expectation equals the exponentially weighted integral of its closed
CDF. The identity holds for atomic laws and uses the same endpoint convention as the
characteristic-function estimate. -/
theorem integral_normalized_put_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℝ) :
    (∫ x : ℝ, max (1 - Real.exp (x - L)) 0 ∂μ) =
      ∫ y : ℝ in Iic L, cdf μ y * Real.exp (y - L) := by
  let weight := fun y : ℝ ↦ Real.exp (y - L)
  let f (x y : ℝ) := if x ≤ y then weight y else 0
  have hweight : IntegrableOn weight (Iic L) := by
    change Integrable _ (volume.restrict (Iic L))
    simpa only [weight, Real.exp_sub, div_eq_mul_inv] using
      (integrableOn_exp_Iic L).mul_const (Real.exp L)⁻¹
  have hw : Measurable weight := by
    dsimp [weight]
    fun_prop
  have hmeas : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (hw.comp measurable_snd) measurable_const
  have hprod : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Iic L))) :=
    (hweight.comp_snd μ).mono hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        change ‖(if p.1 ≤ p.2 then weight p.2 else 0)‖ ≤ ‖weight p.2‖
        split_ifs <;> simp)
  have hleft (x : ℝ) :
      (∫ y : ℝ in Iic L, f x y) = max (1 - Real.exp (x - L)) 0 := by
    change (∫ y : ℝ in Iic L, (Ici x).indicator weight y) = _
    rw [setIntegral_indicator measurableSet_Ici, Iic_inter_Ici]
    by_cases hx : x ≤ L
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
      simp_rw [weight, Real.exp_sub, div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, integral_exp, max_eq_left]
      · field_simp [Real.exp_ne_zero]
      · rw [sub_nonneg, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).2 (Real.exp_le_exp.mpr hx)
    · rw [Icc_eq_empty hx, setIntegral_empty, max_eq_right]
      exact sub_nonpos.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr (le_of_not_ge hx)))
  have hright (y : ℝ) :
      (∫ x : ℝ, f x y ∂μ) = cdf μ y * weight y := by
    change (∫ x : ℝ, (Iic y).indicator (fun _ ↦ weight y) x ∂μ) = _
    rw [integral_indicator_const _ measurableSet_Iic, cdf_eq_real, smul_eq_mul]
  calc
    _ = ∫ x : ℝ, ∫ y : ℝ in Iic L, f x y ∂volume ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hleft x).symm)
    _ = ∫ y : ℝ in Iic L, ∫ x : ℝ, f x y ∂μ := integral_integral_swap hprod
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hright)

/-- The CDF of a real measure is integrable on the lower half-line when
weighted by the exponential relative to its upper endpoint. -/
theorem integrableOn_weighted_cdf (μ : Measure ℝ) (L : ℝ) :
    IntegrableOn (fun y : ℝ ↦ cdf μ y * Real.exp (y - L)) (Iic L) := by
  have he : Measurable (fun y : ℝ ↦ Real.exp (y - L)) := by fun_prop
  have hweight : IntegrableOn (fun y : ℝ ↦ Real.exp (y - L)) (Iic L) := by
    change Integrable _ (volume.restrict (Iic L))
    simpa only [Real.exp_sub, div_eq_mul_inv] using
      (integrableOn_exp_Iic L).mul_const (Real.exp L)⁻¹
  refine Integrable.mono hweight
    ((monotone_cdf μ).measurable.mul he).aestronglyMeasurable ?_
  filter_upwards [] with y
  rw [norm_mul, Real.norm_of_nonneg (cdf_nonneg μ y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cdf_le_one μ y)

/-- The normalized European put expectation is bounded by the positive-frequency
characteristic-function integral for the two underlying log-return laws. -/
theorem abs_integral_normalized_put_sub_le_spectrum (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν) (L : ℝ) :
    |(∫ x : ℝ, max (1 - Real.exp (x - L)) 0 ∂μ) -
      (∫ x : ℝ, max (1 - Real.exp (x - L)) 0 ∂ν)| ≤ Real.pi⁻¹ *
        ∫ t : ℝ in Ioi 0, ‖charFun μ t - charFun ν t‖ / (t * Real.sqrt (1 + t ^ 2)) := by
  rw [integral_normalized_put_eq_cdf μ, integral_normalized_put_eq_cdf ν,
    ← integral_sub (integrableOn_weighted_cdf μ L) (integrableOn_weighted_cdf ν L)]
  simp only [← sub_mul]
  exact abs_integral_cdf_sub_le_integral_Ioi μ ν hμ hν L

/-- A put expectation difference for positive strike and spot is bounded by the
positive-frequency characteristic-function discrepancy times the strike. -/
theorem abs_integral_put_sub_le_spectrum (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun x : ℝ ↦ x) ν)
    {S K : ℝ} (hS : 0 < S) (hK : 0 < K) :
    |(∫ x : ℝ, max (K - S * Real.exp x) 0 ∂μ) -
      (∫ x : ℝ, max (K - S * Real.exp x) 0 ∂ν)| ≤ K * (Real.pi⁻¹ *
        ∫ t : ℝ in Ioi 0, ‖charFun μ t - charFun ν t‖ / (t * Real.sqrt (1 + t ^ 2))) := by
  let L := Real.log (K / S)
  have hpayoff (x : ℝ) :
      max (K - S * Real.exp x) 0 = K * max (1 - Real.exp (x - L)) 0 := by
    rw [mul_max_of_nonneg _ _ hK.le, mul_zero, Real.exp_sub,
      Real.exp_log (div_pos hK hS)]
    congr 1
    field_simp [hS.ne', hK.ne']
  simp_rw [hpayoff, integral_const_mul]
  rw [← mul_sub, abs_mul, abs_of_pos hK]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_normalized_put_sub_le_spectrum μ ν hμ hν L) hK.le

end CDFIndicatorTransform
