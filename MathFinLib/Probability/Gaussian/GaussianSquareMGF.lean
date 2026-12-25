/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic

/-!
# The moment-generating function of a squared Gaussian

For `X ~ N(m, v)` and `2 v t < 1`, `E[e^{t X²}] = e^{t m² / (1 − 2vt)} / √(1 − 2vt)`: completing the
square turns the integrand times the density into a multiple of a Gaussian density. The mean is
finite only for `2 v t < 1`.

## Main results

* `mgf_sq_gaussianReal`: the identity above.
* `integrable_exp_mul_sq_gaussianReal_iff`: `e^{t X²}` is integrable if and only if `2 v t < 1`.

## References

* [N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions,
  Vol.~2*][JohnsonKotzBalakrishnan1995], ch. 29

## Tags

squared normal, quadratic exponential moment, chi-squared, MSC 60E10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- **The moment-generating function of a squared Gaussian**: for `2 v t < 1`,
`∫ e^{t x²} dN(m, v) = e^{t m² / (1 − 2vt)} / √(1 − 2vt)`. At `v = 0` both sides are `e^{t m²}`. -/
theorem mgf_sq_gaussianReal (m : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 2 * v * t < 1) :
    mgf (fun x ↦ x ^ 2) (gaussianReal m v) t
      = exp (t * m ^ 2 / (1 - 2 * v * t)) / √(1 - 2 * v * t) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [mgf, gaussianReal_zero_var]
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hq : 0 < 1 - 2 * v * t := by linarith
  have hsq (x : ℝ) : gaussianPDFReal m v x • exp (t * x ^ 2)
      = (√(2 * π * v))⁻¹ * exp (t * m ^ 2 / (1 - 2 * v * t))
        * exp (-((1 - 2 * v * t) / (2 * v)) * (x - m / (1 - 2 * v * t)) ^ 2) := by
    simp only [gaussianPDFReal, smul_eq_mul, mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring
  rw [mgf, integral_gaussianReal_eq_integral_smul hv]
  simp only [hsq]
  rw [integral_const_mul,
    integral_sub_right_eq_self fun x ↦ exp (-((1 - 2 * v * t) / (2 * v)) * x ^ 2),
    integral_gaussian, div_div_eq_mul_div, show π * (2 * v) = 2 * π * v by ring,
    sqrt_div (by positivity)]
  field_simp

/-- **The exponential moments of a squared Gaussian**: for `X ~ N(m, v)` the variable `e^{t X²}` is
integrable if and only if `2 v t < 1`. -/
theorem integrable_exp_mul_sq_gaussianReal_iff (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x ↦ exp (t * x ^ 2)) (gaussianReal m v) ↔ 2 * v * t < 1 := by
  refine ⟨fun h ↦ ?_, fun ht ↦ .of_integral_ne_zero ?_⟩
  · by_contra! ht
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at ht
    have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    -- a multiple of the integrand times the density is at least `e^{m x / v}`
    have key (x : ℝ) : exp (m * x / v) ≤ √(2 * π * v) * exp (m ^ 2 / (2 * v))
        * (gaussianPDFReal m v x * exp (t * x ^ 2)) := by
      have h1 : 0 < √(2 * π * v) := sqrt_pos.2 (mul_pos two_pi_pos hv')
      have h2 : √(2 * π * v) * exp (m ^ 2 / (2 * v)) * (gaussianPDFReal m v x * exp (t * x ^ 2))
          = exp (m * x / v + (2 * v * t - 1) / (2 * v) * x ^ 2) := by
        rw [gaussianPDFReal, show m * x / v + (2 * v * t - 1) / (2 * v) * x ^ 2
          = m ^ 2 / (2 * v) + -(x - m) ^ 2 / (2 * v) + t * x ^ 2 by field_simp; ring,
          exp_add, exp_add]
        field_simp
      rw [h2, exp_le_exp]
      exact le_add_of_nonneg_right
        (mul_nonneg (div_nonneg (sub_nonneg.2 ht) (by positivity)) (sq_nonneg x))
    rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
    simp only [toReal_gaussianPDF, smul_eq_mul] at h
    -- so the sum of its values at `x` and `-x` is bounded below, which the length does not allow
    have h1 : Integrable fun x : ℝ ↦ exp (-0 * x ^ 2) := by
      refine ((h.add h.comp_neg).const_mul (√(2 * π * v) * exp (m ^ 2 / (2 * v)))).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
      have h2 := add_le_add (key x) (key (-x))
      rw [← mul_add] at h2
      refine le_trans ?_ h2
      rw [mul_neg, neg_div, neg_zero, zero_mul, exp_zero, norm_one]
      linarith [add_one_le_exp (m * x / v), add_one_le_exp (-(m * x / v))]
    exact lt_irrefl _ (integrable_exp_neg_mul_sq_iff.1 h1)
  · have h1 := mgf_sq_gaussianReal m v ht
    rw [mgf] at h1
    rw [h1]
    have : 0 < 1 - 2 * v * t := by linarith
    positivity

end MathFinLib
