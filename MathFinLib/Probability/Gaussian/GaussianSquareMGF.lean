/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic

/-!
# The moment-generating function of a squared Gaussian

For `X ~ N(m, v)` and `2 v t < 1`, `E[e^{t X²}] = e^{t m² / (1 − 2vt)} / √(1 − 2vt)`: completing the
square turns the integrand times the density into a multiple of a Gaussian density.

## Main results

* `mgf_sq_gaussianReal`: the identity above.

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

end MathFinLib
