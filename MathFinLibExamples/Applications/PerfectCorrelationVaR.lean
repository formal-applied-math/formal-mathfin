/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Two desks on one risk factor: value at risk adds up

Two desks have jointly Gaussian losses with standard deviations `3` and `4` million. How much
diversification may the group claim? None when the correlation is one, that is, when the covariance
is `12`: the value at risk of the sum is the sum of the two, at every level `α`. For losses of mean
zero both are `7 Φ⁻¹(α)`; when these are uncorrelated the value at risk of the sum is `5 Φ⁻¹(α)`.

## Main results

* `var_adds_up`: at correlation one the value at risk of the sum is the sum of the two.
* `var_sum_of_mean_zero`: for losses of mean zero it is then `7 Φ⁻¹(α)`.
* `var_uncorrelated`: at correlation zero it is `5 Φ⁻¹(α)`.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Ch 2.3

## Tags

value at risk, comonotonicity, correlation, diversification, MSC 91G70, JEL G32
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set MathFinLib

namespace MathFinLib.Examples.PerfectCorrelationVaR

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ} {α : ℝ}

private lemma sqrt_nine : √(9 : ℝ) = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_sixteen : √(16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Standard deviations `3` and `4` and correlation one: the value at risk of the sum is the sum of
the values at risk. -/
theorem var_adds_up (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hX : Var[X; P] = 9)
    (hY : Var[Y; P] = 16) (hcov : cov[X, Y; P] = 12) (hα : α ∈ Ioo (0 : ℝ) 1) :
    valueAtRisk (fun ω ↦ X ω + Y ω) P α = valueAtRisk X P α + valueAtRisk Y P α := by
  refine valueAtRisk_add_of_covariance_eq h ?_ hα
  rw [hcov, hX, hY, sqrt_nine, sqrt_sixteen]
  norm_num

/-- If moreover both losses have mean zero, the value at risk of the sum is `7 Φ⁻¹(α)`. -/
theorem var_sum_of_mean_zero (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0) (hX : Var[X; P] = 9) (hY : Var[Y; P] = 16)
    (hcov : cov[X, Y; P] = 12) (hα : α ∈ Ioo (0 : ℝ) 1) :
    valueAtRisk (fun ω ↦ X ω + Y ω) P α = 7 * PhiInv α := by
  rw [var_adds_up h hX hY hcov hα, valueAtRisk_of_hasGaussianLaw h.fst hα,
    valueAtRisk_of_hasGaussianLaw h.snd hα, hmX, hmY, hX, hY, sqrt_nine, sqrt_sixteen]
  ring

/-- The same two desks with uncorrelated losses of mean zero: the value at risk of the sum is
`5 Φ⁻¹(α)`. -/
theorem var_uncorrelated (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hmX : ∫ ω, X ω ∂P = 0)
    (hmY : ∫ ω, Y ω ∂P = 0) (hX : Var[X; P] = 9) (hY : Var[Y; P] = 16) (hcov : cov[X, Y; P] = 0)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    valueAtRisk (fun ω ↦ X ω + Y ω) P α = 5 * PhiInv α := by
  have := h.isProbabilityMeasure
  have hvar : Var[fun ω ↦ X ω + Y ω; P] = 25 := by
    have h1 : Var[fun ω ↦ X ω + Y ω; P] = Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P] :=
      variance_add h.fst.memLp_two h.snd.memLp_two
    rw [h1, hX, hcov, hY]
    norm_num
  have h5 : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [valueAtRisk_of_hasGaussianLaw h.fun_add hα, integral_add h.fst.integrable h.snd.integrable,
    hmX, hmY, hvar, h5, add_zero, zero_add]

end MathFinLib.Examples.PerfectCorrelationVaR
