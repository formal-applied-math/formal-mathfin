/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Ten-day value at risk from one-day value at risk

A desk has a one-day 99 % value at risk and is asked for the ten-day figure. The usual answer
multiplies by `√10`. It is right when the daily losses are independent, Gaussian, with mean zero:
here with a standard deviation of `2` million. With an expected gain of `0.1` million a day the rule
overstates the ten-day figure. With independent daily losses of the heavy-tailed law
`P(L ≤ x) = 1 − x^(−1/2)`, `x ≥ 1`, it understates already over two days: the two-day value at risk
is more than twice the one-day value at risk, where the rule says `√2` times.

## Main results

* `ten_day_var`: centred Gaussian days, the rule is exact.
* `ten_day_var_lt_of_expected_gain`: Gaussian days with an expected gain, the rule overstates.
* `two_day_var_heavy_tail`: heavy-tailed days, the rule understates.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Example 9.4

## Tags

value at risk, square-root-of-time rule, heavy tails, holding period, MSC 91G70, JEL G32
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set MathFinLib
open scoped NNReal

namespace MathFinLib.Examples.TenDayValueAtRisk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma level_mem : (99 / 100 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- Independent daily losses `N(0, 4)`, in millions: the ten-day 99 % value at risk is `√10` times
the one-day value at risk. -/
theorem ten_day_var {L : ℕ → Ω → ℝ} (hL : ∀ i, HasLaw (L i) (gaussianReal 0 4) P)
    (hind : iIndepFun L P) :
    valueAtRisk (fun ω ↦ ∑ i ∈ Finset.range 10, L i ω) P (99 / 100)
      = √10 * valueAtRisk (L 0) P (99 / 100) := by
  rw [valueAtRisk_sum_range_of_hasLaw_gaussianReal hL hind 10 level_mem,
    valueAtRisk_of_hasLaw_gaussianReal (hL 0) level_mem, gaussianVaR]
  push_cast
  ring

/-- Independent daily losses `N(−1/10, 4)`, an expected gain of `0.1` million a day: the ten-day
value at risk is below `√10` times the one-day value at risk. -/
theorem ten_day_var_lt_of_expected_gain {L : ℕ → Ω → ℝ}
    (hL : ∀ i, HasLaw (L i) (gaussianReal (-(1 / 10)) 4) P) (hind : iIndepFun L P) :
    valueAtRisk (fun ω ↦ ∑ i ∈ Finset.range 10, L i ω) P (99 / 100)
      < √10 * valueAtRisk (L 0) P (99 / 100) := by
  rw [valueAtRisk_sum_range_of_hasLaw_gaussianReal hL hind 10 level_mem,
    valueAtRisk_of_hasLaw_gaussianReal (hL 0) level_mem, gaussianVaR]
  have h : √(10 : ℝ) < 10 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  push_cast
  linarith

/-- Independent daily losses with `P(L ≤ x) = 1 − x^(−1/2)` for `x ≥ 1`: the two-day 99 % value at
risk exceeds twice the one-day value at risk, and so `√2` times it. -/
theorem two_day_var_heavy_tail {L₁ L₂ : Ω → ℝ}
    (h₁ : HasLaw L₁ (paretoMeasure 1 (1 / 2)) P) (h₂ : HasLaw L₂ (paretoMeasure 1 (1 / 2)) P)
    (hind : IndepFun L₁ L₂ P) :
    √2 * valueAtRisk L₁ P (99 / 100) < 2 * valueAtRisk L₁ P (99 / 100) ∧
      2 * valueAtRisk L₁ P (99 / 100) < valueAtRisk (fun ω ↦ L₁ ω + L₂ ω) P (99 / 100) := by
  have hV (L : Ω → ℝ) (h : HasLaw L (paretoMeasure 1 (1 / 2)) P) :
      valueAtRisk L P (99 / 100) = 10000 := by
    rw [valueAtRisk_eq_quantile h,
      quantile_paretoMeasure (r := 1 / 2) one_pos (by norm_num) level_mem, one_mul,
      show -(1 / 2 : ℝ)⁻¹ = -2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  have h := valueAtRisk_add_gt_of_paretoHalf h₁ h₂ hind level_mem
  rw [hV L₁ h₁, hV L₂ h₂] at h
  rw [hV L₁ h₁]
  have hs : √(2 : ℝ) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  constructor <;> linarith

end MathFinLib.Examples.TenDayValueAtRisk
