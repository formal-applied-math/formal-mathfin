/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What does it cost to hold the wrong share of stocks?

A saver keeps a constant fraction `π` of the wealth in stocks and the rest in cash. For a constant
relative risk aversion `γ` Merton's rule says that the fraction should be
`π* = (m - r) / (γ σ²)`. What is lost with another one, and can clever trading win it back?

The loss is a fee. Holding `π` for good is worth exactly as much as the best of all strategies after
a fee of

`γ σ² (π - π*)² / 2`

a year has been taken from the wealth (`isGreatest_wrong_fraction`). The other strategies may trade
at any time and use the whole past, so no trading rule makes up for the fee. The fee is quadratic:
near `π*` it is small, and twice the right fraction is as bad as no stocks at all
(`fee_twice_eq_fee_zero`).

**Example.** With cash at 2%, stocks at 7% with a volatility of 20%, and `γ = 2`, the right fraction
is 62.5%. Somebody who holds only stocks pays the same as a fee of 0.5625% a year, and somebody who
holds only cash the same as a fee of 1.5625% a year (`fee_all_stock`, `fee_all_cash`,
`isGreatest_all_stock`).

## What the library supplies

* `MertonPortfolio.isGreatest_integral_utility`: the greatest expected utility over all strategies
  with a wealth that is never negative.
* `MertonPortfolio.integral_utility_fractionWealth`: the expected utility of a constant fraction.

## What it does not supply

The return and the volatility are constant and known. An error in the estimate of `m` moves `π*`,
and the fee is then the cost of that error; how large such errors are is a question of statistics.
There are no trading costs and no income besides the wealth.

## Source

R. C. Merton, *Lifetime portfolio selection under uncertainty: the continuous-time case* (1969), for
the rule. The numbers are illustrative.
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.WrongFraction

open MathFinLib MathFinLib.MertonPortfolio MathFinLib.FilteredIto.CommonNoise
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The yearly fee, as a rate, that weighs as much as holding the fraction `π` in place of the
Merton fraction. -/
def fee (r m σ γ π : ℝ) : ℝ := γ * σ ^ 2 / 2 * (π - mertonFraction r m σ γ) ^ 2

/-- **Twice the right fraction is as bad as none.** -/
theorem fee_twice_eq_fee_zero (r m σ γ : ℝ) :
    fee r m σ γ (2 * mertonFraction r m σ γ) = fee r m σ γ 0 := by
  unfold fee
  ring

/-- With cash at 2%, stocks at 7% and 20% volatility, and `γ = 2`, holding only stocks costs 0.5625%
a year. -/
theorem fee_all_stock : fee (2 / 100) (7 / 100) (1 / 5) 2 1 = 0.5625 / 100 := by
  norm_num [fee, mertonFraction]

/-- In the same example, holding only cash costs 1.5625% a year. -/
theorem fee_all_cash : fee (2 / 100) (7 / 100) (1 / 5) 2 0 = 1.5625 / 100 := by
  norm_num [fee, mertonFraction]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T t₀ : ℝ≥0} {w r m σ γ : ℝ} {U : ℝ → ℝ}

/-- The expected utilities at `T` that can be reached from the wealth `w` at `t₀`, by any
predictable strategy with a wealth that is never negative. A strategy that may end with nothing
counts only if `U 0` is at most the utility of every positive wealth. -/
def reachable (hB : IsFilteredPreBrownian B ℱ μ) (U : ℝ → ℝ) (r m σ : ℝ) (T t₀ : ℝ≥0) (w : ℝ) :
    Set ℝ :=
  {v | ∃ φ X, IsWealth hB r m σ T t₀ w φ X ∧ (∀ᵐ ω ∂μ, 0 < X T ω ∨ ∀ z > 0, U 0 ≤ U z) ∧
    Integrable (fun ω ↦ U (X T ω)) μ ∧ v = ∫ ω, U (X T ω) ∂μ}

/-- **The wrong fraction is a fee.** The expected utility of the constant fraction `π` is the
greatest that any strategy reaches from the wealth `w` after the fee has been taken for the years
from `t₀` to `T`. -/
theorem isGreatest_wrong_fraction (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hUm : Measurable U)
    (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z) (hγ : 0 < γ) (hσ : σ ≠ 0) (hw : 0 < w)
    (ht₀ : t₀ < T) (π : ℝ) :
    IsGreatest (reachable hB U r m σ T t₀ (w * Real.exp (-(fee r m σ γ π * (T - t₀)))))
      (∫ ω, U (fractionWealth r m σ t₀ w B π T ω) ∂μ) := by
  have h := isGreatest_integral_utility (r := r) (m := m) hB hBc hUm hU hγ hσ
    (mul_pos hw (Real.exp_pos (-(fee r m σ γ π * (T - t₀))))) ht₀
  have hfee : w * Real.exp (growthRate r m σ γ π * (T - t₀))
      = w * Real.exp (-(fee r m σ γ π * (T - t₀)))
        * Real.exp (growthRate r m σ γ (mertonFraction r m σ γ) * (T - t₀)) := by
    rw [mul_assoc, ← Real.exp_add, growthRate_eq hγ.ne' hσ π, fee]
    ring_nf
  rwa [(integral_utility_fractionWealth hU hB.toIsPreBrownianReal hw ht₀.le π).2, hfee]

/-- **All stocks, in the example**: worth the best strategy after a fee of 0.5625% a year. -/
theorem isGreatest_all_stock (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hw : 0 < w) (ht₀ : t₀ < T) :
    IsGreatest (reachable hB (crraUtility 2) (2 / 100) (7 / 100) (1 / 5) T t₀
        (w * Real.exp (-(0.5625 / 100 * (T - t₀)))))
      (∫ ω, crraUtility 2 (fractionWealth (2 / 100) (7 / 100) (1 / 5) t₀ w B 1 T ω) ∂μ) := by
  rw [← fee_all_stock]
  exact isGreatest_wrong_fraction hB hBc (measurable_crraUtility 2)
    (fun z hz ↦ hasDerivAt_crraUtility (by norm_num) hz.ne') two_pos (by norm_num) hw ht₀ 1

end MathFinLib.Examples.WrongFraction
