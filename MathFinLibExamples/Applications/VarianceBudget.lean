/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A variance budget bounds the risk of a large loss

The delta of a digital option is unbounded near expiry when the price is near the strike. A desk
limits such a holding `K` by a budget: the variance it takes up to the horizon `T`, the integral of
`K²` against the bracket of the price, must stay below `δ`. What does the budget say about losses?

Under the pricing law the probability of a loss of `ε` or more at some time up to `T` is at most
`δ / ε²`. With a budget of 1 and a loss of 10, in the same currency, this is one percent. The
holding need not be bounded or locally bounded. A holding whose variance is finite up to every
horizon is integrable (`IsLocalBracket.isVectorIntegrable_iff`); here the gain `Y` is given.

The bound is of Chebyshev's type and far from sharp. It holds under the pricing law, for one asset
whose discounted price has continuous paths.

## Main results

* `measure_loss_le`: the probability of a large loss under a variance budget.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

digital option, delta, variance budget, risk limit, stochastic integral, local martingale, JEL G32,
MSC 60H05
-/

@[expose] public section

namespace MathFinLib.Examples.VarianceBudget

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **A variance budget bounds the risk of a large loss.** Let `M` be the change of a discounted
price since the time `0`, a continuous local martingale with the bracket `A`. Let `K` be a
predictable holding with the gain `Y`, not necessarily bounded, for instance the delta of a digital
option near expiry. It stays within the variance budget `δ` if `∫_(0,T] K² dA < δ` almost surely for
the horizon `T`. Then the probability that the gain falls to `-ε` or below up to `T` is at most
`δ / ε²`. -/
theorem measure_loss_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {M A Y : ℝ≥0 → Ω → ℝ}
    {K : ℝ≥0 × Ω → ℝ} (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P)
    (hMc : ∀ ω, Continuous (M · ω)) (hM0 : ∀ ω, M 0 ω = 0)
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y) (T : ℝ≥0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hb : ∀ᵐ ω ∂P,
      ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω < ENNReal.ofReal δ) :
    P {ω | ∃ t ≤ T, Y t ω ≤ -ε} ≤ ENNReal.ofReal (δ / ε ^ 2) := by
  have h := hA.measure_exists_le_abs_le hM hMc hM0 hY T hδ hε
  have h0 : P {ω | ENNReal.ofReal δ
      ≤ ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hb.mono fun ω h ↦ not_le.2 h)
  rw [h0, add_zero] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨t, ht, h1⟩
  exact ⟨t, ht, le_abs.2 (.inr (by linarith))⟩

end MathFinLib.Examples.VarianceBudget
