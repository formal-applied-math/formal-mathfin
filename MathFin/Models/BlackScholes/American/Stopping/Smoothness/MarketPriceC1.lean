/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Smoothness.PriceC1
public import MathFin.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice

/-!
# Continuous differentiability of the American put market price

The market price in the normalized usual-filtration Black–Scholes model is the
canonical stopping price. The continuously differentiable stopping price therefore
gives a continuously differentiable market price in log spot and time to expiry.

## Main results

* `canonicalMarketPrice_contDiffOn_one`: joint `C¹` regularity at positive maturities.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups],
  `Stopping/ActualPriceC1.lean`, theorem `canonicalPrice_contDiffOn_one`.

## Tags

American put, optimal stopping, market price, continuous differentiability, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory
open scoped NNReal TotalReturnMarket

/-- The normalized American put market price is jointly `C¹` in log spot and
time to expiry at positive maturities when the dividend yield is at most the rate. -/
theorem canonicalMarketPrice_contDiffOn_one {k h : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦
      let M := brownianUsualTotalReturnMarket (Real.exp z.1) k (Real.sqrt 2)
      M.americanPrice M.P (dividendPutExercisePayoff 1 h) z.2.toNNReal) {z | 0 < z.2} := by
  have hprice : (fun z : ℝ × ℝ ↦
      let M := brownianUsualTotalReturnMarket (Real.exp z.1) k (Real.sqrt 2)
      M.americanPrice M.P (dividendPutExercisePayoff 1 h) z.2.toNNReal) =
        fun z ↦ canonicalPrice k h z.1 z.2 := by
    funext z
    exact (brownianUsualAmericanPut_market 1 k h (Real.sqrt 2) (Real.exp z.1) z.2.toNNReal).2
  rw [hprice]
  exact canonicalPrice_contDiffOn_one hk hh hhk

end MathFin.BlackScholes.AmericanPut.Stopping
