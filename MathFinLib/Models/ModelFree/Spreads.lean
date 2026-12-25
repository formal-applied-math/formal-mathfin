/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.StrikeConvexity
public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.ParityBounds

/-!
# The butterfly spread has a nonnegative price

The butterfly spread pays `max(S − K₁, 0) − 2 · max(S − (K₁+K₃)/2, 0) + max(S − K₃, 0)`, which is
never negative: the call payoff is *convex* in the strike
(`Probability/Analysis/CallPayoff.lean`, `convexOn_call_payoff`), so its discrete second difference
at the midpoint is nonnegative. Its price is therefore nonnegative in every market.

The same convexity, applied infinitesimally rather than discretely, yields
non-negativity of the second `K`-derivative of the European call price —
i.e. the Breeden-Litzenberger implied PDF. The monotonicity of the call price in the strike, the
price of a bull spread, is `Market.IsPricingMeasure.antitone_price_europeanCall`.

## Main results

* `Market.price_butterfly_nonneg`: the butterfly contract (`Contracts.butterfly`) has a nonnegative
  price in every market, under every measure, because it pays a nonnegative amount on every path
  (`Contracts.pathPV_butterfly_nonneg`, from `butterfly_payoff_nonneg`, both beside the butterfly
  in `Contracts/Instruments/`).

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11.5; ch. 12
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]

## Tags

butterfly spread, static arbitrage, call payoff, Breeden–Litzenberger, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib

section Contracts

open Contracts MeasureTheory
open scoped NNReal

/-- **A butterfly has a nonnegative price in every market**, under every measure: the deflator is
positive and the butterfly pays a nonnegative amount on every path. It needs no integrability: a
non-integrable payoff's price is the junk `0`, which is nonnegative too, so the statement has
pricing content when `Q` is a pricing measure and the three calls are integrable. With them,
`Contract.value_both` would turn this into the midpoint convexity of call prices in the strike,
which is not stated here. -/
theorem Market.price_butterfly_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (M : Market Unit Ω)
    (Q : Measure Ω) (K h : ℝ) (T : ℝ≥0) :
    0 ≤ M.price Q (butterfly K h T) := by
  simp only [Market.price_contract]
  exact Contract.value_nonneg (ae_of_all _ fun ω ↦
    pathPV_butterfly_nonneg (M.deflator_pos T ω).le _ K h)

end Contracts

end MathFinLib
