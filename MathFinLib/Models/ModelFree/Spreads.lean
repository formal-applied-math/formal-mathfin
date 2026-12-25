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
# Static spread no-arbitrage relations (bull-call, butterfly)

Two static no-arbitrage payoff inequalities at expiry, both expressing
*structural properties of the call payoff in the strike*:

* **Bull-call spread** `max(S − K₂, 0) ≤ max(S − K₁, 0)` for `K₁ ≤ K₂`:
  the payoff `K ↦ max(S − K, 0)` is *antitone* in `K`.
* **Butterfly spread** `0 ≤ max(S − K₁, 0) − 2 · max(S − (K₁+K₃)/2, 0) +
  max(S − K₃, 0)`: the payoff is *convex* in `K`, so its discrete
  second-difference at the midpoint is non-negative.

These are not two independent theorems; they are the *antitone* and *convex*
faces of `K ↦ max(S − K, 0)`. Both structural facts are recorded in
`Probability/Analysis/CallPayoff.lean` (`antitone_call_payoff` and `convexOn_call_payoff`).

The same convexity, applied infinitesimally rather than discretely, yields
non-negativity of the second `K`-derivative of the European call price —
i.e. the Breeden-Litzenberger implied PDF.

## Main results

* `bull_call_spread_payoff_le`: for `K₁ ≤ K₂`, `max (S - K₂) 0 ≤ max (S - K₁) 0`, a payoff
  inequality at expiry, not a statement about prices.
* `Market.price_butterfly_nonneg`: the butterfly contract (`Contracts.butterfly`) has a nonnegative
  price in every market, under every measure, because it pays a nonnegative amount on every path
  (`Contracts.pathPV_butterfly_nonneg`, from `butterfly_payoff_nonneg`, both beside the butterfly
  in `Contracts/Instruments/`).

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11.5; ch. 12
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]

## Tags

bull spread, butterfly spread, static arbitrage, call payoff, Breeden–Litzenberger, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib

/-- **Bull-call spread payoff non-negativity**: for `K₁ ≤ K₂`,
`max(S − K₂, 0) ≤ max(S − K₁, 0)`. Antitone face of the call payoff in `K`. -/
lemma bull_call_spread_payoff_le (S K₁ K₂ : ℝ) (h : K₁ ≤ K₂) :
    max (S - K₂) 0 ≤ max (S - K₁) 0 :=
  antitone_call_payoff S h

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
