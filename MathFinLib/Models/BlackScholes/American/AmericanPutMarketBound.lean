/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.American.Stopping.Value.AmericanValue

/-!
# The American put dominates the Black–Scholes market's European put

The American put tower (`Models/BlackScholes/American/`) values the put as a supremum of expected
discounted payoffs over stopping rules bounded by the horizon, on the risk-neutral asset driven by
a Brownian motion `B`. The Black–Scholes market (`Models/BlackScholes/Market.lean`) prices the
European put as a `Market.price` under a pricing measure. This file ties the two. Under the
Girsanov measure `Q` of `θ = (m − r)/σ`, the physical asset is, on every path, the risk-neutral
asset of the driver `W_u + θ min(u, H)` (`pathAssets_eq_girsanovDriver`), so the market price of
the European put is the expected discounted payoff of the stopping rule `θ ≡ T`, which is
admissible; the American value over the natural filtration of `W` dominates it.

The deep-in-the-money strict inequality is proved in `PremiumStrict.lean`, and in
`PremiumIntegral.lean`, for a driver with continuous paths, the difference of the two prices as an
integral. The superhedging characterization is tracked at `thm:american-put-superhedging-price`.

## Main results

* `MathFinLib.Contracts.BlackScholes.price_europeanPut_le_americanPutValue`: for `σ ≠ 0`, `T ≤ H`,
  the price of `europeanPut K T` in `BlackScholes.market` under `constGirsanovMeasure` at horizon
  `H` is at most `americanPutValue` of the driver, without dividends, over the rules bounded by `T`.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998], §2.5
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]

## Tags

American put, European put, Black–Scholes market, Girsanov measure, pricing measure,
early exercise, stopping rules, MSC 91G20, MSC 60G40, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib MathFinLib.BlackScholes.AmericanPut.Stopping ItoIntegralL2

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **The American put value dominates the Black–Scholes price of the European put.** For a
nonzero volatility `σ`, at the Girsanov pricing measure `Q` of `θ = (m − r)/σ` with horizon
`H ≥ T`, the price of `europeanPut K T` in `BlackScholes.market` is at most the American put value
(no dividends) of the driver `W_u + θ min(u, H)`, a Brownian motion under `Q`, over the natural
filtration of `W`, for the stopping rules bounded by `T`. The deterministic rule `T` is admissible,
and its expected discounted payoff is the market price because the physical asset is the
risk-neutral asset of the driver. `W` is assumed jointly measurable in time and scenario. -/
theorem price_europeanPut_le_americanPutValue (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {S_0 m r σ K : ℝ} {T H : ℝ≥0} (hσ : σ ≠ 0) (hTH : T ≤ H)
    (hWj : Measurable W.uncurry)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S_0) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanPut K T) ≤
      americanPutValue (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (natFiltration hWmeas)
        (girsanovDriver W ((m - r) / σ) H) K r 0 σ S_0 T := by
  haveI := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  rw [price_market, europeanPut, europeanPutPayoff, Contract.value_pay]
  refine (integral_congr_ae ?_).trans_le (european_expectation_le_value
    (measurable_uncurry_girsanovDriver hWj _ H) hK hr hS)
  filter_upwards with ω
  have hω := pathAssets_eq_girsanovDriver (W := W) (S_0 := S_0) (m := m) (r := r) hσ hTH ω
  simp only [Payoff.eval, scenarioAt, putReward, hω]
  simp only [pathAssets, gbmValue, sub_zero]

end MathFinLib.Contracts.BlackScholes
