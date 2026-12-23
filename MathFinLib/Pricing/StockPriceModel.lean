/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Pricing.Market

/-!
# A stock under a constant rate

`Market.IsStockPriceModel` bundles the standing assumptions on a stock price in Gulisashvili's
study of implied volatility at large strikes: one asset under the money-market numéraire `e^{rt}`,
a measure that prices it up to every horizon, an initial price `x₀ > 0` at which the asset starts
almost surely, a nonnegative asset, and calls of positive maturity that are worth something at
every strike (his class `PF_∞`, without his `r ≥ 0`). It removes a block of hypotheses that nine
statements of `Models/ModelFree/LargeStrike/` and `Pricing/RevealedMarket.lean` repeated.

## Main definitions

* `Market.IsStockPriceModel`: the bundle.

## Main results

* `Market.IsStockPriceModel.of_frequently_price_europeanCall_pos`: under the money-market
  numéraire and a pricing measure a call struck lower is worth at least as much
  (`Market.IsPricingMeasure.antitone_price_europeanCall`), so calls that are worth something at
  arbitrarily large strikes are worth something at every strike, which is what the bundle asks.
* `Market.IsStockPriceModel.initial_pos`: the initial price of a stock-price model is positive —
  a theorem, not a field: the call struck at `0` is worth something and at most the asset.
* `Market.IsStockPriceModel.price_pay_obs`, `Market.IsStockPriceModel.measure_lt_asset_ne_zero`:
  in a stock-price model the stock delivered at any date is worth its initial price, and at every
  positive date it exceeds every level with positive probability.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 1 (the standing assumptions and the class
  `PF_∞`)

## Tags

stock-price model, money-market numéraire, pricing measure, call price, large strike,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **A stock-price model at the rate `r` with the initial price `x₀`**: a market with one asset
and the money-market numéraire `e^{rt}`, and a measure `Q` that prices it up to every horizon,
such that the asset starts at the constant `x₀ > 0`, `Q`-almost surely, is nonnegative at every
date and in every scenario, and every call of positive maturity, at every strike, has a positive
price under `Q`.

These are Gulisashvili's standing assumptions on a stock price (a nonnegative process that starts
at a constant `x₀ > 0`, almost surely, whose discounted price is a martingale under the pricing
measure) together with his class `PF_∞`, which asks for calls with a positive price at every
positive maturity and every large strike. The bundle asks every strike, which asks no more: a
call struck lower is worth at least as much, so calls that are worth something at arbitrarily
large strikes are worth something at every strike
(`IsStockPriceModel.of_frequently_price_europeanCall_pos`). The positivity of `x₀` is not a
field but a theorem: the call struck at `0` is worth something, and a call is worth at most the
asset, whose price is `x₀` (`IsStockPriceModel.initial_pos`). It does not ask `r ≥ 0`, which his
rate satisfies: a statement about his class adds that hypothesis. It gives the start almost
surely, as he has it; a market that starts at `x₀` in every scenario says so beside the bundle. -/
structure IsStockPriceModel (M : Market Unit Ω) (Q : Measure Ω) (r x₀ : ℝ) : Prop where
  /-- The numéraire is the money market at the rate `r`. -/
  isMoneyMarket : M.IsMoneyMarket r
  /-- `Q` prices the market up to every horizon: the discounted asset is a `Q`-martingale. -/
  isPricingMeasure : ∀ T, M.IsPricingMeasure T Q
  /-- The asset starts at `x₀`, `Q`-almost surely. -/
  ae_asset_zero_eq : ∀ᵐ ω ∂Q, M.asset () 0 ω = x₀
  /-- The asset is nonnegative at every date, in every scenario. -/
  asset_nonneg : ∀ t ω, 0 ≤ M.asset () t ω
  /-- Every call of positive maturity, at every strike, has a positive price under `Q`. -/
  price_europeanCall_pos : ∀ (t : ℝ≥0) (K : ℝ), 0 < t → 0 < M.price Q (europeanCall K t)

namespace IsStockPriceModel

variable {M : Market Unit Ω} {Q : Measure Ω} {r x₀ : ℝ}

/-- **The initial price of a stock-price model is positive.** The call struck at `0` of
maturity `1` has a positive price, and it is worth at most the asset, whose price is `x₀`
(`IsPricingMeasure.price_pay_obs_of_ae_eq`): the theorem, which the bundle does not ask as a
field. -/
theorem initial_pos (h : M.IsStockPriceModel Q r x₀) : 0 < x₀ := by
  have hK := h.price_europeanCall_pos 1 0 one_pos
  have := (h.isPricingMeasure 1).isProb
  have hS := (h.isPricingMeasure 1).integrable_asset_of_numeraire_exp h.isMoneyMarket
  rw [← (h.isPricingMeasure 1).price_pay_obs_of_ae_eq (h.isMoneyMarket.numeraire_eq 0) ()
    h.ae_asset_zero_eq le_rfl, price_pay_obs_of_numeraire_exp h.isMoneyMarket]
  rw [price_europeanCall_of_numeraire_exp h.isMoneyMarket] at hK
  exact hK.trans_le (mul_le_mul_of_nonneg_left (integral_mono
    (hS.sub (integrable_const 0)).pos_part hS fun ω ↦
      max_le (sub_le_self _ le_rfl) (h.asset_nonneg 1 ω)) (Real.exp_pos _).le)

/-- **A stock-price model from calls that are worth something at arbitrarily large strikes.**
Let the numéraire be `e^{rt}`, let `Q` price the market up to every horizon, and let the asset
start at a constant `x₀`, `Q`-almost surely, and be nonnegative. The bundle asks in addition a
positive price of every call of positive maturity, and `x₀ > 0`. It is enough that at every
positive maturity the calls have a positive price at arbitrarily large strikes, in particular at
all large strikes: a call struck lower is worth at least as much
(`IsPricingMeasure.antitone_price_europeanCall`), and a call struck at a nonnegative level is
worth at most the asset, whose price is `x₀` (`IsPricingMeasure.price_pay_obs_of_ae_eq`). -/
theorem of_frequently_price_europeanCall_pos
    (hN : M.IsMoneyMarket r) (hQ : ∀ T, M.IsPricingMeasure T Q)
    (h0 : ∀ᵐ ω ∂Q, M.asset () 0 ω = x₀) (hnn : ∀ t ω, 0 ≤ M.asset () t ω)
    (hC : ∀ t : ℝ≥0, 0 < t → ∃ᶠ K in Filter.atTop, 0 < M.price Q (europeanCall K t)) :
    M.IsStockPriceModel Q r x₀ where
  isMoneyMarket := hN
  isPricingMeasure := hQ
  ae_asset_zero_eq := h0
  asset_nonneg := hnn
  price_europeanCall_pos t K ht := by
    obtain ⟨K', hK', hK⟩ := ((hC t ht).and_eventually (Filter.eventually_ge_atTop K)).exists
    exact hK'.trans_le ((hQ t).antitone_price_europeanCall hN hK)

/-- The pricing measure of a stock-price model is a probability measure. -/
theorem isProbabilityMeasure (h : M.IsStockPriceModel Q r x₀) : IsProbabilityMeasure Q :=
  (h.isPricingMeasure 0).isProb

/-- **The stock delivered at any date is worth its initial price** `x₀`
(`IsPricingMeasure.price_pay_obs_of_ae_eq`). -/
theorem price_pay_obs (h : M.IsStockPriceModel Q r x₀) (t : ℝ≥0) :
    M.price Q (.pay t (.obs () t)) = x₀ :=
  (h.isPricingMeasure t).price_pay_obs_of_ae_eq (h.isMoneyMarket.numeraire_eq 0) ()
    h.ae_asset_zero_eq le_rfl

/-- The stock delivered at any date has a positive price. -/
theorem price_pay_obs_pos (h : M.IsStockPriceModel Q r x₀) (t : ℝ≥0) :
    0 < M.price Q (.pay t (.obs () t)) :=
  (h.price_pay_obs t).symm ▸ h.initial_pos

/-- **The stock exceeds every level with positive probability at every positive date**: the call
struck at that level is worth something, and it pays nothing where the stock is at or below the
level. -/
theorem measure_lt_asset_ne_zero (h : M.IsStockPriceModel Q r x₀) {t : ℝ≥0} (ht : 0 < t)
    (K : ℝ) : Q {ω | K < M.asset () t ω} ≠ 0 := fun h0 ↦ by
  have hpos := h.price_europeanCall_pos t K ht
  rw [price_europeanCall_of_numeraire_exp h.isMoneyMarket, integral_eq_zero_of_ae, mul_zero]
    at hpos
  · exact lt_irrefl _ hpos
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    exact max_eq_right (sub_nonpos.2 (not_lt.1 hω))

end IsStockPriceModel

end Market

end MathFinLib
