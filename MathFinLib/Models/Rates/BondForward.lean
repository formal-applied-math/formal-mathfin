/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.NoArbitrageDerivations
public import MathFinLib.Pricing.Market

/-!
# Bond forward price from no-arbitrage

A forward contract on a coupon bond, struck at forward price `X`, maturing at
the forward-expiry date `t_fe`, has zero time-0 value exactly when discounting
the strike `X` paid at `t_fe` back to today equals the bond's price net of the
discounted coupons it sheds before `t_fe`,

  `Df(t_fe) · X = P₀ - Σ_{t ≤ t_fe} Df(t) · CF(t)`,

equivalently (the usual cash-and-carry forward-price statement: each coupon
`CF(t)` paid at `t ≤ t_fe` is kept along the way and is worth `Df(t) · CF(t)`
today)

  `X = (P₀ - Σ_{t ≤ t_fe} Df(t) · CF(t)) / Df(t_fe)`.

Here `s` is the caller-supplied set of coupon dates in `(0, t_fe]`; nothing in
`Finset ι` itself enforces that range, so passing it correctly is the
caller's responsibility. The coupon-stripped spot `P₀ - Σ Df(t)·CF(t)` plays
the role of `S₀` in `forward_price_from_no_arbitrage`
(`MathFinLib/Pricing/NoArbitrageDerivations.lean`), and
`bondForwardPrice_from_no_arbitrage` derives the forward price from it: in a
finite-state market whose state prices price the bond as its pre-expiry coupons
plus its value at `t_fe`, the forward contract paying `B(t_fe) - X` is worth
zero exactly at `X = bondForwardPrice`.

## Main definitions

* `bondForwardDeliveryPrice` is the ratio of two prices from the finite-state functional.
* `bondForwardPrice`: the no-arbitrage forward price `X = (P₀ - Σ Df(t)·CF(t)) / Df(t_fe)` of a
  coupon bond, with the coupons paid before the forward expiry `t_fe` discounted out.

## Main results

* `bondForwardPrice_from_no_arbitrage`: the forward price derived from
  `forward_price_from_no_arbitrage`, with the coupon-stripped bond as the asset.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull]

## Tags

bond forward price, cash-and-carry, coupon-bearing bond, forward contract, no-arbitrage pricing,
state prices, MSC 91G30, JEL G13
-/

@[expose] public section

namespace MathFinLib

variable {ι : Type*}

/-- The **bond forward price**: the no-arbitrage forward price
`X = (P₀ - Σ Df(t)·CF(t)) / Df(t_fe)`. -/
noncomputable def bondForwardPrice (s : Finset ι) (Df : ι → ℝ) (CF : ι → ℝ)
    (P0 Df_fe : ℝ) : ℝ :=
  (P0 - ∑ t ∈ s, Df t * CF t) / Df_fe

/-- The par delivery price in a finite-state market, in units of the zero-coupon bond at
delivery. `B` is the ex-coupon value of the deliverable bond in each state at that date. -/
noncomputable def bondForwardDeliveryPrice {Ω : Type*} (states : Finset Ω) (q B : Ω → ℝ) : ℝ :=
  statePricePricing states q B / statePricePricing states q (fun _ ↦ 1)

/-- The forward has zero value precisely at the par delivery price when the unit payment
at delivery has nonzero value. This algebra applies to signed weights. In a finite market the
weights are its nonnegative state prices under the valuation measure. -/
theorem statePricePricing_bondForward_eq_zero_iff {Ω : Type*} (states : Finset Ω)
    (q B : Ω → ℝ) (X : ℝ) (h : statePricePricing states q (fun _ ↦ 1) ≠ 0) :
    statePricePricing states q (fun ω ↦ B ω - X) = 0 ↔
      X = bondForwardDeliveryPrice states q B :=
  forward_price_from_no_arbitrage states q B _ _ X h (statePricePricing_one states q).symm rfl

/-- Cash and carry expresses the delivery price using the initial bond price, the intervening
coupons and the discount factor to delivery. -/
theorem bondForwardDeliveryPrice_eq_formula {Ω : Type*} (states : Finset Ω) (q B : Ω → ℝ)
    (s : Finset ι) (Df CF : ι → ℝ) (P0 Df_fe : ℝ)
    (h_zcb : statePricePricing states q (fun _ ↦ 1) = Df_fe)
    (h_bond : P0 = (∑ t ∈ s, Df t * CF t) + statePricePricing states q B) :
    bondForwardDeliveryPrice states q B = bondForwardPrice s Df CF P0 Df_fe := by
  rw [bondForwardDeliveryPrice, bondForwardPrice, h_zcb, h_bond, add_sub_cancel_left]

open MeasureTheory in
/-- In a finite market the bond forward with delivery price `X` is worth zero precisely at
the ratio of the prices of the bond delivered and one unit of currency at the delivery date.
The asset indexed by `i` is the ex-coupon deliverable bond. -/
theorem price_bondForward_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [MeasurableSingletonClass Ω] (M : Market ι Ω) (Q : Measure Ω)
    [IsFiniteMeasure Q] (i : ι) (T : NNReal) (X : ℝ)
    (h : M.price Q (.pay T (.const 1)) ≠ 0) :
    M.price Q (.pay T (.sub (.obs i T) (.const X))) = 0 ↔
      X = M.price Q (.pay T (.obs i T)) / M.price Q (.pay T (.const 1)) := by
  simp only [Market.price_pay_eq_statePricePricing, Contracts.Payoff.eval, Contracts.scenarioAt]
    at h ⊢
  exact statePricePricing_bondForward_eq_zero_iff Finset.univ (M.statePrice Q T)
    (M.asset i T) X h

/-- **Bond forward price from no-arbitrage.** A finite-state market with state
prices `q` on the states `Ω` at the forward-expiry date `t_fe`: the zero-coupon
bond to `t_fe` costs `Df_fe = Σ q ω` (`Df_fe ≠ 0`), and the bond, worth `B ω`
(ex-coupon) at `t_fe` in state `ω`, is priced as its coupons paid up to `t_fe`
plus its value then, `P₀ = Σ Df(t)·CF(t) + Σ q ω · B ω`. Then the forward
contract paying `B - X` at `t_fe` is worth zero iff `X = bondForwardPrice`:
this is `forward_price_from_no_arbitrage` with the coupon-stripped bond
`P₀ - Σ Df(t)·CF(t)` as the spot. -/
theorem bondForwardPrice_from_no_arbitrage {Ω : Type*} (states : Finset Ω) (q B : Ω → ℝ)
    (s : Finset ι) (Df CF : ι → ℝ) (P0 Df_fe X : ℝ) (hDf : Df_fe ≠ 0)
    (h_zcbPrice : ∑ ω ∈ states, q ω = Df_fe)
    (h_bond : P0 = ∑ t ∈ s, Df t * CF t + ∑ ω ∈ states, q ω * B ω) :
    ∑ ω ∈ states, q ω * (B ω - X) = 0 ↔ X = bondForwardPrice s Df CF P0 Df_fe := by
  have h_zcb : statePricePricing states q (fun _ ↦ 1) = Df_fe :=
    (statePricePricing_one states q).trans h_zcbPrice
  change statePricePricing states q (fun ω ↦ B ω - X) = 0 ↔ _
  rw [statePricePricing_bondForward_eq_zero_iff states q B X (h_zcb.symm ▸ hDf),
    bondForwardDeliveryPrice_eq_formula states q B s Df CF P0 Df_fe h_zcb h_bond]

end MathFinLib
