/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.NoArbitrageDerivations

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
(`MathFinLib/Pricing/NoArbitrageDerivations.lean`).

In a market (`Pricing/Market.lean`) whose delivered asset is worth at delivery the value of the
bond's remaining flows, the forward on it has value zero exactly at `bondForwardPrice`
(`price_bond_forward_eq_zero_iff`).

## Main definitions

* `bondForwardDeliveryPrice` is the ratio of two prices from the finite-state functional.
* `bondForwardPrice`: the no-arbitrage forward price `X = (P₀ - Σ Df(t)·CF(t)) / Df(t_fe)` of a
  coupon bond, with the coupons paid before the forward expiry `t_fe` discounted out.

## Main results

* `statePricePricing_bondForward_eq_zero_iff`, `bondForwardDeliveryPrice_eq_formula`: with finitely
  many states, the forward has value zero at the delivery price given by cash and carry.
* `price_bond_forward_eq_zero_iff`: the forward price in a market.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull]

## Tags

bond forward price, cash-and-carry, coupon-bearing bond, forward contract, no-arbitrage pricing,
state prices, MSC 91G30, JEL G13
-/

@[expose] public section

namespace MathFinLib

variable {ι : Type*}

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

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

/-- In a market, the forward on a bond has value zero exactly at the textbook forward price:
spot less the value of the coupons before delivery, in units of the zero-coupon bond. -/
theorem price_bond_forward_eq_zero_iff {κ Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market κ Ω}
    {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0} {i : κ} (s' : ℕ → ℝ≥0) (a : ℕ → ℝ) (m : ℕ)
    (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ)
    (hV : ∀ᵐ ω ∂Q, M.asset i T ω = M.priceAt Q T (fixedFlows s' a m) ω)
    (ht : ∀ k < n, Integrable (M.deflator (t k)) Q) (hD : Integrable (M.deflator T) Q)
    (h0 : zeroCurve Q M.deflator T ≠ 0) (P0 X : ℝ)
    (hP0 : P0 = M.price Q (fixedFlows t c n : Contract κ)
      + M.price Q (fixedFlows s' a m : Contract κ)) :
    M.price Q (.pay T (.sub (.obs i T) (.const X))) = 0 ↔
      X = bondForwardPrice (Finset.range n) (fun k ↦ zeroCurve Q M.deflator (t k)) c P0
        (zeroCurve Q M.deflator T) := by
  have hX : Integrable (fun ω ↦ M.deflator T ω * M.asset i T ω) Q := by
    refine (integrable_condExp (m := M.𝓕 T) (μ := Q)
      (f := fun ω' ↦ (fixedFlows s' a m : Contract κ).pathPV (fun s ↦ M.deflator s ω')
        (scenarioAt M.asset ω'))).congr ?_
    filter_upwards [hV] with ω h
    rw [h, M.deflator_mul_priceAt]
  have hZ : M.price Q (zeroCouponBond T) = zeroCurve Q M.deflator T := by
    rw [M.price_contract, Contract.value_pay]
    simp [zeroCurve, Payoff.eval]
  have hS : M.price Q (.pay T (.obs i T))
      = M.price Q (fixedFlows s' a m : Contract κ) := by
    rw [← M.integral_deflator_mul_priceAt Q T (fixedFlows s' a m), M.price_contract,
      Contract.value_pay]
    refine integral_congr_ae ?_
    filter_upwards [hV] with ω h
    simp only [Payoff.eval, scenarioAt, h]
  have hC : M.price Q (fixedFlows t c n : Contract κ)
      = ∑ k ∈ Finset.range n, zeroCurve Q M.deflator (t k) * c k := by
    rw [M.price_contract, value_fixedFlows M.asset t c n ht]
  rw [Market.price_forward_eq_zero_iff hD hX (by rw [hZ]; exact h0) X, hS, hZ, hP0, hC,
    bondForwardPrice, add_sub_cancel_left]

end MathFinLib
