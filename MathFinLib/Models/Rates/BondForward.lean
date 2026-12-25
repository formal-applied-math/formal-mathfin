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

/-- Macaulay's duration as the price sensitivity to the yield: `-dP/dy = D_mac/(1+y) · P`. -/
theorem hasDerivAt_price_yield_macaulay {ι Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (n : ℕ) (t : ℕ → ℕ) (c : ℕ → ℝ) {y : ℝ} (M : ℝ → Market ι Ω)
    (hM : ∀ y, 0 < 1 + y → ∀ s ω, (M y).numeraire s ω = (1 + y) ^ ⌊s⌋₊) (hy : 0 < 1 + y)
    (hP : (M y).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n) ≠ 0) :
    HasDerivAt (fun y' ↦ (M y').price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n))
      (-(macaulayNumerator (Finset.range n) t c y
          / (M y).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n) / (1 + y)
          * (M y).price Q (fixedFlows (fun i ↦ ((t i : ℕ) : ℝ≥0)) c n))) y := by
  have h := hasDerivAt_price_yield Q n t c M hM hy
  rw [modifiedNumerator_eq_macaulayNumerator_div _ _ _ _ hy.ne'] at h
  have e (N P : ℝ) (hP : P ≠ 0) : N / P / (1 + y) * P = N / (1 + y) := by
    rw [div_right_comm, div_mul_cancel₀ _ hP]
  rw [e _ _ hP]
  exact h

end MathFinLib
