/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A par payer swap after its first coupon

The first yearly forward rate is 5% and the second is 10%. On this deterministic curve the
two-year payer swap starts at zero value with fixed rate `31/420` per year. At the first payment
date its floating receipt is below its fixed payment, so the net cashflow is `−1/42` per unit
notional. Immediately after settlement the swap is worth `1/42`: only the second payment, with
its higher floating rate, remains.

The discount factors are `20/21` and `200/231`, from the stated forward rates. The deterministic
market and the payer swap both come from the library. The rates and dates are illustrative
and use a single discounting curve and one unit of notional.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models — Theory and Practice*][BrigoMercurio2006],
  §1.5, for the payer swap and the par rate.
* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], Theorem 2.4.8,
  for the conditional value of the remaining payments.
-/

@[expose] public section

namespace MathFinLib.Examples.PayerSwap

open MathFinLib MathFinLib.Contracts MeasureTheory
open scoped NNReal

/-- The bank account accrues each forward rate over its year. -/
noncomputable def bank (t : ℝ≥0) : ℝ :=
  if t < 1 then 1 else if t < 2 then 21 / 20 else 231 / 200

/-- The account value is strictly positive at every date. -/
theorem bank_pos (t : ℝ≥0) : 0 < bank t := by
  unfold bank
  split_ifs <;> norm_num

/-- The issue-date discount curve from the bank account. -/
noncomputable def curve (t : ℝ≥0) : ℝ := bank 0 / bank t

/-- The deterministic swap market has one outcome. -/
noncomputable def Q : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure Q := Measure.dirac.isProbabilityMeasure

/-- The deterministic market whose bank account realizes the two forward rates. -/
noncomputable def market : Market Unit Unit :=
  Rates.deterministicMarket Q bank bank_pos fun _ ↦ 2

/-- A two-year fixed-against-floating payer swap at the fixed rate `31/420`. -/
noncomputable def swap : Contract Unit := payerSwap curve (fun k ↦ k) 1 2 (31 / 420)

private theorem deflator_eq (t : ℝ≥0) (ω : Unit) : market.deflator t ω = curve t := rfl

private theorem curve_ne (t : ℝ≥0) : curve t ≠ 0 :=
  (div_pos (bank_pos 0) (bank_pos t)).ne'

/-- The first-principles contract par-rate result gives zero inception value. -/
theorem swapAtPar : market.price Q swap = 0 := by
  rw [Market.price_contract]
  change (payerSwap curve (fun k ↦ k) 1 2 (31 / 420) : Contract Unit).value Q
    (fun t _ ↦ curve t) market.asset = 0
  rw [value_payerSwap_eq_zero_iff 2 market.asset one_ne_zero (fun i ↦ curve_ne i)
    (by norm_num [annuity, Finset.sum_range_succ, curve, bank])]
  norm_num [parSwapRate, annuity, Finset.sum_range_succ, curve, bank]

private theorem remainingAtOne : market.remainingPV 1 swap = fun _ ↦ (10 / 441 : ℝ) := by
  funext ω
  simp only [Market.remainingPV, HasCashflows.remainingPV, HasCashflows.pathPV_contract,
    swap, payerSwap, Contract.pathPV_both, Contract.pathPV_scale, floatingLeg, fixedLeg,
    pathPV_fixedFlows]
  norm_num [Finset.sum_range_succ, fraForwardRate, deflator_eq, curve, bank]

private theorem paymentAtOne : market.paymentAt 1 swap = fun _ ↦ (-1 / 42 : ℝ) := by
  funext ω
  simp only [Market.paymentAt, HasCashflows.pathPV_contract, swap, payerSwap,
    Contract.pathPV_both, Contract.pathPV_scale, floatingLeg, fixedLeg, pathPV_fixedFlows]
  norm_num [Finset.sum_range_succ, fraForwardRate, curve, bank]

/-- After the first net coupon the remaining swap is an asset worth `1/42`, while the
cum-dividend value at that date is zero. -/
theorem yearOne_values :
    market.exDividendPriceAt Q 1 swap = (fun _ ↦ (1 / 42 : ℝ)) ∧
      market.cumDividendPriceAt Q 1 swap =ᵐ[Q] 0 := by
  have hEx : market.exDividendPriceAt Q 1 swap = fun _ ↦ (1 / 42 : ℝ) := by
    unfold Market.exDividendPriceAt
    rw [remainingAtOne, condExp_const (market.𝓕.le 1)]
    funext ω
    norm_num [deflator_eq, curve, bank]
  refine ⟨hEx, ?_⟩
  have hPay : Measurable[market.𝓕 1] (market.paymentAt 1 swap) :=
    paymentAtOne ▸ measurable_const
  have hCum := Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment (Q := Q) 1
    hPay Integrable.of_finite Integrable.of_finite
  filter_upwards [hCum] with ω hω
  rw [hω, hEx, paymentAtOne]
  norm_num [Pi.add_apply]

/-- The market prices through maturity, the inception price is zero, and the year-one
mark shifts by the amount just paid. -/
theorem checked :
    market.IsPricingMeasure 2 Q ∧ market.price Q swap = 0 ∧
      market.exDividendPriceAt Q 1 swap = (fun _ ↦ (1 / 42 : ℝ)) ∧
      market.cumDividendPriceAt Q 1 swap =ᵐ[Q] 0 :=
  ⟨Rates.isPricingMeasure_deterministicMarket Q bank bank_pos (fun _ ↦ 2) 2,
    swapAtPar, yearOne_values⟩

end MathFinLib.Examples.PayerSwap
