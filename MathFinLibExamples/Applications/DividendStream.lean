/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Valuing a two-year coupon stream

The claim pays a coupon of 5 at year one and 105 at year two, including return of principal.
The bank account earns 5% per year. At year one, the ex-dividend price is 100 because only
the final payment remains. The conditional price of the entire original schedule is 105 at
that date, including the coupon just paid. At year two the ex-dividend price is zero and the
cum-dividend price is 105, the final payment. The original whole stream is worth 110.25
in maturity-date units because the first coupon earns a year of interest. We also value
the intervening payments using the constant stopping times one and two. In this one-state
market the maturity-bond numéraire induces a density of one. The example checks the conversion
of values between units of account with no change in probabilities.

We use the library's fixed-payment schedule and dynamic valuation API to check the prices
and the martingale of deflated gains. The cashflows and the rate are illustrative.
The market assumes deterministic rates, full payment on the stated dates, and settlement at
those dates.

The future-payment term in the valuation formula of
[S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], Theorem 2.4.8, is the ex-dividend
value here. Adding the current payment gives the value of the stream before that payment.
-/

@[expose] public section

namespace MathFinLib.Examples.DividendStream

open Contracts MeasureTheory
open scoped NNReal ENNReal

/-- The first payment date is year one and the second is year two. -/
def dates (i : ℕ) : ℝ≥0 := if i = 0 then 1 else 2

/-- The year-one coupon is 5. The year-two payment includes principal of 100. -/
noncomputable def amounts (i : ℕ) : ℝ := if i = 0 then 5 else 105

/-- The promised two payments as a contract. -/
noncomputable def stream : Contract Unit := fixedFlows dates amounts 2

/-- The year's interest is credited on each payment date, through the final payment. -/
noncomputable def bankAccount (t : ℝ≥0) : ℝ :=
  if t < 1 then 1 else if t < 2 then 21 / 20 else (21 / 20) ^ 2

theorem bankAccount_pos (t : ℝ≥0) : 0 < bankAccount t := by
  unfold bankAccount
  split_ifs <;> norm_num

/-- The law of the deterministic market. -/
noncomputable def Q : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure Q := Measure.dirac.isProbabilityMeasure

/-- The coupon stream is valued in the library's deterministic-rates market. -/
noncomputable def market : Market Unit Unit :=
  Rates.deterministicMarket Q bankAccount bankAccount_pos fun _ ↦ 2

private theorem deflator_eq (t : ℝ≥0) (ω : Unit) :
    market.deflator t ω = bankAccount 0 / bankAccount t := rfl

private theorem coupon_integrable (i : ℕ) :
    Integrable (fun ω ↦ market.deflator (dates i) ω *
      (Payoff.const (amounts i) : Payoff Unit).eval (scenarioAt market.asset ω)) Q := by
  simp only [deflator_eq, Payoff.eval]
  exact integrable_const _

/-- Each coupon is known on its payment date and each deflated payment is integrable. -/
theorem inputs : market.CashflowValueInputs Q stream := by
  refine Market.CashflowValueInputs.payFlows market dates (fun i ↦ .const (amounts i)) 2
    ?_ (fun i _ ↦ coupon_integrable i)
  simp [Payoff.obsList]

private theorem yearOne_remainingPV : market.remainingPV 1 stream = fun _ ↦ (2000 / 21 : ℝ) := by
  change market.remainingPV 1 (payFlows dates (fun i ↦ .const (amounts i)) 2) = _
  rw [Market.remainingPV_payFlows]
  funext ω
  rw [Finset.sum_apply, Finset.sum_filter]
  norm_num [Finset.sum_range_succ, dates, amounts, deflator_eq, bankAccount, Payoff.eval]

/-- At year one only the final payment of 105 remains, discounted for one year. -/
theorem yearOne_exDividendPrice :
    market.exDividendPriceAt Q 1 stream = fun _ ↦ 100 := by
  unfold Market.exDividendPriceAt
  rw [yearOne_remainingPV, condExp_const (market.𝓕.le 1)]
  funext ω
  norm_num [deflator_eq, bankAccount]

/-- The value of the original stream conditional on year-one information includes the coupon
paid at year one and is 105 in year-one units. -/
theorem yearOne_wholeContractPrice :
    market.priceAt Q 1 stream =ᵐ[Q] fun _ ↦ 105 := by
  have h : market.paidPV 1 stream = fun _ ↦ (5 : ℝ) * (20 / 21) := by
    change market.paidPV 1 (payFlows dates (fun i ↦ .const (amounts i)) 2) = _
    rw [Market.paidPV_payFlows]
    funext ω
    rw [Finset.sum_apply, Finset.sum_filter]
    norm_num [Finset.sum_range_succ, dates, amounts,
      deflator_eq, bankAccount, Payoff.eval]
  filter_upwards [Market.priceAt_eq_exDividendPriceAt_add_paid inputs 1] with ω hω
  rw [hω, yearOne_exDividendPrice, h]
  norm_num [deflator_eq, bankAccount, Pi.add_apply]

/-- As of year two both payments have been made. -/
theorem yearTwo_exDividendPrice : market.exDividendPriceAt Q 2 stream = 0 := by
  refine Market.exDividendPriceAt_eq_zero_of_dates_le 2 fun ω p hp ↦ ?_
  change p ∈ (payFlows dates (fun i ↦ .const (amounts i)) 2).cashflows
    (scenarioAt market.asset ω) at hp
  rw [cashflows_payFlows] at hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
  change dates i ≤ 2
  unfold dates
  split_ifs <;> norm_num

/-- At the final payment date the cum-dividend price includes the final payment alone. -/
theorem yearTwo_cumDividendPrice :
    market.cumDividendPriceAt Q 2 stream =ᵐ[Q] fun _ ↦ 105 := by
  have h : market.paymentAt 2 stream = fun _ ↦ (105 : ℝ) := by
    change market.paymentAt 2 (payFlows dates (fun i ↦ .const (amounts i)) 2) = _
    rw [Market.paymentAt_payFlows]
    funext ω
    rw [Finset.sum_apply, Finset.sum_filter]
    norm_num [Finset.sum_range_succ, dates, amounts, Payoff.eval]
  have hknown : Measurable[market.𝓕 2] (market.paymentAt 2 stream) := h ▸ measurable_const
  have hint : Integrable (fun ω ↦ market.deflator 2 ω * market.paymentAt 2 stream ω) Q := by
    simp only [h, deflator_eq]
    exact integrable_const _
  simpa [h, yearTwo_exDividendPrice] using
    Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment 2 hknown hint
      (inputs.remaining_integrable 2)

/-- At maturity the whole-contract conditional price is 110.25. The original coupon of 5
is worth 5.25 at maturity, in addition to the final payment of 105. -/
theorem yearTwo_wholeContractPrice :
    market.priceAt Q 2 stream =ᵐ[Q] fun _ ↦ 441 / 4 := by
  have h : market.paidPV 2 stream = fun _ ↦ (100 : ℝ) := by
    change market.paidPV 2 (payFlows dates (fun i ↦ .const (amounts i)) 2) = _
    rw [Market.paidPV_payFlows]
    funext ω
    rw [Finset.sum_apply, Finset.sum_filter]
    norm_num [Finset.sum_range_succ, dates, amounts, deflator_eq, bankAccount, Payoff.eval]
  filter_upwards [Market.priceAt_eq_exDividendPriceAt_add_paid inputs 2] with ω hω
  rw [hω, yearTwo_exDividendPrice, h]
  norm_num [deflator_eq, bankAccount, Pi.add_apply]

/-- Starting just after the first coupon and stopping at maturity, the year-one
conditional expectation of the intervening deflated payment is 2000/21. -/
theorem yearOne_to_maturity_receipt :
    Q[market.intervalPV 1 2 stream |
      (isStoppingTime_const market.𝓕 (1 : ℝ≥0)).measurableSpace] =ᵐ[Q] fun _ ↦ 2000 / 21 := by
  have h := Market.exDividendPriceAt_stopping_recursion inputs
    (isStoppingTime_const market.𝓕 (1 : ℝ≥0)) (isStoppingTime_const market.𝓕 (2 : ℝ≥0))
    (show (fun _ : Unit ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) ≤
      (fun _ : Unit ↦ ((2 : ℝ≥0) : WithTop ℝ≥0)) from fun _ ↦ by norm_num) (T := 2)
    (fun _ ↦ le_rfl) (grid := {1})
    (fun _ ↦ ⟨1, by simp, rfl⟩) (Set.countable_range _)
  change (fun ω ↦ market.deflator 1 ω * market.exDividendPriceAt Q 1 stream ω) =ᵐ[Q]
    Q[fun ω ↦ market.intervalPV 1 2 stream ω +
      market.deflator 2 ω * market.exDividendPriceAt Q 2 stream ω |
      (isStoppingTime_const market.𝓕 (1 : ℝ≥0)).measurableSpace] at h
  have hpay : (fun ω ↦ market.intervalPV 1 2 stream ω +
      market.deflator 2 ω * market.exDividendPriceAt Q 2 stream ω) =
      market.intervalPV 1 2 stream := by
    rw [yearTwo_exDividendPrice]
    funext ω
    simp
  rw [hpay, yearOne_exDividendPrice] at h
  filter_upwards [h.symm] with ω hω
  rw [hω]
  norm_num [deflator_eq, bankAccount]

/-- The market when the traded maturity bond is used as numéraire. -/
noncomputable def maturityBondMarket : Market Unit Unit :=
  market.withNumeraire (market.asset ()) (fun t _ ↦ div_pos (bankAccount_pos t) (bankAccount_pos 2))
    (market.asset_adapted ())

/-- The maturity-bond law obtained from the bank-account pricing law. -/
noncomputable def maturityBondMeasure : Measure Unit :=
  numeraireMeasure Q (market.numeraire 2) (market.asset () 2) 1 (market.asset () 0 ())

private theorem maturityBond_density (t : ℝ≥0) (ω : Unit) :
    market.asset () t ω * 1 / (market.asset () 0 () * market.numeraire t ω) = 1 := by
  change (bankAccount t / bankAccount 2) * 1 /
    ((bankAccount 0 / bankAccount 2) * bankAccount t) = 1
  rw [show bankAccount 0 = 1 by norm_num [bankAccount]]
  field_simp [(bankAccount_pos t).ne', (bankAccount_pos 2).ne']

private theorem maturityBondMeasure_eq : maturityBondMeasure = Q := by
  unfold maturityBondMeasure numeraireMeasure numeraireDensity
  have h : (fun ω ↦ ENNReal.ofReal
      (market.asset () 2 ω * 1 / (market.asset () 0 () * market.numeraire 2 ω))) = 1 :=
    funext fun ω ↦ by
      change ENNReal.ofReal
        (market.asset () 2 ω * 1 / (market.asset () 0 () * market.numeraire 2 ω)) = 1
      rw [maturityBond_density, ENNReal.ofReal_one]
  rw [h, withDensity_one]

/-- The already-issued coupon stream is worth 100 at year one under the maturity-bond
numéraire and its pricing law. -/
theorem yearOne_price_using_maturity_bond :
    maturityBondMarket.exDividendPriceAt maturityBondMeasure 1 stream =ᵐ[Q] fun _ ↦ 100 := by
  have hZ : Martingale (fun t ω ↦ market.asset () (min t 2) ω * 1 /
      (market.asset () 0 () * market.numeraire (min t 2) ω)) market.𝓕 Q := by
    simp only [maturityBond_density]
    exact martingale_const _ _ _
  have hint (i : ℕ) : Integrable (fun ω ↦ maturityBondMarket.deflator (dates i) ω *
      (Payoff.const (amounts i) : Payoff Unit).eval (scenarioAt market.asset ω))
      maturityBondMeasure := by
    rw [maturityBondMeasure_eq]
    change Integrable (fun _ : Unit ↦ (bankAccount 0 / bankAccount 2) /
      (bankAccount (dates i) / bankAccount 2) * amounts i) Q
    exact integrable_const _
  refine (Market.exDividendPriceAt_payFlows_withNumeraire (M := market) (Q := Q)
    (fun t _ ↦ div_pos (bankAccount_pos t) (bankAccount_pos 2)) (market.asset_adapted ())
    (b₀ := 1) (n₀ := market.asset () 0 ()) one_pos
    (div_pos (bankAccount_pos 0) (bankAccount_pos 2))
    (fun _ ↦ by change bankAccount 0 = 1; norm_num [bankAccount]) (fun _ ↦ rfl) hZ dates
    (fun i ↦ .const (amounts i)) 2 (fun i _ ↦ by unfold dates; split_ifs <;> norm_num)
    (by simp [Payoff.obsList]) (fun i _ ↦ coupon_integrable i) (fun i _ ↦ hint i) 1).trans ?_
  exact .of_eq yearOne_exDividendPrice

/-- Backward valuation through the last payment gives the issue price of 100. -/
theorem issue_exDividendPrice :
    market.exDividendPriceAt Q 0 stream =ᵐ[Q] fun _ ↦ 100 := by
  have hpay : market.intervalPV 0 2 stream = fun _ ↦ (100 : ℝ) := by
    funext ω
    change (payFlows dates (fun i ↦ .const (amounts i)) 2).pathPV
      (fun d ↦ if 0 < d ∧ d ≤ 2 then market.deflator d ω else 0) (scenarioAt market.asset ω) = _
    rw [pathPV_payFlows]
    norm_num [Finset.sum_range_succ, dates, amounts, deflator_eq, bankAccount, Payoff.eval]
  have htotal : market.intervalPV 0 2 stream +
      (fun ω ↦ market.deflator 2 ω * market.exDividendPriceAt Q 2 stream ω) = fun _ ↦ 100 := by
    rw [hpay, yearTwo_exDividendPrice]
    funext ω
    simp
  filter_upwards [Market.exDividendPriceAt_recursion inputs (zero_le : 0 ≤ (2 : ℝ≥0))] with ω hω
  have hleft : market.deflator 0 ω = 1 := by norm_num [deflator_eq, bankAccount]
  rw [htotal, condExp_const (market.𝓕.le 0), hleft, one_mul] at hω
  exact hω

/-- The cashflow by calendar year, with no payment on the issue date. -/
noncomputable def cashflow (i : ℕ) (_ : Unit) : ℝ := if i = 0 then 0 else amounts (i - 1)

/-- A DCF valuation that has zero ex-payment value after the final payment and an
equivalent martingale measure of the discounted gains must give the year-one value 100. -/
theorem yearOne_dcf_value (V : ℕ → Unit → ℝ)
    (hG : IsEMM (Filtration.const ℕ ⊥ bot_le) Q
      (DCF.discountedGains (fun _ ↦ 1 / 20) cashflow V) 2 Q)
    (hterminal : ∀ ω, V 2 ω = 0) :
    V 1 =ᵐ[Q] fun _ ↦ 100 := by
  let a : ℕ → Payoff Unit := fun i ↦ .const (cashflow i ())
  have hD (i : ℕ) (hi : i ≤ 2) (ω : Unit) :
      market.deflator (i : ℝ≥0) ω = (DCF.discountDenom (fun _ ↦ 1 / 20) 0 i)⁻¹ := by
    rw [deflator_eq, DCF.discountDenom_zero_eq_pow (fun _ _ ↦ rfl)]
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl <;> norm_num [bankAccount]
  have hDCF := DCF.exDividendPriceAt_payFlows_withContinuation (M := market) (a := a)
    (t := 1) (u := 2) (by norm_num) le_rfl hG (by intros; norm_num)
    (fun _ _ ↦ integrable_const _) (fun _ _ ↦ measurable_const) rfl hD
    (fun _ _ _ ↦ rfl) (.const 0) hterminal
  have hPV : market.remainingPV 1 ((payFlows (fun i : ℕ ↦ (i : ℝ≥0)) a 3).both
      (.pay 2 (.const 0))) = market.remainingPV 1 stream := by
    rw [yearOne_remainingPV]
    funext ω
    rw [Market.remainingPV, HasCashflows.remainingPV, HasCashflows.pathPV_contract,
      Contract.pathPV_both, Contract.pathPV_pay, pathPV_payFlows]
    norm_num [Finset.sum_range_succ, a, cashflow, amounts, deflator_eq, bankAccount, Payoff.eval]
  have hPrice : market.exDividendPriceAt Q 1
      ((payFlows (fun i : ℕ ↦ (i : ℝ≥0)) a 3).both (.pay 2 (.const 0))) =
      market.exDividendPriceAt Q 1 stream := by
    unfold Market.exDividendPriceAt
    rw [hPV]
  have hDCF' : market.exDividendPriceAt Q 1
      ((payFlows (fun i : ℕ ↦ (i : ℝ≥0)) a 3).both (.pay 2 (.const 0))) =ᵐ[Q] V 1 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hDCF
  exact hDCF'.symm.trans (.of_eq (hPrice.trans yearOne_exDividendPrice))

/-- The pricing law, the first coupon's effect on the prices, the final ex-dividend value,
and the martingale of deflated gains. -/
theorem sample_checked :
    market.IsPricingMeasure 2 Q ∧
      (market.exDividendPriceAt Q 0 stream =ᵐ[Q] fun _ ↦ 100) ∧
      market.exDividendPriceAt Q 1 stream = (fun _ ↦ 100) ∧
      (market.priceAt Q 1 stream =ᵐ[Q] fun _ ↦ 105) ∧
      market.exDividendPriceAt Q 2 stream = 0 ∧
      (market.cumDividendPriceAt Q 2 stream =ᵐ[Q] fun _ ↦ 105) ∧
      (market.priceAt Q 2 stream =ᵐ[Q] fun _ ↦ 441 / 4) ∧
      Martingale (market.deflatedGains Q stream) market.𝓕 Q :=
  ⟨Rates.isPricingMeasure_deterministicMarket Q bankAccount bankAccount_pos (fun _ ↦ 2) 2,
    issue_exDividendPrice, yearOne_exDividendPrice, yearOne_wholeContractPrice,
    yearTwo_exDividendPrice, yearTwo_cumDividendPrice, yearTwo_wholeContractPrice,
    Market.deflatedGains_martingale inputs⟩

end MathFinLib.Examples.DividendStream
