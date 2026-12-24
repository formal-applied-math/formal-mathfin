/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Contracts.Adapted
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# Ex-dividend prices and deflated gains of dated cashflows

A claim is a finite list of dated cashflows on each scenario, interpreted by `HasCashflows`.
At date `t`, payments through `t` have been made. The ex-dividend price conditions the
deflated payments strictly after `t` and converts the result to date-`t` units. The deflated
gains add back the payments already made, in deflated units.

The cashflow interpreter does not impose adaptedness. To identify gains with the conditional
expectation of the total deflated cashflows, the total and the cumulative paid amounts must
be integrable and the latter known at each date. For a `payFlows` schedule the latter
condition follows from each payoff observing the model only at or before its payment date.
The martingale and recursion hold under any measure satisfying the analytic hypotheses.
For market pricing, the measure is a pricing measure on the claim's horizon.

## Main definitions

* `HasCashflows.paidPV`, `HasCashflows.remainingPV`, `HasCashflows.intervalPV`: the deflated
  payments through a date, after a date, and over a left-open, right-closed interval.
* `Market.exDividendPriceAt`: the conditional price of the remaining cashflows.
* `Market.cumDividendPriceAt`: the conditional price of the current and remaining payments.
* `Market.deflatedGains`: deflated ex-dividend value plus deflated payments already made.
* `Market.CashflowValueInputs`: adaptedness and integrability for the cashflow valuation.

## Main results

* `Market.deflatedGains_martingale`: the deflated gains are a martingale.
* `Market.exDividendPriceAt_recursion`: earlier ex-dividend value from later value and
  intervening payments.
* `Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment`: add the known current
  payment to the ex-dividend price.
* `Market.deflator_mul_priceAt_ae_eq_deflatedGains`: the deflated conditional price of a whole
  contract is its deflated gains.
* `Market.CashflowValueInputs.pay`, `Market.CashflowValueInputs.both`: the hypotheses for a
  single payment, and for two contracts held together.
* `Market.priceAt_eq_exDividendPriceAt_add_paid`: the existing whole-contract conditional
  price decomposes into ex-dividend value and the paid amount, both in date-`t` units.
* `Market.CashflowValueInputs.payFlows`: the analytic hypotheses for a payment schedule.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  Theorem 2.4.8, where the value before the current payment is the sum of that payment
  and the value of future payments.
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2.

## Tags

dated cashflows, dividend stream, ex-dividend price, conditional valuation, martingale,
MSC 91G20, MSC 60G44, JEL G12
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

namespace MathFinLib.Contracts.HasCashflows

variable {ι C : Type*} [HasCashflows ι C]

/-- The discounted value along a scenario of payments dated at or before `t`. -/
noncomputable def paidPV (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) (t : ℝ≥0) : ℝ :=
  pathPV (fun u ↦ if u ≤ t then D u else 0) s c

/-- The discounted value along a scenario of payments dated strictly after `t`. -/
noncomputable def remainingPV (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) (t : ℝ≥0) : ℝ :=
  pathPV (fun u ↦ if t < u then D u else 0) s c

/-- The discounted value along a scenario of payments dated in `(t, u]`. -/
noncomputable def intervalPV (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) (t u : ℝ≥0) : ℝ :=
  pathPV (fun v ↦ if t < v ∧ v ≤ u then D v else 0) s c

/-- Present value along a scenario is additive in the discount function. -/
theorem pathPV_add_deflator (D E : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) :
    pathPV (D + E) s c = pathPV D s c + pathPV E s c := by
  simp only [pathPV, Pi.add_apply, add_mul, List.sum_map_add]

/-- Paid and remaining payments together have the whole claim's present value. -/
theorem paidPV_add_remainingPV (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) (t : ℝ≥0) :
    paidPV D s c t + remainingPV D s c t = pathPV D s c := by
  rw [paidPV, remainingPV, ← pathPV_add_deflator]
  congr 1
  funext v
  simp only [Pi.add_apply, ← not_le]
  by_cases hv : v ≤ t <;> simp [hv]

/-- Payments through a later cutoff consist of payments through the earlier cutoff and
payments over the intervening interval. -/
theorem paidPV_add_intervalPV (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) {t u : ℝ≥0} (htu : t ≤ u) :
    paidPV D s c t + intervalPV D s c t u = paidPV D s c u := by
  rw [paidPV, intervalPV, paidPV, ← pathPV_add_deflator]
  congr 1
  funext v
  simp only [Pi.add_apply, ← not_le]
  by_cases hv : v ≤ t
  · simp [hv, hv.trans htu]
  · simp [hv]

/-- The remaining present value vanishes once every payment date has been reached. -/
theorem remainingPV_eq_zero_of_dates_le (D : ℝ≥0 → ℝ) (s : Scenario ι) (c : C) {t : ℝ≥0}
    (ht : ∀ p ∈ cashflows c s, p.1 ≤ t) : remainingPV D s c t = 0 := by
  unfold remainingPV pathPV
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  simp [not_lt.mpr (ht p hp)]

end MathFinLib.Contracts.HasCashflows

namespace MathFinLib.Market

open Contracts

variable {ι Ω C : Type*} {m : MeasurableSpace Ω} [HasCashflows ι C]
variable (M : Market ι Ω)

/-- The total deflated cashflows of a claim along each outcome. Its expectation is
`Market.price`. -/
noncomputable def cashflowPV (c : C) : Ω → ℝ :=
  fun ω ↦ HasCashflows.pathPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω) c

/-- The sum of cashflows payable exactly at `t`, in date-`t` units. -/
noncomputable def paymentAt (t : ℝ≥0) (c : C) : Ω → ℝ :=
  fun ω ↦ HasCashflows.pathPV (fun u ↦ if u = t then 1 else 0) (scenarioAt M.asset ω) c

/-- The cumulative deflated payments through `t`, including payments made at `t`. -/
noncomputable def paidPV (t : ℝ≥0) (c : C) : Ω → ℝ :=
  fun ω ↦ HasCashflows.paidPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω) c t

/-- The deflated payments strictly after `t`, along each outcome. -/
noncomputable def remainingPV (t : ℝ≥0) (c : C) : Ω → ℝ :=
  fun ω ↦ HasCashflows.remainingPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω) c t

/-- The deflated payments over `(s, t]`, along each outcome. -/
noncomputable def intervalPV (s t : ℝ≥0) (c : C) : Ω → ℝ :=
  fun ω ↦ HasCashflows.intervalPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω) c s t

/-- The date-`t` value of the payments strictly after `t`. The conditional expectation
is under `Q` and the deflator converts it to date-`t` units. -/
noncomputable def exDividendPriceAt (Q : Measure Ω) (t : ℝ≥0) (c : C) : Ω → ℝ :=
  fun ω ↦ Q[M.remainingPV t c | M.𝓕 t] ω / M.deflator t ω

/-- The date-`t` value of the current payment together with the payments strictly after `t`. -/
noncomputable def cumDividendPriceAt (Q : Measure Ω) (t : ℝ≥0) (c : C) : Ω → ℝ :=
  fun ω ↦ Q[(fun v ↦ M.deflator t v * M.paymentAt t c v) + M.remainingPV t c | M.𝓕 t] ω
    / M.deflator t ω

/-- The deflated ex-dividend value plus all deflated payments made through the valuation date. -/
noncomputable def deflatedGains (Q : Measure Ω) (c : C) (t : ℝ≥0) : Ω → ℝ :=
  M.paidPV t c + fun ω ↦ M.deflator t ω * M.exDividendPriceAt Q t c ω

/-- Analytic inputs for dynamic valuation, with cumulative payments known by each date.
Integrability of the total alone can miss integrability of its paid part when signed
payments cancel. -/
structure CashflowValueInputs (Q : Measure Ω) (c : C) : Prop where
  /-- The total deflated payments are integrable. -/
  total_integrable : Integrable (M.cashflowPV c) Q
  /-- The cumulative deflated payments are integrable at every date. -/
  paid_integrable : ∀ t, Integrable (M.paidPV t c) Q
  /-- Cumulative deflated payments are known at the date they have been made. -/
  paid_adapted : StronglyAdapted M.𝓕 fun t ↦ M.paidPV t c

variable {M} {Q : Measure Ω} {c : C}

/-- The original pricing functional averages the total deflated cashflows. -/
theorem price_eq_integral_cashflowPV : M.price Q c = ∫ ω, M.cashflowPV c ω ∂Q :=
  rfl

/-- The total deflated cashflows split into paid and remaining payments at any date. -/
theorem paidPV_add_remainingPV (t : ℝ≥0) : M.paidPV t c + M.remainingPV t c = M.cashflowPV c :=
  funext fun _ ↦ HasCashflows.paidPV_add_remainingPV _ _ _ _

/-- Advancing the cutoff adds the deflated payments over the intervening interval. -/
theorem paidPV_add_intervalPV {s t : ℝ≥0} (hst : s ≤ t) :
    M.paidPV s c + M.intervalPV s t c = M.paidPV t c :=
  funext fun _ ↦ HasCashflows.paidPV_add_intervalPV _ _ _ hst

/-- Remaining payments are integrable as the difference of total and paid payments. -/
theorem CashflowValueInputs.remaining_integrable (h : M.CashflowValueInputs Q c) (t : ℝ≥0) :
    Integrable (M.remainingPV t c) Q := by
  rw [eq_sub_of_add_eq' (paidPV_add_remainingPV (M := M) (c := c) t)]
  exact h.total_integrable.sub (h.paid_integrable t)

/-- Ex-dividend prices are adapted to the market filtration. -/
theorem stronglyMeasurable_exDividendPriceAt (t : ℝ≥0) :
    StronglyMeasurable[M.𝓕 t] (M.exDividendPriceAt Q t c) := by
  have hce : Measurable[M.𝓕 t] (Q[M.remainingPV t c | M.𝓕 t]) :=
    stronglyMeasurable_condExp.measurable
  exact (hce.div (M.stronglyMeasurable_deflator t).measurable).stronglyMeasurable

/-- Deflating the ex-dividend price gives the conditional expectation of the remaining
deflated payments. -/
theorem deflator_mul_exDividendPriceAt (t : ℝ≥0) :
    (fun ω ↦ M.deflator t ω * M.exDividendPriceAt Q t c ω) = Q[M.remainingPV t c | M.𝓕 t] := by
  funext ω
  exact mul_div_cancel₀ _ (M.deflator_pos t ω).ne'

section Conditional

variable [SigmaFiniteFiltration Q M.𝓕]

/-- Deflated gains equal the conditional expectation of the total deflated payments. -/
theorem deflatedGains_ae_eq_condExp (h : M.CashflowValueInputs Q c) (t : ℝ≥0) :
    M.deflatedGains Q c t =ᵐ[Q] Q[M.cashflowPV c | M.𝓕 t] := by
  unfold deflatedGains
  rw [deflator_mul_exDividendPriceAt, ← paidPV_add_remainingPV t]
  refine ((condExp_add (h.paid_integrable t) (h.remaining_integrable t) (M.𝓕 t)).trans ?_).symm
  rw [condExp_of_stronglyMeasurable (M.𝓕.le t) (h.paid_adapted t) (h.paid_integrable t)]

/-- Deflated ex-dividend value plus cumulative deflated payments is a martingale. -/
theorem deflatedGains_martingale (h : M.CashflowValueInputs Q c) :
    Martingale (M.deflatedGains Q c) M.𝓕 Q := by
  refine (martingale_condExp (M.cashflowPV c) M.𝓕 Q).congr_ae
    (fun t ↦ ?_) (fun t ↦ (deflatedGains_ae_eq_condExp h t).symm)
  rw [deflatedGains, deflator_mul_exDividendPriceAt]
  exact (h.paid_adapted t).add stronglyMeasurable_condExp

/-- With integrable deflated current and remaining payments and the current payment known
on its date, the cum-dividend price adds that payment to the ex-dividend price. -/
theorem cumDividendPriceAt_eq_exDividendPriceAt_add_payment (t : ℝ≥0)
    (hknown : Measurable[M.𝓕 t] (M.paymentAt t c))
    (hcurrent : Integrable (fun ω ↦ M.deflator t ω * M.paymentAt t c ω) Q)
    (hremaining : Integrable (M.remainingPV t c) Q) :
    M.cumDividendPriceAt Q t c =ᵐ[Q] M.exDividendPriceAt Q t c + M.paymentAt t c := by
  have hmeas : StronglyMeasurable[M.𝓕 t] (fun ω ↦ M.deflator t ω * M.paymentAt t c ω) :=
    ((M.stronglyMeasurable_deflator t).measurable.mul hknown).stronglyMeasurable
  have hce := condExp_add hcurrent hremaining (M.𝓕 t)
  rw [condExp_of_stronglyMeasurable (M.𝓕.le t) hmeas hcurrent] at hce
  filter_upwards [hce] with ω hω
  change Q[(fun v ↦ M.deflator t v * M.paymentAt t c v) + M.remainingPV t c | M.𝓕 t] ω /
    M.deflator t ω = (Q[M.remainingPV t c | M.𝓕 t] ω / M.deflator t ω) + M.paymentAt t c ω
  rw [hω, Pi.add_apply, add_div, mul_comm (M.deflator t ω),
    mul_div_cancel_right₀ _ (M.deflator_pos t ω).ne', add_comm]

/-- The deflated conditional price of a whole contract at `t` is its deflated gains: the
deflated ex-dividend value plus the deflated payments already made. -/
theorem deflator_mul_priceAt_ae_eq_deflatedGains {c' : Contract ι}
    (h : M.CashflowValueInputs Q c') (t : ℝ≥0) :
    (fun ω ↦ M.deflator t ω * M.priceAt Q t c' ω) =ᵐ[Q] M.deflatedGains Q c' t := by
  filter_upwards [deflatedGains_ae_eq_condExp h t] with ω hω
  rw [hω, M.deflator_mul_priceAt]
  rfl

/-- The existing whole-contract conditional price at `t` is the ex-dividend price plus
payments made through `t`, with the latter also expressed in date-`t` units. -/
theorem priceAt_eq_exDividendPriceAt_add_paid {c' : Contract ι}
    (h : M.CashflowValueInputs Q c') (t : ℝ≥0) :
    M.priceAt Q t c' =ᵐ[Q] M.exDividendPriceAt Q t c' +
      fun ω ↦ M.paidPV t c' ω / M.deflator t ω := by
  filter_upwards [deflator_mul_priceAt_ae_eq_deflatedGains h t] with ω hω
  change M.deflator t ω * M.priceAt Q t c' ω =
    M.paidPV t c' ω + M.deflator t ω * M.exDividendPriceAt Q t c' ω at hω
  rw [Pi.add_apply]
  refine mul_left_cancel₀ (M.deflator_pos t ω).ne' (hω.trans ?_)
  rw [mul_add, mul_div_cancel₀ _ (M.deflator_pos t ω).ne', add_comm]

/-- The deflated ex-dividend price at `s` is the conditional expectation of deflated
payments in `(s, t]` plus the deflated continuation value at `t`. -/
theorem exDividendPriceAt_recursion (h : M.CashflowValueInputs Q c) {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ M.deflator s ω * M.exDividendPriceAt Q s c ω) =ᵐ[Q]
      Q[M.intervalPV s t c + (fun ω ↦ M.deflator t ω * M.exDividendPriceAt Q t c ω) | M.𝓕 s] := by
  have hM := deflatedGains_martingale h
  have hpay : M.intervalPV s t c + (fun ω ↦ M.deflator t ω * M.exDividendPriceAt Q t c ω) =
      M.deflatedGains Q c t - M.paidPV s c := by
    rw [deflatedGains, ← paidPV_add_intervalPV hst]
    abel
  rw [hpay]
  refine ((condExp_sub (hM.integrable t) (h.paid_integrable s) _).trans ?_).symm
  rw [condExp_of_stronglyMeasurable (M.𝓕.le s) (h.paid_adapted s) (h.paid_integrable s)]
  filter_upwards [hM.condExp_ae_eq hst] with ω hω
  change Q[M.deflatedGains Q c t | M.𝓕 s] ω - M.paidPV s c ω = _
  rw [hω]
  simp [deflatedGains]

end Conditional

/-- After all payments have been made the ex-dividend price is zero. -/
theorem exDividendPriceAt_eq_zero_of_dates_le (t : ℝ≥0)
    (ht : ∀ ω, ∀ p ∈ HasCashflows.cashflows c (scenarioAt M.asset ω), p.1 ≤ t) :
    M.exDividendPriceAt Q t c = 0 := by
  have hv : M.remainingPV t c = 0 :=
    funext fun ω ↦ HasCashflows.remainingPV_eq_zero_of_dates_le _ _ _ (ht ω)
  funext ω
  change Q[M.remainingPV t c | M.𝓕 t] ω / M.deflator t ω = 0
  rw [hv, condExp_zero]
  exact zero_div _

/-- The empty contract satisfies the cashflow valuation hypotheses. -/
theorem CashflowValueInputs.zero : M.CashflowValueInputs Q (Contract.zero : Contract ι) := by
  have htot : M.cashflowPV (Contract.zero : Contract ι) = 0 := by
    funext ω
    simp [cashflowPV, HasCashflows.pathPV_contract, Contract.pathPV, Contract.cashflows]
  have hpaid (t : ℝ≥0) : M.paidPV t (Contract.zero : Contract ι) = 0 := by
    funext ω
    simp [paidPV, HasCashflows.paidPV, HasCashflows.pathPV_contract, Contract.pathPV,
      Contract.cashflows]
  refine ⟨htot ▸ integrable_zero _ _ _, fun t ↦ hpaid t ▸ integrable_zero _ _ _, fun t ↦ ?_⟩
  change StronglyMeasurable[M.𝓕 t] (M.paidPV t (Contract.zero : Contract ι))
  rw [hpaid]
  exact stronglyMeasurable_zero

/-- A single payment at `d`, observed by `d` and with integrable deflated value, satisfies
the cashflow valuation hypotheses. -/
theorem CashflowValueInputs.pay {d : ℝ≥0} {a : Payoff ι} (hobs : ∀ p ∈ a.obsList, p.2 ≤ d)
    (hint : Integrable (fun ω ↦ M.deflator d ω * a.eval (scenarioAt M.asset ω)) Q) :
    M.CashflowValueInputs Q (Contract.pay d a) := by
  have hpaid (t : ℝ≥0) : M.paidPV t (Contract.pay d a) =
      if d ≤ t then fun ω ↦ M.deflator d ω * a.eval (scenarioAt M.asset ω) else 0 := by
    funext ω
    rw [paidPV, HasCashflows.paidPV, HasCashflows.pathPV_contract, Contract.pathPV_pay]
    split_ifs <;> simp
  refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine hint.congr (.of_forall fun ω ↦ ?_)
    rw [cashflowPV, HasCashflows.pathPV_contract, Contract.pathPV_pay]
  · rw [hpaid]
    split_ifs
    exacts [hint, integrable_zero _ _ _]
  · change StronglyMeasurable[M.𝓕 t] (M.paidPV t (Contract.pay d a))
    rw [hpaid]
    split_ifs with h
    · exact (((M.stronglyMeasurable_deflator d).measurable.mul
        (a.measurable_eval_of_obsList_le M.asset
          (fun j u ↦ (M.asset_adapted j u).measurable) hobs)).stronglyMeasurable).mono
        (M.𝓕.mono h)
    · exact stronglyMeasurable_zero

/-- The cashflow valuation hypotheses are closed under holding two contracts together. -/
theorem CashflowValueInputs.both {c d : Contract ι} (hc : M.CashflowValueInputs Q c)
    (hd : M.CashflowValueInputs Q d) : M.CashflowValueInputs Q (c.both d) := by
  have htot : M.cashflowPV (c.both d) = M.cashflowPV c + M.cashflowPV d := by
    funext ω
    simp only [cashflowPV, Pi.add_apply, HasCashflows.pathPV_contract, Contract.pathPV_both]
  have hpaid (t : ℝ≥0) : M.paidPV t (c.both d) = M.paidPV t c + M.paidPV t d := by
    funext ω
    simp only [paidPV, HasCashflows.paidPV, Pi.add_apply, HasCashflows.pathPV_contract,
      Contract.pathPV_both]
  refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [htot]
    exact hc.total_integrable.add hd.total_integrable
  · rw [hpaid]
    exact (hc.paid_integrable t).add (hd.paid_integrable t)
  · change StronglyMeasurable[M.𝓕 t] (M.paidPV t (c.both d))
    rw [hpaid]
    exact (hc.paid_adapted t).add (hd.paid_adapted t)

section Schedule

variable (M) (dates : ℕ → ℝ≥0) (a : ℕ → Payoff ι) (n : ℕ)

/-- A paid prefix sums exactly the schedule entries dated at or before the cutoff. The
schedule may be unsorted and can contain several payments on one date. -/
theorem paidPV_payFlows (t : ℝ≥0) :
    M.paidPV t (payFlows dates a n) =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ dates i ≤ t),
        fun ω ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω) := by
  funext ω
  rw [paidPV, HasCashflows.paidPV, HasCashflows.pathPV_contract, pathPV_payFlows,
    Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : dates i ≤ t <;> simp [hi]

/-- The deflated remaining payments of a schedule sum exactly the entries strictly after
the valuation date. -/
theorem remainingPV_payFlows (t : ℝ≥0) :
    M.remainingPV t (payFlows dates a n) =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ t < dates i),
        fun ω ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω) := by
  funext ω
  rw [remainingPV, HasCashflows.remainingPV, HasCashflows.pathPV_contract, pathPV_payFlows,
    Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : t < dates i <;> simp [hi]

/-- The strictly future part of a schedule is obtained by setting all paid payoffs to zero. -/
theorem remainingPV_payFlows_eq_cashflowPV (t : ℝ≥0) :
    M.remainingPV t (payFlows dates a n) =
      M.cashflowPV (payFlows dates (fun i ↦ if t < dates i then a i else .const 0) n) := by
  rw [remainingPV_payFlows]
  funext ω
  rw [Finset.sum_apply, Finset.sum_filter, cashflowPV, HasCashflows.pathPV_contract,
    pathPV_payFlows]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : t < dates i <;> simp [hi, Payoff.eval]

/-- The current payment of a schedule sums exactly the entries dated at the cutoff. -/
theorem paymentAt_payFlows (t : ℝ≥0) :
    M.paymentAt t (payFlows dates a n) =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ dates i = t),
        fun ω ↦ (a i).eval (scenarioAt M.asset ω) := by
  funext ω
  rw [paymentAt, HasCashflows.pathPV_contract, pathPV_payFlows, Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : dates i = t <;> simp [hi]

/-- For a schedule with integrable deflated payments, payment-date adaptedness follows
from checking that each payoff's observation dates are at or before its own payment date. -/
theorem CashflowValueInputs.payFlows
    (hobs : ∀ i < n, ∀ p ∈ (a i).obsList, p.2 ≤ dates i)
    (hint : ∀ i < n, Integrable
      (fun ω ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)) Q) :
    M.CashflowValueInputs Q (Contracts.payFlows dates a n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    exact (ih (fun i hi ↦ hobs i (hi.trans n.lt_succ_self))
      fun i hi ↦ hint i (hi.trans n.lt_succ_self)).both
        (.pay (hobs n n.lt_succ_self) (hint n n.lt_succ_self))

/-- The ex-dividend price of a schedule is the sum of the conditional values of the
payments still due, re-expressed at the valuation date. -/
theorem exDividendPriceAt_payFlows
    (hint : ∀ i < n, Integrable
      (fun ω ↦ M.deflator (dates i) ω * (a i).eval (scenarioAt M.asset ω)) Q) (t : ℝ≥0) :
    M.exDividendPriceAt Q t (payFlows dates a n) =ᵐ[Q] fun ω ↦
      (∑ i ∈ (Finset.range n).filter (fun i ↦ t < dates i),
        Q[fun v ↦ M.deflator (dates i) v * (a i).eval (scenarioAt M.asset v) | M.𝓕 t] ω)
        / M.deflator t ω := by
  unfold exDividendPriceAt
  rw [remainingPV_payFlows]
  have hce := condExp_finsetSum (s := (Finset.range n).filter (fun i ↦ t < dates i))
    (fun i hi ↦ hint i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) (M.𝓕 t)
  filter_upwards [hce] with ω hω
  rw [hω, Finset.sum_apply]

end Schedule

end MathFinLib.Market
