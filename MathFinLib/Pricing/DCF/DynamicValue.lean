/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.MarketPricing
public import MathFinLib.Pricing.DynamicValue

/-!
# Ex-dividend valuation of a DCF cutoff schedule

A finite DCF problem represents the cashflows to a cutoff and its continuation as a
claim in the market. With dates on the integer grid, the paid part of the schedule
is exactly the cumulative discounted DCF payments. If the cutoff continuation is
paid at the cutoff, the ex-dividend value at an earlier date is the DCF ex-payment
value under an equivalent martingale measure of the DCF discounted gains. Interpreting
that value as a market price requires the same law to price the traded assets through
the cutoff. Each amount must be known when paid, including the continuation at the
cutoff. The analytic identity only matches the filtrations at the valuation date.

## Main results

* `MathFinLib.DCF.paidPV_payFlows_nat`: cumulative discounted DCF payments are the
  paid part of a dated contract.
* `MathFinLib.DCF.exDividendPriceAt_payFlows_withContinuation`: actual payment and
  continuation payoffs give the cashflow identity used by the conditional DCF pricing theorem.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §1.4.4, Theorem 1.2 and equations (1.9)–(1.10) for the valuation recursion.
  Realizing the cutoff continuation as a dated payment is the library's application.

## Tags

discounted cash flow, cutoff valuation, ex-dividend price, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal BigOperators

namespace MathFinLib.DCF

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω}
  {r : ℕ → ℝ} {CF V : ℕ → Ω → ℝ} {a : ℕ → Payoff ι} {t u : ℕ}

/-- Cumulative discounted DCF cashflows through date `t` are the paid part of the
integer-dated payment contract to cutoff `u`. -/
theorem paidPV_payFlows_nat (htu : t ≤ u)
    (hD : ∀ i ≤ t, ∀ ω, M.deflator i ω = (discountDenom r 0 i)⁻¹)
    (hCFpay : ∀ i ≤ t, ∀ ω, CF i ω = (a i).eval (scenarioAt M.asset ω)) :
    M.paidPV t (payFlows (fun i ↦ i) a (u + 1)) = discountedPayments r CF t := by
  have hfilter : (Finset.range (u + 1)).filter (fun i : ℕ ↦ (i : ℝ≥0) ≤ t) =
      Finset.range (t + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_le, Nat.lt_succ_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans htu, h⟩⟩
  rw [Market.paidPV_payFlows, hfilter, discountedPayments]
  refine Finset.sum_congr rfl fun i hi ↦ funext fun ω ↦ ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Pi.smul_apply, smul_eq_mul, hD i hi' ω, hCFpay i hi' ω]

/-- An actual cutoff schedule delivers the ex-payment value at every date strictly before
the cutoff. It pays `a i` at each integer date through `u` and the continuation at `u`.
The DCF cashflow and continuation processes are realized by the stated payoffs.
This identifies the conditional valuation under `Q`. The market pricing interpretation
requires `M.IsPricingMeasure u Q` and observable, integrable deflated payments. One
sufficient observability condition is that every observation in `a i` dates from at
most `i` and every observation in `b` dates from at most `u`, as for
`Market.CashflowValueInputs.payFlows`. `dynamicValue_payFlows_withContinuation`
(`Pricing/DCF/ScheduleValue.lean`) has these conditions as hypotheses and produces the
valuation inputs. -/
theorem exDividendPriceAt_payFlows_withContinuation {P Q : Measure Ω} {F : Filtration ℕ m}
    {T : ℕ} (htu : t < u) (hu : u ≤ T)
    (hQ : IsEMM F P (discountedGains r CF V) T Q)
    (hr : ∀ i < T, 0 < 1 + r i)
    (hCF : ∀ i ≤ t, Integrable (CF i) Q) (hknown : ∀ i ≤ t, Measurable[F i] (CF i))
    (hF : M.𝓕 t = F t)
    (hD : ∀ i ≤ u, ∀ ω, M.deflator i ω = (discountDenom r 0 i)⁻¹)
    (hCFpay : ∀ i ≤ u, ∀ ω, CF i ω = (a i).eval (scenarioAt M.asset ω))
    (b : Payoff ι) (hV : ∀ ω, V u ω = b.eval (scenarioAt M.asset ω)) :
    M.exDividendPriceAt Q t ((payFlows (fun i ↦ i) a (u + 1)).both (.pay u b)) =ᵐ[Q] V t := by
  let dates : ℕ → ℝ≥0 := fun i ↦ i
  let scheduled := payFlows dates a (u + 1)
  let future := payFlows dates (fun i ↦ if (t : ℝ≥0) < dates i then a i else .const 0) (u + 1)
  have hfuture := Market.remainingPV_payFlows_eq_cashflowPV M dates a (u + 1) (t : ℝ≥0)
  have hpaid : M.paidPV t scheduled = discountedPayments r CF t :=
    paidPV_payFlows_nat htu.le (fun i hi ↦ hD i (hi.trans htu.le))
      (fun i hi ↦ hCFpay i (hi.trans htu.le))
  have hall : M.cashflowPV scheduled = discountedPayments r CF u := by
    funext ω
    unfold scheduled
    rw [Market.cashflowPV, HasCashflows.pathPV_contract, pathPV_payFlows,
      discountedPayments, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp only [dates, Pi.smul_apply, smul_eq_mul, hD i hi', hCFpay i hi']
  have hprice : M.exDividendPriceAt Q t (scheduled.both (.pay u b)) =
      M.priceAt Q t (future.both (.pay u b)) := by
    have heq : M.remainingPV t (scheduled.both (.pay u b)) =
        M.cashflowPV (future.both (.pay u b)) := by
      funext ω
      change HasCashflows.remainingPV _ _ _ _ = _
      have htu' : (t : ℝ≥0) < (u : ℝ≥0) := Nat.cast_lt.mpr htu
      simp only [HasCashflows.remainingPV, HasCashflows.pathPV_contract, Contract.pathPV_both,
        Contract.pathPV_pay, ite_eq_left htu', Market.cashflowPV]
      congr 1
      exact congrFun hfuture ω
    unfold Market.exDividendPriceAt Market.priceAt
    rw [heq]
    rfl
  rw [hprice]
  refine priceAt_eq_of_discountedGains htu.le hu hQ hr hCF hknown hF (hD t htu.le) _ ?_
  change M.cashflowPV (future.both (.pay u b)) =
    discountedGains r CF V u - discountedPayments r CF t
  funext ω
  have hpaidω := congrFun hpaid ω
  have hallω := congrFun hall ω
  have hsplit := congrFun (Market.paidPV_add_remainingPV (M := M) (c := scheduled) (t : ℝ≥0)) ω
  have hfutureω : M.remainingPV t scheduled ω = M.cashflowPV future ω := congrFun hfuture ω
  change M.paidPV t scheduled ω + M.remainingPV t scheduled ω = M.cashflowPV scheduled ω at hsplit
  change (future.both (.pay u b)).pathPV (fun d ↦ M.deflator d ω) (scenarioAt M.asset ω) =
    (discountedGains r CF V u - discountedPayments r CF t) ω
  rw [Contract.pathPV_both, Contract.pathPV_pay]
  change M.cashflowPV future ω + M.deflator u ω * b.eval (scenarioAt M.asset ω) = _
  rw [← hfutureω, hD u le_rfl, ← hV ω]
  simp only [discountedGains, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [hsplit, hpaidω, hallω]

end MathFinLib.DCF
