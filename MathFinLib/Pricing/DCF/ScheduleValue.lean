/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.DynamicValue

/-!
# A DCF schedule with continuation as a traded claim

A DCF cutoff problem pays an amount at each integer date through the cutoff `u` and the
continuation value at `u`. If each amount is observed by its payment date, the continuation by
`u`, and the amounts and continuation are integrable, the schedule satisfies the hypotheses
of dynamic cashflow valuation. Under a pricing measure of the market for which the discounted
gains, stopped at `u`, are a martingale, the deflated gains of the schedule are the DCF
discounted gains at every date before `u`, and its ex-dividend price is the DCF value.

The martingale property of the discounted gains is a hypothesis: pricing the traded assets does
not by itself make a given DCF value process a price. The market information is required to be
the DCF information at the dates before `u`.

## Main results

* `MathFinLib.DCF.cashflowValueInputs_payFlows_withContinuation`: the schedule with its
  continuation satisfies `Market.CashflowValueInputs`.
* `MathFinLib.DCF.dynamicValue_payFlows_withContinuation`: those hypotheses together with the
  ex-dividend price and deflated gains at every date before the cutoff.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §1.4.4, Theorem 1.2.

## Tags

discounted cash flow, dividend stream, ex-dividend price, continuation value, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.DCF

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}
  {r : ℕ → ℝ} {CF V : ℕ → Ω → ℝ} {a : ℕ → Payoff ι} {b : Payoff ι} {u : ℕ}

/-- A cutoff schedule with its continuation satisfies the cashflow valuation hypotheses when
each amount is observed by its payment date, the continuation by the cutoff, and both are
integrable. The deflator is the deterministic DCF discount factor. -/
theorem cashflowValueInputs_payFlows_withContinuation
    (hD : ∀ i ≤ u, ∀ ω, M.deflator i ω = (discountDenom r 0 i)⁻¹)
    (hCFpay : ∀ i ≤ u, ∀ ω, CF i ω = (a i).eval (scenarioAt M.asset ω))
    (hV : ∀ ω, V u ω = b.eval (scenarioAt M.asset ω))
    (hobs : ∀ i ≤ u, ∀ p ∈ (a i).obsList, p.2 ≤ (i : ℝ≥0))
    (hobsb : ∀ p ∈ b.obsList, p.2 ≤ (u : ℝ≥0))
    (hCF : ∀ i ≤ u, Integrable (CF i) Q) (hVu : Integrable (V u) Q) :
    M.CashflowValueInputs Q ((payFlows (fun i ↦ i) a (u + 1)).both (.pay u b)) := by
  refine (Market.CashflowValueInputs.payFlows M (fun i ↦ (i : ℝ≥0)) a (u + 1)
    (fun i hi ↦ hobs i (Nat.le_of_lt_succ hi)) fun i hi ↦ ?_).both
    (Market.CashflowValueInputs.pay hobsb ?_)
  · have hi' := Nat.le_of_lt_succ hi
    refine ((hCF i hi').const_mul (discountDenom r 0 i)⁻¹).congr (.of_forall fun ω ↦ ?_)
    simp only [hD i hi', hCFpay i hi']
  · refine (hVu.const_mul (discountDenom r 0 u)⁻¹).congr (.of_forall fun ω ↦ ?_)
    simp only [hD u le_rfl, hV]

/-- **A DCF schedule with continuation is a claim of the market.** Let `Q` price the market up
to the cutoff `u` and let the DCF discounted gains, stopped at `u`, be a `Q`-martingale. Then
the schedule satisfies the cashflow valuation hypotheses, and at every date `t < u` its
ex-dividend price is the DCF value and its deflated gains are the DCF discounted gains. -/
theorem dynamicValue_payFlows_withContinuation {F : Filtration ℕ m}
    (hQ : M.IsPricingMeasure u Q)
    (hG : Martingale (fun n ↦ discountedGains r CF V (min n u)) F Q)
    (hr : ∀ i < u, 0 < 1 + r i) (hF : ∀ i < u, M.𝓕 i = F i)
    (hD : ∀ i ≤ u, ∀ ω, M.deflator i ω = (discountDenom r 0 i)⁻¹)
    (hCFpay : ∀ i ≤ u, ∀ ω, CF i ω = (a i).eval (scenarioAt M.asset ω))
    (hV : ∀ ω, V u ω = b.eval (scenarioAt M.asset ω))
    (hobs : ∀ i ≤ u, ∀ p ∈ (a i).obsList, p.2 ≤ (i : ℝ≥0))
    (hobsb : ∀ p ∈ b.obsList, p.2 ≤ (u : ℝ≥0))
    (hCF : ∀ i ≤ u, Integrable (CF i) Q) (hVu : Integrable (V u) Q) :
    let c := (payFlows (fun i ↦ i) a (u + 1)).both (.pay u b)
    M.CashflowValueInputs Q c ∧ ∀ t < u, M.exDividendPriceAt Q t c =ᵐ[Q] V t ∧
      M.deflatedGains Q c t =ᵐ[Q] discountedGains r CF V t := by
  intro c
  refine ⟨cashflowValueInputs_payFlows_withContinuation hD hCFpay hV hobs hobsb hCF hVu,
    fun t ht ↦ ?_⟩
  have := hQ.isProb
  have hE : IsEMM F Q (discountedGains r CF V) u Q := ⟨⟨hQ.isProb, .rfl, .rfl⟩, hG⟩
  have hknown : ∀ i ≤ t, Measurable[F i] (CF i) := fun i hi ↦ by
    have hiu := (hi.trans_lt ht).le
    rw [← hF i (hi.trans_lt ht), funext (hCFpay i hiu)]
    exact (a i).measurable_eval_of_obsList_le M.asset
      (fun j s ↦ (M.asset_adapted j s).measurable) (hobs i hiu)
  have hx : M.exDividendPriceAt Q t c =ᵐ[Q] V t :=
    exDividendPriceAt_payFlows_withContinuation ht le_rfl hE hr
      (fun i hi ↦ hCF i (hi.trans ht.le)) hknown (hF t ht) hD hCFpay b hV
  have hpaid : M.paidPV t c = discountedPayments r CF t := by
    rw [← paidPV_payFlows_nat (M := M) (a := a) ht.le (fun i hi ↦ hD i (hi.trans ht.le))
      (fun i hi ↦ hCFpay i (hi.trans ht.le))]
    funext ω
    have htu : ¬ (u : ℝ≥0) ≤ t := not_le.mpr (Nat.cast_lt.mpr ht)
    simp only [c, Market.paidPV, HasCashflows.paidPV, HasCashflows.pathPV_contract,
      Contract.pathPV_both, Contract.pathPV_pay, ite_eq_right htu, zero_mul, add_zero]
  refine ⟨hx, hx.mono fun ω hω ↦ ?_⟩
  simp only [Market.deflatedGains, discountedGains, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hpaid, hω, hD t ht.le, add_comm]

end MathFinLib.DCF
