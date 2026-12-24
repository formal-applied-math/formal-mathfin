/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.ScheduleValue
public import MathFinLib.Pricing.FundedHedge

/-!
# The DCF value is what the hedge account holds

In a market complete on the integer grid up to the cutoff, a DCF schedule with continuation
has a hedge: initial capital equal to its price and bounded predictable holdings. At every date
before the cutoff the value of that account is the DCF discounted gains, that is, the
discounted payments already made plus the discounted DCF value. So the account net of the
payments is the discounted value of the firm's remaining cashflows.

The hypotheses are those of the schedule valuation: a pricing measure of the market under which
the stopped discounted gains are a martingale, and market information equal to DCF information
before the cutoff.

## Main results

* `MathFinLib.DCF.exists_predictable_gains_discountedGains`: price plus hedge gains is the DCF
  discounted gains at every date before the cutoff.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §1.4.4, Theorem 1.2.

## Tags

discounted cash flow, replication, complete market, self-financing, MSC 91G50, JEL G32, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts
open scoped NNReal

namespace MathFinLib.DCF

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {Q : Measure Ω}
  {r : ℕ → ℝ} {CF V : ℕ → Ω → ℝ} {a : ℕ → Payoff ι} {b : Payoff ι} {u : ℕ}

/-- **The hedge of a DCF schedule.** In a market complete on the integer dates up to `u`, there
are bounded predictable holdings whose gains, added to the price of the schedule with its
continuation, give the DCF discounted gains at every date before `u`. -/
theorem exists_predictable_gains_discountedGains [Fintype ι] [IsFiniteMeasure M.P]
    {F : Filtration ℕ m} (hQ : M.IsPricingMeasure u Q)
    (hc : IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 (Nat.mono_cast (α := ℝ≥0)))
      M.P (fun n ↦ M.deflatedVector n) u)
    (hG : Martingale (fun n ↦ discountedGains r CF V (min n u)) F Q)
    (hr : ∀ i < u, 0 < 1 + r i) (hF : ∀ i < u, M.𝓕 i = F i)
    (hD : ∀ i ≤ u, ∀ ω, M.deflator i ω = (discountDenom r 0 i)⁻¹)
    (hCFpay : ∀ i ≤ u, ∀ ω, CF i ω = (a i).eval (scenarioAt M.asset ω))
    (hV : ∀ ω, V u ω = b.eval (scenarioAt M.asset ω))
    (hobs : ∀ i ≤ u, ∀ p ∈ (a i).obsList, p.2 ≤ (i : ℝ≥0))
    (hobsb : ∀ p ∈ b.obsList, p.2 ≤ (u : ℝ≥0))
    (hCF : ∀ i ≤ u, Integrable (CF i) Q) (hVu : Integrable (V u) Q) :
    let c := (payFlows (fun i ↦ i) a (u + 1)).both (.pay u b)
    ∃ φ : ℕ → Ω → EuclideanSpace ℝ ι,
      (∀ n < u, StronglyMeasurable[M.𝓕 n] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ u, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      ∀ t < u, (fun ω ↦ M.price Q c +
        martingaleTransform φ (fun n ↦ M.deflatedVector n) t ω)
          =ᵐ[Q] discountedGains r CF V t := by
  intro c
  obtain ⟨hI, hval⟩ := dynamicValue_payFlows_withContinuation hQ hG hr hF hD hCFpay hV hobs
    hobsb hCF hVu
  have hfix : c.FixedDated := ⟨payFlows_fixedDated _ _ _, trivial⟩
  have hdates : ∀ d ∈ c.dates, d ≤ (u : ℝ≥0) := fun d hd ↦ by
    rcases List.mem_append.mp hd with hd | hd
    · exact dates_payFlows_le _ _ _ (fun i hi ↦ Nat.cast_le.mpr (Nat.le_of_lt_succ hi)) d hd
    · exact (List.mem_singleton.mp hd).le
  have hobsc : ∀ p ∈ c.obsList, p.2 ≤ (u : ℝ≥0) := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact obsList_payFlows_le _ _ _ (fun i hi q hq ↦
        (hobs i (Nat.le_of_lt_succ hi) q hq).trans (Nat.cast_le.mpr (Nat.le_of_lt_succ hi))) p hp
    · exact hobsb p hp
  obtain ⟨φ, hφ, hb, hgain⟩ := hQ.exists_predictable_gains_deflatedGains
    (Nat.mono_cast (α := ℝ≥0)) hc hfix hobsc hdates hI
  exact ⟨φ, hφ, hb, fun t ht ↦ (hgain t ht.le).trans (hval t ht).2⟩

end MathFinLib.DCF
