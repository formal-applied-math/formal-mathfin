/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The prospective reserve before and after a premium

A two-year term policy collects a level premium of 25 in advance at years zero and one.
The insured survives the first year and has probability one half of dying in the second
year. The policy then pays a death benefit of 100 at year two. The reserve immediately
before the second premium is 25, and immediately after receipt it is 50. At issue the
premium-funded policy has zero value before collection of the first premium.

The library's one-date market recognizes the mortality claim at year two, with a unit
numéraire. The financial valuation uses the same mortality law as the actuarial reserve.
The example equates the actuarial reserve at duration one to the cum-dividend value of
the actual cashflow contract. The figures and the mortality model are illustrative.

## References

* [D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life
  Contingent Risks*][DicksonHardyWaters2013], 2nd ed., §§7.3.2–7.3.3 on policy values
  and their recursion.
* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], Theorem 2.4.8.
-/

@[expose] public section

namespace MathFinLib.Examples.PolicyReserve

open MathFinLib MathFinLib.Contracts MathFinLib.SurvivalModel MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The second-year death probability. -/
noncomputable def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The mortality law assigns probability one half to each state. -/
noncomputable def Q : Measure Bool := bernoulliMeasure true false half

instance : IsProbabilityMeasure Q := by
  unfold Q
  infer_instance

/-- Death occurs at the end of year two on one outcome and after maturity on the other. -/
def lifetime (died : Bool) : ℝ := if died then 2 else 3

/-- The realized death benefit in each outcome. -/
def deathBenefit (died : Bool) : ℝ := if died then 100 else 0

/-- The traded mortality claim realizes the death benefit at year two. -/
noncomputable def market : Market Unit Bool :=
  Market.oneDate Q (X := deathBenefit) Measurable.of_discrete 50 0 2

private theorem benefit_mean : (∫ b, deathBenefit b ∂Q) = 50 := by
  rw [Q, integral_bernoulliMeasure]
  norm_num [deathBenefit, half, smul_eq_mul]

/-- The mortality law also prices the one traded claim through the policy's maturity. -/
theorem market_prices : market.IsPricingMeasure 2 Q := by
  apply Market.isPricingMeasure_oneDate .rfl .rfl Integrable.of_finite
  simpa using benefit_mean

private theorem deflator_eq (t : ℝ≥0) (ω : Bool) : market.deflator t ω = 1 := by
  simp [market, Market.oneDate, Market.deflator]

private theorem benefit_asset (ω : Bool) : market.asset () 2 ω = deathBenefit ω :=
  Market.asset_oneDate_self Q Measurable.of_discrete 50 0 2 ω

/-- Payments at issue and renewal are premiums. The last date pays the benefit. -/
def payoff (k : ℕ) : Payoff Unit :=
  if k < 2 then .const (-25) else .obs () 2

/-- Benefits less premiums, as viewed from the insurer's liabilities. -/
noncomputable def policy : Contract Unit := payFlows (fun k ↦ k) payoff 3

/-- The issue-date value is zero, since two premiums fund the expected benefit of 50. -/
theorem issueValue : market.price Q policy = 0 := by
  rw [Market.price_contract, Contract.value_eq_integral]
  change (∫ ω, (payFlows (fun k ↦ k) payoff 3).pathPV
    (fun t ↦ market.deflator t ω) (scenarioAt market.asset ω) ∂Q) = 0
  simp only [pathPV_payFlows, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [deflator_eq, one_mul]
  norm_num [payoff, Payoff.eval]
  rw [integral_add (integrable_const _) Integrable.of_finite]
  simp only [scenarioAt, benefit_asset, benefit_mean]
  rw [integral_const, probReal_univ]
  norm_num

private theorem yearOne_remaining : market.remainingPV 1 policy = deathBenefit := by
  unfold policy
  rw [Market.remainingPV_payFlows]
  funext ω
  rw [Finset.sum_apply, Finset.sum_filter]
  norm_num [Finset.sum_range_succ, deflator_eq, payoff, Payoff.eval, scenarioAt, benefit_asset]

private theorem yearOne_payment : market.paymentAt 1 policy = fun _ ↦ -25 := by
  unfold policy
  rw [Market.paymentAt_payFlows]
  funext ω
  rw [Finset.sum_apply, Finset.sum_filter]
  norm_num [Finset.sum_range_succ, payoff, Payoff.eval]

private theorem yearOne_filtration : market.𝓕 1 = ⊥ :=
  Market.dateFiltration_of_lt (by norm_num : (1 : ℝ≥0) < 2)

/-- The remaining benefit is worth 50 just after the date-1 premium. -/
theorem afterPremium : market.exDividendPriceAt Q 1 policy = fun _ ↦ 50 := by
  unfold Market.exDividendPriceAt
  rw [yearOne_remaining, yearOne_filtration, condExp_bot, benefit_mean]
  funext ω
  norm_num [deflator_eq]

private theorem alive_one : alive lifetime 1 = univ := by
  ext b
  cases b <;> norm_num [alive, lifetime]

private theorem alive_two : alive lifetime 2 = {false} := by
  ext b
  cases b <;> norm_num [alive, lifetime]

private theorem alive_two_mass : Q.real (alive lifetime 2) = 1 / 2 := by
  rw [alive_two, Q, bernoulliMeasure_real_apply_of_notMem_of_mem half
    (measurableSet_singleton _) (by simp) (by simp)]
  norm_num [half]

private theorem secondYearSurvival : survive Q lifetime 1 1 = 1 / 2 := by
  rw [survive_eq_survivalFunction_div Measurable.of_discrete 1 zero_le_one]
  change Q.real (alive lifetime (1 + 1)) / Q.real (alive lifetime 1) = 1 / 2
  rw [show (1 : ℝ) + 1 = 2 by norm_num, alive_two_mass, alive_one, probReal_univ, div_one]

private theorem actuarialReserveOne :
    netReserve Q lifetime 0 1 (fun _ ↦ 100) (fun _ ↦ 25) 0 2 1 = 25 := by
  have h1 : Q (alive lifetime (0 + ((1 : ℕ) : ℝ))) ≠ 0 := by
    rw [Nat.cast_one, zero_add, alive_one, measure_univ]
    exact one_ne_zero
  have h2 : Q (alive lifetime (0 + ((2 : ℕ) : ℝ))) ≠ 0 := by
    norm_num only [Nat.cast_ofNat, zero_add]
    intro hz
    have hm := alive_two_mass
    rw [measureReal_def, hz] at hm
    norm_num at hm
  rw [netReserve_eq Measurable.of_discrete (by norm_num) h1,
    netReserve_self Measurable.of_discrete 1 (fun _ ↦ 100) (fun _ ↦ 25) 0 h2]
  norm_num [die, secondYearSurvival]

/-- The actuarial reserve before the second premium agrees with the cum-dividend market
value of the contract, and the paid premium accounts for the 25 difference. -/
theorem beforePremium :
    market.cumDividendPriceAt Q 1 policy =ᵐ[Q]
      fun _ ↦ netReserve Q lifetime 0 1 (fun _ ↦ 100) (fun _ ↦ 25) 0 2 1 := by
  have hPay : Measurable[market.𝓕 1] (market.paymentAt 1 policy) :=
    yearOne_payment ▸ measurable_const
  have h := Market.cumDividendPriceAt_eq_exDividendPriceAt_add_payment (Q := Q) 1 hPay
    Integrable.of_finite Integrable.of_finite
  filter_upwards [h] with ω hω
  rw [hω, afterPremium, yearOne_payment, actuarialReserveOne]
  norm_num [Pi.add_apply]

end MathFinLib.Examples.PolicyReserve
