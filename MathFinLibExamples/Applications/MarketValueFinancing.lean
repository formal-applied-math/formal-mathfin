/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Can the same WACC support two firm values?

In Andreas Löffler's deterministic financing scenario from PR #857, the risk-free rate is
`1/5`, the tax rate and market-value debt fraction are `1/2`, and unlevered after-tax cash
flow is `3/20`. We put that scenario on a one-state market with the same subjective and
pricing measure. The constant tax tariff treats a negative liability as a refund. Quotes of
1 and 2 at date zero both satisfy the ordinary firm pricing recursion and pass ordinary
transversality for firm value and debt. Both imply a WACC of `3/20` at every date. The adjusted
continuation selects 1. For the quote of 2, the date-zero adjusted continuation tends to 1,
and the one-period WACC correction cancels even though the next-date remainder is positive.

## Main results

* `ordinary_pricing_and_limits` verifies the ordinary checks for each nonnegative coefficient.
* `unlevered_price` identifies the ordinary transversal value of the unlevered firm.
* `adjusted_limit_selects_one` identifies the quote that passes adjusted transversality.
* `one_has_wacc` obtains the WACC of the selected firm using the perpetual adjustment theorem.
* `two_has_same_wacc` calculates the WACC and continuation of the higher quote.
* `quotes_at_zero` compares the initial values and their adjusted transversality checks.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Problem 1.10 and Theorem 2.13 (nonuniqueness and finite-life financing background).
* [J. A. Miles and J. R. Ezzell, *The Weighted Average Cost of Capital, Perfect Capital
  Markets, and Project Life: A Clarification*][MilesEzzell1980].

## Tags

discounted cash flow, market-value debt, Miles–Ezzell, WACC, transversality, MSC 91G50, JEL G32
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace MathFinLib.Examples.MarketValueFinancing

open DCF DCF.LaitenbergerLoeffler DCF.MilesEzzellDeterministicExample

noncomputable section

/-- The subjective and pricing laws coincide on the one-state market. -/
def law : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))

/-- The single state is known at every valuation date. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥

/-- Constant risk-free net rate. -/
def riskFree : ℕ → ℝ := fun _ ↦ 1 / 5

/-- Constant firm income tax tariff. -/
def tariff : ℝ → ℝ := fun _ ↦ 1 / 2

/-- The fraction of current market value funded by debt. -/
def debtFraction : ℕ → ℝ := fun _ ↦ 1 / 2

/-- The discount rate after moving the interest tax shield into the pricing factor. -/
def adjustedRate (t : ℕ) : ℝ := riskFree t - (1 / 2) * riskFree t * debtFraction t

/-- Pretax cash flow and the unlevered taxable base are both `3/10` at every date. -/
def earnings : ℕ → Unit → ℝ := fun _ _ ↦ 3 / 10

/-- The deterministic family interpreted as a process on one state. -/
def offeredValue (c : ℝ) (t : ℕ) (_ : Unit) : ℝ := value c t

/-- Debt issued at each date in Löffler's deterministic scenario. -/
def offeredDebt (c : ℝ) (t : ℕ) (_ : Unit) : ℝ := debt c t

/-- Deduct risk-free debt interest from the levered firm's taxable base. -/
def leveredBase (c : ℝ) (t : ℕ) (w : Unit) : ℝ :=
  earnings t w - debtInterest (offeredDebt c) riskFree t w

/-- The unlevered perpetuity with cash flow `3/20` and net return `1/5`. -/
def unleveredValue : ℕ → Unit → ℝ := fun _ _ ↦ 3 / 4

local notation "CFu" => firmCashFlowAfterTax tariff earnings earnings

private theorem unit_const (f : Unit → ℝ) : f = fun _ ↦ f () :=
  funext fun w ↦ congrArg f (Subsingleton.elim w ())

private theorem unit_integrable (f : Unit → ℝ) : Integrable f law := by
  rw [unit_const f]
  exact integrable_const _

private theorem unit_measurable {m : MeasurableSpace Unit} (f : Unit → ℝ) : Measurable[m] f := by
  rw [unit_const f]
  exact measurable_const

private theorem condExp_unit (t : ℕ) (f : Unit → ℝ) : law[f | information t] = f :=
  (congrArg (fun g ↦ law[g | information t]) (unit_const f)).trans
    ((condExp_const (information.le t) (f ())).trans (unit_const f).symm)

private theorem law_equiv : IsEquivProbMeasure law law :=
  ⟨inferInstance, .rfl, .rfl⟩

private theorem unit_ae_iff {p : Unit → Prop} : (∀ᵐ w ∂law, p w) ↔ p () := by
  rw [law, ae_dirac_eq]
  exact Filter.eventually_pure

private theorem ordinary_denom (t n : ℕ) :
    discountDenom riskFree t (t + n) = (6 / 5 : ℝ) ^ n := by
  unfold riskFree
  rw [discountDenom_const_add, show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num]

private theorem adjustedRate_const : adjustedRate = fun _ ↦ 3 / 20 := by
  funext t
  norm_num [adjustedRate, riskFree, debtFraction]

private theorem offered_pos {c : ℝ} (hc : 0 ≤ c) (t : ℕ) (w : Unit) :
    0 < offeredValue c t w := by
  unfold offeredValue value
  positivity

private theorem unlevered_cash (t : ℕ) (w : Unit) : CFu t w = 3 / 20 := by
  norm_num [firmCashFlowAfterTax, firmIncomeTax, tariff, earnings]

private theorem flat_growth (t : ℕ) :
    law[CFu (t + 1) | information t] =ᵐ[law] (1 + (0 : ℝ)) • CFu t := by
  rw [condExp_unit]
  apply ae_of_all law
  intro w
  change CFu (t + 1) w = (1 + (0 : ℝ)) * CFu t w
  norm_num [unlevered_cash]

private theorem debt_ratio {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    debtRatio (offeredDebt c) (offeredValue c) t =ᵐ[law] fun _ ↦ debtFraction t := by
  apply ae_of_all law
  intro w
  have hn : value c t ≠ 0 := (offered_pos hc t w).ne'
  change (value c t / 2) / value c t = 1 / 2
  field_simp [hn]

private theorem ordinary_step (c : ℝ) (t : ℕ) :
    (1 + riskFree t) • offeredValue c t =ᵐ[law]
      law[firmCashFlowAfterTax tariff (leveredBase c) earnings (t + 1) +
        offeredValue c (t + 1) | information t] := by
  rw [condExp_unit]
  apply ae_of_all law
  intro w
  change (1 + riskFree t) * value c t =
    firmCashFlowAfterTax tariff (leveredBase c) earnings (t + 1) w + value c (t + 1)
  have hcash : firmCashFlowAfterTax tariff (leveredBase c) earnings (t + 1) w =
      3 / 20 + (1 / 2) * (1 / 5) * debt c t := by
    unfold firmCashFlowAfterTax firmIncomeTax tariff leveredBase
    simp only [debtInterest, riskFree, offeredDebt, earnings]
    ring
  rw [hcash]
  simpa only [riskFree, show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] using (pricing_step c t).1

private theorem adjusted_step {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    (1 + adjustedRate t) • offeredValue c t =ᵐ[law]
      law[CFu (t + 1) + offeredValue c (t + 1) | information t] :=
  marketValueFinancing_pricingStep (τ₀ := 1 / 2) (Bu := earnings) (Xu := earnings)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (unit_integrable _)
    (unit_integrable _) (unit_measurable _) (ae_of_all law fun w ↦ (offered_pos hc t w).ne')
    (debt_ratio hc t) (ordinary_step c t)

private theorem risk_free_inputs {CF V : ℕ → Unit → ℝ}
    (hv : ∀ t w, V t w ≠ 0)
    (hs : ∀ t, (1 + riskFree t) • V t =ᵐ[law] law[CF (t + 1) + V (t + 1) | information t])
    (T : ℕ) : ValuationInputs law information CF V riskFree T where
  cash_integrable _ _ := unit_integrable _
  value_integrable _ _ := unit_integrable _
  value_measurable _ _ := unit_measurable _
  value_ne_zero t _ := ae_of_all law (hv t)
  gross_ne_zero _ _ := by norm_num [riskFree]
  deterministic t _ := (return_iff_grossValue (ae_of_all law (hv t))).mpr (hs t)

/-- Ordinary pricing and both ordinary risk-free continuation checks hold for every
nonnegative coefficient, which includes the offers with initial values 1 and 2. -/
theorem ordinary_pricing_and_limits {c : ℝ} (hc : 0 ≤ c) :
    (∀ T, ValuationInputs law information (firmCashFlowAfterTax tariff (leveredBase c) earnings)
      (offeredValue c) riskFree T) ∧
    TV law information (offeredValue c) riskFree ∧ TV law information (offeredDebt c) riskFree := by
  refine ⟨risk_free_inputs (fun t w ↦ (offered_pos hc t w).ne') (ordinary_step c), ?_, ?_⟩
  · intro t
    exact ae_of_all law fun _ ↦ by
      simpa only [condExp_unit, ordinary_denom, offeredValue] using ordinary_transversality c t
  · intro t
    exact ae_of_all law fun _ ↦ by
      simpa only [condExp_unit, ordinary_denom, offeredDebt] using debt_ordinary_transversality c t

private theorem one_from_cash_flow :
    (fun i ↦ ((1 + (0 : ℝ)) / (adjustedRate i - 0)) • CFu i) = offeredValue 0 := by
  funext i w
  change ((1 + (0 : ℝ)) / (adjustedRate i - 0)) * CFu i w = value 0 i
  rw [adjustedRate_const]
  norm_num [unlevered_cash, value]

private theorem one_adjusted_transversal : TV law information (offeredValue 0) adjustedRate := by
  obtain ⟨_, _, _, htv⟩ := milesEzzell_constant_value_exists (M := law) (F := information)
    (τ := tariff) (Bu := earnings) (Xu := earnings) (τ₀ := 1 / 2)
    (l := 1 / 2) (r := 1 / 5) (gQ := 0)
    (fun _ ↦ unit_integrable _) (fun _ ↦ unit_measurable _) flat_growth
    (by norm_num) (by norm_num) (by norm_num)
  change TV law information (fun i ↦ ((1 + (0 : ℝ)) / (adjustedRate i - 0)) • CFu i)
    adjustedRate at htv
  exact one_from_cash_flow ▸ htv

/-- The tax-adjusted continuation vanishes exactly for the offer with initial value 1. -/
theorem adjusted_limit_selects_one {c : ℝ} (hc : 0 ≤ c) :
    TV law information (offeredValue c) adjustedRate ↔ offeredValue c 0 () = 1 := by
  have hu := milesEzzell_values_eq_iff_adjusted_transversality
    (τ := tariff) (Bu := earnings) (Xu := earnings) (τ₀ := 1 / 2)
    (r := riskFree) (l := debtFraction)
    (fun _ ↦ unit_integrable _) (fun _ ↦ unit_integrable _) (fun _ ↦ unit_integrable _)
    (fun _ ↦ unit_measurable _) (fun _ ↦ unit_measurable _)
    (fun _ ↦ by norm_num [riskFree, debtFraction]) (adjusted_step hc)
    (adjusted_step (le_refl 0)) one_adjusted_transversal
  refine hu.symm.trans ⟨?_, ?_⟩
  · intro h
    have hzero : offeredValue c 0 () = offeredValue 0 0 () := unit_ae_iff.mp (h 0)
    simpa [offeredValue, value] using hzero
  · intro h
    have hc0 : c = 0 := by simpa [offeredValue, value] using h
    subst c
    exact fun _ ↦ EventuallyEq.rfl

private theorem unlevered_inputs (T : ℕ) :
    ValuationInputs law information CFu unleveredValue riskFree T := by
  refine risk_free_inputs (fun _ _ ↦ by norm_num [unleveredValue]) (fun t ↦ ?_) T
  rw [condExp_unit]
  apply ae_of_all law
  intro w
  change (1 + riskFree t) * unleveredValue t w = CFu (t + 1) w + unleveredValue (t + 1) w
  norm_num [riskFree, unleveredValue, unlevered_cash]

private theorem unlevered_transversal : TV law information unleveredValue riskFree := by
  intro t
  apply ae_of_all law
  intro w
  simpa only [condExp_unit, ordinary_denom, unleveredValue, value, zero_mul, add_zero,
    ← mul_div_assoc, mul_one, mul_zero] using
    (ordinary_transversality 0 t).const_mul (3 / 4 : ℝ)

/-- The unlevered firm has a unique ordinary transversal quote of `3/4` at every date. -/
theorem unlevered_price {U : ℕ → Unit → ℝ}
    (inputs : ∀ T, ValuationInputs law information CFu U riskFree T)
    (continuation : TV law information U riskFree) (t : ℕ) : U t () = 3 / 4 := by
  have h := valuation_eq_iff_conditional_transversality
    (fun _ ↦ unit_integrable _) (fun _ ↦ unit_integrable _) (fun _ ↦ unit_integrable _)
    (fun _ ↦ unit_measurable _) (fun _ ↦ unit_measurable _)
    (fun _ ↦ by norm_num [riskFree])
    (fun i ↦ onePeriodGrossValue (inputs (i + 1)) (Nat.lt_succ_self i))
    (fun i ↦ onePeriodGrossValue (unlevered_inputs (i + 1)) (Nat.lt_succ_self i))
    unlevered_transversal
  exact unit_ae_iff.mp (h.mpr continuation t)

/-- The selected firm's WACC comes from the perpetual Miles–Ezzell adjustment of the
unlevered return `1/5`. -/
theorem one_has_wacc (t : ℕ) :
    waccCostOfCapital law information tariff earnings earnings (offeredValue 0) t =ᵐ[law]
      fun _ ↦ 3 / 20 := by
  have hA (i : ℕ) := cashFlowValueMultiplier_const_limit 0 (1 / 5) i
    (by norm_num) (by norm_num) (by norm_num)
  have hqgrowth : (fun j ↦ (1 + riskFree j) * (1 + (0 : ℝ)) / (1 + riskFree j) - 1) =
      fun _ ↦ 0 := by
    funext j
    norm_num [riskFree]
  have hB (i : ℕ) : Tendsto (fun n ↦ cashFlowValueMultiplier (fun j ↦
      (1 + riskFree j) * (1 + (0 : ℝ)) / (1 + riskFree j) - 1) adjustedRate i (i + n))
      atTop (𝓝 ((1 + 0 : ℝ) / (3 / 20 - 0))) := by
    rw [hqgrowth, adjustedRate_const]
    exact cashFlowValueMultiplier_const_limit 0 (3 / 20) i (by norm_num) (by norm_num) (by norm_num)
  have h := milesEzzell_perpetual_from_unlevered (τ := tariff) (τ₀ := 1 / 2)
    (Bu := earnings) (Xu := earnings) (k := riskFree) (r := riskFree) (l := debtFraction)
    law_equiv (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    unlevered_inputs unlevered_inputs (ordinary_pricing_and_limits (le_refl 0)).1
    (fun _ ↦ unit_integrable _) (fun _ ↦ unit_integrable _) (fun _ ↦ unit_measurable _)
    (fun _ ↦ unit_integrable _) (fun _ ↦ unit_measurable _) (debt_ratio (le_refl 0))
    flat_growth (fun _ ↦ by norm_num) (fun _ ↦ by norm_num [riskFree])
    (fun _ ↦ by norm_num [riskFree, debtFraction]) hA hB
    unlevered_transversal one_adjusted_transversal t
  exact h.trans (ae_of_all law fun _ ↦ by norm_num [riskFree, debtFraction])

/-- The higher quote implies the same WACC, with a positive adjusted continuation limit.
The next-date remainder in the WACC identity is the adjusted limit at date `t + 1`. -/
theorem two_has_same_wacc (t : ℕ) :
    (waccCostOfCapital law information tariff earnings earnings (offeredValue 1) t =ᵐ[law]
      fun _ ↦ 3 / 20) ∧
    (∀ w, Tendsto (fun n ↦ (law[offeredValue 1 (t + n) | information t]) w /
      discountDenom adjustedRate t (t + n)) atTop (𝓝 ((23 / 20 : ℝ) ^ t))) := by
  constructor
  · have hsplit : offeredValue 1 (t + 1) =ᵐ[law] (20 / 3 : ℝ) • CFu (t + 1) +
        (fun _ ↦ (23 / 20 : ℝ) ^ (t + 1)) := by
      apply ae_of_all law
      intro w
      change value 1 (t + 1) = (20 / 3) * CFu (t + 1) w + (23 / 20) ^ (t + 1)
      norm_num [unlevered_cash, value]
    have hscale : law[CFu (t + 1) | information t] =ᵐ[law]
        ((1 + riskFree t) / (1 + riskFree t)) • law[CFu (t + 1) | information t] := by
      rw [div_self (by norm_num [riskFree]), one_smul]
    have h := milesEzzell_residual_identity (τ := tariff) (Bu := earnings) (Xu := earnings)
      (k := riskFree t) (r := riskFree t) (τ₀ := 1 / 2) (l := debtFraction t) law_equiv
      (by norm_num [riskFree]) (by norm_num [riskFree])
      (ae_of_all law fun w ↦ (offered_pos zero_le_one t w).ne')
      (unit_integrable _) (unit_integrable _) (unit_integrable _) (unit_integrable _)
      hsplit hscale (adjusted_step zero_le_one t)
    exact h.trans (ae_of_all law fun _ ↦ by norm_num [riskFree, debtFraction])
  · intro w
    simpa only [condExp_unit, offeredValue, adjustedRate_const, one_mul] using
      adjusted_continuation_dcf 1 t

/-- The offers are 1 and 2 at date zero. Adjusted transversality accepts the first offer
and rejects the higher one. -/
theorem quotes_at_zero :
    offeredValue 0 0 () = 1 ∧ offeredValue 1 0 () = 2 ∧
    TV law information (offeredValue 0) adjustedRate ∧
    ¬ TV law information (offeredValue 1) adjustedRate := by
  have h₁ : offeredValue 0 0 () = 1 := by norm_num [offeredValue, value]
  have h₂ : offeredValue 1 0 () = 2 := by norm_num [offeredValue, value]
  refine ⟨h₁, h₂, one_adjusted_transversal, fun tv ↦ ?_⟩
  exact (by norm_num : (1 : ℝ) ≠ 2) (((adjusted_limit_selects_one zero_le_one).mp tv).symm.trans h₂)

end
end MathFinLib.Examples.MarketValueFinancing
