/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.TaxedValuation
public import MathFinLib.Pricing.DCF.ValuationEquivalence

/-!
# Miles–Ezzell adjustment under firm income tax

Financing based on market values fixes the debt ratio, not the debt balance.
Only the unlevered after-tax cash-flow process is assumed to have deterministic
conditional growth. The levered market value can be priced against this same
cash-flow process under the pricing measure with the adjusted gross factor
`1 + r - τ₀ * r * l`. This is a valuation factor, not a new risk-free rate.

## Main definitions

* `MarketValueFinancingInputs`

## Main results

* `marketValueFinancing_pricingStep`: the adjusted pricing recursion.
* `milesEzzell_from_unlevered` and `milesEzzell_from_wacc`: the two directions
  of the finite-horizon Miles–Ezzell adjustment (Theorem 2.13).
* `milesEzzell_equity_adjustment` and `milesEzzell_tcf_adjustment`: the
  adjustment for FTE (equation (2.30)) and its TCF consequence via equation (2.29).
* `modiglianiMiller_adjustment_inconsistent`: Theorem 2.14, the inconsistency of
  the Modigliani–Miller adjustment under market-value financing.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §2.5.4
* [Kruschwitz and Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  June 2026 draft, Theorems 2.13 and 2.14.
* [J. A. Miles and J. R. Ezzell, *The Weighted Average Cost of Capital, Perfect Capital
  Markets, and Project Life*][MilesEzzell1980].

## Tags

discounted cash flow, firm income tax, market-value financing, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ m} {CF V W : ℕ → Ω → ℝ} {g k a b : ℕ → ℝ} {T : ℕ}

/-- Two prices of the same cash-flow stream with deterministic pricing-measure
gross factors have proportional subjective gross factors if one has deterministic
subjective costs and the cash flow has deterministic conditional growth.
Nonvanishing of the next-date total-payoff multiplier follows from the
nonzero source gross returns and current market values. -/
private theorem sharedCashFlow_deterministicCost
    (hequiv : IsEquivProbMeasure P Q)
    (hsource : ValuationInputs P F CF V k T)
    (htarget : ValuationInputs Q F CF W b T)
    (hP : ∀ i ≤ T, Integrable (CF i) P)
    (hQ : ∀ i ≤ T, Integrable (CF i) Q)
    (hknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hg : DeterministicCashFlowGrowth P F CF g T)
    (ha : ∀ i < T, 1 + a i ≠ 0)
    (hq : ∀ i < T, (1 + a i) • V i =ᵐ[Q] Q[CF (i + 1) + V (i + 1) | F i])
    (hterminalV : V T =ᵐ[P] 0) (hterminalW : W T =ᵐ[Q] 0) :
    DeterministicCostOfCapital P F CF W
      (fun i => (1 + k i) * (1 + b i) / (1 + a i) - 1) T := by
  let A : ℕ → ℝ := fun i => cashFlowValueMultiplier g k i T
  have hV : ∀ i < T, V (i + 1) =ᵐ[P] A (i + 1) • CF (i + 1) := by
    intro i hi
    exact valuation_proportional_to_cashFlow hsource hP (hknown _ hi)
      hg hterminalV hi
  have hA : ∀ i < T, 1 + A (i + 1) ≠ 0 := by
    intro i hi hz
    have hminus : A (i + 1) = -1 := by linarith
    have hpay : CF (i + 1) + V (i + 1) =ᵐ[P] 0 := by
      filter_upwards [hV i hi] with ω hw
      change V (i + 1) ω = A (i + 1) * CF (i + 1) ω at hw
      change CF (i + 1) ω + V (i + 1) ω = 0
      rw [hw, hminus]
      ring
    have hzero : P[CF (i + 1) + V (i + 1) | F i] =ᵐ[P] 0 := by
      simpa using condExp_congr_ae (m := F i) hpay
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [onePeriodGrossValue hsource hi, hzero,
        hsource.value_ne_zero i hi] with ω hp hz' hv
      change (1 + k i) * V i ω = (P[CF (i + 1) + V (i + 1) | F i]) ω at hp
      change (P[CF (i + 1) + V (i + 1) | F i]) ω = 0 at hz'
      exact (mul_ne_zero (hsource.gross_ne_zero i hi) hv) (hp.trans hz')
    obtain ⟨_, hf⟩ := hfalse.exists
    exact hf
  have hgQ := riskNeutral_deterministicCashFlowGrowth hequiv hg hV hA
    hsource.gross_ne_zero (fun i hi => onePeriodGrossValue hsource hi) hq
  intro i hi
  let B := cashFlowValueMultiplier (fun j => (1 + a j) * (1 + g j) / (1 + k j) - 1) b (i + 1) T
  have hW : W (i + 1) =ᵐ[Q] B • CF (i + 1) :=
    valuation_proportional_to_cashFlow htarget hQ (hknown _ hi) hgQ hterminalW hi
  have hpay : CF (i + 1) + W (i + 1) =ᵐ[Q] (1 + B) • CF (i + 1) := by
    filter_upwards [hW] with ω hw
    change W (i + 1) ω = B * CF (i + 1) ω at hw
    change CF (i + 1) ω + W (i + 1) ω = (1 + B) * CF (i + 1) ω
    rw [hw]
    ring
  have hpPay : P[CF (i + 1) + W (i + 1) | F i] =ᵐ[P]
      (1 + B) • P[CF (i + 1) | F i] :=
    (condExp_congr_ae (m := F i) (hequiv.ac'.ae_le hpay)).trans (condExp_smul _ _ _)
  have hqPay : Q[CF (i + 1) + W (i + 1) | F i] =ᵐ[Q]
      (1 + B) • Q[CF (i + 1) | F i] :=
    (condExp_congr_ae (m := F i) hpay).trans (condExp_smul _ _ _)
  have hc := condExp_cashFlow_riskNeutral_eq_subjective hequiv (hV i hi)
    (hA i hi) (hsource.gross_ne_zero i hi) (onePeriodGrossValue hsource hi) (hq i hi)
  apply (return_iff_grossValue (hequiv.ac'.ae_le (htarget.value_ne_zero i hi))).mpr
  filter_upwards [hpPay, hequiv.ac'.ae_le hqPay, hequiv.ac'.ae_le hc,
    hequiv.ac'.ae_le (onePeriodGrossValue htarget hi)] with ω hp hq' hc' hw
  change (P[CF (i + 1) + W (i + 1) | F i]) ω = (1 + B) * (P[CF (i + 1) | F i]) ω at hp
  change (Q[CF (i + 1) + W (i + 1) | F i]) ω = (1 + B) * (Q[CF (i + 1) | F i]) ω at hq'
  change (Q[CF (i + 1) | F i]) ω =
    ((1 + a i) / (1 + k i)) * (P[CF (i + 1) | F i]) ω at hc'
  change (1 + b i) * W i ω = (Q[CF (i + 1) + W (i + 1) | F i]) ω at hw
  change (1 + ((1 + k i) * (1 + b i) / (1 + a i) - 1)) * W i ω =
    (P[CF (i + 1) + W (i + 1) | F i]) ω
  rw [hq', hc'] at hw
  rw [hp]
  have hcross : (1 + k i) * ((1 + b i) * W i ω) =
      (1 + a i) * ((1 + B) * (P[CF (i + 1) | F i]) ω) := by
    rw [hw]
    field_simp [hsource.gross_ne_zero i hi]
  calc
    _ = ((1 + k i) * ((1 + b i) * W i ω)) / (1 + a i) := by ring
    _ = _ := by
      rw [hcross]
      field_simp [ha i hi]

section Taxed

variable {τ : ℝ → ℝ} {τ₀ : ℝ} {Bu Bl Xu Xl D Vu Vl : ℕ → Ω → ℝ}
  {r l : ℕ → ℝ}

omit [IsProbabilityMeasure P] in
/-- The levered firm's pricing recursion, written using the unlevered cash
flow. The risk-free debt's tax advantage is known at the valuation date.
The coefficient on levered value includes the deterministic debt ratio. -/
theorem marketValueFinancing_pricingStep {t : ℕ}
    (hrate : ∀ z : ℝ, τ z = τ₀)
    (hbase : ∀ ω, Bl (t + 1) ω = Bu (t + 1) ω - debtInterest D r (t + 1) ω)
    (hpre : ∀ ω, Xu (t + 1) ω = Xl (t + 1) ω)
    (hpay : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1) + Vl (t + 1)) Q)
    (hD : Integrable (D t) Q) (hknown : Measurable[F t] (D t))
    (hv : ∀ᵐ ω ∂Q, Vl t ω ≠ 0)
    (hratio : debtRatio D Vl t =ᵐ[Q] fun _ => l t)
    (hstep : (1 + r t) • Vl t =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bl Xl (t + 1) + Vl (t + 1) | F t]) :
    (1 + (r t - τ₀ * r t * l t)) • Vl t =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bu Xu (t + 1) + Vl (t + 1) | F t] := by
  have hgap := tcf_eq_wacc_add_taxDebt (P := Q) hrate hbase hpre hv hpay hD hknown
  have htcf := (return_iff_grossValue hv).mpr hstep
  apply (return_iff_grossValue hv).mp
  filter_upwards [hgap, htcf, hratio] with ω hg ht hl
  change tcfCostOfCapital Q F τ Bl Xl Vl t ω =
    waccCostOfCapital Q F τ Bu Xu Vl t ω + τ₀ * r t * debtRatio D Vl t ω at hg
  change debtRatio D Vl t ω = l t at hl
  change tcfCostOfCapital Q F τ Bl Xl Vl t ω = r t at ht
  change waccCostOfCapital Q F τ Bu Xu Vl t ω = r t - τ₀ * r t * l t
  rw [ht, hl] at hg
  linarith

/-- Finite-horizon market-value financing under a constant tax tariff.
The pricing inputs under Q concern the respective total after-tax cash
flows; the conditional growth assumption concerns only the unlevered one.
This algebraic formulation needs nonzero gross factors, not strict positivity;
the tax rate and financing ratio can be restricted to their usual economic
ranges independently. -/
structure MarketValueFinancingInputs (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (F : Filtration ℕ m)
    (τ : ℝ → ℝ) (τ₀ : ℝ) (Bu Bl Xu Xl D Vu Vl : ℕ → Ω → ℝ)
    (r l g : ℕ → ℝ) (T : ℕ) : Prop where
  equiv : IsEquivProbMeasure P Q
  tariff : ∀ z : ℝ, τ z = τ₀
  tax_base : ∀ i < T, ∀ ω, Bl (i + 1) ω = Bu (i + 1) ω - debtInterest D r (i + 1) ω
  pre_tax : ∀ i < T, ∀ ω, Xu (i + 1) ω = Xl (i + 1) ω
  unlevered : ValuationInputs Q F (firmCashFlowAfterTax τ Bu Xu) Vu r T
  levered : ValuationInputs Q F (firmCashFlowAfterTax τ Bl Xl) Vl r T
  debt_integrable : ∀ i < T, Integrable (D i) Q
  debt_measurable : ∀ i < T, Measurable[F i] (D i)
  debt_ratio : ∀ i < T, debtRatio D Vl i =ᵐ[Q] fun _ => l i
  adjusted_nonzero : ∀ i < T, 1 + (r i - τ₀ * r i * l i) ≠ 0
  cash_integrable_P : ∀ i ≤ T, Integrable (firmCashFlowAfterTax τ Bu Xu i) P
  cash_integrable_Q : ∀ i ≤ T, Integrable (firmCashFlowAfterTax τ Bu Xu i) Q
  cash_measurable : ∀ i ≤ T, Measurable[F i] (firmCashFlowAfterTax τ Bu Xu i)
  growth : DeterministicCashFlowGrowth P F (firmCashFlowAfterTax τ Bu Xu) g T
  terminal_unlevered : Vu T =ᵐ[Q] 0
  terminal_levered : Vl T =ᵐ[Q] 0

/-- Under market-value financing the Q-pricing inputs for the levered
value can be rewritten against the unlevered after-tax cash flows. -/
private theorem adjustedPricingInputs
    (h : MarketValueFinancingInputs P Q F τ τ₀ Bu Bl Xu Xl D Vu Vl r l g T) :
    ValuationInputs Q F (firmCashFlowAfterTax τ Bu Xu) Vl
      (fun i => r i - τ₀ * r i * l i) T where
  cash_integrable := h.unlevered.cash_integrable
  value_integrable := h.levered.value_integrable
  value_measurable := h.levered.value_measurable
  value_ne_zero := h.levered.value_ne_zero
  gross_ne_zero := h.adjusted_nonzero
  deterministic := by
    intro i hi
    apply (return_iff_grossValue (h.levered.value_ne_zero i hi)).mpr
    exact marketValueFinancing_pricingStep h.tariff (h.tax_base i hi) (h.pre_tax i hi)
      ((h.unlevered.cash_integrable i hi).add (h.levered.value_integrable _ hi))
      (h.debt_integrable i hi) (h.debt_measurable i hi) (h.levered.value_ne_zero i hi)
      (h.debt_ratio i hi) (onePeriodGrossValue h.levered hi)

/-- Miles–Ezzell (Theorem 2.13), forward direction. If unlevered capital
costs are deterministic with nonzero gross factors, WACC is deterministic
with gross factor `(1 + k) * (1 - τ₀ * r * l / (1 + r))`. The finite-horizon
liquidation and analytic pricing assumptions are in the financing inputs. -/
theorem milesEzzell_from_unlevered
    (h : MarketValueFinancingInputs P Q F τ τ₀ Bu Bl Xu Xl D Vu Vl r l g T)
    (hu : ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vu k T) :
    DeterministicCostOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vl
      (fun i => (1 + k i) * (1 - τ₀ * r i * l i / (1 + r i)) - 1) T := by
  have he := sharedCashFlow_deterministicCost h.equiv hu (adjustedPricingInputs h)
    h.cash_integrable_P h.cash_integrable_Q h.cash_measurable h.growth
    h.unlevered.gross_ne_zero (fun i hi => onePeriodGrossValue h.unlevered hi)
    (h.equiv.ac'.ae_le h.terminal_unlevered) h.terminal_levered
  intro i hi
  filter_upwards [he i hi] with ω hω
  change costOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vl i ω =
    (1 + k i) * (1 + (r i - τ₀ * r i * l i)) / (1 + r i) - 1 at hω
  rw [hω]
  field_simp [h.unlevered.gross_ne_zero i hi]
  ring

/-- Miles–Ezzell (Theorem 2.13), converse direction. Given deterministic
WACC with nonzero gross factors, the unlevered capital costs are
deterministic. Solving the same adjustment for the unlevered gross return
gives `(1 + k) * (1 + r) / (1 + r - τ₀ * r * l)`. -/
theorem milesEzzell_from_wacc
    (h : MarketValueFinancingInputs P Q F τ τ₀ Bu Bl Xu Xl D Vu Vl r l g T)
    (hw : ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vl k T) :
    DeterministicCostOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vu
      (fun i => (1 + k i) * (1 + r i) / (1 + (r i - τ₀ * r i * l i)) - 1) T :=
  sharedCashFlow_deterministicCost h.equiv hw h.unlevered
    h.cash_integrable_P h.cash_integrable_Q h.cash_measurable h.growth
    h.adjusted_nonzero (fun _ hi ↦ onePeriodGrossValue (adjustedPricingInputs h) hi)
    (h.equiv.ac'.ae_le h.terminal_levered) h.terminal_unlevered

omit [IsProbabilityMeasure P] in
/-- Equation (2.30) with default-free debt, expressed using the deterministic
debt–equity ratio `l / (1 - l)`. This combines the Miles–Ezzell adjustment
with the WACC textbook formula, not a separate growth assumption. -/
theorem milesEzzell_equity_adjustment {E : ℕ → Ω → ℝ} {t : ℕ}
    (hr : 1 + r t ≠ 0) (hl : 1 - l t ≠ 0)
    (hME : waccCostOfCapital P F τ Bu Xu Vl t =ᵐ[P]
      fun _ => (1 + k t) * (1 - τ₀ * r t * l t / (1 + r t)) - 1)
    (htextbook : waccCostOfCapital P F τ Bu Xu Vl t =ᵐ[P] fun ω =>
      leveredCostOfEquity P F τ Bl Xl D E r t ω * (1 - debtRatio D Vl t ω) +
        r t * (1 - τ₀) * debtRatio D Vl t ω)
    (hratio : debtRatio D Vl t =ᵐ[P] fun _ => l t) :
    leveredCostOfEquity P F τ Bl Xl D E r t =ᵐ[P] fun _ =>
      k t + (l t / (1 - l t)) * (k t - r t) * (1 - τ₀ * r t / (1 + r t)) := by
  filter_upwards [hME, htextbook, hratio] with ω hm ht hd
  change waccCostOfCapital P F τ Bu Xu Vl t ω =
    (1 + k t) * (1 - τ₀ * r t * l t / (1 + r t)) - 1 at hm
  change waccCostOfCapital P F τ Bu Xu Vl t ω =
    leveredCostOfEquity P F τ Bl Xl D E r t ω * (1 - debtRatio D Vl t ω) +
      r t * (1 - τ₀) * debtRatio D Vl t ω at ht
  change debtRatio D Vl t ω = l t at hd
  rw [hm, hd] at ht
  have he : leveredCostOfEquity P F τ Bl Xl D E r t ω =
      ((1 + k t) * (1 - τ₀ * r t * l t / (1 + r t)) - 1 - r t * (1 - τ₀) * l t) / (1 - l t) := by
    apply (eq_div_iff hl).2
    linarith
  rw [he]
  field_simp [hr, hl]
  ring

omit [IsProbabilityMeasure P] in
/-- The TCF adjustment follows by adding the tax advantage per unit of firm
value to the Miles–Ezzell WACC, using equation (2.29). -/
theorem milesEzzell_tcf_adjustment {t : ℕ}
    (hr : 1 + r t ≠ 0)
    (hME : waccCostOfCapital P F τ Bu Xu Vl t =ᵐ[P]
      fun _ => (1 + k t) * (1 - τ₀ * r t * l t / (1 + r t)) - 1)
    (hgap : tcfCostOfCapital P F τ Bl Xl Vl t =ᵐ[P] fun ω =>
      waccCostOfCapital P F τ Bu Xu Vl t ω + τ₀ * r t * debtRatio D Vl t ω)
    (hratio : debtRatio D Vl t =ᵐ[P] fun _ => l t) :
    tcfCostOfCapital P F τ Bl Xl Vl t =ᵐ[P] fun _ =>
      k t - τ₀ * r t * l t * (k t - r t) / (1 + r t) := by
  filter_upwards [hME, hgap, hratio] with ω hm ht hd
  change waccCostOfCapital P F τ Bu Xu Vl t ω =
    (1 + k t) * (1 - τ₀ * r t * l t / (1 + r t)) - 1 at hm
  change tcfCostOfCapital P F τ Bl Xl Vl t ω =
    waccCostOfCapital P F τ Bu Xu Vl t ω + τ₀ * r t * debtRatio D Vl t ω at ht
  change debtRatio D Vl t ω = l t at hd
  rw [ht, hm, hd]
  field_simp [hr]
  ring

/-- Difference between the Miles–Ezzell and Modigliani–Miller adjustments.
This identity isolates the degeneracies before a contradiction is claimed:
if the tax rate, debt ratio or risk premium vanishes, the two expressions
agree. The risk-free gross factor must be nonzero. -/
theorem milesEzzell_sub_modiglianiMiller (u r τ l : ℝ) (hr : 1 + r ≠ 0) :
    ((1 + u) * (1 - τ * r * l / (1 + r)) - 1) - u * (1 - τ * l) = τ * l * (u - r) / (1 + r) := by
  field_simp [hr]
  ring

/-- Algebraic ingredient of Theorem 2.14: the two adjustment expressions
are unequal when the tax rate, debt ratio and risk premium have nonzero
product. The model-level contradiction is proved below. -/
theorem modiglianiMiller_adjustment_contradiction (u r τ l : ℝ)
    (hr : 1 + r ≠ 0) (hnon : τ * l * (u - r) ≠ 0) :
    (1 + u) * (1 - τ * r * l / (1 + r)) - 1 ≠ u * (1 - τ * l) := by
  intro h
  have hd := milesEzzell_sub_modiglianiMiller u r τ l hr
  rw [h, sub_self] at hd
  exact (div_ne_zero hnon hr) hd.symm

/-- Theorem 2.14 (Contradiction of the Modigliani–Miller adjustment).
Under market-value financing and deterministic unlevered capital costs,
the Modigliani–Miller adjustment cannot hold for WACC throughout the horizon
if at some date the product of the tax rate, debt ratio and unlevered risk
premium is nonzero. This is a contradiction with the valuation assumptions,
not a refutation of Modigliani–Miller under autonomous financing. -/
theorem modiglianiMiller_adjustment_inconsistent
    (h : MarketValueFinancingInputs P Q F τ τ₀ Bu Bl Xu Xl D Vu Vl r l g T)
    (hu : ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vu k T)
    {t : ℕ} (ht : t < T) (hnon : τ₀ * l t * (k t - r t) ≠ 0) :
    ¬ DeterministicCostOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vl
      (fun i => k i * (1 - τ₀ * l i)) T := by
  intro hMM
  have hME := milesEzzell_from_unlevered h hu t ht
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hME, hMM t ht] with ω hm hmm
    exact modiglianiMiller_adjustment_contradiction (k t) (r t) τ₀ (l t)
      (h.unlevered.gross_ne_zero t ht) hnon (hm.symm.trans hmm)
  obtain ⟨_, hf⟩ := hfalse.exists
  exact hf

end Taxed
end MathFinLib.DCF
