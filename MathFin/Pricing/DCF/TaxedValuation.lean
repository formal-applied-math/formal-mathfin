/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.TaxShield

/-!
# Flow to equity, total cash flow and WACC under firm income tax

All values are ex-payment market values. The one-period loans are refinanced
at their market values without default. In the equity payoff, principal
repayment is net of the new borrowing: the new debt is not an additional
payment from the shareholders. In equation (2.29), the repayment must be
read as net principal repayment; using the full old balance there would
omit the proceeds of the new borrowing. The three approaches use different
cash-flow/value pairings, and each discounted valuation uses only its own
deterministic (possibly time-dependent) cost of capital.

The textbook identities concern conditional expected returns, whether or not
they are deterministic. No cash-flow growth or martingale-like cash-flow
hypothesis is used here. When applying the general Gordon–Shapiro result
in the subsequent adjustment formulas, the cash-flow and value processes
to which it is applied are those of the unlevered firm. This restriction
belongs to that application, not to the general result.

## Main definitions

* `leveredCostOfEquity`, `tcfCostOfCapital`, `waccCostOfCapital`, `debtRatio`

## Main results

* `leveredEquityCashFlow_eq_netRepayment`: equation (2.29) with net principal repayment.
* `flowToEquity_valuation`, `totalCashFlow_valuation`, `wacc_valuation`: Theorems 2.8, 2.9, 2.11.
* `tcf_textbookFormula`, `wacc_textbookFormula`: Theorems 2.10 and 2.12.
* `tcf_eq_wacc_add_taxDebt`: equation (2.30).
* `debtRatio_of_distinct_rates`: recovery of a weight requires distinct component rates.
* `deterministicCapitalCosts_iff`: with deterministic debt ratios and nonzero equity
  shares, determinism of any one of the three costs implies determinism of the others.
* `valuationMethods_agree`: the three finite-horizon formulas give the same levered value.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §2.5.1–2.5.3

## Tags

discounted cash flow, firm income tax, cost of capital, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFin.DCF

variable {Ω : Type*}

/-- Equation (2.29) for risk-free debt. Net principal repayment is old debt
minus new debt. Both balances are market values. -/
theorem leveredEquityCashFlow_eq_netRepayment (τ : ℝ → ℝ)
    (Bl Xl D : ℕ → Ω → ℝ) (r : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    leveredEquityCashFlow τ Bl Xl D r (t + 1) ω =
      firmCashFlowAfterTax τ Bl Xl (t + 1) ω -
        debtInterest D r (t + 1) ω - (D t ω - D (t + 1) ω) := by
  simp only [leveredEquityCashFlow, debtCashFlow]
  ring

/-- Debt divided by the levered firm's market value (at nonzero firm value). -/
noncomputable def debtRatio (D Vl : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun t ω => D t ω / Vl t ω

variable [m : MeasurableSpace Ω]

/-- Definition 2.7: conditional expected net return on the levered equity. -/
noncomputable def leveredCostOfEquity (P : Measure Ω) (F : Filtration ℕ m)
    (τ : ℝ → ℝ) (Bl Xl D E : ℕ → Ω → ℝ) (r : ℕ → ℝ) (t : ℕ) : Ω → ℝ :=
  costOfCapital P F (leveredEquityCashFlow τ Bl Xl D r) E t

/-- Definition 2.8: type 1 weighted average cost of capital, using the
levered firm's after-tax cash flow and its own market value. -/
noncomputable def tcfCostOfCapital (P : Measure Ω) (F : Filtration ℕ m)
    (τ : ℝ → ℝ) (Bl Xl Vl : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  costOfCapital P F (firmCashFlowAfterTax τ Bl Xl) Vl t

/-- Definition 2.9: type 2 weighted average cost of capital, using unlevered
after-tax cash flow but the levered firm's market value. -/
noncomputable def waccCostOfCapital (P : Measure Ω) (F : Filtration ℕ m)
    (τ : ℝ → ℝ) (Bu Xu Vl : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  costOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vl t

section Valuation

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ m}
  {τ : ℝ → ℝ} {Bu Bl Xu Xl D E Vl : ℕ → Ω → ℝ} {r k : ℕ → ℝ} {T t : ℕ}

/-- Theorem 2.8 (FTE Theorem). Only the equity conditional expected return
is required to equal a deterministic date-dependent rate; the equity value
after the last payment is zero. -/
theorem flowToEquity_valuation
    (h : ValuationInputs P F (leveredEquityCashFlow τ Bl Xl D r) E k T)
    (hterminal : E T =ᵐ[P] 0) (ht : t ≤ T) :
    E t =ᵐ[P] fun ω => ∑ s ∈ Finset.Ioc t T,
      (P[leveredEquityCashFlow τ Bl Xl D r s | F t]) ω / discountDenom k t s :=
  valuation_under_subjective_measure h hterminal ht

/-- Theorem 2.9 (TCF Theorem). Only the type 1 weighted average cost
of capital is required to equal a deterministic date-dependent rate. -/
theorem totalCashFlow_valuation
    (h : ValuationInputs P F (firmCashFlowAfterTax τ Bl Xl) Vl k T)
    (hterminal : Vl T =ᵐ[P] 0) (ht : t ≤ T) :
    Vl t =ᵐ[P] fun ω => ∑ s ∈ Finset.Ioc t T,
      (P[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom k t s :=
  valuation_under_subjective_measure h hterminal ht

/-- Theorem 2.11 (WACC Theorem). Only the type 2 weighted average cost of capital
is required to equal a deterministic date-dependent rate. -/
theorem wacc_valuation
    (h : ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vl k T)
    (hterminal : Vl T =ᵐ[P] 0) (ht : t ≤ T) :
    Vl t =ᵐ[P] fun ω => ∑ s ∈ Finset.Ioc t T,
      (P[firmCashFlowAfterTax τ Bu Xu s | F t]) ω / discountDenom k t s :=
  valuation_under_subjective_measure h hterminal ht

end Valuation

section Textbook

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ m}
  {τ : ℝ → ℝ} {Bu Bl Xu Xl D E Vl : ℕ → Ω → ℝ} {r : ℕ → ℝ} {t : ℕ}

/-- Theorem 2.10 (TCF textbook formula) for default-free debt.
Equity plus debt equals the levered firm value at the two relevant dates.
The next equity payoff is integrable; the old debt balance is known and
integrable. No division by the debt balance is needed, and the returns
and debt ratio need not be deterministic. -/
theorem tcf_textbookFormula
    (hcurrent : Vl t = E t + D t)
    (hnext : Vl (t + 1) = E (t + 1) + D (t + 1))
    (hE : ∀ᵐ ω ∂P, E t ω ≠ 0) (hV : ∀ᵐ ω ∂P, Vl t ω ≠ 0)
    (hEpay : Integrable (leveredEquityCashFlow τ Bl Xl D r (t + 1) + E (t + 1)) P)
    (hD : Integrable (D t) P) (hknown : Measurable[F t] (D t)) :
    tcfCostOfCapital P F τ Bl Xl Vl t =ᵐ[P] fun ω =>
      leveredCostOfEquity P F τ Bl Xl D E r t ω * (1 - debtRatio D Vl t ω) +
        r t * debtRatio D Vl t ω := by
  have hpay : firmCashFlowAfterTax τ Bl Xl (t + 1) + Vl (t + 1) =
      (leveredEquityCashFlow τ Bl Xl D r (t + 1) + E (t + 1)) +
        (1 + r t) • D t := by
    funext ω
    have hd := debtCashFlow_add_value D r t ω
    have hv := congrFun hnext ω
    change Vl (t + 1) ω = E (t + 1) ω + D (t + 1) ω at hv
    change firmCashFlowAfterTax τ Bl Xl (t + 1) ω + Vl (t + 1) ω =
      (firmCashFlowAfterTax τ Bl Xl (t + 1) ω - debtCashFlow D r (t + 1) ω +
        E (t + 1) ω) + (1 + r t) * D t ω
    linarith
  have hi : Integrable ((1 + r t) • D t) P := hD.const_mul (1 + r t)
  have hm : Measurable[F t] ((1 + r t) • D t) := measurable_const.mul hknown
  have hc : P[firmCashFlowAfterTax τ Bl Xl (t + 1) + Vl (t + 1) | F t] =ᵐ[P]
      P[leveredEquityCashFlow τ Bl Xl D r (t + 1) + E (t + 1) | F t] +
        (1 + r t) • D t := by
    rw [hpay]
    have h := condExp_add hEpay hi (F t)
    rwa [condExp_of_stronglyMeasurable (F.le t) hm.stronglyMeasurable hi] at h
  filter_upwards [hc, hE, hV] with ω hcω he hv
  have hvalue := congrFun hcurrent ω
  change Vl t ω = E t ω + D t ω at hvalue
  change (P[firmCashFlowAfterTax τ Bl Xl (t + 1) + Vl (t + 1) | F t]) ω =
    (P[leveredEquityCashFlow τ Bl Xl D r (t + 1) + E (t + 1) | F t]) ω +
      (1 + r t) * D t ω at hcω
  simp only [tcfCostOfCapital, leveredCostOfEquity, debtRatio, costOfCapital]
  rw [hcω]
  field_simp [he, hv] <;> (try rw [hvalue]) <;> ring

/-- Equation (2.30). The only tax-base assumption is that deductible interest
reduces the levered tax base; pre-tax, pre-financing cash flows agree.
The rate of the common constant tariff is `τ₀`. With risk-free debt the
difference between the two conditional expected returns is the tax advantage
on debt divided by levered firm value. The algebra needs only a constant
tariff; the model's strict bounds on the tax rate are not needed here. -/
theorem tcf_eq_wacc_add_taxDebt {τ₀ : ℝ}
    (hrate : ∀ b : ℝ, τ b = τ₀)
    (hbase : ∀ ω, Bl (t + 1) ω = Bu (t + 1) ω - debtInterest D r (t + 1) ω)
    (hpre : ∀ ω, Xu (t + 1) ω = Xl (t + 1) ω)
    (hV : ∀ᵐ ω ∂P, Vl t ω ≠ 0)
    (hUpay : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1) + Vl (t + 1)) P)
    (hD : Integrable (D t) P) (hknown : Measurable[F t] (D t)) :
    tcfCostOfCapital P F τ Bl Xl Vl t =ᵐ[P] fun ω =>
      waccCostOfCapital P F τ Bu Xu Vl t ω + τ₀ * r t * debtRatio D Vl t ω := by
  have hpay : firmCashFlowAfterTax τ Bl Xl (t + 1) + Vl (t + 1) =
      (firmCashFlowAfterTax τ Bu Xu (t + 1) + Vl (t + 1)) +
        (τ₀ * r t) • D t := by
    funext ω
    change firmCashFlowAfterTax τ Bl Xl (t + 1) ω + Vl (t + 1) ω =
      firmCashFlowAfterTax τ Bu Xu (t + 1) ω + Vl (t + 1) ω + (τ₀ * r t) * D t ω
    simp only [firmCashFlowAfterTax, firmIncomeTax, hrate, hpre ω, hbase ω, debtInterest]
    ring
  have hi : Integrable ((τ₀ * r t) • D t) P := hD.const_mul (τ₀ * r t)
  have hm : Measurable[F t] ((τ₀ * r t) • D t) := measurable_const.mul hknown
  have hc : P[firmCashFlowAfterTax τ Bl Xl (t + 1) + Vl (t + 1) | F t] =ᵐ[P]
      P[firmCashFlowAfterTax τ Bu Xu (t + 1) + Vl (t + 1) | F t] +
        (τ₀ * r t) • D t := by
    rw [hpay]
    have h := condExp_add hUpay hi (F t)
    rwa [condExp_of_stronglyMeasurable (F.le t) hm.stronglyMeasurable hi] at h
  filter_upwards [hc, hV] with ω hcω hv
  change (P[firmCashFlowAfterTax τ Bl Xl (t + 1) + Vl (t + 1) | F t]) ω =
    (P[firmCashFlowAfterTax τ Bu Xu (t + 1) + Vl (t + 1) | F t]) ω +
      (τ₀ * r t) * D t ω at hcω
  simp only [tcfCostOfCapital, waccCostOfCapital, debtRatio, costOfCapital]
  rw [hcω]
  field_simp [hv] <;> ring

/-- Theorem 2.12 (WACC textbook formula) for risk-free debt. This combines the
TCF payoff decomposition and the tax difference; the conditional expected
returns and debt ratio may all be stochastic. -/
theorem wacc_textbookFormula {τ₀ : ℝ}
    (hrate : ∀ b : ℝ, τ b = τ₀)
    (hbase : ∀ ω, Bl (t + 1) ω = Bu (t + 1) ω - debtInterest D r (t + 1) ω)
    (hpre : ∀ ω, Xu (t + 1) ω = Xl (t + 1) ω)
    (hcurrent : Vl t = E t + D t)
    (hnext : Vl (t + 1) = E (t + 1) + D (t + 1))
    (hE : ∀ᵐ ω ∂P, E t ω ≠ 0) (hV : ∀ᵐ ω ∂P, Vl t ω ≠ 0)
    (hEpay : Integrable (leveredEquityCashFlow τ Bl Xl D r (t + 1) + E (t + 1)) P)
    (hUpay : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1) + Vl (t + 1)) P)
    (hD : Integrable (D t) P) (hknown : Measurable[F t] (D t)) :
    waccCostOfCapital P F τ Bu Xu Vl t =ᵐ[P] fun ω =>
      leveredCostOfEquity P F τ Bl Xl D E r t ω * (1 - debtRatio D Vl t ω) +
        r t * (1 - τ₀) * debtRatio D Vl t ω := by
  filter_upwards [tcf_textbookFormula hcurrent hnext hE hV hEpay hD hknown,
    tcf_eq_wacc_add_taxDebt hrate hbase hpre hV hUpay hD hknown] with ω htcf hgap
  change tcfCostOfCapital P F τ Bl Xl Vl t ω =
    leveredCostOfEquity P F τ Bl Xl D E r t ω * (1 - debtRatio D Vl t ω) +
      r t * debtRatio D Vl t ω at htcf
  change tcfCostOfCapital P F τ Bl Xl Vl t ω =
    waccCostOfCapital P F τ Bu Xu Vl t ω + τ₀ * r t * debtRatio D Vl t ω at hgap
  calc
    _ = tcfCostOfCapital P F τ Bl Xl Vl t ω - τ₀ * r t * debtRatio D Vl t ω := by
      linarith
    _ = _ := by rw [htcf]; ring

end Textbook

/-- A deterministic weighted rate identifies a deterministic weight only if
the component rates are distinct. At equal component rates the weighted
rate is independent of the weight. Apply with the debt rate for TCF and
the after-tax debt rate for WACC. Equation (2.30) identifies the weight
from the two deterministic weighted rates only when the tax rate times
the debt rate is nonzero. -/
theorem debtRatio_of_distinct_rates {a b k : ℝ} {l : Ω → ℝ} {P : Measure Ω}
    (hne : b ≠ a) (h : ∀ᵐ ω ∂P, k = a * (1 - l ω) + b * l ω) :
    l =ᵐ[P] fun _ => (k - a) / (b - a) := by
  filter_upwards [h] with ω hω
  change l ω = (k - a) / (b - a)
  apply (eq_div_iff (sub_ne_zero.mpr hne)).2
  rw [hω]
  ring

/-! ## Deterministic debt ratios and agreement of the three approaches -/

section DeterministicDebtRatio

variable {P : Measure Ω} {F : Filtration ℕ m} {T t : ℕ}

/-- A deterministic affine transformation of a conditional return preserves
determinism in both directions when its slope is nonzero at every relevant date. -/
private theorem deterministicCostOfCapital_iff_affine
    {C₁ V₁ C₂ V₂ : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (ha : ∀ i < T, a i ≠ 0)
    (h : ∀ i < T, costOfCapital P F C₂ V₂ i =ᵐ[P] fun ω =>
      costOfCapital P F C₁ V₁ i ω * a i + b i) :
    (∃ k, DeterministicCostOfCapital P F C₁ V₁ k T) ↔
      (∃ k, DeterministicCostOfCapital P F C₂ V₂ k T) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨fun i => k i * a i + b i, ?_⟩
    intro i hi
    filter_upwards [h i hi, hk i hi] with ω hw hω
    change costOfCapital P F C₂ V₂ i ω =
      costOfCapital P F C₁ V₁ i ω * a i + b i at hw
    change costOfCapital P F C₁ V₁ i ω = k i at hω
    change costOfCapital P F C₂ V₂ i ω = k i * a i + b i
    rw [hw, hω]
  · rintro ⟨k, hk⟩
    refine ⟨fun i => (k i - b i) / a i, ?_⟩
    intro i hi
    filter_upwards [h i hi, hk i hi] with ω hw hω
    change costOfCapital P F C₂ V₂ i ω =
      costOfCapital P F C₁ V₁ i ω * a i + b i at hw
    change costOfCapital P F C₂ V₂ i ω = k i at hω
    change costOfCapital P F C₁ V₁ i ω = (k i - b i) / a i
    apply (eq_div_iff (ha i hi)).2
    rw [hω] at hw
    linarith

variable [IsProbabilityMeasure P]
  {τ : ℝ → ℝ} {Bu Bl Xu Xl D E Vl : ℕ → Ω → ℝ} {r l : ℕ → ℝ}

/-- Under a deterministic debt ratio strictly different from one, either of the
two textbook formulas transports determinism in both directions between the
equity return and the weighted return. Equation (2.30) transports it between
the two weighted returns without any nonzero tax advantage requirement.
Thus any one of FTE, TCF and WACC having deterministic date-dependent costs
implies that the other two do as well. This does not assert that the costs
are equal or that any of their gross returns is nonzero. -/
theorem deterministicCapitalCosts_iff {τ₀ : ℝ}
    (hrate : ∀ b : ℝ, τ b = τ₀)
    (hbase : ∀ i < T, ∀ ω, Bl (i + 1) ω = Bu (i + 1) ω - debtInterest D r (i + 1) ω)
    (hpre : ∀ i < T, ∀ ω, Xu (i + 1) ω = Xl (i + 1) ω)
    (hvalues : ∀ i ≤ T, Vl i = E i + D i)
    (hE : ∀ i < T, ∀ᵐ ω ∂P, E i ω ≠ 0)
    (hV : ∀ i < T, ∀ᵐ ω ∂P, Vl i ω ≠ 0)
    (hEpay : ∀ i < T,
      Integrable (leveredEquityCashFlow τ Bl Xl D r (i + 1) + E (i + 1)) P)
    (hUpay : ∀ i < T, Integrable (firmCashFlowAfterTax τ Bu Xu (i + 1) + Vl (i + 1)) P)
    (hD : ∀ i < T, Integrable (D i) P)
    (hknown : ∀ i < T, Measurable[F i] (D i))
    (hratio : ∀ i < T, debtRatio D Vl i =ᵐ[P] fun _ => l i)
    (hequityShare : ∀ i < T, 1 - l i ≠ 0) :
    ((∃ k, DeterministicCostOfCapital P F (leveredEquityCashFlow τ Bl Xl D r) E k T) ↔
      (∃ k, DeterministicCostOfCapital P F (firmCashFlowAfterTax τ Bl Xl) Vl k T)) ∧
    ((∃ k, DeterministicCostOfCapital P F (firmCashFlowAfterTax τ Bl Xl) Vl k T) ↔
      (∃ k, DeterministicCostOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vl k T)) := by
  constructor
  · apply deterministicCostOfCapital_iff_affine (a := fun i => 1 - l i)
      (b := fun i => r i * l i) hequityShare
    intro i hi
    filter_upwards [tcf_textbookFormula (hvalues i hi.le) (hvalues (i + 1) hi)
      (hE i hi) (hV i hi) (hEpay i hi) (hD i hi) (hknown i hi), hratio i hi] with ω hf hl
    change debtRatio D Vl i ω = l i at hl
    change tcfCostOfCapital P F τ Bl Xl Vl i ω =
      leveredCostOfEquity P F τ Bl Xl D E r i ω * (1 - debtRatio D Vl i ω) +
        r i * debtRatio D Vl i ω at hf
    simpa only [tcfCostOfCapital, leveredCostOfEquity, hl] using hf
  · symm
    apply deterministicCostOfCapital_iff_affine (a := fun _ => 1)
      (b := fun i => τ₀ * r i * l i) (fun _ _ => one_ne_zero)
    intro i hi
    filter_upwards [tcf_eq_wacc_add_taxDebt hrate (hbase i hi) (hpre i hi)
      (hV i hi) (hUpay i hi) (hD i hi) (hknown i hi), hratio i hi] with ω hf hl
    change debtRatio D Vl i ω = l i at hl
    change tcfCostOfCapital P F τ Bl Xl Vl i ω =
      waccCostOfCapital P F τ Bu Xu Vl i ω + τ₀ * r i * debtRatio D Vl i ω at hf
    simpa only [tcfCostOfCapital, waccCostOfCapital, hl, mul_one] using hf

/-- Agreement of the finite-horizon FTE, TCF and WACC valuations of the same
levered firm. FTE gives equity value, so division by the nonzero deterministic
equity share gives firm value (equivalently, add the current debt balance).
The three valuation inputs supply the analytic conditions and the respective
nonzero deterministic gross rates. Under the hypotheses of
`deterministicCapitalCosts_iff`, determinism of one rate suffices for all three;
the other analytic conditions and the terminal liquidation conditions must
still hold. No cash-flow growth hypothesis is used. -/
theorem valuationMethods_agree {kE kTCF kWACC : ℕ → ℝ}
    (hE : ValuationInputs P F (leveredEquityCashFlow τ Bl Xl D r) E kE T)
    (hTCF : ValuationInputs P F (firmCashFlowAfterTax τ Bl Xl) Vl kTCF T)
    (hWACC : ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vl kWACC T)
    (hcapital : Vl t = E t + D t)
    (hratio : debtRatio D Vl t =ᵐ[P] fun _ => l t)
    (hequityShare : 1 - l t ≠ 0)
    (hEterminal : E T =ᵐ[P] 0) (hVterminal : Vl T =ᵐ[P] 0) (ht : t < T) :
    ((fun ω => (∑ s ∈ Finset.Ioc t T,
      (P[leveredEquityCashFlow τ Bl Xl D r s | F t]) ω / discountDenom kE t s) /
        (1 - l t)) =ᵐ[P] fun ω => ∑ s ∈ Finset.Ioc t T,
      (P[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom kTCF t s) ∧
    ((fun ω => ∑ s ∈ Finset.Ioc t T,
      (P[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom kTCF t s) =ᵐ[P] fun ω =>
      ∑ s ∈ Finset.Ioc t T,
        (P[firmCashFlowAfterTax τ Bu Xu s | F t]) ω / discountDenom kWACC t s) := by
  have he := flowToEquity_valuation hE hEterminal ht.le
  have hc := totalCashFlow_valuation hTCF hVterminal ht.le
  have hw := wacc_valuation hWACC hVterminal ht.le
  constructor
  · filter_upwards [he, hc, hratio, hTCF.value_ne_zero t ht] with ω heω hcω hl hv
    have hcapitalω := congrFun hcapital ω
    change Vl t ω = E t ω + D t ω at hcapitalω
    change D t ω / Vl t ω = l t at hl
    have hd := (div_eq_iff hv).mp hl
    change E t ω = (∑ s ∈ Finset.Ioc t T,
      (P[leveredEquityCashFlow τ Bl Xl D r s | F t]) ω / discountDenom kE t s) at heω
    change Vl t ω = (∑ s ∈ Finset.Ioc t T,
      (P[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom kTCF t s) at hcω
    change (∑ s ∈ Finset.Ioc t T,
      (P[leveredEquityCashFlow τ Bl Xl D r s | F t]) ω / discountDenom kE t s) /
        (1 - l t) = ∑ s ∈ Finset.Ioc t T,
          (P[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom kTCF t s
    rw [← heω, ← hcω]
    apply (div_eq_iff hequityShare).2
    linarith
  · exact hc.symm.trans hw

end DeterministicDebtRatio

end MathFin.DCF
