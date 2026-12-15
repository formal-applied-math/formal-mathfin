/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.FirmIncomeTax
public import MathFin.Pricing.DCF.DiscountedGains
public import MathFin.Pricing.DCF.GordonGrowth
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Tax shields and firm value under firm income tax

The unlevered and levered firms have equal pre-tax, pre-financing cash flows,
and their tax bases differ by deductible interest. The pricing recursion
under a common pricing measure gives the value of the future tax advantages.
The finite and perpetual cases are kept separate.

## Main definitions

* `firmCashFlowAfterTax`, `leveredEquityCashFlow`, `taxShield`, `DebtPolicyTransversality`

## Main results

* `debtInterest_eq_of_isEMM`: full repayment and interest known at the borrowing date,
  together with the debt gains martingale condition, imply risk-free interest.
* `firmIncomeTax_difference_of_isEMM`: for an unlevered and a levered firm whose
  tax bases differ only by interest, the tax difference equals the constant tax
  rate times risk-free interest under the debt gains martingale condition.
* `firmCashFlowAfterTax_difference`: equal pre-tax, pre-financing cash flows imply
  that the difference in total after-tax cash flows equals the tax difference.
* `taxShield_eq_of_taxDifference`: the tax shield can be represented by the
  discounted conditional expectations of the tax-rate-weighted interest.
* `taxShield_eq_afterTaxCashFlowDifference`: discounted after-tax cash-flow differences
  give the finite-cutoff tax shield without liquidation assumptions.
* `modiglianiMiller_withTaxes`: the levered firm value equals the unlevered
  firm value plus the tax shield under common risk-neutral valuation and equal
  pre-tax, pre-financing cash flows, with zero terminal ex-payment values.
* `modiglianiMiller_withTaxes_perpetual`: under separate firm-value transversality
  conditions the tax shield converges to the difference of firm values.
* `fernandezTheorem`: the levered firm value equals the unlevered firm value
  plus the tax-rate-weighted current debt and discounted expected debt changes.
* `myersTheorem`: deterministic debt balances yield the APV tax-shield formula.

* `taxShield_eq_debtChanges_withContinuation`: finite-cutoff Fernández identity.
* `debtPolicyTransversality_iff_valuation`: debt valuation and transversality.
* `fernandezTheorem_perpetual`: the terminal debt residual vanishes under transversality.
* `myersTheorem_perpetual_constantDebt`: with positive constant rates and constant debt,
  the tax shield converges to the tax rate times debt.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  Chapter 2

## Tags

discounted cash flow, firm income tax, debt financing, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFin.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Treat debt as a traded security with market value `D` and net payments `CF`.
At the next date the old balance is repaid in full with interest `Z`, and the
new balance is raised at its market value. Thus the net payment plus the new
market value equals the old balance plus interest. If the interest is already
known at the borrowing date and discounted gains form a martingale under an
equivalent probability measure, the interest equals `debtInterest D r` almost
surely under `Q`. The interest rate is not assumed in the repayment identity.
The payment process includes date zero (zero for ordinary debt payments),
following the upstream discounted-gains convention. -/
theorem debtInterest_eq_of_isEMM {P Q : Measure Ω} {F : Filtration ℕ m}
    {CF D Z : ℕ → Ω → ℝ} {r : ℕ → ℝ} {T t : ℕ}
    (hr : ∀ i < T, 0 < 1 + r i)
    (hCF : ∀ i ≤ T, Integrable (CF i) Q)
    (hD : ∀ i ≤ T, Integrable (D i) Q)
    (hCFknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hDknown : ∀ i ≤ T, Measurable[F i] (D i))
    (hEMM : IsEMM F P (discountedGains r CF D) T Q) (ht : t < T)
    (hpayoff : CF (t + 1) + D (t + 1) = D t + Z (t + 1))
    (hZknown : Measurable[F t] (Z (t + 1))) :
    Z (t + 1) =ᵐ[Q] debtInterest D r (t + 1) := by
  haveI := hEMM.isProb
  have hstep := (isEMM_discountedGains_iff hEMM.toIsEquivProbMeasure
    hr hCF hD hCFknown hDknown).mp hEMM t ht
  have hInt : Integrable (D t + Z (t + 1)) Q := by
    rw [← hpayoff]
    exact (hCF (t + 1) ht).add (hD (t + 1) ht)
  have hce : Q[CF (t + 1) + D (t + 1) | F t] =ᵐ[Q] D t + Z (t + 1) := by
    rw [hpayoff, condExp_of_stronglyMeasurable (F.le t)
      ((hDknown t ht.le).add hZknown).stronglyMeasurable hInt]
  filter_upwards [hstep.trans hce] with ω hω
  change (1 + r t) * D t ω = D t ω + Z (t + 1) ω at hω
  change Z (t + 1) ω = r t * D t ω
  rw [add_mul, one_mul] at hω
  exact (add_left_cancel hω).symm

/-! ## Comparison of an unlevered and a levered firm -/

/-- The unlevered and levered firms have separate tax-base processes `Bu` and
`Bl`. Under a common constant firm income tax tariff, their bases differ only
by the interest `Z` paid by the levered firm. If its debt satisfies the
default-free repayment and pricing hypotheses of `debtInterest_eq_of_isEMM`,
the difference between their tax liabilities is the constant tax rate times
risk-free interest on the preceding debt market value, almost surely under
`Q`. No formula for either tax base in terms of operating cash flows is
required. Adaptedness of the two tax bases is needed for adapted tax liabilities
but not for this payment identity; see `firmIncomeTax_adapted`. -/
theorem firmIncomeTax_difference_of_isEMM {P Q : Measure Ω} {F : Filtration ℕ m}
    {Bu Bl CF D Z : ℕ → Ω → ℝ} {τ : ℝ → ℝ} {r : ℕ → ℝ} {T : ℕ}
    (hτ : IsConstantTaxTariff τ)
    (hbase : ∀ s ω, Bl s ω = Bu s ω - Z s ω)
    (hr : ∀ i < T, 0 < 1 + r i)
    (hCF : ∀ i ≤ T, Integrable (CF i) Q)
    (hD : ∀ i ≤ T, Integrable (D i) Q)
    (hCFknown : ∀ i ≤ T, Measurable[F i] (CF i))
    (hDknown : ∀ i ≤ T, Measurable[F i] (D i))
    (hEMM : IsEMM F P (discountedGains r CF D) T Q)
    (hpayoff : ∀ t < T, CF (t + 1) + D (t + 1) = D t + Z (t + 1))
    (hZknown : ∀ t < T, Measurable[F t] (Z (t + 1))) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ (∀ b : ℝ, τ b = τ₀) ∧
      ∀ t < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (t + 1) ω - firmIncomeTax τ Bl (t + 1) ω =
        τ₀ * (r t * D t ω) := by
  obtain ⟨τ₀, hpos, hlt, hrate, htax⟩ := firmIncomeTax_difference hτ hbase
  refine ⟨τ₀, hpos, hlt, hrate, ?_⟩
  intro t ht
  filter_upwards [debtInterest_eq_of_isEMM hr hCF hD hCFknown hDknown hEMM ht
    (hpayoff t ht) (hZknown t ht)] with ω hω
  change Z (t + 1) ω = r t * D t ω at hω
  rw [htax (t + 1) ω, hω]

/-- Cash flow to all capital providers after firm income tax, where `X`
denotes cash flow before firm income tax and financing payments. -/
noncomputable def firmCashFlowAfterTax (τ : ℝ → ℝ) (B X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun t ω => X t ω - firmIncomeTax τ B t ω

/-- Cash flow to the equity holders of a levered firm: the after-tax cash flow
to all capital providers less the net cash flow to debt holders. At each
positive date the old debt is repaid with interest and the new debt is raised.
Date zero is excluded from DCF payment sums. -/
noncomputable def leveredEquityCashFlow (τ : ℝ → ℝ) (Bl Xl D : ℕ → Ω → ℝ)
    (r : ℕ → ℝ) : ℕ → Ω → ℝ :=
  fun t ω => firmCashFlowAfterTax τ Bl Xl t ω - debtCashFlow D r t ω

omit m in
/-- Compare two firms whose pre-tax, pre-financing cash flows are equal.
The levered firm's total after-tax cash flow minus the unlevered firm's
equals the unlevered tax liability minus the levered tax liability. The
equality of the pre-tax cash flows is an explicit assumption, independent
of the relation between the tax bases. -/
theorem firmCashFlowAfterTax_difference {τ : ℝ → ℝ} {Bu Bl Xu Xl : ℕ → Ω → ℝ}
    (hpre : ∀ s ω, Xu s ω = Xl s ω) (s : ℕ) (ω : Ω) :
    firmCashFlowAfterTax τ Bl Xl s ω - firmCashFlowAfterTax τ Bu Xu s ω =
      firmIncomeTax τ Bu s ω - firmIncomeTax τ Bl s ω := by
  simp only [firmCashFlowAfterTax, hpre]
  ring

/-- Finite-horizon tax shield at date `t`: discounted conditional expectations
of future differences between the unlevered and levered firm's tax liabilities,
through date `T`. Under the risk-neutral probability measure, integrability of
these differences and positive gross risk-free rates, this is their pricing
formula. No continuation value beyond `T` is included. -/
noncomputable def taxShield (Q : Measure Ω) (F : Filtration ℕ m)
    (τ : ℝ → ℝ) (Bu Bl : ℕ → Ω → ℝ) (r : ℕ → ℝ) (t T : ℕ) : Ω → ℝ :=
  fun ω => ∑ s ∈ Finset.Ioc t T,
    (Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t]) ω / discountDenom r t s

/-- When the tax difference at each positive date equals the constant rate
times the risk-free interest on the preceding debt market value, as in
`firmIncomeTax_difference_of_isEMM`, the tax shield equals the discounted
conditional-expectation expression for these interest-related tax differences,
almost surely under `Q`. This substitution does not require the analytic
hypotheses for interpreting the expression as a market value. -/
theorem taxShield_eq_of_taxDifference {Q : Measure Ω} {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl D : ℕ → Ω → ℝ} {r : ℕ → ℝ} {τ₀ : ℝ} {t T : ℕ}
    (htax : ∀ i < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i + 1) ω -
      firmIncomeTax τ Bl (i + 1) ω = τ₀ * (r i * D i ω)) :
    taxShield Q F τ Bu Bl r t T =ᵐ[Q] fun ω =>
      ∑ s ∈ Finset.Ioc t T, (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s := by
  have hcond : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t]) ω =
        (Q[τ₀ • debtInterest D r s | F t]) ω := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hce : Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t] =ᵐ[Q]
          Q[τ₀ • debtInterest D r s | F t] := by
        apply condExp_congr_ae
        cases s with
        | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
        | succ i =>
          filter_upwards [htax i (Finset.mem_Ioc.mp hs).2] with ω hω
          exact hω
      exact hce.mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [hcond] with ω hω
  unfold taxShield
  apply Finset.sum_congr rfl
  intro s hs
  rw [hω s hs]

/-- At a finite cutoff, equal pre-tax, pre-financing cash flows imply that
the tax shield is the difference of discounted after-tax cash-flow sums.
This does not require either firm to terminate at the cutoff. -/
theorem taxShield_eq_afterTaxCashFlowDifference {Q : Measure Ω}
    {F : Filtration ℕ m} {τ : ℝ → ℝ} {Bu Bl Xu Xl : ℕ → Ω → ℝ}
    {r : ℕ → ℝ} {t T : ℕ} (hpre : ∀ s ω, Xu s ω = Xl s ω)
    (hCu : ∀ i < T, Integrable (firmCashFlowAfterTax τ Bu Xu (i + 1)) Q)
    (hCl : ∀ i < T, Integrable (firmCashFlowAfterTax τ Bl Xl (i + 1)) Q) :
    taxShield Q F τ Bu Bl r t T =ᵐ[Q] fun ω =>
      (∑ s ∈ Finset.Ioc t T,
        (Q[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom r t s) -
      (∑ s ∈ Finset.Ioc t T,
        (Q[firmCashFlowAfterTax τ Bu Xu s | F t]) ω / discountDenom r t s) := by
  have hcond : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[firmCashFlowAfterTax τ Bl Xl s | F t]) ω -
        (Q[firmCashFlowAfterTax τ Bu Xu s | F t]) ω =
      (Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t]) ω := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hdiff : firmCashFlowAfterTax τ Bl Xl s - firmCashFlowAfterTax τ Bu Xu s =
          firmIncomeTax τ Bu s - firmIncomeTax τ Bl s := by
        funext ω
        exact firmCashFlowAfterTax_difference hpre s ω
      have hce : Q[firmCashFlowAfterTax τ Bl Xl s - firmCashFlowAfterTax τ Bu Xu s | F t]
          =ᵐ[Q] Q[firmCashFlowAfterTax τ Bl Xl s | F t] -
            Q[firmCashFlowAfterTax τ Bu Xu s | F t] := by
        cases s with
        | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
        | succ i =>
          exact condExp_sub (hCl i (Finset.mem_Ioc.mp hs).2)
            (hCu i (Finset.mem_Ioc.mp hs).2) (F t)
      rw [hdiff] at hce
      exact hce.symm.mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [hcond] with ω hc
  change taxShield Q F τ Bu Bl r t T ω = _
  rw [← Finset.sum_sub_distrib]
  unfold taxShield
  apply Finset.sum_congr rfl
  intro s hs
  rw [← sub_div, hc s hs]

/-- Modigliani-Miller theorem with firm income taxes over a finite horizon.
The two firms have identical pre-tax, pre-financing cash flows. Their total
after-tax cash flows and market values satisfy the one-period pricing equations
under the same risk-neutral probability and risk-free rates, and both terminal
ex-payment values vanish. Then the levered firm value equals the unlevered firm
value plus the tax shield, almost surely under the pricing measure. Neither
the precise calculation of the tax bases nor a particular financing policy is
required for this valuation identity. The relation to interest payments is
provided separately by `firmIncomeTax_difference_of_isEMM`. -/
theorem modiglianiMiller_withTaxes {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℕ m} {τ : ℝ → ℝ} {Bu Bl Xu Xl Vu Vl : ℕ → Ω → ℝ}
    {r : ℕ → ℝ} {t T : ℕ} (hpre : ∀ s ω, Xu s ω = Xl s ω)
    (hCu : ∀ i < T, Integrable (firmCashFlowAfterTax τ Bu Xu (i + 1)) Q)
    (hCl : ∀ i < T, Integrable (firmCashFlowAfterTax τ Bl Xl (i + 1)) Q)
    (hVu : ∀ i ≤ T, Integrable (Vu i) Q) (hVl : ∀ i ≤ T, Integrable (Vl i) Q)
    (hVuknown : Measurable[F t] (Vu t)) (hVlknown : Measurable[F t] (Vl t))
    (hr : ∀ i < T, 0 < 1 + r i)
    (hstepu : ∀ i < T, (1 + r i) • Vu i =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bu Xu (i + 1) + Vu (i + 1) | F i])
    (hstepl : ∀ i < T, (1 + r i) • Vl i =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bl Xl (i + 1) + Vl (i + 1) | F i])
    (hterminalu : Vu T =ᵐ[Q] 0) (hterminall : Vl T =ᵐ[Q] 0) (ht : t ≤ T) :
    Vl t =ᵐ[Q] Vu t + taxShield Q F τ Bu Bl r t T := by
  have hvalU := valuation_under_risk_neutral_measure hCu hVu hVuknown
    (fun i hi => (hr i hi).ne') hstepu hterminalu ht
  have hvalL := valuation_under_risk_neutral_measure hCl hVl hVlknown
    (fun i hi => (hr i hi).ne') hstepl hterminall ht
  filter_upwards [hvalU, hvalL,
    taxShield_eq_afterTaxCashFlowDifference (F := F) (r := r) (t := t) hpre hCu hCl]
      with ω hu hl hshield
  change Vu t ω = (∑ s ∈ Finset.Ioc t T,
    (Q[firmCashFlowAfterTax τ Bu Xu s | F t]) ω / discountDenom r t s) at hu
  change Vl t ω = (∑ s ∈ Finset.Ioc t T,
    (Q[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom r t s) at hl
  change taxShield Q F τ Bu Bl r t T ω =
    (∑ s ∈ Finset.Ioc t T,
      (Q[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom r t s) -
    (∑ s ∈ Finset.Ioc t T,
      (Q[firmCashFlowAfterTax τ Bu Xu s | F t]) ω / discountDenom r t s) at hshield
  change Vl t ω = Vu t ω + taxShield Q F τ Bu Bl r t T ω
  rw [hshield, ← hl, ← hu]
  ring

/-- Modigliani-Miller theorem with firm income taxes over an infinite horizon.
At the valuation date, each firm's conditional expected discounted continuation
value tends almost surely to zero under the common pricing measure. For equal
pre-tax, pre-financing cash flows and the stated one-period valuation equations,
the chronological finite-cutoff tax shields converge to the difference between
the levered and unlevered firm values. No debt transversality or separate
summability hypothesis for the tax advantages is required. -/
theorem modiglianiMiller_withTaxes_perpetual {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℕ m} {τ : ℝ → ℝ} {Bu Bl Xu Xl Vu Vl : ℕ → Ω → ℝ}
    {r : ℕ → ℝ} {t : ℕ} (hpre : ∀ s ω, Xu s ω = Xl s ω)
    (hCu : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu (i + 1)) Q)
    (hCl : ∀ i, Integrable (firmCashFlowAfterTax τ Bl Xl (i + 1)) Q)
    (hVu : ∀ i, Integrable (Vu i) Q) (hVl : ∀ i, Integrable (Vl i) Q)
    (hVuknown : Measurable[F t] (Vu t)) (hVlknown : Measurable[F t] (Vl t))
    (hr : ∀ i, 0 < 1 + r i)
    (hstepu : ∀ i, (1 + r i) • Vu i =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bu Xu (i + 1) + Vu (i + 1) | F i])
    (hstepl : ∀ i, (1 + r i) • Vl i =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bl Xl (i + 1) + Vl (i + 1) | F i])
    (htransu : ∀ᵐ ω ∂Q, Tendsto (fun n =>
      (Q[Vu (t + n) | F t]) ω / discountDenom r t (t + n)) atTop (𝓝 0))
    (htransl : ∀ᵐ ω ∂Q, Tendsto (fun n =>
      (Q[Vl (t + n) | F t]) ω / discountDenom r t (t + n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => taxShield Q F τ Bu Bl r t (t + n) ω)
      atTop (𝓝 (Vl t ω - Vu t ω)) := by
  have hu := (infinite_valuation_iff_conditional_transversality hCu hVu hVuknown
    (fun i => (hr i).ne') hstepu).mpr htransu
  have hl := (infinite_valuation_iff_conditional_transversality hCl hVl hVlknown
    (fun i => (hr i).ne') hstepl).mpr htransl
  have hf : ∀ᵐ ω ∂Q, ∀ n : ℕ, taxShield Q F τ Bu Bl r t (t + n) ω =
      (∑ s ∈ Finset.Ioc t (t + n),
        (Q[firmCashFlowAfterTax τ Bl Xl s | F t]) ω / discountDenom r t s) -
      (∑ s ∈ Finset.Ioc t (t + n),
        (Q[firmCashFlowAfterTax τ Bu Xu s | F t]) ω / discountDenom r t s) := by
    rw [ae_all_iff]
    intro n
    exact taxShield_eq_afterTaxCashFlowDifference hpre (fun i _ => hCu i) (fun i _ => hCl i)
  filter_upwards [hu, hl, hf] with ω hU hL hfinite
  exact (hL.sub hU).congr fun n => (hfinite n).symm

/-- Discounted interest can be written as the current balance plus discounted
balance changes, less the discounted terminal balance. This is a deterministic
summation identity; the balances need not be positive. -/
private theorem discountedInterest_sum_eq {r : ℕ → ℝ} (x : ℕ → ℝ)
    {t T : ℕ} (ht : t ≤ T) (hr : ∀ i < T, 1 + r i ≠ 0) :
    (∑ s ∈ Finset.Ioc t T, r (s - 1) * x (s - 1) / discountDenom r t s) =
      x t + (∑ s ∈ Finset.Ioc t T, (x s - x (s - 1)) / discountDenom r t s) -
        x T / discountDenom r t T := by
  induction T, ht using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hrate := hr n (Nat.lt_succ_self n)
    have hden := discountDenom_ne_zero (t := t) (s := n) hr (Nat.le_succ n)
    rw [Finset.sum_Ioc_succ_top hn, Finset.sum_Ioc_succ_top hn,
      ih (fun i hi => hr i (hi.trans (Nat.lt_succ_self n)))]
    simp only [Nat.add_sub_cancel, discountDenom_succ r hn]
    field_simp [hden, hrate]; ring

/-- The finite-cutoff tax shield retains the discounted terminal debt balance.
This identity does not require the firm to terminate at the cutoff. -/
theorem taxShield_eq_debtChanges_withContinuation {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl D : ℕ → Ω → ℝ} {r : ℕ → ℝ} {τ₀ : ℝ} {t T : ℕ}
    (ht : t ≤ T) (hr : ∀ i < T, 0 < 1 + r i)
    (hD : ∀ i ≤ T, Integrable (D i) Q)
    (hknown : Measurable[F t] (D t))
    (htax : ∀ i < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i + 1) ω -
      firmIncomeTax τ Bl (i + 1) ω = τ₀ * (r i * D i ω)) :
    taxShield Q F τ Bu Bl r t T =ᵐ[Q] fun ω => τ₀ * D t ω +
      (∑ s ∈ Finset.Ioc t T,
        τ₀ * (Q[D s - D (s - 1) | F t]) ω / discountDenom r t s) -
      τ₀ * ((Q[D T | F t]) ω / discountDenom r t T) := by
  have hinterest : ∀ᵐ ω ∂Q, ∀ s : ℕ,
      (Q[τ₀ • debtInterest D r (s + 1) | F t]) ω =
        r s * (τ₀ * (Q[D s | F t]) ω) := by
    rw [ae_all_iff]
    intro s
    have heq : τ₀ • debtInterest D r (s + 1) = (τ₀ * r s) • D s := by
      funext ω
      change τ₀ * (r s * D s ω) = (τ₀ * r s) * D s ω
      ring
    rw [heq]
    filter_upwards [condExp_smul (τ₀ * r s) (D s) (F t)] with ω hω
    change _ = (τ₀ * r s) * (Q[D s | F t]) ω at hω
    rw [hω]
    ring
  have hchange : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[D s - D (s - 1) | F t]) ω =
        (Q[D s | F t]) ω - (Q[D (s - 1) | F t]) ω := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hle := (Finset.mem_Ioc.mp hs).2
      exact (condExp_sub (hD s hle) (hD (s - 1) ((Nat.sub_le s 1).trans hle))
        (F t)).mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  have hcurrent : Q[D t | F t] = D t :=
    condExp_of_stronglyMeasurable (F.le t) hknown.stronglyMeasurable (hD t ht)
  filter_upwards [taxShield_eq_of_taxDifference (F := F) (t := t) htax,
    hinterest, hchange] with ω hshield hi hc
  change taxShield Q F τ Bu Bl r t T ω = (∑ s ∈ Finset.Ioc t T,
    (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s) at hshield
  rw [hshield]
  let x : ℕ → ℝ := fun s => τ₀ * (Q[D s | F t]) ω
  have hsum : (∑ s ∈ Finset.Ioc t T,
      (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s) =
      ∑ s ∈ Finset.Ioc t T, r (s - 1) * x (s - 1) / discountDenom r t s := by
    apply Finset.sum_congr rfl
    intro s hs
    cases s with
    | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
    | succ i => simpa [x] using congrArg (fun z : ℝ => z / discountDenom r t (i + 1)) (hi i)
  have hdelta : (∑ s ∈ Finset.Ioc t T, (x s - x (s - 1)) / discountDenom r t s) =
      ∑ s ∈ Finset.Ioc t T,
        τ₀ * (Q[D s - D (s - 1) | F t]) ω / discountDenom r t s := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [hc s hs]
    simp only [x, mul_sub]
  have hxt : x t = τ₀ * D t ω := by simp [x, hcurrent]
  rw [hsum, discountedInterest_sum_eq x ht (fun i hi => (hr i hi).ne'),
    hdelta, hxt]
  dsimp [x]
  ring

/-- Fernández's theorem (Fernández 2004, eq. (12); Fernández 2005, eq. (16a)).
Under the valuation identity from `modiglianiMiller_withTaxes` and the
interest-related tax difference from `firmIncomeTax_difference_of_isEMM`, the
tax shield can be written using current debt market value and the discounted
risk-neutral conditional expectations of future changes in
that market value. The debt process is integrable, the current balance is
known, and the terminal balance vanishes. Deterministic risk-free rates may
vary by date. The differences are changes in balances, not additional issues
of debt. No particular financing policy or separate formula for the tax base
is imposed.

References: P. Fernández (2004), *The Value of Tax Shields and the Risk of the
Net Increase of Debt*, IESE Working Paper 544, SSRN 506005; P. Fernández (2005),
*Reply to ‘comment on the value of tax shields is NOT equal to the present
value of tax shields’*, Quarterly Review of Economics and Finance 45, 188–192. -/
theorem fernandezTheorem {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl D Vu Vl : ℕ → Ω → ℝ} {r : ℕ → ℝ} {τ₀ : ℝ} {t T : ℕ}
    (ht : t ≤ T) (hr : ∀ i < T, 0 < 1 + r i)
    (hD : ∀ i ≤ T, Integrable (D i) Q)
    (hknown : Measurable[F t] (D t)) (hterminal : D T =ᵐ[Q] 0)
    (htax : ∀ i < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i + 1) ω -
      firmIncomeTax τ Bl (i + 1) ω = τ₀ * (r i * D i ω))
    (hvalue : Vl t =ᵐ[Q] Vu t + taxShield Q F τ Bu Bl r t T) :
    Vl t =ᵐ[Q] fun ω => Vu t ω + τ₀ * D t ω +
      ∑ s ∈ Finset.Ioc t T,
        τ₀ * (Q[D s - D (s - 1) | F t]) ω / discountDenom r t s := by
  have hidentity := taxShield_eq_debtChanges_withContinuation (F := F) ht hr hD hknown htax
  have hzero : Q[D T | F t] =ᵐ[Q] 0 := by
    simpa using condExp_congr_ae (m := F t) hterminal
  filter_upwards [hidentity, hzero, hvalue] with ω hi hz hv
  change (Q[D T | F t]) ω = 0 at hz
  change Vl t ω = Vu t ω + taxShield Q F τ Bu Bl r t T ω at hv
  change taxShield Q F τ Bu Bl r t T ω = τ₀ * D t ω +
    (∑ s ∈ Finset.Ioc t T,
      τ₀ * (Q[D s - D (s - 1) | F t]) ω / discountDenom r t s) -
    τ₀ * ((Q[D T | F t]) ω / discountDenom r t T) at hi
  rw [hv, hi, hz, zero_div, mul_zero, sub_zero, ← add_assoc]

/-- Myers's theorem (adjusted present value, deterministic financing policy).
If the debt market values from the valuation date through the last borrowing
date are deterministic under the pricing probability, the tax shield reduces
to the discounted sum of the corresponding deterministic tax benefits. The
tax-difference hypothesis is supplied by `firmIncomeTax_difference_of_isEMM`.
Combining this formula with `modiglianiMiller_withTaxes` yields APV firm
valuation. No assumption that the debt is constant over time is needed.
The identity itself is algebraic; its valuation interpretation uses the
pricing hypotheses of `modiglianiMiller_withTaxes`.

This is the deterministic-debt specialization of the APV approach of S. C. Myers
(1974), *Interactions of Corporate Financing and Investment Decisions—
Implications for Capital Budgeting*, Journal of Finance 29, 1–25,
doi:10.1111/j.1540-6261.1974.tb00021.x. Myers's general APV rule is broader. -/
theorem myersTheorem {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl D : ℕ → Ω → ℝ} {r d : ℕ → ℝ} {τ₀ : ℝ} {t T : ℕ}
    (hD : ∀ i, t ≤ i → i < T → D i =ᵐ[Q] fun _ => d i)
    (htax : ∀ i < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i + 1) ω -
      firmIncomeTax τ Bl (i + 1) ω = τ₀ * (r i * D i ω)) :
    taxShield Q F τ Bu Bl r t T =ᵐ[Q] fun _ =>
      ∑ s ∈ Finset.Ioc t T, τ₀ * (r (s - 1) * d (s - 1)) / discountDenom r t s := by
  have hcond : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[τ₀ • debtInterest D r s | F t]) ω = τ₀ * (r (s - 1) * d (s - 1)) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hce : Q[τ₀ • debtInterest D r s | F t] =ᵐ[Q]
          fun _ => τ₀ * (r (s - 1) * d (s - 1)) := by
        cases s with
        | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
        | succ i =>
          have heq : τ₀ • debtInterest D r (i + 1) =ᵐ[Q]
              fun _ => τ₀ * (r i * d i) := by
            filter_upwards [hD i (Nat.lt_succ_iff.mp (Finset.mem_Ioc.mp hs).1)
              (Finset.mem_Ioc.mp hs).2] with ω hω
            change τ₀ * (r i * D i ω) = τ₀ * (r i * d i)
            change D i ω = d i at hω
            rw [hω]
          exact (condExp_congr_ae (m := F t) heq).trans
            (condExp_const (F.le t) (τ₀ * (r i * d i))).eventuallyEq
      exact hce.mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [taxShield_eq_of_taxDifference (F := F) (t := t) htax,
    hcond] with ω hshield hc
  change taxShield Q F τ Bu Bl r t T ω = (∑ s ∈ Finset.Ioc t T,
    (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s) at hshield
  rw [hshield]
  exact Finset.sum_congr rfl fun s hs => by rw [hc s hs]

/-- Assumption 2.4 (debt policy satisfies transversality).
This is the existing risk-neutral transversality condition applied to the debt
market-value process and the deterministic money-market account. -/
abbrev DebtPolicyTransversality (Q : Measure Ω) (F : Filtration ℕ m)
    (r : ℕ → ℝ) (D : ℕ → Ω → ℝ) : Prop :=
  MathFin.RiskNeutralTransversality Q F (fun i _ => discountDenom r 0 i) D

/-- For nonzero gross rates, discounting to the valuation date gives the
equivalent formulation of debt transversality in Assumption 2.4. -/
theorem debtPolicyTransversality_iff {Q : Measure Ω} {F : Filtration ℕ m}
    {r : ℕ → ℝ} {D : ℕ → Ω → ℝ} (hr : ∀ i, 1 + r i ≠ 0) :
    DebtPolicyTransversality Q F r D ↔
      ∀ t : ℕ, ∀ᵐ ω ∂Q, Tendsto (fun n =>
        (Q[D (t + n) | F t]) ω / discountDenom r t (t + n)) atTop (𝓝 0) := by
  have hsplit (t n : ℕ) : discountDenom r 0 (t + n) =
      discountDenom r 0 t * discountDenom r t (t + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ, discountDenom_succ r (Nat.zero_le (t + n)),
        discountDenom_succ r (Nat.le_add_right t n), ih, mul_assoc]
  have hrel (t : ℕ) : ∀ᵐ ω ∂Q, ∀ n : ℕ,
      (Q[(fun x => D (t + n) x / discountDenom r 0 (t + n)) | F t]) ω *
        discountDenom r 0 t =
      (Q[D (t + n) | F t]) ω / discountDenom r t (t + n) := by
    rw [ae_all_iff]
    intro n
    have heq : (fun x => D (t + n) x / discountDenom r 0 (t + n)) =
        (discountDenom r 0 (t + n))⁻¹ • D (t + n) := by
      funext x
      change _ = (discountDenom r 0 (t + n))⁻¹ * D (t + n) x
      rw [div_eq_mul_inv, mul_comm]
    rw [heq]
    filter_upwards [condExp_smul (discountDenom r 0 (t + n))⁻¹ (D (t + n)) (F t)]
      with ω hw
    change _ = (discountDenom r 0 (t + n))⁻¹ * (Q[D (t + n) | F t]) ω at hw
    rw [hw, hsplit t n]
    have h0 := discountDenom_ne_zero (k := r) (t := 0) (s := t) (fun i _ => hr i) le_rfl
    have h1 := discountDenom_ne_zero (k := r) (t := t) (s := t + n) (fun i _ => hr i) le_rfl
    field_simp [h0, h1]
  constructor
  · intro h t
    filter_upwards [h t, hrel t] with ω hw he
    have hl := hw.mul_const (discountDenom r 0 t)
    rw [zero_mul] at hl
    exact hl.congr he
  · intro h t
    filter_upwards [h t, hrel t] with ω hw he
    have h0 := discountDenom_ne_zero (t := 0) (s := t) (fun i _ => hr i) le_rfl
    have hl := hw.div_const (discountDenom r 0 t)
    rw [zero_div] at hl
    apply hl.congr
    intro n
    rw [← he n, mul_div_cancel_right₀ _ h0]

/-- Under debt transversality the chronological discounted net debt payments
converge to the current debt market value (and conversely). The debt payments
must satisfy the one-period risk-neutral pricing equation; this follows
from adaptation, integrability and full repayment with risk-free interest. -/
theorem debtPolicyTransversality_iff_valuation {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℕ m} {D : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hr : ∀ i, 1 + r i ≠ 0) (hD : ∀ i, Integrable (D i) Q)
    (hknown : Adapted F D) :
    DebtPolicyTransversality Q F r D ↔
      ∀ t : ℕ, ∀ᵐ ω ∂Q, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
        (Q[debtCashFlow D r s | F t]) ω / discountDenom r t s)
        atTop (𝓝 (D t ω)) := by
  have hC (i : ℕ) : Integrable (debtCashFlow D r (i + 1)) Q := by
    have h := ((hD i).add ((hD i).const_mul (r i))).sub (hD (i + 1))
    exact h
  have hstep (i : ℕ) : (1 + r i) • D i =ᵐ[Q]
      Q[debtCashFlow D r (i + 1) + D (i + 1) | F i] := by
    have heq : debtCashFlow D r (i + 1) + D (i + 1) = (1 + r i) • D i :=
      funext (debtCashFlow_add_value D r i)
    rw [heq]
    have hm : Measurable[F i] ((1 + r i) • D i) :=
      measurable_const.mul (hknown i)
    have hi : Integrable ((1 + r i) • D i) Q := (hD i).const_mul (1 + r i)
    exact (condExp_of_stronglyMeasurable (F.le i) hm.stronglyMeasurable hi).symm.eventuallyEq
  rw [debtPolicyTransversality_iff hr]
  constructor
  · intro h t
    exact (infinite_valuation_iff_conditional_transversality hC hD (hknown t) hr hstep).mpr (h t)
  · intro h t
    exact (infinite_valuation_iff_conditional_transversality hC hD (hknown t) hr hstep).mp (h t)

/-- Infinite-horizon Fernández identity for the tax shield. Transversality of
debt removes the terminal debt residual, but does not assert convergence of
either sum. If the tax shield converges to a finite limit, the discounted
debt changes converge to that limit less the current tax-weighted debt. -/
theorem fernandezTheorem_perpetual {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℕ m} {τ : ℝ → ℝ} {Bu Bl D : ℕ → Ω → ℝ}
    {r : ℕ → ℝ} {τ₀ : ℝ} {t : ℕ} {L : Ω → ℝ}
    (hr : ∀ i, 0 < 1 + r i) (hD : ∀ i, Integrable (D i) Q)
    (hknown : Measurable[F t] (D t))
    (htax : ∀ i, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i + 1) ω -
      firmIncomeTax τ Bl (i + 1) ω = τ₀ * (r i * D i ω))
    (htrans : DebtPolicyTransversality Q F r D)
    (hlimit : ∀ᵐ ω ∂Q, Tendsto (fun n => taxShield Q F τ Bu Bl r t (t + n) ω)
      atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => τ₀ * D t ω +
      ∑ s ∈ Finset.Ioc t (t + n),
        τ₀ * (Q[D s - D (s - 1) | F t]) ω / discountDenom r t s)
      atTop (𝓝 (L ω)) := by
  have hf : ∀ᵐ ω ∂Q, ∀ n : ℕ, taxShield Q F τ Bu Bl r t (t + n) ω =
      τ₀ * D t ω + (∑ s ∈ Finset.Ioc t (t + n),
        τ₀ * (Q[D s - D (s - 1) | F t]) ω / discountDenom r t s) -
        τ₀ * ((Q[D (t + n) | F t]) ω / discountDenom r t (t + n)) := by
    rw [ae_all_iff]
    intro n
    exact taxShield_eq_debtChanges_withContinuation (Nat.le_add_right t n)
      (fun i _ => hr i) (fun i _ => hD i) hknown (fun i _ => htax i)
  have ht := (debtPolicyTransversality_iff (fun i => (hr i).ne')).mp htrans t
  filter_upwards [hf, ht, hlimit] with ω he hz hl
  have hres := hz.const_mul τ₀
  rw [mul_zero] at hres
  have h := hl.add hres
  rw [add_zero] at h
  apply h.congr
  intro n
  rw [he n, sub_add_cancel]

/-- Perpetual Myers special case: a constant deterministic debt market value,
positive constant risk-free rate, and the interest-related tax difference imply
that the finite-cutoff tax shields converge almost surely to the tax rate
times the debt balance. No separate convergence premise is needed. -/
theorem myersTheorem_perpetual_constantDebt {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℕ m} {τ : ℝ → ℝ} {Bu Bl D : ℕ → Ω → ℝ}
    {a d τ₀ : ℝ} {t : ℕ} (ha : 0 < a)
    (hD : ∀ i, t ≤ i → D i =ᵐ[Q] fun _ => d)
    (htax : ∀ i, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i + 1) ω -
      firmIncomeTax τ Bl (i + 1) ω = τ₀ * (a * D i ω)) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => taxShield Q F τ Bu Bl (fun _ => a) t (t + n) ω)
      atTop (𝓝 (τ₀ * d)) := by
  have hf : ∀ᵐ ω ∂Q, ∀ n : ℕ, taxShield Q F τ Bu Bl (fun _ => a) t (t + n) ω =
      τ₀ * d - τ₀ * d / (1 + a)^n := by
    rw [ae_all_iff]
    intro n
    filter_upwards [myersTheorem (F := F) (r := fun _ => a) (d := fun _ => d)
      (t := t) (T := t + n) (fun i hi _ => hD i hi) (fun i _ => htax i)] with ω hw
    change taxShield Q F τ Bu Bl (fun _ => a) t (t + n) ω =
      ∑ s ∈ Finset.Ioc t (t + n), τ₀ * (a * d) / discountDenom (fun _ => a) t s at hw
    rw [hw]
    calc
      _ = ∑ s ∈ Finset.Ioc t (t + n), a * (τ₀ * d) / discountDenom (fun _ => a) t s :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        have h := discountedInterest_sum_eq (r := fun _ => a) (fun _ => τ₀ * d)
          (Nat.le_add_right t n) (fun _ _ => (show 1 + a ≠ 0 by positivity))
        simpa [discountDenom_const_add] using h
  have hpow : Tendsto (fun n : ℕ => (1 + a)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have hz : Tendsto (fun n : ℕ => τ₀ * d / (1 + a)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => τ₀ * d)
    atTop (𝓝 (τ₀ * d))).sub hz
  rw [sub_zero] at hl
  filter_upwards [hf] with ω hw
  exact hl.congr fun n => (hw n).symm

end MathFin.DCF
