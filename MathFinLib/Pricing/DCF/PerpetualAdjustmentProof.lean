/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.AdjustmentFormulas
public import MathFinLib.Pricing.DCF.Transversality

/-!
# Infinite-horizon valuation equivalence and adjustment

The finite-horizon equivalence of valuation concepts and the finite
Miles–Ezzell adjustment remain unchanged. The perpetual results separate
convergence of deterministic cash-flow multipliers from the conditional
continuation limits for the source and target value processes.

## Main results

* `valuation_equivalence_perpetual_deterministic`: termwise valuation
  equivalence with time-dependent deterministic rates.
* `sharedCashFlow_perpetual_deterministicCost`: adjustment between two
  values of a common cash-flow stream, given the appropriate continuation limits.
* `milesEzzell_perpetual_from_unlevered`: perpetual Miles–Ezzell with
  subjective unlevered and tax-adjusted risk-neutral levered transversality.
* `milesEzzell_perpetual_from_wacc_of_adjusted_pricing`: the converse,
  with subjective WACC and risk-neutral unlevered continuation limits.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorems 2.3 and 2.13.

## Tags

discounted cash flow, transversality, market-value financing, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ m} {CF V W : ℕ → Ω → ℝ} {g k a b A B : ℕ → ℝ}

/-- The discount denominator from date zero factors at any valuation date. -/
theorem discountDenom_zero_add_mul (k : ℕ → ℝ) (t n : ℕ) :
    discountDenom k 0 (t+n) = discountDenom k 0 t * discountDenom k t (t+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, discountDenom_succ _ (Nat.zero_le (t+n)),
      discountDenom_succ _ (Nat.le_add_right t n), ih, mul_assoc]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Date-zero deflation and discounting from the valuation date describe
the same conditional vanishing limit for deterministic nonzero gross factors.
This holds for any probability law; the law itself is not changed. -/
theorem conditional_transversality_iff_deflated_deterministic
    {M : Measure Ω} (h : ∀ i, 1+k i ≠ 0) (t : ℕ) :
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) ↔
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[(fun x => V (t+n) x / discountDenom k 0 (t+n)) | F t]) ω)
        atTop (𝓝 0)) := by
  have hd : discountDenom k 0 t ≠ 0 :=
    discountDenom_ne_zero (T := t) (fun i _ => h i) le_rfl
  have he (n : ℕ) : ∀ᵐ ω ∂M,
      (M[(fun x => V (t+n) x / discountDenom k 0 (t+n)) | F t]) ω =
        (discountDenom k 0 t)⁻¹ *
          ((M[V (t+n) | F t]) ω / discountDenom k t (t+n)) := by
    have hc : (fun x => V (t+n) x / discountDenom k 0 (t+n)) =
        (discountDenom k 0 (t+n))⁻¹ • V (t+n) := by
      funext x
      change V (t+n) x / discountDenom k 0 (t+n) =
        (discountDenom k 0 (t+n))⁻¹ * V (t+n) x
      ring
    rw [hc]
    filter_upwards [condExp_smul (μ := M) (discountDenom k 0 (t+n))⁻¹ (V (t+n)) (F t)] with ω hw
    change (M[(discountDenom k 0 (t+n))⁻¹ • V (t+n) | F t]) ω =
      (discountDenom k 0 (t+n))⁻¹ * (M[V (t+n) | F t]) ω at hw
    rw [hw, discountDenom_zero_add_mul]
    have hn : discountDenom k t (t+n) ≠ 0 :=
      discountDenom_ne_zero (T := t+n) (fun i _ => h i) le_rfl
    field_simp [hd, hn]
  have hall : ∀ᵐ ω ∂M, ∀ n : ℕ,
      (M[(fun x => V (t+n) x / discountDenom k 0 (t+n)) | F t]) ω =
        (discountDenom k 0 t)⁻¹ *
          ((M[V (t+n) | F t]) ω / discountDenom k t (t+n)) := ae_all_iff.mpr he
  constructor
  · intro ht
    filter_upwards [ht, hall] with ω ht he
    have hfun := funext he
    rw [hfun]
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (discountDenom k 0 t)⁻¹)
        atTop (𝓝 ((discountDenom k 0 t)⁻¹))).mul ht
  · intro ht
    filter_upwards [ht, hall] with ω ht he
    have hfun : (fun n : ℕ => (M[V (t+n) | F t]) ω / discountDenom k t (t+n)) =
        fun n => discountDenom k 0 t *
          (M[(fun x => V (t+n) x / discountDenom k 0 (t+n)) | F t]) ω := by
      funext n
      rw [he n, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    rw [hfun]
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => discountDenom k 0 t)
        atTop (𝓝 (discountDenom k 0 t))).mul ht

/-- Sufficient transfer from Q-transversality to the subjective continuation
limit for deterministic rates. Bounded likelihood ratio, nonnegative
risk premium and nonnegative value are additional economic/analytic hypotheses. -/
theorem subjective_conditional_transversality_of_bounded_density
    {Z : Ω → ℝ} {C : ℝ} {r : ℕ → ℝ}
    (hequiv : IsEquivProbMeasure P Q)
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z Q)
    (hZpos : ∀ᵐ ω ∂Q, 0 < Z ω)
    (hP : P = Q.withDensity (fun ω => ENNReal.ofReal (Z ω)))
    (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂Q, Z ω ≤ C)
    (hr : ∀ i, 0 < 1+r i) (hrisk : ∀ i, r i ≤ k i)
    (hV : ∀ᵐ ω ∂Q, ∀ i, 0 ≤ V i ω)
    (hIQ : ∀ i, Integrable (fun ω => V i ω / discountDenom r 0 i) Q)
    (hIP : ∀ i, Integrable (fun ω => V i ω / discountDenom k 0 i) P)
    (htv : MathFinLib.RiskNeutralTransversality Q F
      (fun i _ => discountDenom r 0 i) V) :
    ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0) := by
  have hk (i : ℕ) : 1+k i ≠ 0 := ne_of_gt (by linarith [hr i, hrisk i])
  have ht := subjective_transversality_of_bounded_density_nonnegative_risk_premium
    hequiv F (fun i _ => r i) (fun i _ => k i) V hZ hZ0 hZi hZpos hP hC hbound
    (ae_of_all Q fun _ => hr) (ae_of_all Q fun _ => hrisk) hV hIQ hIP htv
  intro t
  exact (conditional_transversality_iff_deflated_deterministic
    (M := P) (F := F) (V := V) hk t).mpr (ht t)

/-- Under a vanishing subjective continuation and a convergent deterministic
cash-flow multiplier, the termwise equality of valuation concepts holds even
when the deterministic costs and growth rates vary with date. -/
theorem valuation_equivalence_perpetual_deterministic
    (hequiv : IsEquivProbMeasure P Q)
    (hP : ∀ i, Integrable (CF i) P) (hQ : ∀ i, Integrable (CF i) Q)
    (hV : ∀ i, Integrable (V i) P)
    (hknown : ∀ i, Measurable[F i] (CF i)) (hknownV : ∀ i, Measurable[F i] (V i))
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i)
    (hk : ∀ i, 1+k i ≠ 0) (ha : ∀ i, 1+a i ≠ 0)
    (hp : ∀ i, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hq : ∀ i, (1+a i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i])
    (hL : ∀ i, Tendsto (fun n => cashFlowValueMultiplier g k i (i+n)) atTop (𝓝 (A i)))
    (hA : ∀ i, 1+A i ≠ 0)
    (htv : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[V (i+n) | F i]) ω / discountDenom k i (i+n)) atTop (𝓝 0))
    {t s : ℕ} (hts : t ≤ s) :
    (fun ω => (P[CF s | F t]) ω / discountDenom k t s) =ᵐ[Q]
      fun ω => (Q[CF s | F t]) ω / discountDenom a t s := by
  have hprop (i : ℕ) : V i =ᵐ[P] A i • CF i :=
    (infinite_proportional_value_iff_transversality hP hV (hknown i)
      (hknownV i) hg hk hp (hL i)).mpr (htv i)
  exact valuation_equivalence_of_proportional_value (T := s)
    hequiv (fun i _ => hP i) (fun i _ => hQ i) (hknown t)
    (fun i _ => hg i) (fun i _ => hprop (i+1)) (fun i _ => hA (i+1))
    (fun i _ => hk i) (fun i _ => ha i) (fun i _ => hp i) (fun i _ => hq i)
    hts le_rfl

/-- For nonnegative gross growth and positive gross discount factors a finite
limit of cash-flow multipliers cannot equal minus one. -/
theorem perpetual_multiplier_nonneg
    (hg : ∀ i, 0 ≤ 1+g i) (hk : ∀ i, 0 < 1+k i)
    (hL : ∀ i, Tendsto (fun n => cashFlowValueMultiplier g k i (i+n)) atTop (𝓝 (A i))) :
    ∀ i, 0 ≤ A i := by
  intro i
  exact ge_of_tendsto (hL i) (Eventually.of_forall fun n =>
    cashFlowValueMultiplier_nonneg (t := i) (T := i+n)
      (fun j _ => hg j) (fun j _ => (hk j).le))

/-- The two prices of a common cash-flow stream need not have zero terminal
values at any finite date. The source's P-continuation and the target's
Q-continuation must vanish for their own discount factors. Both limiting
multipliers are deterministic; at the target the multiplier uses the
risk-neutral growth rates inferred from the source. -/
theorem sharedCashFlow_perpetual_deterministicCost
    (hequiv : IsEquivProbMeasure P Q)
    (hP : ∀ i, Integrable (CF i) P) (hQ : ∀ i, Integrable (CF i) Q)
    (hV : ∀ i, Integrable (V i) P) (hW : ∀ i, Integrable (W i) Q)
    (hknown : ∀ i, Measurable[F i] (CF i))
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hknownW : ∀ i, Measurable[F i] (W i))
    (hWne : ∀ i, ∀ᵐ ω ∂Q, W i ω ≠ 0)
    (hg : ∀ i, P[CF (i+1) | F i] =ᵐ[P] (1+g i) • CF i)
    (hk : ∀ i, 1+k i ≠ 0) (ha : ∀ i, 1+a i ≠ 0) (hb : ∀ i, 1+b i ≠ 0)
    (hp : ∀ i, (1+k i) • V i =ᵐ[P] P[CF (i+1) + V (i+1) | F i])
    (hq : ∀ i, (1+a i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i])
    (hw : ∀ i, (1+b i) • W i =ᵐ[Q] Q[CF (i+1) + W (i+1) | F i])
    (hLA : ∀ i, Tendsto (fun n => cashFlowValueMultiplier g k i (i+n)) atTop (𝓝 (A i)))
    (hA : ∀ i, 1+A i ≠ 0)
    (hLB : ∀ i, Tendsto (fun n => cashFlowValueMultiplier
      (fun j => (1+a j)*(1+g j)/(1+k j)-1) b i (i+n)) atTop (𝓝 (B i)))
    (htv : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[V (i+n) | F i]) ω / discountDenom k i (i+n)) atTop (𝓝 0))
    (htw : ∀ i, ∀ᵐ ω ∂Q, Tendsto (fun n =>
      (Q[W (i+n) | F i]) ω / discountDenom b i (i+n)) atTop (𝓝 0)) :
    ∀ i, costOfCapital P F CF W i =ᵐ[P]
      fun _ => (1+k i)*(1+b i)/(1+a i)-1 := by
  have hprop (i : ℕ) : V i =ᵐ[P] A i • CF i :=
    (infinite_proportional_value_iff_transversality hP hV (hknown i)
      (hknownV i) hg hk hp (hLA i)).mpr (htv i)
  have hgQ (i : ℕ) : Q[CF (i+1) | F i] =ᵐ[Q]
      (1+((1+a i)*(1+g i)/(1+k i)-1)) • CF i := by
    exact (riskNeutral_deterministicCashFlowGrowth (T := i+1)
      hequiv (fun j _ => hg j) (fun j _ => hprop (j+1))
      (fun j _ => hA (j+1)) (fun j _ => hk j)
      (fun j _ => hp j) (fun j _ => hq j)) i (Nat.lt_succ_self i)
  have htarget (i : ℕ) : W i =ᵐ[Q] B i • CF i :=
    (infinite_proportional_value_iff_transversality hQ hW (hknown i)
      (hknownW i) hgQ hb hw (hLB i)).mpr (htw i)
  intro i
  have hpay : CF (i+1) + W (i+1) =ᵐ[Q] (1+B (i+1)) • CF (i+1) := by
    filter_upwards [htarget (i+1)] with ω hω
    change W (i+1) ω = B (i+1) * CF (i+1) ω at hω
    change CF (i+1) ω + W (i+1) ω = (1+B (i+1)) * CF (i+1) ω
    rw [hω]
    ring
  have hpPay : P[CF (i+1) + W (i+1) | F i] =ᵐ[P]
      (1+B (i+1)) • P[CF (i+1) | F i] :=
    (condExp_congr_ae (m := F i) (hequiv.ac'.ae_le hpay)).trans (condExp_smul _ _ _)
  have hqPay : Q[CF (i+1) + W (i+1) | F i] =ᵐ[Q]
      (1+B (i+1)) • Q[CF (i+1) | F i] :=
    (condExp_congr_ae (m := F i) hpay).trans (condExp_smul _ _ _)
  have hc := condExp_cashFlow_riskNeutral_eq_subjective hequiv (hprop (i+1))
    (hA (i+1)) (hk i) (hp i) (hq i)
  apply (return_iff_grossValue (P := P) (v := W i)
    (hequiv.ac'.ae_le (hWne i))).mpr
  filter_upwards [hpPay, hequiv.ac'.ae_le hqPay, hequiv.ac'.ae_le hc,
    hequiv.ac'.ae_le (hw i)] with ω hp' hq' hc' hw'
  change (P[CF (i+1) + W (i+1) | F i]) ω =
    (1+B (i+1)) * (P[CF (i+1) | F i]) ω at hp'
  change (Q[CF (i+1) + W (i+1) | F i]) ω =
    (1+B (i+1)) * (Q[CF (i+1) | F i]) ω at hq'
  change (Q[CF (i+1) | F i]) ω =
    ((1+a i)/(1+k i)) * (P[CF (i+1) | F i]) ω at hc'
  change (1+b i) * W i ω = (Q[CF (i+1) + W (i+1) | F i]) ω at hw'
  change (1+((1+k i)*(1+b i)/(1+a i)-1)) * W i ω =
    (P[CF (i+1) + W (i+1) | F i]) ω
  rw [hq', hc'] at hw'
  rw [hp']
  have hcross : (1+k i) * ((1+b i) * W i ω) =
      (1+a i) * ((1+B (i+1)) * (P[CF (i+1) | F i]) ω) := by
    rw [hw']
    field_simp [hk i]
  calc
    _ = ((1+k i) * ((1+b i) * W i ω)) / (1+a i) := by ring
    _ = _ := by rw [hcross]; field_simp [ha i]

section Taxed

variable {τ : ℝ → ℝ} {τ₀ : ℝ} {Bu Bl Xu Xl D Vu Vl : ℕ → Ω → ℝ}
  {r l : ℕ → ℝ}

/-- The perpetual Miles–Ezzell forward adjustment follows from deterministic
unlevered costs if the unlevered subjective continuation and the levered
tax-adjusted Q-continuation vanish. The ordinary money-market condition on
levered value is not substituted for the adjusted condition.
The multipliers' convergence is a separate hypothesis; no martingale-like
assumption is made on levered cash flows. -/
theorem milesEzzell_perpetual_from_unlevered
    (hequiv : IsEquivProbMeasure P Q)
    (hrate : ∀ z, τ z = τ₀)
    (hbase : ∀ i ω, Bl (i+1) ω = Bu (i+1) ω - debtInterest D r (i+1) ω)
    (hpre : ∀ i ω, Xu (i+1) ω = Xl (i+1) ω)
    (hu : ∀ T, ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vu k T)
    (huQ : ∀ T, ValuationInputs Q F (firmCashFlowAfterTax τ Bu Xu) Vu r T)
    (hlQ : ∀ T, ValuationInputs Q F (firmCashFlowAfterTax τ Bl Xl) Vl r T)
    (hP : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu i) P)
    (hQ : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu i) Q)
    (hknown : ∀ i, Measurable[F i] (firmCashFlowAfterTax τ Bu Xu i))
    (hD : ∀ i, Integrable (D i) Q)
    (hDknown : ∀ i, Measurable[F i] (D i))
    (hratio : ∀ i, debtRatio D Vl i =ᵐ[Q] fun _ => l i)
    (hg : ∀ i, P[firmCashFlowAfterTax τ Bu Xu (i+1) | F i] =ᵐ[P]
      (1+g i) • firmCashFlowAfterTax τ Bu Xu i)
    (hposg : ∀ i, 0 ≤ 1+g i) (hposk : ∀ i, 0 < 1+k i)
    (hadj : ∀ i, 1+(r i-τ₀*r i*l i) ≠ 0)
    (hLA : ∀ i, Tendsto (fun n => cashFlowValueMultiplier g k i (i+n)) atTop (𝓝 (A i)))
    (hLB : ∀ i, Tendsto (fun n => cashFlowValueMultiplier
      (fun j => (1+r j)*(1+g j)/(1+k j)-1)
      (fun j => r j-τ₀*r j*l j) i (i+n)) atTop (𝓝 (B i)))
    (htu : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[Vu (i+n) | F i]) ω / discountDenom k i (i+n)) atTop (𝓝 0))
    (htl : ∀ i, ∀ᵐ ω ∂Q, Tendsto (fun n =>
      (Q[Vl (i+n) | F i]) ω /
        discountDenom (fun j => r j-τ₀*r j*l j) i (i+n)) atTop (𝓝 0)) :
    ∀ i, waccCostOfCapital P F τ Bu Xu Vl i =ᵐ[P]
      fun _ => (1+k i)*(1-τ₀*r i*l i/(1+r i))-1 := by
  have hstep (i : ℕ) :
      (1+(r i-τ₀*r i*l i)) • Vl i =ᵐ[Q]
        Q[firmCashFlowAfterTax τ Bu Xu (i+1) + Vl (i+1) | F i] :=
    marketValueFinancing_pricingStep hrate (hbase i) (hpre i)
      ((hQ (i+1)).add ((hlQ (i+1)).value_integrable _ le_rfl))
      (hD i) (hDknown i) ((hlQ (i+1)).value_ne_zero i (Nat.lt_succ_self i))
      (hratio i) (onePeriodGrossValue (hlQ (i+1)) (Nat.lt_succ_self i))
  have hr (i : ℕ) : 1+r i ≠ 0 := (huQ (i+1)).gross_ne_zero i (Nat.lt_succ_self i)
  have hA (i : ℕ) : 1+A i ≠ 0 := by
    have := perpetual_multiplier_nonneg hposg hposk hLA i
    linarith
  have hh := sharedCashFlow_perpetual_deterministicCost
    hequiv hP hQ (fun i => (hu i).value_integrable i le_rfl)
    (fun i => (hlQ i).value_integrable i le_rfl) hknown
    (fun i => (hu i).value_measurable i le_rfl)
    (fun i => (hlQ i).value_measurable i le_rfl)
    (fun i => (hlQ (i+1)).value_ne_zero i (Nat.lt_succ_self i)) hg
    (fun i => (hposk i).ne') hr hadj
    (fun i => onePeriodGrossValue (hu (i+1)) (Nat.lt_succ_self i))
    (fun i => onePeriodGrossValue (huQ (i+1)) (Nat.lt_succ_self i))
    hstep hLA hA hLB htu htl
  intro i
  filter_upwards [hh i] with ω hw
  change waccCostOfCapital P F τ Bu Xu Vl i ω =
    (1+k i)*(1+(r i-τ₀*r i*l i))/(1+r i)-1 at hw
  rw [hw]
  field_simp [hr i]; ring

/-- Conversely, deterministic WACC can be used as the source. Its subjective
continuation must vanish; the target is unlevered value and its Q-continuation
uses the ordinary risk-free denominator. The adjusted pricing recursion is
the conclusion of `marketValueFinancing_pricingStep`, applied at every date. -/
theorem milesEzzell_perpetual_from_wacc_of_adjusted_pricing
    (hequiv : IsEquivProbMeasure P Q)
    (hl : ∀ T, ValuationInputs P F (firmCashFlowAfterTax τ Bu Xu) Vl k T)
    (huQ : ∀ T, ValuationInputs Q F (firmCashFlowAfterTax τ Bu Xu) Vu r T)
    (hP : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu i) P)
    (hQ : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu i) Q)
    (hknown : ∀ i, Measurable[F i] (firmCashFlowAfterTax τ Bu Xu i))
    (hstep : ∀ i, (1+(r i-τ₀*r i*l i)) • Vl i =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bu Xu (i+1) + Vl (i+1) | F i])
    (hg : ∀ i, P[firmCashFlowAfterTax τ Bu Xu (i+1) | F i] =ᵐ[P]
      (1+g i) • firmCashFlowAfterTax τ Bu Xu i)
    (hposg : ∀ i, 0 ≤ 1+g i) (hposk : ∀ i, 0 < 1+k i)
    (hadj : ∀ i, 1+(r i-τ₀*r i*l i) ≠ 0)
    (hLA : ∀ i, Tendsto (fun n => cashFlowValueMultiplier g k i (i+n)) atTop (𝓝 (A i)))
    (hLB : ∀ i, Tendsto (fun n => cashFlowValueMultiplier
      (fun j => (1+(r j-τ₀*r j*l j))*(1+g j)/(1+k j)-1)
      r i (i+n)) atTop (𝓝 (B i)))
    (htl : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[Vl (i+n) | F i]) ω / discountDenom k i (i+n)) atTop (𝓝 0))
    (htu : ∀ i, ∀ᵐ ω ∂Q, Tendsto (fun n =>
      (Q[Vu (i+n) | F i]) ω / discountDenom r i (i+n)) atTop (𝓝 0)) :
    ∀ i, costOfCapital P F (firmCashFlowAfterTax τ Bu Xu) Vu i =ᵐ[P]
      fun _ => (1+k i)*(1+r i)/(1+r i-τ₀*r i*l i)-1 := by
  have hr (i : ℕ) : 1+r i ≠ 0 := (huQ (i+1)).gross_ne_zero i (Nat.lt_succ_self i)
  have hA (i : ℕ) : 1+A i ≠ 0 := by
    have := perpetual_multiplier_nonneg hposg hposk hLA i
    linarith
  have hh := sharedCashFlow_perpetual_deterministicCost
    hequiv hP hQ (fun i => (hl i).value_integrable i le_rfl)
    (fun i => (huQ i).value_integrable i le_rfl) hknown
    (fun i => (hl i).value_measurable i le_rfl)
    (fun i => (huQ i).value_measurable i le_rfl)
    (fun i => (huQ (i+1)).value_ne_zero i (Nat.lt_succ_self i)) hg
    (fun i => (hposk i).ne') hadj hr
    (fun i => onePeriodGrossValue (hl (i+1)) (Nat.lt_succ_self i))
    hstep (fun i => onePeriodGrossValue (huQ (i+1)) (Nat.lt_succ_self i))
    hLA hA hLB htl htu
  intro i
  have he : 1+(r i-τ₀*r i*l i) = 1+r i-τ₀*r i*l i := by ring
  simpa only [he] using hh i

end Taxed
end MathFinLib.DCF
