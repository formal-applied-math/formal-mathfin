/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.BarrierClaimPrice
public import MathFinLib.Models.BlackScholes.Dividends
public import MathFinLib.Models.BlackScholes.PriceProcess
import MathFinLib.Models.BlackScholes.DividendProcess
import MathFinLib.Models.BlackScholes.ImpliedVolExistence
import MathFinLib.Models.BlackScholes.PayoffFlow
import MathFinLib.Models.BlackScholes.PriceLimits
import MathFinLib.Models.BlackScholes.PutGreeks
import MathFinLib.Models.Jumps.JumpDiffusionBrownian

/-!
# Gap options and compound options

A gap option pays the difference between the price and the strike `K₁` when the price is beyond a
different level, the trigger `K₂`. A compound option is the right to buy or sell a European option
of maturity `T₂` for `K₁` at an earlier date `T₁`. This file prices both in the Black–Scholes market
under every pricing measure, on an asset with a constant dividend yield.

The gap call is an asset-or-nothing digital less `K₁` cash-or-nothing digitals, and the gap put is
the opposite difference of the put digitals, all at the trigger. So each price is the Black–Scholes
formula with `d₁` and `d₂` at `K₂` and the cash leg at `K₁`.

The compound option is exercised when the price at `T₁` is on one side of the critical price `L`, at
which the underlying option is worth `K₁`. On that event, which is known at `T₁`, the value of the
underlying option integrates to its discounted payoff at `T₂`. What is left is the law of the prices
at two dates on a quadrant, a bivariate normal probability with the correlation `√(T₁/T₂)`. The
asset leg is the same probability under the share measure. One statement covers the four options, a
call or a put on a call or a put, with a sign for each choice.

The payoff of `compoundOption` is written with the Black–Scholes price of the underlying option.
`condExp_max_eq_bsDivOptionFormula` shows that this is the conditional value of the underlying
option, and `compoundOption_payoff_ae_eq_priceAt` identifies it with `Market.priceAt` of the
European call or put when there are no dividends.

The compound formulas take the critical price as a hypothesis. It exists and is unique for an
underlying call when `K₁ > 0`, and for an underlying put when `K₁` is also below the discounted
strike `K₂ e^{−r(T₂−T₁)}`.

## Main definitions

* `compoundOption`: the call or put on a European call or put.

## Main results

* `condExp_max_eq_bsDivOptionFormula`: the option price is the conditional expectation of the
  discounted payoff.
* `value_gapOption`, `value_compoundOption`: the values on the asset with the carry `r - q`.
* `price_gapCall_of_isPricingMeasure`, `price_gapPut_of_isPricingMeasure`: the contracts `gapCall`
  and `gapPut` in the market, from the form with one sign `price_gapOption_of_isPricingMeasure`.
* `price_compoundOption_of_isPricingMeasure`: the four compound options in the market.
* `existsUnique_criticalPrice`, `existsUnique_criticalPrice_put`: the critical price of an option
  on a call and on a put.
* `price_callOnCall_of_isPricingMeasure`: Geske's formula for a call on a call.
* `compoundOption_payoff_ae_eq_priceAt`: the payoff is an option on the market price of the
  underlying option.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11th ed., §§26.4 and 26.7
* [J. C. Hull, lecture slides to the 11th ed.][HullOFOD11eSlides], ch. 26, slide 7 for the gap call
  and put and slide 10 for the four compound options (§26.7)
* [R. Geske, *The valuation of compound options*][Geske1979]
* [J. L. Teall, *Beyond Plain Vanilla Options on Stock*][TeallCompoundOptions], part A, pp. 8-9, for
  the four compound formulas without dividends. The call on a put is misprinted there: its asset leg
  reads `M(−d₂, −y₂; ·)` where `M(−d₁, −y₁; ·)` belongs.
* [M. Čudina, *Black–Scholes: Gap options*][CudinaGapOptions], for the formula of the gap put

The printed text of Hull and of Geske was not consulted. The formulas were read in the slides, in
Teall's notes and in Čudina's problem set.

## Tags

gap option, compound option, option on an option, critical price, Geske formula, bivariate normal,
change of measure, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory ItoIntegralL2
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {W : ℝ≥0 → Ω → ℝ}

/-- The payment of the gap call (`isCall = true`) or gap put at the terminal price `x`, written as
digitals at the trigger `K₂`. -/
private noncomputable def gapPayoff (isCall : Bool) (K₁ K₂ x : ℝ) : ℝ :=
  (exerciseSide isCall).eta *
    (digitalPayoff isCall 1 K₂ x - K₁ * digitalPayoff isCall 0 K₂ x)

private lemma measurable_gapPayoff (isCall : Bool) (K₁ K₂ : ℝ) :
    Measurable (gapPayoff isCall K₁ K₂) := by
  unfold gapPayoff
  fun_prop

/-- The contracts `gapCall` and `gapPut` pay `gapPayoff` of the terminal price. -/
private lemma pathPV_gap (isCall : Bool) (K₁ K₂ : ℝ) (T : ℝ≥0) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    HasCashflows.pathPV D s (bif isCall then gapCall K₁ K₂ T else gapPut K₁ K₂ T) =
      HasCashflows.pathPV D s (TerminalClaim.onAsset () T (gapPayoff isCall K₁ K₂)
        (measurable_gapPayoff isCall K₁ K₂)) := by
  cases isCall
  · simp only [gapPayoff, gapPut, TerminalClaim.onAsset, exerciseSide, digitalPayoff,
      HasCashflows.pathPV_contract, TerminalClaim.pathPV_eq, Contract.pathPV_pay, Payoff.eval,
      Bool.cond_false, BarrierDirection.eta_up]
    by_cases h : s () T < K₂ <;> simp [h]
  · simp only [gapPayoff, gapCall, TerminalClaim.onAsset, exerciseSide, digitalPayoff,
      HasCashflows.pathPV_contract, TerminalClaim.pathPV_eq, Contract.pathPV_pay, Payoff.eval,
      Bool.cond_true, BarrierDirection.eta_down]
    by_cases h : K₂ < s () T <;> simp [h]

/-- The **compound option**: at `T₁` the holder may buy (`isCall₁ = true`) or sell
(`isCall₁ = false`) for `K₁` the European call (`isCall₂ = true`) or put with strike `K₂` and
maturity `T₂`. The value of the underlying option at `T₁` is its Black–Scholes price, so the payoff
carries the rate, the dividend yield and the volatility of the model. It is a `TerminalClaim` with
that payoff, not a contract of the payoff language. -/
noncomputable def compoundOption (isCall₁ isCall₂ : Bool) (K₁ K₂ r q σ : ℝ) (T₁ T₂ : ℝ≥0) :
    TerminalClaim Unit :=
  .onAsset () T₁ (fun x ↦ max ((exerciseSide isCall₁).eta *
    (bsDivOptionFormula isCall₂ K₂ r q σ x (T₂ - T₁) - K₁)) 0) (by fun_prop)

/-- The option price is on one side of its value at `L` exactly as the spot is on one side of `L`:
the payoff of the compound option lives on one half-line. -/
private theorem compound_payoff_eq (isCall₁ isCall₂ : Bool) {K₁ K₂ r q σ τ L s : ℝ} (hK₂ : 0 < K₂)
    (hσ : 0 < σ) (hτ : 0 < τ) (hL : 0 < L) (hLK : bsDivOptionFormula isCall₂ K₂ r q σ L τ = K₁)
    (hs : 0 < s) :
    max ((exerciseSide isCall₁).eta * (bsDivOptionFormula isCall₂ K₂ r q σ s τ - K₁)) 0 =
      {x | ¬ (exerciseSide (isCall₁ == isCall₂)).Beyond L x}.indicator (fun x ↦
        (exerciseSide isCall₁).eta * (bsDivOptionFormula isCall₂ K₂ r q σ x τ - K₁)) s := by
  subst hLK
  have hc := monotoneOn_bsCallFormula_S (r := r - q) hK₂ hσ hτ
  have hp := antitoneOn_bsPutFormula_S (r := r - q) hK₂ hσ hτ
  have he := (Real.exp_pos (-(q * τ))).le
  classical
  rw [Set.indicator_apply]
  cases isCall₁ <;> cases isCall₂ <;>
    simp only [exerciseSide, bsDivOptionFormula, bsDivCallFormula, bsDivPutFormula,
      beq_self_eq_true, show (false == true) = false from rfl,
      show (true == false) = false from rfl,
      Bool.cond_true, Bool.cond_false,
      BarrierDirection.eta_down, BarrierDirection.eta_up, BarrierDirection.down_beyond,
      BarrierDirection.up_beyond, Set.mem_ofPred_eq, not_le, ← mul_sub] <;>
    split_ifs with h
  · exact max_eq_left (by have := mul_le_mul_of_nonneg_left (hp hL hs h.le) he; linarith)
  · exact max_eq_right (by have := mul_le_mul_of_nonneg_left (hp hs hL (not_lt.1 h)) he; linarith)
  · exact max_eq_left (by have := mul_le_mul_of_nonneg_left (hc hs hL h.le) he; linarith)
  · exact max_eq_right (by have := mul_le_mul_of_nonneg_left (hc hL hs (not_lt.1 h)) he; linarith)
  · exact max_eq_left (by have := mul_le_mul_of_nonneg_left (hp hs hL h.le) he; linarith)
  · exact max_eq_right (by have := mul_le_mul_of_nonneg_left (hp hL hs (not_lt.1 h)) he; linarith)
  · exact max_eq_left (by have := mul_le_mul_of_nonneg_left (hc hL hs h.le) he; linarith)
  · exact max_eq_right (by have := mul_le_mul_of_nonneg_left (hc hs hL (not_lt.1 h)) he; linarith)

omit [IsProbabilityMeasure Q] in
/-- **The option price at `t` is the conditional expectation of the discounted payoff** given the
past of the driver, on the asset with the carry `r - q`. -/
theorem condExp_max_eq_bsDivOptionFormula (hB : IsPreBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (isCall : Bool) {S K r q σ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) {t T : ℝ≥0} (htT : t < T) :
    Q[fun ω ↦ Real.exp (-r * (T - t)) *
        max ((exerciseSide isCall).eta * (gbmValue S (r - q) σ T (W T ω) - K)) 0 |
        natFiltration hW t] =ᵐ[Q]
      fun ω ↦ bsDivOptionFormula isCall K r q σ (gbmValue S (r - q) σ t (W t ω)) (T - t) := by
  have := hB.isFilteredPreBrownian hW
  have hτ : ((T - t : ℝ≥0) : ℝ) = T - t := NNReal.coe_sub htT.le
  have he : Real.exp (-r * (T - t)) =
      Real.exp (-(q * (T - t))) * Real.exp (-(r - q) * (T - t)) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [he, mul_assoc]
  refine (condExp_smul (𝕜 := ℝ) _ _ _).trans ?_
  cases isCall
  · have hn : -((r - q) * (T - t : ℝ)) = -(r - q) * (T - t) := (neg_mul _ _).symm
    filter_upwards [IsFilteredPreBrownian.condExp_put_eq_bsPut (P := Q) (𝓕 := natFiltration hW)
      (B := W) (r := r - q) hS hK hσ htT] with ω h
    simp only [hτ] at h
    simp only [exerciseSide, Bool.cond_false, BarrierDirection.eta_up, neg_one_mul, neg_sub _ K,
      Pi.smul_apply, smul_eq_mul, bsDivOptionFormula, bsDivPutFormula, bsPutFormula, gbmValue, hn]
    rw [h]
  · filter_upwards [IsFilteredPreBrownian.condExp_call_eq_bsCallFormula (P := Q)
      (𝓕 := natFiltration hW) (B := W) (r := r - q) hS hK hσ htT] with ω h
    simp only [hτ] at h
    simp only [exerciseSide, Bool.cond_true, BarrierDirection.eta_down, one_mul,
      Pi.smul_apply, smul_eq_mul, bsDivOptionFormula, bsDivCallFormula, gbmValue]
    rw [h]

/-- The integral of the digital payoff at `T` over the event that the price at `t ≤ T` is strictly
on the live side of `L`. -/
private theorem setIntegral_digitalPayoff_not_beyond (hB : IsPreBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) (isCall : Bool) {S K L b σ : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hL : 0 < L) (hσ : 0 < σ) (n : ℕ) {t T : ℝ≥0} (ht : 0 < t)
    (htT : t ≤ T) :
    ∫ ω in {ω | ¬ d.Beyond L (gbmValue S b σ t (W t ω))},
        digitalPayoff isCall n K (gbmValue S b σ T (W T ω)) ∂Q =
      S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        bivariateNormalCDF ((exerciseSide isCall).eta * bsd2 S K (b + n * σ ^ 2) σ T)
          (d.eta * bsd2 S L (b + n * σ ^ 2) σ t)
          ((exerciseSide isCall).eta * d.eta * √(t / T)) := by
  have hX (s : ℝ≥0) (c : BarrierDirection) (H : ℝ) :
      MeasurableSet {ω | ¬ c.Beyond H (gbmValue S b σ s (W s ω))} :=
    measurable_gbmValue_comp hW S b σ s (c.isClosed_beyond H).measurableSet.compl
  have := constGirsanovMeasure_isProbabilityMeasure hB hW (-(n * σ)) T
  rw [← measureReal_gbm_not_beyond_inter (isPreBrownianReal_girsanovDriver hB hW (-(n * σ)) T) _ d
    hS hK hL hσ ht htT]
  simp only [← gbmValue_eq_girsanovDriver W S b σ n le_rfl,
    ← gbmValue_eq_girsanovDriver W S b σ n htT]
  rw [← setIntegral_gbm_pow hB hW, digitalPayoff_eq_indicator]
  exact setIntegral_indicator (hX T _ K)

/-- **The value of the compound option** on the asset with the carry `r - q`. The critical price `L`
is the spot at `T₁` where the underlying option is worth `K₁`. The compound option is exercised
above `L` for a call on a call and a put on a put and below it for the other two. The sign `φ` is
`1` for the right to buy the underlying option and `-1` for the right to sell it, and `ψ` is `1` for
an underlying call and `-1` for an underlying put. -/
theorem value_compoundOption (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (isCall₁ isCall₂ : Bool) {S K₁ K₂ r q σ L : ℝ} (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ)
    {T₁ T₂ : ℝ≥0} (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hL : 0 < L)
    (hLK : bsDivOptionFormula isCall₂ K₂ r q σ L (T₂ - T₁) = K₁) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S (r - q) σ W)
        (compoundOption isCall₁ isCall₂ K₁ K₂ r q σ T₁ T₂) =
      let φ := (exerciseSide isCall₁).eta
      let ψ := (exerciseSide isCall₂).eta
      φ * ψ * (S * Real.exp (-q * T₂) * bivariateNormalCDF (φ * ψ * bsd1 S L (r - q) σ T₁)
            (ψ * bsd1 S K₂ (r - q) σ T₂) (φ * √(T₁ / T₂)) -
          K₂ * Real.exp (-r * T₂) * bivariateNormalCDF (φ * ψ * bsd2 S L (r - q) σ T₁)
            (ψ * bsd2 S K₂ (r - q) σ T₂) (φ * √(T₁ / T₂))) -
        φ * K₁ * Real.exp (-r * T₁) * Phi (φ * ψ * bsd2 S L (r - q) σ T₁) := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  set d := exerciseSide (isCall₁ == isCall₂) with hd
  have hdη : d.eta = (exerciseSide isCall₁).eta * (exerciseSide isCall₂).eta := by
    rw [hd]
    cases isCall₁ <;> cases isCall₂ <;> simp [exerciseSide]
  have hψ : (exerciseSide isCall₂).eta * (exerciseSide isCall₂).eta = 1 := by
    rcases (exerciseSide isCall₂).eta_eq with h | h <;> rw [h] <;> norm_num
  have hρ : (exerciseSide isCall₂).eta * d.eta = (exerciseSide isCall₁).eta := by
    rw [hdη, mul_left_comm, hψ, mul_one]
  let X (t : ℝ≥0) (ω : Ω) := gbmValue S (r - q) σ t (W t ω)
  let A := {ω | ¬ d.Beyond L (X T₁ ω)}
  let P (x : ℝ) := max ((exerciseSide isCall₂).eta * (x - K₂)) 0
  let V (x : ℝ) := bsDivOptionFormula isCall₂ K₂ r q σ x (T₂ - T₁)
  have hAm : MeasurableSet[natFiltration hW T₁] A := by
    have h : Measurable[natFiltration hW T₁] (W T₁) :=
      (stronglyAdapted_natFiltration hW T₁).measurable
    exact (((h.const_mul σ).const_add _).exp.const_mul S)
      (d.isClosed_beyond L).measurableSet.compl
  have hA : MeasurableSet A := (natFiltration hW).le T₁ _ hAm
  have hc := condExp_max_eq_bsDivOptionFormula hB hW isCall₂ hS hK₂ hσ (q := q) (r := r) hT
  have hPi : Integrable (fun ω ↦ Real.exp (-r * (T₂ - T₁)) * P (X T₂ ω)) Q :=
    (integrable_max_eta_mul_sub_gbm hB hW S (r - q) σ isCall₂ K₂ T₂).const_mul _
  have hVi : Integrable (fun ω ↦ V (X T₁ ω)) Q := integrable_condExp.congr hc
  have hV : ∫ ω in A, V (X T₁ ω) ∂Q = Real.exp (-r * (T₂ - T₁)) * ∫ ω in A, P (X T₂ ω) ∂Q := by
    rw [← integral_const_mul, ← setIntegral_condExp ((natFiltration hW).le T₁) hPi hAm]
    exact (setIntegral_congr_ae hA (hc.mono fun ω h _ ↦ h)).symm
  have hdi (n : ℕ) :=
    (integrable_digitalPayoff_gbm hB hW S (r - q) σ isCall₂ n K₂ T₂).integrableOn (s := A)
  have hP : ∫ ω in A, P (X T₂ ω) ∂Q = (exerciseSide isCall₂).eta *
      (S * Real.exp ((r - q) * T₂) * bivariateNormalCDF ((exerciseSide isCall₂).eta *
          bsd1 S K₂ (r - q) σ T₂) (d.eta * bsd1 S L (r - q) σ T₁)
          ((exerciseSide isCall₁).eta * √(T₁ / T₂)) -
        K₂ * bivariateNormalCDF ((exerciseSide isCall₂).eta * bsd2 S K₂ (r - q) σ T₂)
          (d.eta * bsd2 S L (r - q) σ T₁) ((exerciseSide isCall₁).eta * √(T₁ / T₂))) := by
    simp only [P, max_eta_mul_sub_zero_eq_digitalPayoff]
    rw [integral_const_mul, integral_sub (hdi 1) ((hdi 0).const_mul K₂), integral_const_mul,
      setIntegral_digitalPayoff_not_beyond hB hW d isCall₂ hS hK₂ hL hσ 1 hT₁ hT.le,
      setIntegral_digitalPayoff_not_beyond hB hW d isCall₂ hS hK₂ hL hσ 0 hT₁ hT.le]
    simp [hρ, bsd2_add_sq _ _ _ hσ (NNReal.coe_pos.2 hT₁),
      bsd2_add_sq _ _ _ hσ (NNReal.coe_pos.2 hT₂)]
  have hr : ((exerciseSide isCall₁).eta * √((T₁ : ℝ) / T₂)) ^ 2 ≤ 1 := by
    have h : (exerciseSide isCall₁).eta ^ 2 = 1 := by
      rcases (exerciseSide isCall₁).eta_eq with h | h <;> rw [h] <;> norm_num
    rw [mul_pow, h, one_mul, Real.sq_sqrt (by positivity)]
    exact div_le_one_of_le₀ (NNReal.coe_le_coe.2 hT.le) T₂.2
  rw [compoundOption, value_onAsset_gbm]
  have hpay : ∀ ω, max ((exerciseSide isCall₁).eta * (V (X T₁ ω) - K₁)) 0 =
      A.indicator (fun ω ↦ (exerciseSide isCall₁).eta * (V (X T₁ ω) - K₁)) ω := fun ω ↦
    compound_payoff_eq isCall₁ isCall₂ hK₂ hσ (sub_pos.2 (NNReal.coe_lt_coe.2 hT)) hL hLK
      (mul_pos hS (Real.exp_pos _))
  have hQA : Q.real A = Phi (d.eta * bsd2 S L (r - q) σ T₁) :=
    measureReal_gbm_not_beyond hB d hS hL hσ hT₁
  have hint : ∫ ω, max ((exerciseSide isCall₁).eta * (V (X T₁ ω) - K₁)) 0 ∂Q =
      (exerciseSide isCall₁).eta * (Real.exp (-r * (T₂ - T₁)) * ∫ ω in A, P (X T₂ ω) ∂Q -
        K₁ * Q.real A) := by
    simp only [hpay]
    rw [integral_indicator hA, integral_const_mul,
      integral_sub hVi.integrableOn (integrable_const _), hV, setIntegral_const, smul_eq_mul,
      mul_comm (Q.real A)]
  refine (congrArg _ hint).trans ?_
  have h1 : Real.exp (-r * T₁) * Real.exp (-r * (T₂ - T₁)) = Real.exp (-r * T₂) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-r * T₂) * Real.exp ((r - q) * T₂) = Real.exp (-q * T₂) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hP, hQA, bivariateNormalCDF_comm _ (d.eta * bsd1 S L (r - q) σ T₁) hr,
    bivariateNormalCDF_comm _ (d.eta * bsd2 S L (r - q) σ T₁) hr, hdη, ← h2, ← h1]
  ring

private lemma value_gapPayoff (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (isCall : Bool) {S K₂ σ : ℝ} (K₁ r q : ℝ) (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S (r - q) σ W)
        (TerminalClaim.onAsset () T (gapPayoff isCall K₁ K₂)
          (measurable_gapPayoff isCall K₁ K₂)) =
      (exerciseSide isCall).eta *
        (S * Real.exp (-q * T) * Phi ((exerciseSide isCall).eta * bsd1 S K₂ (r - q) σ T) -
          K₁ * Real.exp (-r * T) * Phi ((exerciseSide isCall).eta * bsd2 S K₂ (r - q) σ T)) := by
  have hd (n : ℕ) := integrable_digitalPayoff_gbm hB hW S (r - q) σ isCall n K₂ T
  have h : Real.exp (-r * T) * Real.exp ((r - q) * T) = Real.exp (-q * T) := by
    rw [← Real.exp_add]
    ring_nf
  rw [value_onAsset_gbm]
  simp only [gapPayoff]
  rw [integral_const_mul, integral_sub (hd 1) ((hd 0).const_mul K₁), integral_const_mul,
    integral_digitalPayoff_gbm hB hW hS hK₂ hσ isCall 1 hT,
    integral_digitalPayoff_gbm hB hW hS hK₂ hσ isCall 0 hT, ← h]
  simp only [Nat.cast_one, one_mul, sub_self, mul_zero, zero_div, zero_mul, add_zero, pow_one,
    CharP.cast_eq_zero, pow_zero, Real.exp_zero, mul_one,
    bsd2_add_sq S K₂ _ hσ (NNReal.coe_pos.2 hT)]
  ring

/-- **The value of the gap call and put** on the asset with the carry `r - q`: the formula of the
call or put with `d₁` and `d₂` at the trigger `K₂` and the cash leg at the strike `K₁`. The strike
`K₁` is any real number. The payment is negative at a price that triggers the exercise on the wrong
side of the strike. -/
theorem value_gapOption (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t)) (isCall : Bool)
    {S K₂ σ : ℝ} (K₁ r q : ℝ) (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S (r - q) σ W)
        (bif isCall then gapCall K₁ K₂ T else gapPut K₁ K₂ T) =
      (exerciseSide isCall).eta *
        (S * Real.exp (-q * T) * Phi ((exerciseSide isCall).eta * bsd1 S K₂ (r - q) σ T) -
          K₁ * Real.exp (-r * T) * Phi ((exerciseSide isCall).eta * bsd2 S K₂ (r - q) σ T)) := by
  rw [← value_gapPayoff hB hW isCall K₁ r q hS hK₂ hσ hT]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  exact pathPV_gap isCall K₁ K₂ T _ _

/-! ### Prices in the Black–Scholes market -/

section Market

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {S m r σ : ℝ}

/-- **The Black–Scholes price of the gap call and put** under every pricing measure up to a horizon
`U ≥ T`, on an asset with the dividend yield `q`:
`S e^{−qT} Φ(d₁) − K₁ e^{−rT} Φ(d₂)` for the call and `K₁ e^{−rT} Φ(−d₂) − S e^{−qT} Φ(−d₁)` for the
put, with `d₁` and `d₂` at the trigger `K₂`. All paths of `W` are continuous. -/
theorem price_gapOption_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K₂ : ℝ}
    {T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R)
    (isCall : Bool) (K₁ q : ℝ) (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hWmeas S m r σ).price R
        (ExDividendClaim.mk q (bif isCall then gapCall K₁ K₂ T else gapPut K₁ K₂ T)) =
      (exerciseSide isCall).eta *
        (S * Real.exp (-q * T) * Phi ((exerciseSide isCall).eta * bsd1 S K₂ (r - q) σ T) -
          K₁ * Real.exp (-r * T) * Phi ((exerciseSide isCall).eta * bsd2 S K₂ (r - q) σ T)) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) U
  have h : (market μ hWmeas S m r σ).price R
        (ExDividendClaim.mk q (bif isCall then gapCall K₁ K₂ T else gapPut K₁ K₂ T)) =
      (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q
        (TerminalClaim.onAsset () T (gapPayoff isCall K₁ K₂)
          (measurable_gapPayoff isCall K₁ K₂))) := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [ExDividendClaim.pathPV_eq, pathPV_gap]
  rw [h, price_exDividend_terminalClaim_of_isPricingMeasure hW hWmeas hWcont hS hσ hR q _ hU]
  exact value_gapPayoff (isPreBrownianReal_girsanovDriver hW hWmeas _ U)
    (measurable_girsanovDriver hWmeas _ U) isCall K₁ r q hS hK₂ hσ hT

/-- **The price of the contract `gapCall`** under every pricing measure up to a horizon `U ≥ T`. -/
theorem price_gapCall_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K₂ : ℝ}
    {T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R) (K₁ q : ℝ)
    (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q (gapCall K₁ K₂ T)) =
      S * Real.exp (-q * T) * Phi (bsd1 S K₂ (r - q) σ T) -
        K₁ * Real.exp (-r * T) * Phi (bsd2 S K₂ (r - q) σ T) := by
  refine (price_gapOption_of_isPricingMeasure hW hWmeas hWcont hR true K₁ q hS hK₂ hσ hT hU).trans
    ?_
  simp only [exerciseSide, Bool.cond_true, BarrierDirection.eta_down, one_mul]

/-- **The price of the contract `gapPut`** under every pricing measure up to a horizon `U ≥ T`. -/
theorem price_gapPut_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K₂ : ℝ}
    {T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R) (K₁ q : ℝ)
    (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q (gapPut K₁ K₂ T)) =
      K₁ * Real.exp (-r * T) * Phi (-bsd2 S K₂ (r - q) σ T) -
        S * Real.exp (-q * T) * Phi (-bsd1 S K₂ (r - q) σ T) := by
  refine (price_gapOption_of_isPricingMeasure hW hWmeas hWcont hR false K₁ q hS hK₂ hσ hT hU).trans
    ?_
  simp only [exerciseSide, Bool.cond_false, BarrierDirection.eta_up, neg_one_mul, neg_sub]

/-- **The four compound options under every pricing measure** up to a horizon `U ≥ T₁`, on an asset
with the dividend yield `q`: the formula of `value_compoundOption`. The critical price `L` is a
hypothesis. For a call on a call and a put on a call it exists for every `K₁ > 0`
(`existsUnique_criticalPrice`). For an underlying put it exists for every positive `K₁` below
`K₂ e^{−r(T₂−T₁)}` (`existsUnique_criticalPrice_put`). -/
theorem price_compoundOption_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    {K₁ K₂ q L : ℝ} {T₁ T₂ U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R) (isCall₁ isCall₂ : Bool) (hS : 0 < S)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : T₁ ≤ U) (hL : 0 < L)
    (hLK : bsDivOptionFormula isCall₂ K₂ r q σ L (T₂ - T₁) = K₁) :
    (market μ hWmeas S m r σ).price R
        (ExDividendClaim.mk q (compoundOption isCall₁ isCall₂ K₁ K₂ r q σ T₁ T₂)) =
      let φ := (exerciseSide isCall₁).eta
      let ψ := (exerciseSide isCall₂).eta
      φ * ψ * (S * Real.exp (-q * T₂) * bivariateNormalCDF (φ * ψ * bsd1 S L (r - q) σ T₁)
            (ψ * bsd1 S K₂ (r - q) σ T₂) (φ * √(T₁ / T₂)) -
          K₂ * Real.exp (-r * T₂) * bivariateNormalCDF (φ * ψ * bsd2 S L (r - q) σ T₁)
            (ψ * bsd2 S K₂ (r - q) σ T₂) (φ * √(T₁ / T₂))) -
        φ * K₁ * Real.exp (-r * T₁) * Phi (φ * ψ * bsd2 S L (r - q) σ T₁) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) U
  rw [price_exDividend_terminalClaim_of_isPricingMeasure hW hWmeas hWcont hS hσ hR q _ hU]
  exact value_compoundOption (isPreBrownianReal_girsanovDriver hW hWmeas _ U)
    (measurable_girsanovDriver hWmeas _ U) isCall₁ isCall₂ hS hK₂ hσ hT₁ hT hL hLK

omit mΩ in
/-- **The critical price of an option on a call**: for every `K₁ > 0` there is exactly one positive
spot at which the call with strike `K₂` and time `τ` to maturity is worth `K₁`. -/
theorem existsUnique_criticalPrice {K₁ K₂ σ τ : ℝ} (r q : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃! L, 0 < L ∧ bsDivCallFormula K₂ r q σ L τ = K₁ := by
  have he := Real.exp_pos (q * τ)
  have hv : 0 < K₁ * Real.exp (q * τ) := mul_pos hK₁ he
  have hiff (x : ℝ) : bsDivCallFormula K₂ r q σ x τ = K₁ ↔
      bsCallFormula K₂ (r - q) σ x τ = K₁ * Real.exp (q * τ) := by
    rw [bsDivCallFormula, Real.exp_neg, inv_mul_eq_iff_eq_mul₀ he.ne', mul_comm K₁]
  simp only [hiff]
  set v := K₁ * Real.exp (q * τ)
  have hm := strictMonoOn_bsCallFormula_S (r := r - q) hK₂ hσ hτ
  have hle : v ≤ v + K₂ * Real.exp (-((r - q) * τ)) := by
    have := Real.exp_pos (-((r - q) * τ))
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨L, hL, hLv⟩ := intermediate_value_Icc hle
    (f := fun x ↦ bsCallFormula K₂ (r - q) σ x τ)
    (fun x hx ↦ (hasDerivAt_bsCallFormula_S hK₂ hσ (hv.trans_le hx.1)
      hτ).continuousAt.continuousWithinAt)
    ⟨(bsCallFormula_lt_S K₂ (r - q) σ v τ hK₂ hv).le, by
      have := (le_max_left _ _).trans_lt
        (bsCallFormula_gt_intrinsic (r := r - q) hK₂ hτ (hv.trans_le hle) hσ)
      simpa using this.le⟩
  exact ⟨L, ⟨hv.trans_le hL.1, hLv⟩, fun x hx ↦
    hm.injOn (Set.mem_Ioi.2 hx.1) (Set.mem_Ioi.2 (hv.trans_le hL.1)) (hx.2.trans hLv.symm)⟩

omit mΩ in
/-- **The critical price of an option on a put**: for every positive `K₁` below the discounted
strike `K₂ e^{−rτ}` there is exactly one positive spot at which the put with strike `K₂` and time
`τ` to maturity is worth `K₁`. -/
theorem existsUnique_criticalPrice_put {K₁ K₂ σ τ : ℝ} (r q : ℝ) (hK₁ : 0 < K₁)
    (hK : K₁ < K₂ * Real.exp (-(r * τ))) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃! L, 0 < L ∧ bsDivPutFormula K₂ r q σ L τ = K₁ := by
  have he := Real.exp_pos (q * τ)
  have hv : 0 < K₁ * Real.exp (q * τ) := mul_pos hK₁ he
  have hiff (x : ℝ) : bsDivPutFormula K₂ r q σ x τ = K₁ ↔
      bsPutFormula K₂ (r - q) σ x τ = K₁ * Real.exp (q * τ) := by
    rw [bsDivPutFormula, Real.exp_neg, inv_mul_eq_iff_eq_mul₀ he.ne', mul_comm K₁]
  simp only [hiff]
  set v := K₁ * Real.exp (q * τ)
  set k := K₂ * Real.exp (-((r - q) * τ)) with hk
  have hvk : v < k := by
    have h : v < K₂ * Real.exp (-(r * τ)) * Real.exp (q * τ) := mul_lt_mul_of_pos_right hK he
    have hke : K₂ * Real.exp (-(r * τ)) * Real.exp (q * τ) = k := by
      rw [hk, mul_assoc, ← Real.exp_add]
      ring_nf
    exact h.trans_eq hke
  have ha : 0 < k - v := sub_pos.2 hvk
  have hm : StrictAntiOn (fun x ↦ bsPutFormula K₂ (r - q) σ x τ) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx ↦ (hasDerivAt_bsPutFormula_S hK₂ hσ hx hτ).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_bsPutFormula_S hK₂ hσ hx hτ).deriv]
    exact sub_neg.2 (Phi_mem_Ioo _).2
  have hlow : v ≤ bsPutFormula K₂ (r - q) σ (k - v) τ := by
    have h := (le_max_right _ _).trans_lt
      (bsCallFormula_gt_intrinsic (r := r - q) hK₂ hτ ha hσ)
    rw [bsPutFormula_eq_bsCallFormula, ← hk]
    linarith
  have hev : ∀ᶠ x in Filter.atTop, bsPutFormula K₂ (r - q) σ x τ < v := by
    refine ((tendsto_bsCallFormula_S_atTop (r := r - q) hK₂ hσ hτ).eventually
      (Iio_mem_nhds hv)).mono fun x hx ↦ ?_
    have hx' : bsCallFormula K₂ (r - q) σ x τ - (x - K₂ * Real.exp (-((r - q) * τ))) < v := hx
    rw [bsPutFormula_eq_bsCallFormula]
    linarith
  obtain ⟨b, hb, hab⟩ := (hev.and (Filter.eventually_ge_atTop (k - v))).exists
  obtain ⟨L, hL, hLv⟩ := intermediate_value_Icc' hab
    (f := fun x ↦ bsPutFormula K₂ (r - q) σ x τ)
    (fun x hx ↦ (hasDerivAt_bsPutFormula_S hK₂ hσ (ha.trans_le hx.1)
      hτ).continuousAt.continuousWithinAt)
    ⟨hb.le, hlow⟩
  exact ⟨L, ⟨ha.trans_le hL.1, hLv⟩, fun x hx ↦
    hm.injOn (Set.mem_Ioi.2 hx.1) (Set.mem_Ioi.2 (ha.trans_le hL.1)) (hx.2.trans hLv.symm)⟩

/-- **Geske's formula for a call on a call**, under every pricing measure, with a dividend yield
`q`. With the critical price `L` at which the underlying call is worth `K₁` at `T₁`, the price is
`S e^{−qT₂} N₂(a₁, b₁; √(T₁/T₂)) − K₂ e^{−rT₂} N₂(a₂, b₂; √(T₁/T₂)) − e^{−rT₁} K₁ Φ(a₂)`, where
`a₁, a₂` are `d₁, d₂` at `(L, T₁)` and `b₁, b₂` are `d₁, d₂` at `(K₂, T₂)`. The price `L` is unique
by `existsUnique_criticalPrice`. -/
theorem price_callOnCall_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    {K₁ K₂ : ℝ} {T₁ T₂ U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R) (q : ℝ) (hS : 0 < S) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : T₁ ≤ U) :
    ∃ L, 0 < L ∧ bsDivCallFormula K₂ r q σ L (T₂ - T₁) = K₁ ∧
      (market μ hWmeas S m r σ).price R
          (ExDividendClaim.mk q (compoundOption true true K₁ K₂ r q σ T₁ T₂)) =
        S * Real.exp (-q * T₂) * bivariateNormalCDF (bsd1 S L (r - q) σ T₁)
            (bsd1 S K₂ (r - q) σ T₂) √(T₁ / T₂) -
          K₂ * Real.exp (-r * T₂) * bivariateNormalCDF (bsd2 S L (r - q) σ T₁)
            (bsd2 S K₂ (r - q) σ T₂) √(T₁ / T₂) -
          Real.exp (-r * T₁) * K₁ * Phi (bsd2 S L (r - q) σ T₁) := by
  obtain ⟨L, hL, -⟩ := existsUnique_criticalPrice r q hK₁ hK₂ hσ
    (sub_pos.2 (NNReal.coe_lt_coe.2 hT))
  refine ⟨L, hL.1, hL.2, ?_⟩
  rw [price_compoundOption_of_isPricingMeasure hW hWmeas hWcont hR true true hS hK₂ hσ hT₁ hT hU
    hL.1 hL.2]
  simp only [exerciseSide, Bool.cond_true, BarrierDirection.eta_down, one_mul]
  ring

/-- **The payoff of the compound option is an option on the market price of the underlying
option.** Without dividends, at `T₁` the claim pays the call or put with strike `K₁` on
`Market.priceAt` of the European call or put, almost surely under every pricing measure up to
`T₂`. -/
theorem compoundOption_payoff_ae_eq_priceAt (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    {K₂ : ℝ} {T₁ T₂ : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hWmeas S m r σ).IsPricingMeasure T₂ R) (isCall₁ isCall₂ : Bool) (K₁ : ℝ)
    (hS : 0 < S) (hK₂ : 0 < K₂) (hσ : 0 < σ) (hT : T₁ < T₂) :
    (fun ω ↦ (compoundOption isCall₁ isCall₂ K₁ K₂ r 0 σ T₁ T₂).payoff
        fun i ↦ (market μ hWmeas S m r σ).asset i T₁ ω) =ᵐ[R]
      fun ω ↦ max ((exerciseSide isCall₁).eta * ((market μ hWmeas S m r σ).priceAt R T₁
        (bif isCall₂ then europeanCall K₂ T₂ else europeanPut K₂ T₂) ω - K₁)) 0 := by
  have hτ : ((T₂ - T₁ : ℝ≥0) : ℝ) = T₂ - T₁ := NNReal.coe_sub hT.le
  cases isCall₂
  · filter_upwards [priceAt_europeanPut_of_isPricingMeasure hW hWmeas hWcont hS hK₂ hσ hT hR]
      with ω h
    simp [compoundOption, TerminalClaim.onAsset, bsDivOptionFormula, bsDivPutFormula, h, hτ]
  · filter_upwards [priceAt_europeanCall_of_isPricingMeasure hW hWmeas hWcont hS hK₂ hσ hT hR]
      with ω h
    simp [compoundOption, TerminalClaim.onAsset, bsDivOptionFormula, bsDivCallFormula, h, hτ]

end Market

end MathFinLib.Contracts.BlackScholes
