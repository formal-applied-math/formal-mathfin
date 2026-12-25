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
import MathFinLib.Models.BlackScholes.PayoffFlow
import MathFinLib.Models.Jumps.JumpDiffusionBrownian

/-!
# Gap options

A gap option pays the difference between the price and the strike `K₁` when the price is beyond a
different level, the trigger `K₂`. This file prices the gap call and put in the Black–Scholes market
under every pricing measure, on an asset with a constant dividend yield.

The gap call is an asset-or-nothing digital less `K₁` cash-or-nothing digitals, and the gap put is
the opposite difference of the put digitals, all at the trigger. So each price is the Black–Scholes
formula with `d₁` and `d₂` at `K₂` and the cash leg at `K₁`.

## Main results

* `value_gapOption`: the value on the asset with the carry `r - q`.
* `price_gapCall_of_isPricingMeasure`, `price_gapPut_of_isPricingMeasure`: the contracts `gapCall`
  and `gapPut` in the market, from the form with one sign `price_gapOption_of_isPricingMeasure`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11th ed., §26.4
* [J. C. Hull, lecture slides to the 11th ed.][HullOFOD11eSlides], ch. 26, slide 7 for the gap call
  and put
* [M. Čudina, *Black–Scholes: Gap options*][CudinaGapOptions], for the formula of the gap put

The printed text of Hull was not consulted. The formulas were read in the slides and in Čudina's
problem set.

## Tags

gap option, digital option, trigger price, Black–Scholes, MSC 91G20, JEL G13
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

end Market

end MathFinLib.Contracts.BlackScholes
