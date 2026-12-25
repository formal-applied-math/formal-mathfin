/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Contracts.Instruments.Options
public import MathFinLib.Models.LocalVol.CEV.TransitionLaw
public import MathFinLib.Pricing.Market
public import MathFinLib.Probability.Martingales.LowerBoundedLimit

/-!
# The CEV call price

The CEV model as a `Market`: the asset is the process `dS = r S dt + σ S ^ β dW`, `0 ≤ β < 1`,
absorbed at zero (`IsAbsorbedCEV`), and the numéraire is `e^{rt}`. The reference measure is a
pricing measure up to the horizon `T` (`isPricingMeasure_market`): the discounted price is a
nonnegative local martingale, so a supermartingale, and the transition law gives it a constant
mean.

The European call of strike `K` then costs

`S₀ (1 − χ²(2y; 2 + 1/(1−β), 2x)) − K e^{−rT} χ²(2x; 1/(1−β), 2y)`,

where `χ²(·; δ, λ)` is the distribution function of the noncentral chi-squared law with `δ` degrees
of freedom and noncentrality `λ` (`price_europeanCall`). For `r ≠ 0`, `x` and `y` are the printed
`x = k S₀^{2(1−β)} e^{2r(1−β)T}` and `y = k K^{2(1−β)}` with
`k = r / (σ² (1−β) (e^{2r(1−β)T} − 1))` (`price_europeanCall_of_rate_ne_zero`).

## Main definitions

* `market`: the CEV market.

## Main results

* `isPricingMeasure_market`, `price_europeanCall`, `price_europeanCall_of_rate_ne_zero`.

## References

* [M. Schroder, *Computing the Constant Elasticity of Variance Option Pricing
  Formula*][Schroder1989], as quoted in the next two
* [A. E. Lindsay and D. R. Brecher, *Simulation of the CEV process and the local martingale
  property*][LindsayBrecher2012]
* [A. Araneda, *The fractional and mixed-fractional CEV model*][Araneda2020], eq. (11)

## Tags

constant elasticity of variance, European call, noncentral chi-squared, pricing measure,
MSC 91G20, MSC 60J60, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.CEV

open MeasureTheory ProbabilityTheory
open MathFinLib.Contracts MathFinLib.FilteredIto
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {β r σ s₀ K : ℝ}
  {hW : IsFilteredPreBrownian W ℱ μ} {hβ : 0 ≤ β}

/-- **The CEV market**: the absorbed CEV process and the numéraire `e^{rt}`, under the reference
measure `μ`. -/
def market (h : IsAbsorbedCEV hW hβ r σ s₀ T S) : Market Unit Ω where
  P := μ
  𝓕 := ℱ
  asset _ := S
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ := h.adapted
  numeraire_adapted _ := stronglyMeasurable_const

theorem isMoneyMarket_market (h : IsAbsorbedCEV hW hβ r σ s₀ T S) :
    (market h).IsMoneyMarket r := ⟨fun _ _ ↦ rfl⟩

/-- **The reference measure is a pricing measure of the CEV market** up to the horizon `T`. -/
theorem isPricingMeasure_market (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T) :
    (market h).IsPricingMeasure T μ := by
  refine .of_isEquivProbMeasure ⟨inferInstance, Measure.AbsolutelyContinuous.rfl,
    Measure.AbsolutelyContinuous.rfl⟩ fun _ ↦ ?_
  have hM := (h.supermartingale_discounted hWc).martingale_min_of_integral_le (T := T) (by
    rw [bot_eq_zero, min_eq_left zero_le, min_self, integral_const_mul,
      integral_const_mul, (h.integral_eq hWc hβ1 hσ hs₀ hT).2]
    simp only [h.initial, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, integral_const,
      probReal_univ, one_smul]
    rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one])
  simp only [min_assoc, min_self] at hM
  refine (congrArg (Martingale · ℱ μ) (funext fun t ↦ funext fun ω ↦ ?_)).mpr hM
  rw [Market.deflated, neg_mul, Real.exp_neg, inv_mul_eq_div]
  rfl

/-- **The CEV call price.** With `x` and `y` the scaled forward price and the scaled strike
(`scaledPrice`), the European call costs
`S₀ (1 − χ²(2y; 2 + 1/(1−β), 2x)) − K e^{−rT} χ²(2x; 1/(1−β), 2y)`. -/
theorem price_europeanCall (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T)
    (hK : 0 ≤ K) :
    let x := scaledPrice β r σ T (s₀ * Real.exp (r * T))
    let y := scaledPrice β r σ T K
    (market h).price μ (europeanCall K T)
      = s₀ * (1 - cdf (noncentralChiSquaredMeasure (2 + 1 / (1 - β)) (2 * x)) (2 * y))
        - K * Real.exp (-r * T)
          * cdf (noncentralChiSquaredMeasure (1 / (1 - β)) (2 * y)) (2 * x) := by
  intro x y
  have hb : 0 < 1 - β := sub_pos.2 hβ1
  have hm := ((h.adapted T).mono (ℱ.le T)).measurable
  have hset : MeasurableSet {ω | K < S T ω} := measurableSet_lt measurable_const hm
  have hi := (h.integral_eq hWc hβ1 hσ hs₀ hT).1
  have := isProbabilityMeasure_noncentralChiSquaredMeasure
    (show 0 < 2 + 1 / (1 - β) by positivity) (2 * x)
  have := isProbabilityMeasure_noncentralChiSquaredMeasure
    (show 0 < 1 / (1 - β) by positivity) (2 * y)
  have h1 : ∫ ω in {ω | K < S T ω}, S T ω ∂μ = s₀ * Real.exp (r * T)
      * (1 - cdf (noncentralChiSquaredMeasure (2 + 1 / (1 - β)) (2 * x)) (2 * y)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (h.nonneg T)) hm.aestronglyMeasurable,
      h.setLIntegral_gt hWc hβ1 hσ hs₀ hT hK, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), cdf_eq_real, ← probReal_compl_eq_one_sub
      measurableSet_Iic, Set.compl_Iic]
    rfl
  have h2 : μ.real {ω | K < S T ω}
      = cdf (noncentralChiSquaredMeasure (1 / (1 - β)) (2 * y)) (2 * x) := by
    rw [measureReal_def, h.measure_gt hWc hβ1 hσ hs₀ hT hK, cdf_eq_real]
    rfl
  have h3 : (fun ω ↦ max (S T ω - K) 0) = {ω | K < S T ω}.indicator fun ω ↦ S T ω - K := by
    funext ω
    by_cases hω : K < S T ω
    · rw [Set.indicator_of_mem (by exact hω), max_eq_left (sub_nonneg.2 hω.le)]
    · rw [Set.indicator_of_notMem (by exact hω), max_eq_right (sub_nonpos.2 (not_lt.1 hω))]
  rw [Market.price_europeanCall_of_numeraire_exp (isMoneyMarket_market h)]
  change Real.exp (-r * T) * ∫ ω, max (S T ω - K) 0 ∂μ = _
  rw [h3, integral_indicator hset, integral_sub hi.integrableOn (integrable_const K).integrableOn,
    h1, setIntegral_const, h2, smul_eq_mul]
  have h4 : Real.exp (-r * T) * Real.exp (r * T) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  linear_combination (s₀ * (1 - cdf (noncentralChiSquaredMeasure (2 + 1 / (1 - β)) (2 * x))
    (2 * y))) * h4

/-- **The CEV call price in the printed form**, for a rate `r ≠ 0`. -/
theorem price_europeanCall_of_rate_ne_zero (h : IsAbsorbedCEV hW hβ r σ s₀ T S)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hβ1 : β < 1) (hσ : σ ≠ 0) (hs₀ : 0 < s₀) (hT : 0 < T)
    (hK : 0 ≤ K) (hr : r ≠ 0) {k : ℝ} {x y : ℝ≥0}
    (hk : k = r / (σ ^ 2 * (1 - β) * (Real.exp (2 * r * (1 - β) * T) - 1)))
    (hx : x = k * s₀ ^ (2 * (1 - β)) * Real.exp (2 * r * (1 - β) * T))
    (hy : y = k * K ^ (2 * (1 - β))) :
    (market h).price μ (europeanCall K T)
      = s₀ * (1 - cdf (noncentralChiSquaredMeasure (2 + 1 / (1 - β)) (2 * x)) (2 * y))
        - K * Real.exp (-r * T)
          * cdf (noncentralChiSquaredMeasure (1 / (1 - β)) (2 * y)) (2 * x) := by
  have hk' : k = (clock β r σ T)⁻¹ := by rw [hk, clock_eq hβ1 hr, inv_div]
  have h1 : x = scaledPrice β r σ T (s₀ * Real.exp (r * T)) := NNReal.eq <| by
    rw [hx, hk', coe_scaledPrice T.coe_nonneg (by positivity),
      Real.mul_rpow hs₀.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have h2 : y = scaledPrice β r σ T K := NNReal.eq <| by
    rw [hy, hk', coe_scaledPrice T.coe_nonneg hK, inv_mul_eq_div]
  rw [h1, h2]
  exact price_europeanCall h hWc hβ1 hσ hs₀ hT hK

end MathFinLib.CEV
