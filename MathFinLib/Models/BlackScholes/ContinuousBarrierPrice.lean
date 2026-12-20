/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BarrierParity
public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Models.BlackScholes.PartialTimeBarrierOption
public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Models.BlackScholes.RunningMinimumDrift
public import MathFinLib.Probability.Brownian.ExitTime

/-!
# A continuously monitored down-and-out call

Take a lower barrier `H` below the initial spot `S` and at most the strike `K`. With no
dividends, reflection of the drifted log spot gives the value of the knock-in leg. Its
image is a vanilla call at spot `H ^ 2 / S`, weighted by `(H / S) ^ (2*r/σ^2 - 1)`.
In–out parity then gives the whole-life knock-out contract value.

With continuous dividend yield `q`, the stock path has carry `r − q`. Holding the
path fixed and discounting its maturity payment at `r` multiplies the value at
carry by `exp(−qT)`. This gives the dividend-adjusted formula with the same
monitoring event. Neither calculation approximates discrete monitoring.

## Main results

* `knockInValue_gbm_eq_image`: the down-and-in leg is the reflected vanilla call.
* `value_continuousDownOutCall`: the cashflow value equals the down-and-out closed form.
* `value_continuousDownOutCall_eq_image`: the price is a difference of canonical call values.
* `value_continuousDownOutCall_of_carry`: separates asset carry from the discount rate.
* `value_continuousDownOutCall_dividends_eq_image`: the two vanilla terms use dividend yields.

## References

* [R. C. Merton, *Theory of Rational Option Pricing*][Merton1973], §9, equation (55) with a
  constant barrier and zero rebate.
* [M. Rubinstein and E. Reiner, *Breaking Down the Barriers*][ReinerRubinstein1991].
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §7.2, Theorem 7.2.1.
* [S. Howison and M. Steinberg, *A matched asymptotic expansions approach to continuity
  corrections for discretely sampled options. Part 1: barrier options*][HowisonSteinberg2005],
  §2, continuous benchmark.
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], 2nd ed., ch. 4,
  for the formula `ptDownOutCall` in Yang Ye's partial-time barrier development.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 26.

## Tags

barrier option, reflection principle, continuous monitoring, Black–Scholes, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem nullMeasurableSet_gbm_crossing (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (S H r σ : ℝ) (T : ℝ≥0) :
    NullMeasurableSet {ω | ∃ t ≤ T, gbmValue S r σ t (W t ω) ≤ H} Q := by
  let X (t : ℝ≥0) (ω : Ω) := gbmValue S r σ t (W t ω)
  have hm (t : ℝ≥0) : Measurable (X t) := by dsimp [X, gbmValue]; fun_prop
  have hc : ∀ᵐ ω ∂Q, Continuous fun t ↦ X t ω := by
    filter_upwards [hB.cont] with ω hω
    dsimp [X, gbmValue] at *
    fun_prop
  refine (nullMeasurableSet_hittingAfter_le hm hc (s := Set.Iic H) isClosed_Iic T).congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hc] with ω hω
  simpa only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Iic, zero_le, true_and] using
    hittingAfter_le_iff_of_isClosed (s := Set.Iic H) isClosed_Iic hω 0 T

/-- Reflection of the paths hitting the lower barrier identifies the knock-in call with a
weighted vanilla call at the image spot. This branch uses `H ≤ K`. -/
theorem knockInValue_gbm_eq_image (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S K H r σ : ℝ} {T : ℝ≥0} (hH : 0 < H) (hHS : H < S) (hHK : H ≤ K) (hσ : 0 < σ)
    (hT : 0 < T) :
    knockInValue (Real.exp (-r * T)) Q {ω | ∃ t ≤ T, gbmValue S r σ t (W t ω) ≤ H}
      (fun ω ↦ max (gbmValue S r σ T (W T ω) - K) 0) =
      (H / S) ^ (2 * r / σ ^ 2 - 1) * bsCallFormula K r σ (H ^ 2 / S) T := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hA := nullMeasurableSet_gbm_crossing hB hW S H r σ T
  have hS := hH.trans hHS
  have hK := hH.trans_le hHK
  have hratio := div_pos hS hH
  let β := Real.log (S / H) / σ
  let ν := -(r - σ ^ 2 / 2) / σ
  let f (y : ℝ) := max (S * Real.exp (-σ * y) - K) 0
  have hβ : 0 < β := div_pos (Real.log_pos ((one_lt_div hH).mpr hHS)) hσ
  have hBarrier : S * Real.exp (-σ * β) = H := by
    have hlog : -σ * β = -(Real.log (S / H)) := by dsimp [β]; field_simp
    rw [hlog, Real.exp_neg, Real.exp_log hratio]
    field_simp
  have hSpot (t : ℝ≥0) (ω : Ω) :
      gbmValue S r σ t (W t ω) = S * Real.exp (-σ * (-W t ω + ν * t)) := by
    unfold gbmValue
    congr 2
    dsimp [ν]
    field_simp
    ring
  have hEvent : {ω | ∃ t ≤ T, gbmValue S r σ t (W t ω) ≤ H} =
      {ω | ∃ t ≤ T, β ≤ -W t ω + ν * t} := by
    ext ω
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [hSpot, ← hBarrier, mul_le_mul_iff_right₀ hS, Real.exp_le_exp,
      neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hσ]
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hzero (y : ℝ) (hy : β ≤ y) : f y = 0 := by
    have hSy : S * Real.exp (-σ * y) ≤ H := by
      rw [← hBarrier]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr hσ.le))) hS.le
    exact max_eq_right (sub_nonpos.mpr (hSy.trans hHK))
  have hreflect := integral_on_crossing_add_drift hB.neg (fun t ↦ (hW t).neg) hT.ne' ν hβ hf hzero
  change (∫ ω in {ω | ∃ t ≤ T, β ≤ -W t ω + ν * t}, f (-W T ω + ν * T) ∂Q) = _ at hreflect
  rw [← hEvent] at hreflect
  simp only [f, ← hSpot] at hreflect
  have hshift : HasLaw (fun ω ↦ W T ω + -ν * T) (gaussianReal (-ν * T) T) Q := by
    simpa only [zero_add] using gaussianReal_add_const (hB.hasLaw_eval T) (-ν * T)
  have hImage : S * Real.exp (-σ * (2 * β)) = H ^ 2 / S := by
    rw [show -σ * (2 * β) = -σ * β + -σ * β from by ring, Real.exp_add]
    apply (eq_div_iff hS.ne').2
    rw [← mul_assoc, hBarrier, mul_assoc, mul_comm (Real.exp _) S, hBarrier]
    ring
  have hReflectedPayoff (z : ℝ) :
      S * Real.exp (-σ * (2 * β - z)) = (H ^ 2 / S) * Real.exp (σ * z) := by
    rw [show -σ * (2 * β - z) = -σ * (2 * β) + σ * z from by ring, Real.exp_add,
      ← mul_assoc, hImage]
  have hFinalSpot (ω : Ω) :
      H ^ 2 / S * Real.exp (σ * (W T ω + -ν * T)) = gbmValue (H ^ 2 / S) r σ T (W T ω) := by
    unfold gbmValue
    congr 2
    dsimp [ν]
    field_simp
    ring
  have hPayoffLaw : ∫ z, max (S * Real.exp (-σ * (2 * β - z)) - K) 0
      ∂(gaussianReal (-ν * T) T) = ∫ ω, max (gbmValue (H ^ 2 / S) r σ T (W T ω) - K) 0 ∂Q := by
    rw [← hshift.integral_comp (f := fun z ↦ max (S * Real.exp (-σ * (2 * β - z)) - K) 0)
      (by fun_prop)]
    simp only [Function.comp_def, hReflectedPayoff, hFinalSpot]
  have hWeight : Real.exp (2 * ν * β) = (H / S) ^ (2 * r / σ ^ 2 - 1) := by
    rw [Real.rpow_def_of_pos (div_pos hH hS), Real.log_div hH.ne' hS.ne']
    congr 1
    dsimp [ν, β]
    rw [Real.log_div hS.ne' hH.ne']
    field_simp
    ring
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hTerminal (ω : Ω) : gbmValue (H ^ 2 / S) r σ T (W T ω) =
      bsTerminal (H ^ 2 / S) r σ T (W T ω / Real.sqrt T) :=
    pathAssets_eq_bsTerminal W hT' _ r σ ω
  have hCall := integral_bsCall_payoff_eq_bsCallFormula
    (BSCallHyp.of_isPreBrownian Q W hB.toIsPreBrownianReal (r := r)
      (div_pos (sq_pos_of_pos hH) hS) hK hσ hT')
  rw [knockInValue, discountedValue_eq_integral, integral_indicator₀ hA, hreflect,
    hPayoffLaw, hWeight,
    mul_left_comm, ← integral_const_mul]
  simpa only [hTerminal, Real.toNNReal_coe] using
    congrArg ((H / S) ^ (2 * r / σ ^ 2 - 1) * ·) hCall

/-- The value of the continuously monitored Black–Scholes knock-out call in the `H ≤ K` branch.
The valuation uses the whole asset path and pays only at maturity. -/
theorem value_continuousDownOutCall (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S K H r σ : ℝ} {T : ℝ≥0} (hH : 0 < H) (hHS : H < S) (hHK : H ≤ K) (hσ : 0 < σ)
    (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S r σ W)
        (ContinuousDownOutCall.mk K H T) = ptDownOutCall S K H r r σ T := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  let A : Set Ω := {ω | ∃ t ≤ T, gbmValue S r σ t (W t ω) ≤ H}
  let payoff (ω : Ω) := max (gbmValue S r σ T (W T ω) - K) 0
  have hS := hH.trans hHS
  have hK := hH.trans_le hHK
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hTerminal (ω : Ω) : gbmValue S r σ T (W T ω) =
      bsTerminal S r σ T (W T ω / Real.sqrt T) :=
    pathAssets_eq_bsTerminal W hT' S r σ ω
  have hCall : BSCallHyp Q S K r σ T (fun ω ↦ W T ω / Real.sqrt T) := by
    simpa only [Real.toNNReal_coe] using
      BSCallHyp.of_isPreBrownian Q W hB.toIsPreBrownianReal (r := r) hS hK hσ hT'
  have hParity := knockIn_add_knockOut_eq_bsCallFormula_of_nullMeasurableSet hCall (A := A)
    (nullMeasurableSet_gbm_crossing hB hW S H r σ T)
  simp only [← hTerminal] at hParity
  have hIn := knockInValue_gbm_eq_image hB hW (r := r) hH hHS hHK hσ hT
  have hOut : knockOutValue (Real.exp (-r * T)) Q A payoff = ptDownOutCall S K H r r σ T := by
    rw [ptDownOutCall_eq_image hS hK hH hσ]
    linarith [hParity, hIn]
  rw [← hOut]
  simp only [HasCashflows.value, HasCashflows.valueOf, ContinuousDownOutCall.pathPV_eq,
    knockOutValue, discountedValue_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ∃ t ≤ T, gbmValue S r σ t (W t ω) ≤ H <;>
    simp [scenarioAt, pathAssets_eq_gbmValue, payoff, A, hω]

/-- The price is the vanilla call value less the weighted call value at the reflected spot. -/
theorem value_continuousDownOutCall_eq_image (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) {S K H r σ : ℝ} {T : ℝ≥0}
    (hH : 0 < H) (hHS : H < S) (hHK : H ≤ K) (hσ : 0 < σ) (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S r σ W)
        (ContinuousDownOutCall.mk K H T) =
      bsCallPrice K r σ S T - (H / S) ^ (2 * r / σ ^ 2 - 1) * bsCallPrice K r σ (H ^ 2 / S) T := by
  have hS := hH.trans hHS
  have hK := hH.trans_le hHK
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  rw [value_continuousDownOutCall hB hW hH hHS hHK hσ hT, ptDownOutCall_eq_image hS hK hH hσ,
    bsCallPrice_eq_formula hS hK hσ hT',
    bsCallPrice_eq_formula (div_pos (sq_pos_of_pos hH) hS) hK hσ hT']

/-- Under the valuation measure the asset has carry `b`, while the payment is discounted
at `r`. Because this contract pays once at maturity, replacing the discount rate multiplies
the value by a single deterministic factor. The barrier event is unchanged. -/
theorem value_continuousDownOutCall_of_carry (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) {S K H b r σ : ℝ} {T : ℝ≥0}
    (hH : 0 < H) (hHS : H < S) (hHK : H ≤ K) (hσ : 0 < σ) (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (ContinuousDownOutCall.mk K H T) = ptDownOutCall S K H b r σ T := by
  have he : Real.exp (-r * T) = Real.exp ((b - r) * T) * Real.exp (-b * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.exp ((b - r) * T) *
        HasCashflows.value Q (fun t _ ↦ Real.exp (-b * t)) (pathAssets S b σ W)
          (ContinuousDownOutCall.mk K H T) := by
      simp only [HasCashflows.value, HasCashflows.valueOf, ContinuousDownOutCall.pathPV_eq,
        ← integral_const_mul, he, mul_assoc]
    _ = _ := by
      rw [value_continuousDownOutCall hB hW hH hHS hHK hσ hT]
      simp only [ptDownOutCall, sub_self, zero_mul, Real.exp_zero, he]
      ring

/-- Howison and Steinberg's image formula for continuous dividend yield `q`.
Both vanilla terms are values of calls. The lower barrier is at or below the strike. -/
theorem value_continuousDownOutCall_dividends_eq_image (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) {S K H r q σ : ℝ} {T : ℝ≥0}
    (hH : 0 < H) (hHS : H < S) (hHK : H ≤ K) (hσ : 0 < σ) (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S (r - q) σ W)
        (ContinuousDownOutCall.mk K H T) =
      bsDivCallPrice K r q σ S T -
        (S / H) ^ (1 - 2 * (r - q) / σ ^ 2) * bsDivCallPrice K r q σ (H ^ 2 / S) T := by
  have hS := hH.trans hHS
  have hK := hH.trans_le hHK
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  rw [value_continuousDownOutCall_of_carry hB hW hH hHS hHK hσ hT,
    ptDownOutCall_eq_image_printed hS hK hH hσ, bsDivCallPrice_eq_formula hS hK hσ hT',
    bsDivCallPrice_eq_formula (div_pos (sq_pos_of_pos hH) hS) hK hσ hT']

end MathFinLib.Contracts.BlackScholes
