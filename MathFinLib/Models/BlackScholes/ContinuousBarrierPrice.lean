/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.BarrierParity
public import MathFinLib.Models.BlackScholes.BarrierClaimPrice
public import MathFinLib.Models.BlackScholes.PartialTimeBarrierOption
public import MathFinLib.Models.BlackScholes.Price

/-!
# Calls with a continuously monitored barrier

A call that is knocked out when the asset reaches a barrier `H` during `[0, t₁]`, with `t₁ ≤ T`. Its
value on the Black–Scholes asset with carry `b`, discounted at `r`, is the Heynen–Kat formula
`ptCA`, for a barrier at or beyond the spot and any positive strike (`value_partialBarrierCall`).
The proof reads the formula as two survival probabilities, one for the asset leg and one for the
strike leg (`ptCA_eq_barrierSurvival`), which the image principle gives
(`Models/BlackScholes/BarrierClaimPrice.lean`).

With `t₁ = T` the barrier is monitored over the whole life. For a down barrier `H` at or below the
spot `S` and at most the strike `K` the formula becomes univariate (`ptDownOutCall`): the vanilla
call less a vanilla call at spot `H ^ 2 / S`, weighted by `(H / S) ^ (2*r/σ^2 - 1)` when there are
no dividends. A continuous dividend yield `q` is the carry `r − q`. No statement here approximates
discrete monitoring.

## Main results

* `ptCA_eq_barrierSurvival`: the Heynen–Kat formula in terms of the survival probability.
* `value_partialBarrierCall`: `ptCA` is a discounted expected payoff, for a down and an up barrier.
  `value_partialBarrierCall_knockIn_eq_sub` is the knock-in.
* `price_exDividend_partialBarrierCall_constGirsanovMeasure`,
  `price_exDividend_partialBarrierCall_of_isPricingMeasure`: the same as a price in the
  Black–Scholes market, on an asset with a dividend yield, under the Girsanov measure and, for
  continuous paths, under every pricing measure. `price_partialBarrierCall_of_isPricingMeasure` is
  the case without dividends.
* `value_continuousDownOutCall_of_carry`: the cashflow value of the down-and-out call monitored over
  the whole life is `ptDownOutCall`; `value_continuousDownOutCall` is the case `b = r`.
* `knockInValue_gbm_eq_image`: the down-and-in leg is the reflected vanilla call.
* `value_continuousDownOutCall_eq_image`: the price is a difference of canonical call values.
* `value_continuousDownOutCall_dividends_eq_image`: the two vanilla terms use dividend yields.
* `price_exDividend_continuousDownOutCall_of_isPricingMeasure`: the down-and-out call in the market.
  `price_continuousDownOutCall_of_isPricingMeasure` is the case without dividends.

## References

* [R. C. Merton, *Theory of Rational Option Pricing*][Merton1973], §9, equation (55) with a
  constant barrier and zero rebate.
* [M. Rubinstein and E. Reiner, *Breaking Down the Barriers*][ReinerRubinstein1991].
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §7.2, Theorem 7.2.1.
* [S. Howison and M. Steinberg, *A matched asymptotic expansions approach to continuity
  corrections for discretely sampled options. Part 1: barrier options*][HowisonSteinberg2005],
  §2, continuous benchmark.
* [R. Heynen and H. Kat, *Partial barrier options*][HeynenKat1994b].
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], 2nd ed., ch. 4,
  for the formulas `ptCA` and `ptDownOutCall` in Yang Ye's partial-time barrier development.
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 26.

## Tags

barrier option, partial-time barrier, Heynen–Kat, reflection principle, continuous monitoring,
Black–Scholes, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-! ### The partial-time barrier call -/

section Formula

variable {S X H b σ t₁ T : ℝ}

/-- **The Heynen–Kat formula in terms of the survival probability.** The four bivariate terms of
`ptCA` are `barrierSurvival` at the carry `b + σ²`, for the asset leg, and at the carry `b`, for the
strike leg. The exponents `f₁, f₂, e₃, e₄` are `d₁, d₂, e₁, e₂` at the image spot `H²/S`. -/
theorem ptCA_eq_barrierSurvival (d : BarrierDirection) (r : ℝ) (hS : 0 < S) (hX : 0 < X)
    (hH : 0 < H) (hσ : 0 < σ) (ht : 0 < t₁) (hT : 0 < T) :
    ptCA d.eta S X H b r σ t₁ T =
      S * Real.exp ((b - r) * T) * barrierSurvival .down d S X H (b + σ ^ 2) σ t₁ T -
        X * Real.exp (-r * T) * barrierSurvival .down d S X H b σ t₁ T := by
  have hlog {y : ℝ} (hy : 0 < y) :
      Real.log (H ^ 2 / S / y) = Real.log (S / y) + 2 * Real.log (H / S) := by
    rw [Real.log_div (by positivity) hy.ne', Real.log_div (by positivity) hS.ne',
      Real.log_div hS.ne' hy.ne', Real.log_div hH.ne' hS.ne', Real.log_pow]
    push_cast
    ring
  have hf1 : ptF1 S X H b σ T = bsd1 (H ^ 2 / S) X b σ T := by
    rw [ptF1, bsd1, hlog hX]
  have he3 : ptE3 S H b σ t₁ = bsd1 (H ^ 2 / S) H b σ t₁ := by
    rw [ptE3, ptE1, bsd1, bsd1, hlog hH, ← add_div]
    ring_nf
  have hf2 : ptF2 S X H b σ T = bsd2 (H ^ 2 / S) X b σ T := by rw [ptF2, bsd2, hf1]
  have he4 : ptE4 S H b σ t₁ = bsd2 (H ^ 2 / S) H b σ t₁ := by rw [ptE4, bsd2, he3]
  have hmu : (b + σ ^ 2 - σ ^ 2 / 2) / σ ^ 2 = ptMu b σ + 1 := by
    rw [ptMu, hkMu]
    field_simp
    ring
  have hmu' : (b - σ ^ 2 / 2) / σ ^ 2 = ptMu b σ := by rw [ptMu, hkMu]
  simp only [ptCA, barrierSurvival, hf1, hf2, he3, he4, hmu, hmu', bsd2_add_sq _ _ _ hσ hT,
    bsd2_add_sq _ _ _ hσ ht, ptD1, ptD2, ptE1, ptE2, ptRho, BarrierDirection.eta_down, one_mul]

end Formula

variable {S K H b r σ : ℝ} {t₁ T : ℝ≥0}

/-- **The Heynen–Kat formula is a discounted expected payoff.** The call struck at `K` that is
knocked out when the barrier `H` is reached during `[0, t₁]`, `0 < t₁ ≤ T`, is worth
`ptCA η S K H b r σ t₁ T` on the Black–Scholes asset with carry `b`, discounted at the rate `r`:
`η = 1` for a down barrier `H ≤ S`, `η = -1` for an up barrier `S ≤ H`. The strike may lie on either
side of the barrier. -/
theorem value_partialBarrierCall (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ)
    (hHS : d.Beyond S H) (ht : 0 < t₁) (htT : t₁ ≤ T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockOut true K H htT) = ptCA d.eta S K H b r σ t₁ T := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [value_barrierOption_knockOut hB hW d r hS hK hH hσ hHS true ht htT,
    ptCA_eq_barrierSurvival d r hS hK hH hσ (NNReal.coe_pos.2 ht)
      (NNReal.coe_pos.2 (ht.trans_le htT))]
  exact one_mul _

/-- The knock-in with the same terms is worth the Black–Scholes call with carry `b` less `ptCA`. -/
theorem value_partialBarrierCall_knockIn_eq_sub (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H)
    (hσ : 0 < σ) (hHS : d.Beyond S H) (ht : 0 < t₁) (htT : t₁ ≤ T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockIn true K H htT) =
      S * Real.exp ((b - r) * T) * Phi (bsd1 S K b σ T) - K * Real.exp (-r * T) *
        Phi (bsd2 S K b σ T) - ptCA d.eta S K H b r σ t₁ T := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [value_barrierOption_knockIn hB hW d r hS hK hH hσ hHS true ht htT,
    ptCA_eq_barrierSurvival d r hS hK hH hσ (NNReal.coe_pos.2 ht)
      (NNReal.coe_pos.2 (ht.trans_le htT))]
  simp only [exerciseSide, Bool.cond_true, BarrierDirection.eta_down, one_mul]
  ring

section Market

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℝ}

/-- **The Heynen–Kat formula prices the partial-time barrier call in the Black–Scholes market**,
under the Girsanov measure at a horizon `U ≥ T`, on an asset with the dividend yield `q`. The paths
of `W` are continuous almost surely. The window is `[0, t₁]` with `0 < t₁ ≤ T`, the barrier lies at
or beyond the spot (`η = 1`, `H ≤ S`; `η = −1`, `S ≤ H`) and the strike is any positive number. -/
theorem price_exDividend_partialBarrierCall_constGirsanovMeasure (hB : IsBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) (q : ℝ) (hS : 0 < S) (hK : 0 < K)
    (hH : 0 < H) (hσ : 0 < σ) (hHS : d.Beyond S H) (ht : 0 < t₁) (htT : t₁ ≤ T) {U : ℝ≥0}
    (hU : T ≤ U) :
    (market μ hW S m r σ).price
        (constGirsanovMeasure hB.toIsPreBrownianReal hW ((m - r) / σ) U)
        (ExDividendClaim.mk q (barrierOption d .knockOut true K H htT)) =
      ptCA d.eta S K H (r - q) r σ t₁ T := by
  rw [price_exDividend_barrierClaim_constGirsanovMeasure _ hW hσ.ne' q _ hU]
  exact value_partialBarrierCall (isBrownianReal_girsanovDriver hB hW _ U)
    (measurable_girsanovDriver hW _ U) d hS hK hH hσ hHS ht htT

/-- **The Heynen–Kat formula prices the partial-time barrier call under every pricing measure**, on
an asset with the dividend yield `q`. The market is driven by a Brownian motion with continuous
paths and `R` is any pricing measure up to a horizon `U ≥ T`. The window is `[0, t₁]` with
`0 < t₁ ≤ T`, the barrier lies at or beyond the spot (`η = 1`, `H ≤ S`; `η = −1`, `S ≤ H`) and the
strike is any positive number. It is the call of
`price_exDividend_barrierOption_knockOut_of_isPricingMeasure`. -/
theorem price_exDividend_partialBarrierCall_of_isPricingMeasure (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {U : ℝ≥0}
    {R : Measure Ω} (hR : (market μ hW S m r σ).IsPricingMeasure U R) (d : BarrierDirection)
    (q : ℝ) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ) (hHS : d.Beyond S H)
    (ht : 0 < t₁) (htT : t₁ ≤ T) (hU : T ≤ U) :
    (market μ hW S m r σ).price R
        (ExDividendClaim.mk q (barrierOption d .knockOut true K H htT)) =
      ptCA d.eta S K H (r - q) r σ t₁ T := by
  rw [price_exDividend_barrierOption_knockOut_of_isPricingMeasure hB hW hWc hR d q hS hK hH hσ hHS
    true ht htT hU, ptCA_eq_barrierSurvival d r hS hK hH hσ (NNReal.coe_pos.2 ht)
      (NNReal.coe_pos.2 (ht.trans_le htT)), sub_sub_cancel_left]
  exact one_mul _

/-- **The Heynen–Kat formula prices the partial-time barrier call in the Black–Scholes market**: the
case without dividends of `price_exDividend_partialBarrierCall_of_isPricingMeasure`. -/
theorem price_partialBarrierCall_of_isPricingMeasure (hB : IsPreBrownianReal W μ)
    (hW : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {U : ℝ≥0}
    {R : Measure Ω} (hR : (market μ hW S m r σ).IsPricingMeasure U R) (d : BarrierDirection)
    (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ) (hHS : d.Beyond S H) (ht : 0 < t₁)
    (htT : t₁ ≤ T) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (barrierOption d .knockOut true K H htT) =
      ptCA d.eta S K H r r σ t₁ T := by
  simpa only [price_exDividendClaim_zero, sub_zero] using
    price_exDividend_partialBarrierCall_of_isPricingMeasure hB hW hWc hR d 0 hS hK hH hσ hHS ht htT
      hU

end Market

/-! ### The down-and-out call monitored over the whole life -/

/-- **The down-and-out call monitored over the whole life**, in the `H ≤ K` branch. Under the
valuation measure the asset has carry `b`, while the payment is discounted at `r`. This is the
partial-time barrier call with `t₁ = T` (`value_partialBarrierCall`), where the bivariate terms
become univariate (`ptCA_down_monitored_full_life`). -/
theorem value_continuousDownOutCall_of_carry (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) {S K H b r σ : ℝ} {T : ℝ≥0}
    (hH : 0 < H) (hHS : H ≤ S) (hHK : H ≤ K) (hσ : 0 < σ) (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (ContinuousDownOutCall.mk K H T) = ptDownOutCall S K H b r σ T := by
  have hS := hH.trans_le hHS
  have hK := hH.trans_le hHK
  rw [← ptCA_down_monitored_full_life S K H b r σ T hS hK hH hHK hσ (NNReal.coe_pos.2 hT)]
  refine Eq.trans ?_ (value_partialBarrierCall hB hW .down hS hK hH hσ
    (BarrierDirection.down_beyond.2 hHS) hT le_rfl)
  exact integral_congr_ae (.of_forall fun ω ↦
    (pathPV_barrierOption_eq_continuousDownOutCall K H T _ _).symm)

/-- The value of the continuously monitored Black–Scholes knock-out call in the `H ≤ K` branch.
The valuation uses the whole asset path and pays only at maturity. -/
theorem value_continuousDownOutCall (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S K H r σ : ℝ} {T : ℝ≥0} (hH : 0 < H) (hHS : H ≤ S) (hHK : H ≤ K) (hσ : 0 < σ)
    (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S r σ W)
        (ContinuousDownOutCall.mk K H T) = ptDownOutCall S K H r r σ T :=
  value_continuousDownOutCall_of_carry hB hW hH hHS hHK hσ hT

/-- The knock-in call is a weighted vanilla call at the image spot `H²/S`. This branch uses
`H ≤ K`. -/
theorem knockInValue_gbm_eq_image (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S K H r σ : ℝ} {T : ℝ≥0} (hH : 0 < H) (hHS : H ≤ S) (hHK : H ≤ K) (hσ : 0 < σ)
    (hT : 0 < T) :
    knockInValue (Real.exp (-r * T)) Q {ω | ∃ t ≤ T, gbmValue S r σ t (W t ω) ≤ H}
      (fun ω ↦ max (gbmValue S r σ T (W T ω) - K) 0) =
      (H / S) ^ (2 * r / σ ^ 2 - 1) * bsCallFormula K r σ (H ^ 2 / S) T := by
  have hS := hH.trans_le hHS
  have hK := hH.trans_le hHK
  have hA := nullMeasurableSet_gbm_touched hB hW .down S H r σ T
  have hin := value_partialBarrierCall_knockIn_eq_sub (r := r) (b := r) hB hW .down hS hK hH hσ
    (BarrierDirection.down_beyond.2 hHS) hT le_rfl
  rw [value_barrierClaim hB hW, BarrierDirection.eta_down, ptCA_down_monitored_full_life S K H r r σ
    T hS hK hH hHK hσ (NNReal.coe_pos.2 hT), ptDownOutCall_eq_image hS hK hH hσ] at hin
  simp only [BarrierDirection.down_beyond] at hA
  rw [knockInValue, discountedValue_eq_integral, integral_indicator₀ hA]
  refine Eq.trans ?_ (hin.trans ?_)
  · simp only [BarrierClaim.alive, BarrierClaim.touched, barrierOption, BarrierClaim.onAsset,
      BarrierDirection.down_beyond, exerciseSide, Bool.cond_true, BarrierDirection.eta_down,
      one_mul]
    rfl
  · rw [bsCallFormula, sub_self, zero_mul, Real.exp_zero, ← neg_mul]
    ring

/-- The price is the vanilla call value less the weighted call value at the reflected spot. -/
theorem value_continuousDownOutCall_eq_image (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) {S K H r σ : ℝ} {T : ℝ≥0}
    (hH : 0 < H) (hHS : H ≤ S) (hHK : H ≤ K) (hσ : 0 < σ) (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S r σ W)
        (ContinuousDownOutCall.mk K H T) =
      bsCallPrice K r σ S T - (H / S) ^ (2 * r / σ ^ 2 - 1) * bsCallPrice K r σ (H ^ 2 / S) T := by
  have hS := hH.trans_le hHS
  have hK := hH.trans_le hHK
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  rw [value_continuousDownOutCall hB hW hH hHS hHK hσ hT, ptDownOutCall_eq_image hS hK hH hσ,
    bsCallPrice_eq_formula hS hK hσ hT',
    bsCallPrice_eq_formula (div_pos (sq_pos_of_pos hH) hS) hK hσ hT']

/-- Howison and Steinberg's image formula for continuous dividend yield `q`.
Both vanilla terms are values of calls. The lower barrier is at or below the strike. -/
theorem value_continuousDownOutCall_dividends_eq_image (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) {S K H r q σ : ℝ} {T : ℝ≥0}
    (hH : 0 < H) (hHS : H ≤ S) (hHK : H ≤ K) (hσ : 0 < σ) (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S (r - q) σ W)
        (ContinuousDownOutCall.mk K H T) =
      bsDivCallPrice K r q σ S T -
        (S / H) ^ (1 - 2 * (r - q) / σ ^ 2) * bsDivCallPrice K r q σ (H ^ 2 / S) T := by
  have hS := hH.trans_le hHS
  have hK := hH.trans_le hHK
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  rw [value_continuousDownOutCall_of_carry hB hW hH hHS hHK hσ hT,
    ptDownOutCall_eq_image_printed hS hK hH hσ, bsDivCallPrice_eq_formula hS hK hσ hT',
    bsDivCallPrice_eq_formula (div_pos (sq_pos_of_pos hH) hS) hK hσ hT']

/-- **The down-and-out call in the Black–Scholes market**: under every pricing measure up to a
horizon `U ≥ T`, on an asset with the dividend yield `q`, its price is `ptDownOutCall` at the carry
`r − q`, in the `H ≤ K` branch. The market is driven by a Brownian motion with continuous paths. For
`K < H` the price is `ptCA 1` with `t₁ = T`
(`price_exDividend_partialBarrierCall_of_isPricingMeasure`). -/
theorem price_exDividend_continuousDownOutCall_of_isPricingMeasure {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {S K H m r σ : ℝ} {T U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (q : ℝ) (hH : 0 < H) (hHS : H ≤ S)
    (hHK : H ≤ K) (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (ExDividendClaim.mk q (ContinuousDownOutCall.mk K H T)) =
      ptDownOutCall S K H (r - q) r σ T := by
  have hS := hH.trans_le hHS
  have hK := hH.trans_le hHK
  rw [← ptCA_down_monitored_full_life S K H (r - q) r σ T hS hK hH hHK hσ (NNReal.coe_pos.2 hT)]
  refine Eq.trans ?_ (price_exDividend_partialBarrierCall_of_isPricingMeasure hB hW hWc hR .down q
    hS hK hH hσ (BarrierDirection.down_beyond.2 hHS) hT le_rfl hU)
  exact integral_congr_ae (.of_forall fun ω ↦ by
    simp only [ExDividendClaim.pathPV_eq, pathPV_barrierOption_eq_continuousDownOutCall])

/-- The case without dividends of `price_exDividend_continuousDownOutCall_of_isPricingMeasure`. -/
theorem price_continuousDownOutCall_of_isPricingMeasure {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {S K H m r σ : ℝ} {T U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hW S m r σ).IsPricingMeasure U R) (hH : 0 < H) (hHS : H ≤ S) (hHK : H ≤ K)
    (hσ : 0 < σ) (hT : 0 < T) (hU : T ≤ U) :
    (market μ hW S m r σ).price R (ContinuousDownOutCall.mk K H T) =
      ptDownOutCall S K H r r σ T := by
  simpa only [price_exDividendClaim_zero, sub_zero] using
    price_exDividend_continuousDownOutCall_of_isPricingMeasure hB hW hWc hR 0 hH hHS hHK hσ hT hU

end MathFinLib.Contracts.BlackScholes
