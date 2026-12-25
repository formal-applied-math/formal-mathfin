/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Contracts.Instruments.ContinuousBarrier
public import MathFinLib.Models.BlackScholes.BarrierReflection
public import MathFinLib.Models.BlackScholes.Completeness
public import MathFinLib.Models.BlackScholes.PathAssets
public import MathFinLib.Models.BlackScholes.RunningMinimumDrift
public import MathFinLib.Probability.Gaussian.GaussianPairLinearLaw

/-!
# Black–Scholes prices of barrier claims

Let `S_t = S e^{(b − σ²/2)t + σ W_t}` be the Black–Scholes asset with carry `b`, and let a barrier
`H` lie at or beyond the spot, below it for a down barrier and above it for an up barrier. The
barrier is monitored on `[0, t]` and the claim pays at `T ≥ t`. One statement prices the family: the
image principle for the pair `(S_t, S_T)` (`map_restrict_gbm_touched`). On the event that the
barrier is reached the pair has its own law where `S_t` is at or beyond `H`, plus `(H/S)^{2μ}` times
the law of the motion started at `H²/S` where that image is on the live side of `H`, with
`μ = (b − σ²/2)/σ²`. Both directions of the barrier are the same statement, with a sign `η`.

The probability that the barrier is not reached and that `S_T` ends on a given side of a strike `K`
is therefore a difference of two bivariate normal probabilities, `barrierSurvival`
(`measureReal_gbm_survival`). A payoff `S_T ^ n` on that event is the same probability under the
measure with density proportional to `S_T ^ n`, which moves the carry to `b + nσ²`
(`setIntegral_gbm_pow_survival`). The cases `n = 0` and `n = 1` are the two legs of a call.

The claims are `BarrierClaim`s, valued by the common cashflow functional and priced in the
Black–Scholes market by `Market.price`. The Rubinstein–Reiner table is read off in
`Models/BlackScholes/BinaryBarrierOption.lean`, the Heynen–Kat formula in
`Models/BlackScholes/ContinuousBarrierPrice.lean`.

The formulas need `0 < t`: at `t = 0` the exponent of the barrier divides by `√0`. They need the
barrier at or beyond the spot. If the spot starts beyond the barrier the values are those of
`value_barrierClaim_of_beyond` and the prices those of `price_exDividend_barrierClaim_of_beyond`,
whatever `barrierSurvival` gives there.

The market trades one asset, which pays no dividend. For an asset with a constant dividend yield `q`
that asset is the one with the dividends reinvested, and the claims read the price without them
(`ExDividendClaim`). Its carry under a pricing measure is `r − q`.

The statements were not compared with the printed works listed under References. The table is the
library's transcription from QuantLib, and the titles and years of the two articles are those given
in other bibliographies.

## Main definitions

* `barrierSurvival`: the closed form of the probability that the barrier is not reached and that the
  asset ends in the money.

## Main results

* `map_restrict_gbm_touched`: the image principle, as an identity of measures on pairs of prices.
* `setIntegral_gbm_not_touched`: the same for the integral of any integrable payoff `g (S_T)`.
* `measureReal_gbm_not_beyond_inter`: the law of `(S_t, S_T)` on quadrants, with the correlation
  `√(t/T)`.
* `measureReal_gbm_survival`: `barrierSurvival` is the probability it is named for.
* `barrierSurvival_down_add_up`: the two sides of the strike together, without bivariate terms.
* `setIntegral_gbm_pow`: a power of the asset as a change of measure, on every event.
* `setIntegral_gbm_pow_survival`: the integral of `S_T ^ n` on survival.
* `value_barrierClaim`, `value_knockIn_add_knockOut`: the value of any barrier claim as an integral
  over the live scenarios, and in–out parity.
* `value_onAsset_knockOut_eq_image`: the image formula for the knock-out on any payoff `g (S_T)`.
* `value_noTouch`, `value_oneTouch`: one unit at maturity if the barrier is not reached, or is
  reached, in the monitoring window.
* `value_barrierClaim_of_beyond`: if the spot starts at or beyond the barrier, a knock-in is the
  terminal claim and a knock-out is worthless.
* `value_binaryBarrier_knockOut`, `value_binaryBarrier_knockIn`: the binary barrier options.
* `value_barrierOption_knockOut`, `value_barrierOption_knockIn`: the call and the put with a barrier
  monitored on `[0, t₁]`.
* `value_barrierOption_knockOut_call_sub_put`: put–call parity with a barrier.
* `price_exDividendClaim`: in the market a dividend yield `q` lowers the drift by `q`.
* `price_exDividend_barrierClaim_constGirsanovMeasure`: the market price of a barrier claim under
  the Girsanov measure is its value on the asset with carry `r − q`.
* `price_exDividend_barrierClaim_of_isPricingMeasure`: for continuous paths every pricing measure
  gives this price. `price_exDividendClaim_zero` is the case without dividends.
* `price_exDividend_barrierOption_knockOut_of_isPricingMeasure`,
  `price_exDividend_barrierOption_knockIn_of_isPricingMeasure`: the call and the put with a barrier
  monitored on `[0, t₁]` in the market.
* `price_exDividend_oneTouch_of_isPricingMeasure`: the one-touch claim in the market.
* `price_exDividend_barrierClaim_of_beyond`: the case of a spot at or beyond the barrier.
* `price_exDividend_terminalClaim_of_isPricingMeasure`: every pricing measure gives a claim
  without a barrier the same price.

## References

* [M. Rubinstein and E. Reiner, *Unscrambling the binary code*][RubinsteinReiner1991]
* [R. Heynen and H. Kat, *Partial barrier options*][HeynenKat1994b]
* [E. G. Haug, *The Complete Guide to Option Pricing Formulas*][Haug2007], 2nd ed., ch. 4
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], ch. 7
* [S. Howison and M. Steinberg, *A matched asymptotic expansions approach to continuity
  corrections for discretely sampled options. Part 1: barrier options*][HowisonSteinberg2005], §2,
  for the image form of the down-and-out call

## Tags

barrier option, one-touch, no-touch, reflection principle, image method, running maximum, running
minimum, binary option, partial-time barrier, change of measure, bivariate normal, MSC 91G20,
MSC 60J65, JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory ItoIntegralL2
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {W : ℝ≥0 → Ω → ℝ}

/-- The Black–Scholes asset at a date is a measurable function of the outcome. -/
theorem measurable_gbmValue_comp (hW : ∀ t, Measurable (W t)) (S b σ : ℝ) (t : ℝ≥0) :
    Measurable fun ω ↦ gbmValue S b σ t (W t ω) :=
  (((hW t).const_mul σ).const_add ((b - σ ^ 2 / 2) * (t : ℝ))).exp.const_mul S

/-- Growth at the carry `b` discounted at the rate `r`. -/
theorem exp_carry_sub_rate_mul (b r T : ℝ) :
    Real.exp ((b - r) * T) = Real.exp (-r * T) * Real.exp (b * T) := by
  rw [← Real.exp_add]
  ring_nf

/-! ### The image of a geometric Brownian motion in a barrier -/

/-- `S e^x` is at or beyond `L` exactly when `x` is at or beyond `log (L/S)`. -/
theorem beyond_mul_exp_iff (d : BarrierDirection) {S L : ℝ} (hS : 0 < S) (hL : 0 < L) (x : ℝ) :
    d.Beyond L (S * Real.exp x) ↔ d.eta * x ≤ d.eta * Real.log (L / S) := by
  cases d
  · simp only [BarrierDirection.down_beyond, BarrierDirection.eta, one_mul]
    rw [Real.le_log_iff_exp_le (div_pos hL hS), le_div_iff₀ hS, mul_comm]
  · simp only [BarrierDirection.up_beyond, BarrierDirection.eta, neg_one_mul, neg_le_neg_iff]
    rw [Real.log_le_iff_le_exp (div_pos hL hS), div_le_iff₀ hS, mul_comm]

/-- **The image of geometric Brownian motion in a barrier.** Let `S_t = S e^{(b − σ²/2)t + σ W_t}`,
let the barrier `H` lie at or beyond the spot in the direction `d`, and `t ≤ T`. On the event that
the barrier is reached by time `t`, the law of `(S_t, S_T)` is the sum of its law on the event that
`S_t` is at or beyond `H`, and of `(H/S)^{2μ}`, `μ = (b − σ²/2)/σ²`, times the law of the same
motion started at `H²/S`, on the event that this image is at time `t` strictly on the live side of
`H`. -/
theorem map_restrict_gbm_touched (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S H b σ : ℝ} (hS : 0 < S) (hH : 0 < H) (hσ : σ ≠ 0)
    (hHS : d.Beyond S H) {t T : ℝ≥0} (htT : t ≤ T) :
    (Q.restrict {ω | ∃ s ≤ t, d.Beyond H (gbmValue S b σ s (W s ω))}).map
        (fun ω ↦ (gbmValue S b σ t (W t ω), gbmValue S b σ T (W T ω))) =
      (Q.restrict {ω | d.Beyond H (gbmValue S b σ t (W t ω))}).map
          (fun ω ↦ (gbmValue S b σ t (W t ω), gbmValue S b σ T (W T ω))) +
        ENNReal.ofReal (barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2)) •
          (Q.restrict {ω | ¬ d.Beyond H (gbmValue (H ^ 2 / S) b σ t (W t ω))}).map
            (fun ω ↦ (gbmValue (H ^ 2 / S) b σ t (W t ω), gbmValue (H ^ 2 / S) b σ T (W T ω))) := by
  set a := Real.log (H / S) with ha
  have ha0 : d.eta * a ≤ 0 := by
    have h := (beyond_mul_exp_iff d hS hS a).1 (by
      rwa [ha, Real.exp_log (div_pos hH hS), mul_div_cancel₀ _ hS.ne'])
    rwa [div_self hS.ne', Real.log_one, mul_zero] at h
  have h := congrArg (Measure.map fun p : ℝ × ℝ ↦ (S * Real.exp p.1, S * Real.exp p.2))
    (map_restrict_exists_drift_le hB hW htT (m := b - σ ^ 2 / 2) d.eta_eq hσ ha0)
  have hF : Measurable fun p : ℝ × ℝ ↦ (S * Real.exp p.1, S * Real.exp p.2) := by fun_prop
  have hX (s : ℝ≥0) : Measurable fun ω ↦ (b - σ ^ 2 / 2) * s + σ * W s ω :=
    ((hW s).const_mul σ).const_add _
  rw [Measure.map_add _ _ hF, Measure.map_smul _ hF.aemeasurable,
    Measure.map_map hF ((hX t).prodMk (hX T)), Measure.map_map hF ((hX t).prodMk (hX T)),
    Measure.map_map hF (((hX t).const_add _).prodMk ((hX T).const_add _))] at h
  have himg (x : ℝ) : S * Real.exp (2 * a + x) = H ^ 2 / S * Real.exp x := by
    rw [Real.exp_add, two_mul, Real.exp_add, ha, Real.exp_log (div_pos hH hS)]
    field_simp
  have hexp : Real.exp (2 * (b - σ ^ 2 / 2) * a / σ ^ 2)
      = barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) := by
    rw [barrierReflection]
    congr 1
    ring
  have e3 : {ω | d.eta * a < d.eta * (2 * a + ((b - σ ^ 2 / 2) * t + σ * W t ω))}
      = {ω | ¬ d.Beyond H (gbmValue (H ^ 2 / S) b σ t (W t ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, gbmValue]
    rw [← himg, beyond_mul_exp_iff d hS hH, not_le]
  rw [e3, hexp] at h
  simp only [Function.comp_def, himg] at h
  simp only [ha, ← beyond_mul_exp_iff d hS hH] at h
  exact h

omit [IsProbabilityMeasure Q] in
/-- Reaching the barrier by time `t` is a null-measurable event. -/
theorem nullMeasurableSet_gbm_touched (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) (S H b σ : ℝ) (t : ℝ≥0) :
    NullMeasurableSet {ω | ∃ s ≤ t, d.Beyond H (gbmValue S b σ s (W s ω))} Q := by
  obtain ⟨A, hA, hE⟩ := exists_measurableSet_ae_eq_exists_le_mem (μ := Q) (𝓕 := natFiltration hW)
    (X := fun s ω ↦ gbmValue S b σ s (W s ω))
    (fun s ↦ ((((stronglyAdapted_natFiltration hW s).measurable.const_mul σ).const_add
      ((b - σ ^ 2 / 2) * (s : ℝ))).exp.const_mul S))
    (by filter_upwards [hB.cont] with ω hω; unfold gbmValue; fun_prop) (d.isClosed_beyond H) t
  exact ((natFiltration hW).le t _ hA).nullMeasurableSet.congr hE.symm

/-- **The image principle for a knocked-out payoff.** With the barrier `H` at or beyond the spot and
monitored on `[0, t]`, `t ≤ T`, an integrable payoff `g (S_T)` that is lost when the barrier is
reached is worth the same payoff on the event `S_t` strictly on the live side of `H`, less
`(H/S)^{2μ}` times that quantity for the motion started at `H²/S`. -/
theorem setIntegral_gbm_not_touched (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S H b σ : ℝ} (hS : 0 < S) (hH : 0 < H) (hσ : σ ≠ 0)
    (hHS : d.Beyond S H) {t T : ℝ≥0} (htT : t ≤ T) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun ω ↦ g (gbmValue S b σ T (W T ω))) Q)
    (hi' : Integrable (fun ω ↦ g (gbmValue (H ^ 2 / S) b σ T (W T ω))) Q) :
    ∫ ω in {ω | ¬ ∃ s ≤ t, d.Beyond H (gbmValue S b σ s (W s ω))},
        g (gbmValue S b σ T (W T ω)) ∂Q =
      ∫ ω in {ω | ¬ d.Beyond H (gbmValue S b σ t (W t ω))}, g (gbmValue S b σ T (W T ω)) ∂Q -
        barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) *
          ∫ ω in {ω | ¬ d.Beyond H (gbmValue (H ^ 2 / S) b σ t (W t ω))},
            g (gbmValue (H ^ 2 / S) b σ T (W T ω)) ∂Q := by
  have hX (s : ℝ) (u : ℝ≥0) := measurable_gbmValue_comp hW s b σ u
  have hG : Measurable fun p : ℝ × ℝ ↦ g p.2 := hg.comp measurable_snd
  have hint {s : ℝ} (E : Set Ω) (h : Integrable (fun ω ↦ g (gbmValue s b σ T (W T ω))) Q) :
      Integrable (fun p : ℝ × ℝ ↦ g p.2) ((Q.restrict E).map
        fun ω ↦ (gbmValue s b σ t (W t ω), gbmValue s b σ T (W T ω))) :=
    (integrable_map_measure hG.aestronglyMeasurable
      ((hX s t).prodMk (hX s T)).aemeasurable).2 h.restrict
  have h := congrArg (fun ν ↦ ∫ p, g p.2 ∂ν) 
    (map_restrict_gbm_touched hB hW d (b := b) hS hH hσ hHS htT)
  rw [integral_add_measure (hint _ hi) ((hint _ hi').smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_map ((hX S t).prodMk (hX S T)).aemeasurable
      hG.aestronglyMeasurable, integral_map ((hX S t).prodMk (hX S T)).aemeasurable
      hG.aestronglyMeasurable, integral_map ((hX _ t).prodMk (hX _ T)).aemeasurable
      hG.aestronglyMeasurable,
    ENNReal.toReal_ofReal (r := barrierReflection _ _ _) (Real.exp_pos _).le, smul_eq_mul] at h
  have h1 := integral_add_compl₀ (nullMeasurableSet_gbm_touched hB hW d S H b σ t) hi
  have h2 := integral_add_compl ((hX S t) (d.isClosed_beyond H).measurableSet) hi
  simp only [Set.compl_def, Set.mem_ofPred_eq, Set.preimage] at h1 h2
  linarith

/-! ### Black–Scholes probabilities at one and two dates -/

/-- `d₂` at the carry `b + σ²` is `d₁` at the carry `b`: the share measure shifts the drift by
`σ²`. -/
theorem bsd2_add_sq (S K b : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    bsd2 S K (b + σ ^ 2) σ T = bsd1 S K b σ T := by
  rw [bsd2_eq hσ hT, bsd1]
  ring_nf

/-- `s` lies on the live side of `L` at time `t` exactly when the standardised Brownian value lies
below `η d₂`, up to the sign `-η`. -/
theorem not_beyond_gbmValue_iff (d : BarrierDirection) {s L b σ t : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hσ : 0 < σ) (ht : 0 < t) (w : ℝ) :
    ¬ d.Beyond L (gbmValue s b σ t w) ↔ -d.eta / √t * w < d.eta * bsd2 s L b σ t := by
  have hd : 0 < σ * √t := mul_pos hσ (Real.sqrt_pos.2 ht)
  have hlog : Real.log (L / s) = -Real.log (s / L) := by rw [← Real.log_inv, inv_div]
  rw [gbmValue, beyond_mul_exp_iff d hs hL, not_le, bsd2_eq hσ ht, hlog, ← sub_pos,
    ← sub_pos (b := -d.eta / √t * w)]
  have : d.eta * ((Real.log (s / L) + (b - σ ^ 2 / 2) * t) / (σ * √t)) - -d.eta / √t * w =
      (d.eta * ((b - σ ^ 2 / 2) * t + σ * w) - d.eta * -Real.log (s / L)) / (σ * √t) := by
    field_simp
    ring
  rw [this, div_pos_iff_of_pos_right hd]

omit [IsProbabilityMeasure Q] in
/-- The standardised value `∓W_t/√t` of a Brownian motion is standard normal. -/
theorem hasLaw_neg_eta_div_sqrt_mul (hB : IsPreBrownianReal W Q) (d : BarrierDirection) {t : ℝ≥0}
    (ht : 0 < t) : HasLaw (fun ω ↦ -d.eta / √t * W t ω) (gaussianReal 0 1) Q := by
  have h := gaussianReal_const_mul (hB.hasLaw_eval t) (-d.eta / √(t : ℝ))
  convert h using 1
  have h0 : (0 : ℝ) < t := ht
  rw [mul_zero]
  congr 1
  ext
  push_cast
  rw [div_pow, Real.sq_sqrt h0.le]
  cases d <;> simp [BarrierDirection.eta, h0.ne']

omit [IsProbabilityMeasure Q] in
/-- **The law of the geometric Brownian motion at one date**: it ends strictly on the live side of
`K` with probability `Φ(η d₂)`. -/
theorem measureReal_gbm_not_beyond (hB : IsPreBrownianReal W Q) (c : BarrierDirection)
    {s K b σ : ℝ} (hs : 0 < s) (hK : 0 < K) (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) :
    Q.real {ω | ¬ c.Beyond K (gbmValue s b σ T (W T ω))} = Phi (c.eta * bsd2 s K b σ T) := by
  have hU := hasLaw_neg_eta_div_sqrt_mul hB c hT
  simp only [not_beyond_gbmValue_iff c hs hK hσ (NNReal.coe_pos.2 hT)]
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  calc Q.real {ω | -c.eta / √T * W T ω < c.eta * bsd2 s K b σ T}
      = (gaussianReal 0 1).real (Set.Iio (c.eta * bsd2 s K b σ T)) := by
        rw [← hU.map_eq, map_measureReal_apply_of_aemeasurable hU.aemeasurable measurableSet_Iio]
        rfl
    _ = Phi (c.eta * bsd2 s K b σ T) :=
        (measureReal_congr Iio_ae_eq_Iic).trans (cdf_eq_real _ _).symm

omit [IsProbabilityMeasure Q] in
/-- **The law of the geometric Brownian motion at two dates**: for `0 < t ≤ T` it is strictly on the
live side of `L` (in the direction `d`) at `t` and strictly on the live side of `K` (in the
direction `c`) at `T` with probability `N₂(η_c d₂(K, T), η_d d₂(L, t); η_c η_d √(t/T))`. -/
theorem measureReal_gbm_not_beyond_inter (hB : IsPreBrownianReal W Q) (c d : BarrierDirection)
    {s K L b σ : ℝ} (hs : 0 < s) (hK : 0 < K) (hL : 0 < L) (hσ : 0 < σ) {t T : ℝ≥0} (ht : 0 < t)
    (htT : t ≤ T) :
    Q.real {ω | ¬ d.Beyond L (gbmValue s b σ t (W t ω)) ∧
        ¬ c.Beyond K (gbmValue s b σ T (W T ω))} =
      bivariateNormalCDF (c.eta * bsd2 s K b σ T) (d.eta * bsd2 s L b σ t)
        (c.eta * d.eta * √(t / T)) := by
  have h0 : (0 : ℝ) < t := ht
  have h1 : (0 : ℝ) < T := ht.trans_le htT
  have hU := hasLaw_neg_eta_div_sqrt_mul hB c (ht.trans_le htT)
  have hV := hasLaw_neg_eta_div_sqrt_mul hB d ht
  have hUV : HasGaussianLaw (fun ω ↦ (-c.eta / √T * W T ω, -d.eta / √t * W t ω)) Q := by
    have h := (hB.isGaussianProcess.hasGaussianLaw_prodMk (s := T) (t := t)).map_fun
      (((-c.eta / √T) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-d.eta / √t) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    simpa using h
  have hcov : cov[fun ω ↦ -c.eta / √T * W T ω, fun ω ↦ -d.eta / √t * W t ω; Q] =
      c.eta * d.eta * √(t / T) := by
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval, min_eq_right htT,
      Real.sqrt_div h0.le]
    nth_rewrite 2 [← Real.mul_self_sqrt h0.le]
    field_simp
  have hlaw := hasLaw_bivariateNormalLaw_of_gaussianPair hUV hU hV hcov
  simp only [not_beyond_gbmValue_iff c hs hK hσ h1, not_beyond_gbmValue_iff d hs hL hσ h0]
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hne {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) Q) (a : ℝ) : ∀ᵐ ω ∂Q, X ω ≠ a := by
    refine ae_of_ae_map hX.aemeasurable (p := (· ≠ a)) ?_
    rw [hX.map_eq]
    exact Measure.ae_ne _ a
  rw [bivariateNormalCDF_eq_law, ← hlaw.map_eq, map_measureReal_apply_of_aemeasurable
    hlaw.aemeasurable (measurableSet_Iic.prod measurableSet_Iic)]
  refine measureReal_congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hne hU (c.eta * bsd2 s K b σ T), hne hV (d.eta * bsd2 s L b σ t)] with ω h2 h3
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, lt_iff_le_and_ne]
  tauto

/-- **The probability of surviving a barrier and ending in the money**, in closed form. The barrier
`H` is monitored on `[0, t]` in the direction `d`; the claim is exercised when `S_T` is strictly on
the live side of `K` in the direction `c`. The first term ignores the barrier except at `t`, the
second is the same for the image spot `H²/S`. It is that probability for `0 < t ≤ T` and a barrier
at or beyond the spot (`measureReal_gbm_survival`). At `t = 0` it divides by `√0`, and for `T < t`
the correlation is outside `[−1, 1]`: junk values. -/
noncomputable def barrierSurvival (c d : BarrierDirection) (S K H b σ t T : ℝ) : ℝ :=
  bivariateNormalCDF (c.eta * bsd2 S K b σ T) (d.eta * bsd2 S H b σ t) (c.eta * d.eta * √(t / T)) -
    barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) *
      bivariateNormalCDF (c.eta * bsd2 (H ^ 2 / S) K b σ T) (d.eta * bsd2 (H ^ 2 / S) H b σ t)
        (c.eta * d.eta * √(t / T))

/-- The two sides of the strike together give the probability that the barrier is not reached. -/
theorem barrierSurvival_down_add_up (d : BarrierDirection) (S K H b σ : ℝ) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) :
    barrierSurvival .down d S K H b σ t T + barrierSurvival .up d S K H b σ t T =
      Phi (d.eta * bsd2 S H b σ t) - barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) *
        Phi (d.eta * bsd2 (H ^ 2 / S) H b σ t) := by
  have hρ : √(t / T) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (div_nonneg ht (ht.trans htT))]
    exact div_le_one_of_le₀ htT (ht.trans htT)
  have hr : (d.eta * √(t / T)) ^ 2 ≤ 1 := by rcases d.eta_eq with h | h <;> simpa [h] using hρ
  have h (x y : ℝ) : bivariateNormalCDF x y (d.eta * √(t / T)) +
      bivariateNormalCDF (-x) y (-(d.eta * √(t / T))) = Phi y := by
    have hr' : (-(d.eta * √(t / T))) ^ 2 ≤ 1 := by rwa [neg_sq]
    rw [bivariateNormalCDF_comm x y hr, bivariateNormalCDF_comm (-x) y hr',
      bivariateNormalCDF_flip_snd y x hr]
  simp only [barrierSurvival, BarrierDirection.eta_down, BarrierDirection.eta_up, one_mul,
    neg_mul]
  rw [← h (bsd2 S K b σ T) (d.eta * bsd2 S H b σ t),
    ← h (bsd2 (H ^ 2 / S) K b σ T) (d.eta * bsd2 (H ^ 2 / S) H b σ t)]
  ring

/-- **The joint law of the running extremum and the terminal value.** For a barrier `H` at or beyond
the spot in the direction `d`, monitored on `[0, t]` with `0 < t ≤ T`, and any strike `K > 0`,
`barrierSurvival` is the probability that the barrier is not reached and that `S_T` is strictly on
the live side of `K` in the direction `c`. For `d = down` the first event is `H < S_s` for all
`s ≤ t`, which on a continuous path is `H < min_{s ≤ t} S_s`; for `d = up` it is `S_s < H` for all
`s ≤ t`. -/
theorem measureReal_gbm_survival (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (c d : BarrierDirection) {S K H b σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ)
    (hHS : d.Beyond S H) {t T : ℝ≥0} (ht : 0 < t) (htT : t ≤ T) :
    Q.real {ω | (¬ ∃ s ≤ t, d.Beyond H (gbmValue S b σ s (W s ω))) ∧
        ¬ c.Beyond K (gbmValue S b σ T (W T ω))} = barrierSurvival c d S K H b σ t T := by
  have hX (s : ℝ) := measurable_gbmValue_comp hW s b σ T
  have hC : MeasurableSet {x | ¬ c.Beyond K x} := (c.isClosed_beyond K).measurableSet.compl
  have hg : Measurable ({x | ¬ c.Beyond K x}.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hC
  have hi (s : ℝ) : Integrable
      (fun ω ↦ {x | ¬ c.Beyond K x}.indicator (1 : ℝ → ℝ) (gbmValue s b σ T (W T ω))) Q :=
    (integrable_const (1 : ℝ)).indicator (hX s hC)
  have hE (s : ℝ) (E : Set Ω) :
      ∫ ω in E, {x | ¬ c.Beyond K x}.indicator (1 : ℝ → ℝ) (gbmValue s b σ T (W T ω)) ∂Q =
        Q.real {ω | ω ∈ E ∧ ¬ c.Beyond K (gbmValue s b σ T (W T ω))} := by
    refine (setIntegral_indicator (f := fun _ ↦ (1 : ℝ)) (hX s hC)).trans ?_
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    rfl
  have h := setIntegral_gbm_not_touched hB hW d (b := b) hS hH hσ.ne' hHS htT hg (hi _) (hi _)
  simp only [hE] at h
  rw [barrierSurvival, ← measureReal_gbm_not_beyond_inter hB.toIsPreBrownianReal c d hS hK hH hσ ht
    htT, ← measureReal_gbm_not_beyond_inter hB.toIsPreBrownianReal c d (by positivity) hK hH hσ ht
    htT]
  exact h

/-! ### Powers of the asset: the change of measure -/

omit mΩ in
/-- Under the Girsanov measure of the constant `-(nσ)` the asset is the geometric Brownian motion of
the driver with the carry `b + nσ²`, up to the horizon. -/
theorem gbmValue_eq_girsanovDriver (W : ℝ≥0 → Ω → ℝ) (S b σ : ℝ) (n : ℕ) {s T : ℝ≥0} (hs : s ≤ T)
    (ω : Ω) : gbmValue S b σ s (W s ω) =
      gbmValue S (b + n * σ ^ 2) σ s (girsanovDriver W (-(n * σ)) T s ω) := by
  simp only [gbmValue, girsanovDriver, min_eq_left hs]
  congr 2
  ring

/-- **A power of the asset as a change of measure.** On every event the integral of `S_T ^ n` is
`𝔼[S_T ^ n] = S ^ n · e^{(nb + n(n−1)σ²/2)T}` times the probability of the event under the Girsanov
measure of the constant `-(nσ)`. For `n = 1` this is the share measure. -/
theorem setIntegral_gbm_pow (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (S b σ : ℝ) (n : ℕ) (T : ℝ≥0) (A : Set Ω) :
    ∫ ω in A, gbmValue S b σ T (W T ω) ^ n ∂Q =
      S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        (constGirsanovMeasure hB hW (-(n * σ)) T).real A := by
  have hf (ω : Ω) : gbmValue S b σ T (W T ω) ^ n =
      S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        Real.exp (- -(n * σ) * W T ω - (-(n * σ)) ^ 2 * (T : ℝ) / 2) := by
    rw [gbmValue, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hm : Measurable fun ω ↦ Real.exp (- -(n * σ) * W T ω - (-(n * σ)) ^ 2 * (T : ℝ) / 2) :=
    (((hW T).const_mul _).sub_const _).exp
  simp only [hf]
  rw [integral_const_mul, constGirsanovMeasure_eq_withDensity_wald hB hW, measureReal_def,
    withDensity_apply', integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      hm.aestronglyMeasurable]

/-- The truncated moment of the asset without a barrier. -/
theorem setIntegral_gbm_pow_not_beyond (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (c : BarrierDirection) {S K b σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (n : ℕ) {T : ℝ≥0}
    (hT : 0 < T) :
    ∫ ω in {ω | ¬ c.Beyond K (gbmValue S b σ T (W T ω))}, gbmValue S b σ T (W T ω) ^ n ∂Q =
      S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        Phi (c.eta * bsd2 S K (b + n * σ ^ 2) σ T) := by
  have := constGirsanovMeasure_isProbabilityMeasure hB hW (-(n * σ)) T
  rw [setIntegral_gbm_pow hB hW]
  simp only [gbmValue_eq_girsanovDriver W S b σ n le_rfl]
  rw [measureReal_gbm_not_beyond (isPreBrownianReal_girsanovDriver hB hW _ T) c hS hK hσ hT]

/-- **The truncated moment of the asset on survival.** The integral of `S_T ^ n` on the event that
the barrier is not reached by `t` and `S_T` is strictly on the live side of `K` is
`𝔼[S_T ^ n]` times `barrierSurvival` at the carry `b + nσ²`. -/
theorem setIntegral_gbm_pow_survival (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (c d : BarrierDirection) {S K H b σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ)
    (hHS : d.Beyond S H) (n : ℕ) {t T : ℝ≥0} (ht : 0 < t) (htT : t ≤ T) :
    ∫ ω in {ω | (¬ ∃ s ≤ t, d.Beyond H (gbmValue S b σ s (W s ω))) ∧
        ¬ c.Beyond K (gbmValue S b σ T (W T ω))}, gbmValue S b σ T (W T ω) ^ n ∂Q =
      S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        barrierSurvival c d S K H (b + n * σ ^ 2) σ t T := by
  have := constGirsanovMeasure_isProbabilityMeasure hB.toIsPreBrownianReal hW (-(n * σ)) T
  rw [setIntegral_gbm_pow hB.toIsPreBrownianReal hW, ← measureReal_gbm_survival
    (isBrownianReal_girsanovDriver hB hW (-(n * σ)) T) (measurable_girsanovDriver hW _ T) c d hS hK
    hH hσ hHS ht htT]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, gbmValue_eq_girsanovDriver W S b σ n (le_refl T)]
  refine and_congr_left' (not_congr (exists_congr fun s ↦ and_congr_right fun hs ↦ ?_))
  rw [gbmValue_eq_girsanovDriver W S b σ n (hs.trans htT)]

/-! ### Digital payoffs with a barrier -/

omit [IsProbabilityMeasure Q] in
/-- The digital payoff of the asset at a date is integrable. -/
theorem integrable_digitalPayoff_gbm (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (S b σ : ℝ) (isCall : Bool) (n : ℕ) (K : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ digitalPayoff isCall n K (gbmValue S b σ T (W T ω))) Q := by
  have hX := measurable_gbmValue_comp hW S b σ T
  rw [digitalPayoff_eq_indicator]
  exact (integrable_gbm_pow hB S b σ n T).indicator
    (hX ((exerciseSide isCall).isClosed_beyond K).measurableSet.compl)

/-- The integral of the digital payoff without a barrier. -/
theorem integral_digitalPayoff_gbm (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    {S K b σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (isCall : Bool) (n : ℕ) {T : ℝ≥0}
    (hT : 0 < T) :
    ∫ ω, digitalPayoff isCall n K (gbmValue S b σ T (W T ω)) ∂Q =
      S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        Phi ((exerciseSide isCall).eta * bsd2 S K (b + n * σ ^ 2) σ T) := by
  have hX := measurable_gbmValue_comp hW S b σ T
  rw [← setIntegral_gbm_pow_not_beyond hB hW _ hS hK hσ n hT, digitalPayoff_eq_indicator]
  exact integral_indicator (hX ((exerciseSide isCall).isClosed_beyond K).measurableSet.compl)

/-- The integral of the digital payoff on the event that the barrier is not reached by `t`. -/
theorem setIntegral_digitalPayoff_gbm (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S K H b σ : ℝ} (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ)
    (hHS : d.Beyond S H) (isCall : Bool) (n : ℕ) {t T : ℝ≥0} (ht : 0 < t) (htT : t ≤ T) :
    ∫ ω in {ω | ¬ ∃ s ≤ t, d.Beyond H (gbmValue S b σ s (W s ω))},
        digitalPayoff isCall n K (gbmValue S b σ T (W T ω)) ∂Q =
      S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        barrierSurvival (exerciseSide isCall) d S K H (b + n * σ ^ 2) σ t T := by
  have hX := measurable_gbmValue_comp hW S b σ T
  rw [← setIntegral_gbm_pow_survival hB hW _ d hS hK hH hσ hHS n ht htT, digitalPayoff_eq_indicator]
  exact setIntegral_indicator (hX ((exerciseSide isCall).isClosed_beyond K).measurableSet.compl)

/-! ### Values of barrier claims -/

omit [IsProbabilityMeasure Q] in
/-- **The value of a barrier claim** on the Black–Scholes asset with carry `b`, discounted at the
rate `r`: the discounted integral of the payoff over the scenarios on which the claim is alive. -/
theorem value_barrierClaim (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t)) (S b r σ : ℝ)
    (c : BarrierClaim) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W) c =
      Real.exp (-r * c.maturity) *
        ∫ ω in {ω | scenarioAt (pathAssets S b σ W) ω ∈ c.alive},
          c.payoff (fun _ ↦ gbmValue S b σ c.maturity (W c.maturity ω)) ∂Q := by
  have ht : NullMeasurableSet {ω | scenarioAt (pathAssets S b σ W) ω ∈ c.touched} Q :=
    nullMeasurableSet_gbm_touched hB hW c.direction S c.barrier b σ c.window
  have ha : NullMeasurableSet {ω | scenarioAt (pathAssets S b σ W) ω ∈ c.alive} Q := by
    unfold BarrierClaim.alive
    split
    · exact ht
    · exact ht.compl
  simp only [HasCashflows.value, HasCashflows.valueOf, BarrierClaim.pathPV_eq]
  rw [integral_const_mul, ← integral_indicator₀ ha]
  rfl

omit [IsProbabilityMeasure Q] in
/-- The value of a claim on the terminal price, without a barrier. -/
theorem value_onAsset_gbm (S b r σ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (T : ℝ≥0) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (TerminalClaim.onAsset () T g hg) =
      Real.exp (-r * T) * ∫ ω, g (gbmValue S b σ T (W T ω)) ∂Q := by
  simp only [HasCashflows.value, HasCashflows.valueOf, TerminalClaim.pathPV_eq]
  exact integral_const_mul _ _

omit [IsProbabilityMeasure Q] in
/-- **In–out parity of the values.** If the payoff is integrable, the knock-in and the knock-out
with the same terms are together worth the terminal claim. -/
theorem value_knockIn_add_knockOut (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (S b r σ : ℝ) (c : BarrierClaim)
    (hi : Integrable (fun ω ↦ c.payoff fun _ ↦ gbmValue S b σ c.maturity (W c.maturity ω)) Q) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        { c with effect := .knockIn } +
      HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        { c with effect := .knockOut } =
      HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        c.toTerminalClaim := by
  rw [value_barrierClaim hB hW, value_barrierClaim hB hW, ← mul_add]
  simp only [HasCashflows.value, HasCashflows.valueOf, TerminalClaim.pathPV_eq]
  rw [integral_const_mul]
  exact congrArg _ (integral_add_compl₀
    (nullMeasurableSet_gbm_touched hB hW c.direction S c.barrier b σ c.window) hi)

/-- **The image formula for any payoff.** With the barrier `H` at or beyond the spot and monitored
on `[0, t₁]`, `t₁ ≤ T`, and `g (S_T)` integrable from the spots `S` and `H²/S`, the knock-out that
pays `g (S_T)` is worth the payoff on the event that `S_{t₁}` is strictly on the live side of `H`,
less `(H/S)^{2μ}` times that quantity for the asset started at `H²/S`. The knock-in is the terminal
claim less this (`value_knockIn_add_knockOut`). -/
theorem value_onAsset_knockOut_eq_image (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S H b σ : ℝ} (r : ℝ) (hS : 0 < S) (hH : 0 < H) (hσ : σ ≠ 0)
    (hHS : d.Beyond S H) {t₁ T : ℝ≥0} (htT : t₁ ≤ T) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun ω ↦ g (gbmValue S b σ T (W T ω))) Q)
    (hi' : Integrable (fun ω ↦ g (gbmValue (H ^ 2 / S) b σ T (W T ω))) Q) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (.onAsset d .knockOut H g hg htT : BarrierClaim) =
      Real.exp (-r * T) *
        (∫ ω in {ω | ¬ d.Beyond H (gbmValue S b σ t₁ (W t₁ ω))}, g (gbmValue S b σ T (W T ω)) ∂Q -
          barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) *
            ∫ ω in {ω | ¬ d.Beyond H (gbmValue (H ^ 2 / S) b σ t₁ (W t₁ ω))},
              g (gbmValue (H ^ 2 / S) b σ T (W T ω)) ∂Q) := by
  rw [value_barrierClaim hB hW, ← setIntegral_gbm_not_touched hB hW d hS hH hσ hHS htT hg hi hi']
  rfl

/-- **The no-touch claim** pays one unit at `T` if the barrier `H` is not reached on `[0, t₁]`, for
`0 < t₁ ≤ T`. With the barrier at or beyond the spot, in either direction, it is worth
`e^{−rT} (Φ(η d₂(S, H)) − (H/S)^{2μ} Φ(η d₂(H²/S, H)))` with `d₂` at time `t₁`. -/
theorem value_noTouch (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t)) (d : BarrierDirection)
    {S H b σ : ℝ} (r : ℝ) (hS : 0 < S) (hH : 0 < H) (hσ : 0 < σ) (hHS : d.Beyond S H) {t₁ T : ℝ≥0}
    (ht : 0 < t₁) (htT : t₁ ≤ T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (.onAsset d .knockOut H (fun _ ↦ 1) measurable_const htT : BarrierClaim) =
      Real.exp (-r * T) * (Phi (d.eta * bsd2 S H b σ t₁) -
        barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) *
          Phi (d.eta * bsd2 (H ^ 2 / S) H b σ t₁)) := by
  have h (s : ℝ) (hs : 0 < s) :
      ∫ _ω in {ω | ¬ d.Beyond H (gbmValue s b σ t₁ (W t₁ ω))}, (1 : ℝ) ∂Q =
        Phi (d.eta * bsd2 s H b σ t₁) := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      measureReal_gbm_not_beyond hB.toIsPreBrownianReal d hs hH hσ ht]
  refine (value_onAsset_knockOut_eq_image hB hW d r hS hH hσ.ne' hHS htT measurable_const
    (integrable_const _) (integrable_const _)).trans ?_
  simp only [h S hS, h (H ^ 2 / S) (by positivity)]

/-- **The one-touch claim** pays one unit at `T` if the barrier `H` is reached on `[0, t₁]`, for
`0 < t₁ ≤ T`. With the barrier at or beyond the spot, in either direction, it is worth
`e^{−rT} (Φ(−η d₂(S, H)) + (H/S)^{2μ} Φ(η d₂(H²/S, H)))` with `d₂` at time `t₁`: the bond less the
no-touch. -/
theorem value_oneTouch (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S H b σ : ℝ} (r : ℝ) (hS : 0 < S) (hH : 0 < H) (hσ : 0 < σ)
    (hHS : d.Beyond S H) {t₁ T : ℝ≥0} (ht : 0 < t₁) (htT : t₁ ≤ T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (.onAsset d .knockIn H (fun _ ↦ 1) measurable_const htT : BarrierClaim) =
      Real.exp (-r * T) * (Phi (-(d.eta * bsd2 S H b σ t₁)) +
        barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) *
          Phi (d.eta * bsd2 (H ^ 2 / S) H b σ t₁)) := by
  have h : HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (.onAsset d .knockIn H (fun _ ↦ 1) measurable_const htT : BarrierClaim) +
      HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (.onAsset d .knockOut H (fun _ ↦ 1) measurable_const htT : BarrierClaim) = _ :=
    (value_knockIn_add_knockOut hB hW S b r σ
      (.onAsset d .knockOut H (fun _ ↦ 1) measurable_const htT) (integrable_const _)).trans
      (value_onAsset_gbm S b r σ measurable_const T)
  rw [value_noTouch hB hW d r hS hH hσ hHS ht htT, integral_const, probReal_univ, one_smul] at h
  rw [Phi_neg]
  linear_combination h

omit [IsProbabilityMeasure Q] in
/-- **A spot at or beyond the barrier.** The barrier is reached at the start, so the knock-in is the
terminal claim and the knock-out is worthless, for any payoff and any driver that starts at `0`. -/
theorem value_barrierClaim_of_beyond (hW0 : ∀ᵐ ω ∂Q, W 0 ω = 0) {S : ℝ} (b r σ : ℝ)
    (c : BarrierClaim) (h : c.direction.Beyond c.barrier S) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W) c =
      match c.effect with
      | .knockIn =>
        HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W) c.toTerminalClaim
      | .knockOut => 0 := by
  have ht : ∀ᵐ ω ∂Q, scenarioAt (pathAssets S b σ W) ω ∈ c.touched := by
    filter_upwards [hW0] with ω hω
    exact ⟨0, zero_le, by simpa [scenarioAt, pathAssets, hω] using h⟩
  unfold HasCashflows.value HasCashflows.valueOf
  split
  next he =>
    refine integral_congr_ae (ht.mono fun ω hω ↦ ?_)
    simp only [BarrierClaim.pathPV_eq, TerminalClaim.pathPV_eq, BarrierClaim.alive, he]
    rw [Set.indicator_of_mem hω]
  next he =>
    refine integral_eq_zero_of_ae (ht.mono fun ω hω ↦ ?_)
    simp only [BarrierClaim.pathPV_eq, BarrierClaim.alive, he]
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω), mul_zero, Pi.zero_apply]

/-- **The binary barrier knock-out** is worth `e^{−rT} 𝔼[S_T ^ n]` times `barrierSurvival` at the
carry `b + nσ²`, with the barrier monitored over the whole life. The barrier lies at or beyond the
spot. -/
theorem value_binaryBarrier_knockOut (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S K H b σ : ℝ} (r : ℝ) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H)
    (hσ : 0 < σ) (hHS : d.Beyond S H) (isCall : Bool) (n : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (binaryBarrier d .knockOut isCall n K H T) =
      Real.exp (-r * T) * (S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        barrierSurvival (exerciseSide isCall) d S K H (b + n * σ ^ 2) σ T T) := by
  rw [value_barrierClaim hB hW, ← setIntegral_digitalPayoff_gbm hB hW d hS hK hH hσ hHS isCall n hT
    le_rfl]
  rfl

/-- **The binary barrier knock-in** is worth the digital option less the knock-out. -/
theorem value_binaryBarrier_knockIn (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S K H b σ : ℝ} (r : ℝ) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H)
    (hσ : 0 < σ) (hHS : d.Beyond S H) (isCall : Bool) (n : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (binaryBarrier d .knockIn isCall n K H T) =
      Real.exp (-r * T) * (S ^ n * Real.exp ((n * b + n * (n - 1) / 2 * σ ^ 2) * T) *
        (Phi ((exerciseSide isCall).eta * bsd2 S K (b + n * σ ^ 2) σ T) -
          barrierSurvival (exerciseSide isCall) d S K H (b + n * σ ^ 2) σ T T)) := by
  have h : HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (binaryBarrier d .knockIn isCall n K H T) +
      HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (binaryBarrier d .knockOut isCall n K H T) = _ :=
    (value_knockIn_add_knockOut hB hW S b r σ (binaryBarrier d .knockOut isCall n K H T)
      (integrable_digitalPayoff_gbm hB.toIsPreBrownianReal hW S b σ isCall n K T)).trans
      (value_onAsset_gbm S b r σ (by fun_prop) T)
  rw [integral_digitalPayoff_gbm hB.toIsPreBrownianReal hW hS hK hσ isCall n hT] at h
  rw [mul_sub, mul_sub, ← value_binaryBarrier_knockOut hB hW d r hS hK hH hσ hHS isCall n hT]
  exact eq_sub_of_add_eq h

omit [IsProbabilityMeasure Q] in
/-- The payoff of a call or put on the asset at a date is integrable. -/
theorem integrable_max_eta_mul_sub_gbm (hB : IsPreBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (S b σ : ℝ) (isCall : Bool) (K : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ max ((exerciseSide isCall).eta * (gbmValue S b σ T (W T ω) - K)) 0) Q := by
  have hd (n : ℕ) := integrable_digitalPayoff_gbm hB hW S b σ isCall n K T
  simp only [max_eta_mul_sub_zero_eq_digitalPayoff]
  exact ((hd 1).sub' ((hd 0).const_mul K)).const_mul _

/-- **The barrier option, knock-out.** With the barrier monitored on `[0, t₁]`, `0 < t₁ ≤ T`, the
call is worth `S e^{(b−r)T}` times `barrierSurvival` at the carry `b + σ²` less `K e^{−rT}` times
`barrierSurvival` at the carry `b`. The put has the opposite sign and its own side of the strike.
The barrier lies at or beyond the spot. -/
theorem value_barrierOption_knockOut (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S K H b σ : ℝ} (r : ℝ) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H)
    (hσ : 0 < σ) (hHS : d.Beyond S H) (isCall : Bool) {t₁ T : ℝ≥0} (ht : 0 < t₁) (htT : t₁ ≤ T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockOut isCall K H htT) =
      (exerciseSide isCall).eta *
        (S * Real.exp ((b - r) * T) *
            barrierSurvival (exerciseSide isCall) d S K H (b + σ ^ 2) σ t₁ T -
          K * Real.exp (-r * T) * barrierSurvival (exerciseSide isCall) d S K H b σ t₁ T) := by
  have hi (n : ℕ) := (integrable_digitalPayoff_gbm (Q := Q) hB.toIsPreBrownianReal hW S b σ isCall
    n K T).integrableOn (s := {ω | ¬ ∃ s ≤ t₁, d.Beyond H (gbmValue S b σ s (W s ω))})
  have h : ∫ ω in {ω | ¬ ∃ s ≤ t₁, d.Beyond H (gbmValue S b σ s (W s ω))},
      max ((exerciseSide isCall).eta * (gbmValue S b σ T (W T ω) - K)) 0 ∂Q =
        (exerciseSide isCall).eta * (S * Real.exp (b * T) *
            barrierSurvival (exerciseSide isCall) d S K H (b + σ ^ 2) σ t₁ T -
          K * barrierSurvival (exerciseSide isCall) d S K H b σ t₁ T) := by
    simp only [max_eta_mul_sub_zero_eq_digitalPayoff]
    rw [integral_const_mul, integral_sub (hi 1) ((hi 0).const_mul K), integral_const_mul,
      setIntegral_digitalPayoff_gbm hB hW d hS hK hH hσ hHS isCall 1 ht htT,
      setIntegral_digitalPayoff_gbm hB hW d hS hK hH hσ hHS isCall 0 ht htT]
    simp
  rw [value_barrierClaim hB hW]
  refine (congrArg _ h).trans ?_
  change Real.exp (-r * T) * _ = _
  rw [exp_carry_sub_rate_mul]
  ring

/-- **Put–call parity with a barrier.** The knock-out call less the knock-out put with the same
terms is the forward contract that pays `S_T − K` unless the barrier is reached during `[0, t₁]`:
the two probabilities are those of not reaching the barrier, at the carries `b + σ²` and `b`. -/
theorem value_barrierOption_knockOut_call_sub_put (hB : IsBrownianReal W Q)
    (hW : ∀ t, Measurable (W t)) (d : BarrierDirection) {S K H b σ : ℝ} (r : ℝ) (hS : 0 < S)
    (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ) (hHS : d.Beyond S H) {t₁ T : ℝ≥0} (ht : 0 < t₁)
    (htT : t₁ ≤ T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockOut true K H htT) -
      HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockOut false K H htT) =
      S * Real.exp ((b - r) * T) * (Phi (d.eta * bsd2 S H (b + σ ^ 2) σ t₁) -
          barrierReflection S H ((b + σ ^ 2 - σ ^ 2 / 2) / σ ^ 2) *
            Phi (d.eta * bsd2 (H ^ 2 / S) H (b + σ ^ 2) σ t₁)) -
        K * Real.exp (-r * T) * (Phi (d.eta * bsd2 S H b σ t₁) -
          barrierReflection S H ((b - σ ^ 2 / 2) / σ ^ 2) *
            Phi (d.eta * bsd2 (H ^ 2 / S) H b σ t₁)) := by
  rw [value_barrierOption_knockOut hB hW d r hS hK hH hσ hHS true ht htT,
    value_barrierOption_knockOut hB hW d r hS hK hH hσ hHS false ht htT,
    ← barrierSurvival_down_add_up d S K H (b + σ ^ 2) σ t₁.coe_nonneg (NNReal.coe_le_coe.2 htT),
    ← barrierSurvival_down_add_up d S K H b σ t₁.coe_nonneg (NNReal.coe_le_coe.2 htT)]
  simp only [exerciseSide, Bool.cond_true, Bool.cond_false, BarrierDirection.eta_down,
    BarrierDirection.eta_up]
  ring

/-- **The barrier option, knock-in**: the Black–Scholes option with carry `b` less the
knock-out. -/
theorem value_barrierOption_knockIn (hB : IsBrownianReal W Q) (hW : ∀ t, Measurable (W t))
    (d : BarrierDirection) {S K H b σ : ℝ} (r : ℝ) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H)
    (hσ : 0 < σ) (hHS : d.Beyond S H) (isCall : Bool) {t₁ T : ℝ≥0} (ht : 0 < t₁) (htT : t₁ ≤ T) :
    HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockIn isCall K H htT) =
      (exerciseSide isCall).eta *
        (S * Real.exp ((b - r) * T) * (Phi ((exerciseSide isCall).eta * bsd1 S K b σ T) -
            barrierSurvival (exerciseSide isCall) d S K H (b + σ ^ 2) σ t₁ T) -
          K * Real.exp (-r * T) * (Phi ((exerciseSide isCall).eta * bsd2 S K b σ T) -
            barrierSurvival (exerciseSide isCall) d S K H b σ t₁ T)) := by
  have hT := ht.trans_le htT
  have hd (n : ℕ) := integrable_digitalPayoff_gbm (Q := Q) hB.toIsPreBrownianReal hW S b σ isCall n
    K T
  have h : HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockIn isCall K H htT) +
      HasCashflows.value Q (fun t _ ↦ Real.exp (-r * t)) (pathAssets S b σ W)
        (barrierOption d .knockOut isCall K H htT) = _ :=
    (value_knockIn_add_knockOut hB hW S b r σ (barrierOption d .knockOut isCall K H htT)
      (integrable_max_eta_mul_sub_gbm hB.toIsPreBrownianReal hW S b σ isCall K T)).trans
      (value_onAsset_gbm S b r σ (by fun_prop) T)
  have h3 : ∫ ω, max ((exerciseSide isCall).eta * (gbmValue S b σ T (W T ω) - K)) 0 ∂Q =
      (exerciseSide isCall).eta *
        (S * Real.exp (b * T) * Phi ((exerciseSide isCall).eta * bsd1 S K b σ T) -
          K * Phi ((exerciseSide isCall).eta * bsd2 S K b σ T)) := by
    simp only [max_eta_mul_sub_zero_eq_digitalPayoff]
    rw [integral_const_mul, integral_sub (hd 1) ((hd 0).const_mul K), integral_const_mul,
      integral_digitalPayoff_gbm hB.toIsPreBrownianReal hW hS hK hσ isCall 1 hT,
      integral_digitalPayoff_gbm hB.toIsPreBrownianReal hW hS hK hσ isCall 0 hT]
    simp [bsd2_add_sq S K b hσ (NNReal.coe_pos.2 hT)]
  rw [h3, value_barrierOption_knockOut hB hW d r hS hK hH hσ hHS isCall ht htT,
    exp_carry_sub_rate_mul] at h
  rw [exp_carry_sub_rate_mul]
  linear_combination h

/-! ### Prices in the Black–Scholes market -/

section Market

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {S m r σ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- **A dividend yield lowers the drift.** The market trades the asset with its dividends
reinvested. A claim on the price without them, at the yield `q`, is worth the claim on the asset
with the drift `m − q`, under any measure. At `q = 0` the asset is the traded one. -/
theorem price_exDividendClaim {C : Type*} [HasCashflows Unit C] (hWmeas : ∀ t, Measurable (W t))
    (R : Measure Ω) (q : ℝ) (c : C) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q c) =
      HasCashflows.value R (fun t _ ↦ Real.exp (-r * t)) (pathAssets S (m - q) σ W) c := by
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have h : (fun i (t : ℝ≥0) ↦
        Real.exp (-q * t) * scenarioAt (market μ hWmeas S m r σ).asset ω i t) =
      scenarioAt (pathAssets S (m - q) σ W) ω := by
    funext _ t
    simp only [scenarioAt, market, pathAssets]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simp only [deflator_market, ExDividendClaim.pathPV_eq, h]

/-- **A barrier claim priced under the Girsanov measure** is its value on the asset with the
risk-neutral carry `r − q`, driven by the Girsanov driver. The horizon `U` of the measure is at or
beyond the maturity. -/
theorem price_exDividend_barrierClaim_constGirsanovMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hσ : σ ≠ 0) (q : ℝ) (c : BarrierClaim) {U : ℝ≥0}
    (hU : c.maturity ≤ U) :
    (market μ hWmeas S m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) U)
        (ExDividendClaim.mk q c) =
      HasCashflows.value (constGirsanovMeasure hW hWmeas ((m - r) / σ) U)
        (fun t _ ↦ Real.exp (-r * t))
        (pathAssets S (r - q) σ (girsanovDriver W ((m - r) / σ) U)) c := by
  rw [price_exDividendClaim]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  refine c.pathPV_congr _ fun t ht ↦ ?_
  have h := pathAssets_eq_girsanovDriver (W := W) (S_0 := S) (m := m - q) (r := r - q) hσ
    (ht.trans hU) ω
  rwa [sub_sub_sub_cancel_right] at h

/-- **Every pricing measure gives a barrier claim the same price**, with any dividend yield `q`: the
value on the asset with the carry `r − q`. If all paths of `W` are continuous, the present value of
the claim is known at the horizon `U`, where the pricing measures agree. -/
theorem price_exDividend_barrierClaim_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) (hS : 0 < S)
    (hσ : 0 < σ) {U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R)
    (q : ℝ) (c : BarrierClaim) (hU : c.maturity ≤ U) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q c) =
      HasCashflows.value (constGirsanovMeasure hW hWmeas ((m - r) / σ) U)
        (fun t _ ↦ Real.exp (-r * t))
        (pathAssets S (r - q) σ (girsanovDriver W ((m - r) / σ) U)) c := by
  rw [← price_exDividend_barrierClaim_constGirsanovMeasure hW hWmeas hσ.ne' q c hU,
    price_exDividendClaim, price_exDividendClaim]
  have hX (t : ℝ≥0) : Measurable[natFiltration hWmeas t] (pathAssets S (m - q) σ W () t) :=
    ((market μ hWmeas S (m - q) r σ).asset_adapted () t).measurable
  have ht : MeasurableSet[natFiltration hWmeas U]
      {ω | scenarioAt (pathAssets S (m - q) σ W) ω ∈ c.touched} := by
    have h := measurableSet_forall_mem_of_isOpen hX
      (fun ω ↦ by have := hWcont ω; simp only [pathAssets]; fun_prop)
      (c.direction.isClosed_beyond c.barrier).isOpen_compl c.window
    refine (natFiltration hWmeas).mono (c.window_le.trans hU) _ ?_
    convert h.compl using 1
    ext ω
    simp [BarrierClaim.touched, scenarioAt]
  have ha : MeasurableSet[natFiltration hWmeas U]
      {ω | scenarioAt (pathAssets S (m - q) σ W) ω ∈ c.alive} := by
    unfold BarrierClaim.alive
    split
    · exact ht
    · exact ht.compl
  have hp : Measurable[natFiltration hWmeas U]
      fun ω ↦ c.payoff fun i ↦ scenarioAt (pathAssets S (m - q) σ W) ω i c.maturity :=
    c.measurable.comp (@measurable_pi_iff _ _ _ (natFiltration hWmeas U) _ _ |>.2 fun _ ↦
      (hX c.maturity).mono ((natFiltration hWmeas).mono hU) le_rfl)
  have hm : StronglyMeasurable[natFiltration hWmeas U] fun ω ↦
      HasCashflows.pathPV (fun t : ℝ≥0 ↦ Real.exp (-r * t))
        (scenarioAt (pathAssets S (m - q) σ W) ω) c := by
    simp only [BarrierClaim.pathPV_eq]
    exact ((hp.indicator ha).const_mul _).stronglyMeasurable
  exact hm.integral_eq_of_trim_eq
    (trim_eq_of_isPricingMeasure hW hWmeas hWcont hS.ne' hσ.ne' le_rfl hR)

/-- **The knock-out call or put with a barrier monitored on `[0, t₁]`**, under every pricing measure
up to a horizon `U ≥ T`, on an asset with the dividend yield `q`. All paths of `W` are continuous,
`0 < t₁ ≤ T`, the barrier lies at or beyond the spot and the strike is any positive number. -/
theorem price_exDividend_barrierOption_knockOut_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K H : ℝ}
    {t₁ T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R)
    (d : BarrierDirection) (q : ℝ) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ)
    (hHS : d.Beyond S H) (isCall : Bool) (ht : 0 < t₁) (htT : t₁ ≤ T) (hU : T ≤ U) :
    (market μ hWmeas S m r σ).price R
        (ExDividendClaim.mk q (barrierOption d .knockOut isCall K H htT)) =
      (exerciseSide isCall).eta *
        (S * Real.exp (-q * T) *
            barrierSurvival (exerciseSide isCall) d S K H (r - q + σ ^ 2) σ t₁ T -
          K * Real.exp (-r * T) *
            barrierSurvival (exerciseSide isCall) d S K H (r - q) σ t₁ T) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) U
  rw [price_exDividend_barrierClaim_of_isPricingMeasure hW hWmeas hWcont hS hσ hR q _ hU]
  refine (value_barrierOption_knockOut (isBrownianReal_girsanovDriver ⟨hW, .of_forall hWcont⟩ hWmeas
    _ U) (measurable_girsanovDriver hWmeas _ U) d r hS hK hH hσ hHS isCall ht htT).trans ?_
  rw [sub_sub_cancel_left]

/-- **The knock-in call or put with a barrier monitored on `[0, t₁]`**, under the hypotheses of
`price_exDividend_barrierOption_knockOut_of_isPricingMeasure`: the Black–Scholes option with the
dividend yield `q` less the knock-out. -/
theorem price_exDividend_barrierOption_knockIn_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K H : ℝ}
    {t₁ T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R)
    (d : BarrierDirection) (q : ℝ) (hS : 0 < S) (hK : 0 < K) (hH : 0 < H) (hσ : 0 < σ)
    (hHS : d.Beyond S H) (isCall : Bool) (ht : 0 < t₁) (htT : t₁ ≤ T) (hU : T ≤ U) :
    (market μ hWmeas S m r σ).price R
        (ExDividendClaim.mk q (barrierOption d .knockIn isCall K H htT)) =
      (exerciseSide isCall).eta *
        (S * Real.exp (-q * T) * (Phi ((exerciseSide isCall).eta * bsd1 S K (r - q) σ T) -
            barrierSurvival (exerciseSide isCall) d S K H (r - q + σ ^ 2) σ t₁ T) -
          K * Real.exp (-r * T) * (Phi ((exerciseSide isCall).eta * bsd2 S K (r - q) σ T) -
            barrierSurvival (exerciseSide isCall) d S K H (r - q) σ t₁ T)) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) U
  rw [price_exDividend_barrierClaim_of_isPricingMeasure hW hWmeas hWcont hS hσ hR q _ hU]
  refine (value_barrierOption_knockIn (isBrownianReal_girsanovDriver ⟨hW, .of_forall hWcont⟩ hWmeas
    _ U) (measurable_girsanovDriver hWmeas _ U) d r hS hK hH hσ hHS isCall ht htT).trans ?_
  rw [sub_sub_cancel_left]

/-- **The one-touch claim in the market**, one unit at `T` if the barrier `H` is reached on
`[0, t₁]`, under every pricing measure up to a horizon `U ≥ T`, on an asset with the dividend yield
`q`. All paths of `W` are continuous, `0 < t₁ ≤ T`, and the barrier lies at or beyond the spot. -/
theorem price_exDividend_oneTouch_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {H : ℝ}
    {t₁ T U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R)
    (d : BarrierDirection) (q : ℝ) (hS : 0 < S) (hH : 0 < H) (hσ : 0 < σ) (hHS : d.Beyond S H)
    (ht : 0 < t₁) (htT : t₁ ≤ T) (hU : T ≤ U) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q
        (.onAsset d .knockIn H (fun _ ↦ 1) measurable_const htT : BarrierClaim)) =
      Real.exp (-r * T) * (Phi (-(d.eta * bsd2 S H (r - q) σ t₁)) +
        barrierReflection S H ((r - q - σ ^ 2 / 2) / σ ^ 2) *
          Phi (d.eta * bsd2 (H ^ 2 / S) H (r - q) σ t₁)) := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) U
  rw [price_exDividend_barrierClaim_of_isPricingMeasure hW hWmeas hWcont hS hσ hR q _ hU]
  exact value_oneTouch (isBrownianReal_girsanovDriver ⟨hW, .of_forall hWcont⟩ hWmeas _ U)
    (measurable_girsanovDriver hWmeas _ U) d r hS hH hσ hHS ht htT

omit [IsProbabilityMeasure μ] in
/-- **A spot at or beyond the barrier, in the market.** For any payoff, window and dividend yield, a
knock-out is worth `0` under every pricing measure and a knock-in is the terminal claim. The paths
of `W` need not be continuous. -/
theorem price_exDividend_barrierClaim_of_beyond (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {U : ℝ≥0} {R : Measure Ω}
    (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R) (q : ℝ) (c : BarrierClaim)
    (h : c.direction.Beyond c.barrier S) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q c) =
      match c.effect with
      | .knockIn => (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q c.toTerminalClaim)
      | .knockOut => 0 := by
  have hm : MeasurableSet[natFiltration hWmeas U] {ω | ¬ W 0 ω = 0} :=
    (natFiltration hWmeas).mono (zero_le : (0 : ℝ≥0) ≤ U) _
      ((stronglyAdapted_natFiltration hWmeas 0).measurable (measurableSet_singleton 0).compl)
  have h0 : ∀ᵐ ω ∂R, W 0 ω = 0 := by
    rw [ae_iff, ← trim_measurableSet_eq ((natFiltration hWmeas).le U) hm]
    exact hR.ac ((trim_measurableSet_eq ((natFiltration hWmeas).le U) hm).trans
      (ae_iff.1 hW.eval_zero_ae_eq_zero))
  rw [price_exDividendClaim, price_exDividendClaim]
  exact value_barrierClaim_of_beyond h0 _ _ _ c h

/-- **Every pricing measure gives a terminal claim the same price**, with any dividend yield `q`:
the value on the asset with the carry `r − q`. The claim is the one knocked in by a barrier at the
spot. All paths of `W` are continuous. -/
theorem price_exDividend_terminalClaim_of_isPricingMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) (hS : 0 < S)
    (hσ : 0 < σ) {U : ℝ≥0} {R : Measure Ω} (hR : (market μ hWmeas S m r σ).IsPricingMeasure U R)
    (q : ℝ) (c : TerminalClaim Unit) (hU : c.maturity ≤ U) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk q c) =
      HasCashflows.value (constGirsanovMeasure hW hWmeas ((m - r) / σ) U)
        (fun t _ ↦ Real.exp (-r * t))
        (pathAssets S (r - q) σ (girsanovDriver W ((m - r) / σ) U)) c := by
  have := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) U
  let b : BarrierClaim := ⟨c, .down, .knockIn, S, 0, zero_le⟩
  have hb : b.direction.Beyond b.barrier S := le_rfl
  refine (price_exDividend_barrierClaim_of_beyond hW hWmeas hR q b hb).symm.trans
    ((price_exDividend_barrierClaim_of_isPricingMeasure hW hWmeas hWcont hS hσ hR q b hU).trans ?_)
  exact value_barrierClaim_of_beyond
    (isPreBrownianReal_girsanovDriver hW hWmeas _ U).eval_zero_ae_eq_zero _ _ _ b hb

omit [IsProbabilityMeasure μ] in
/-- Without dividends the ex-dividend claim is the claim itself. -/
theorem price_exDividendClaim_zero {C : Type*} [HasCashflows Unit C]
    (hWmeas : ∀ t, Measurable (W t)) (R : Measure Ω) (c : C) :
    (market μ hWmeas S m r σ).price R (ExDividendClaim.mk 0 c) =
      (market μ hWmeas S m r σ).price R c := by
  rw [price_exDividendClaim, sub_zero]
  exact (integral_congr_ae (.of_forall fun ω ↦ by simp only [deflator_market]; rfl)).symm

end Market

end MathFinLib.Contracts.BlackScholes
