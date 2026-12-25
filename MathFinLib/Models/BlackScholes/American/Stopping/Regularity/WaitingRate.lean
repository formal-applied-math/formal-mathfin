/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Optimality.DiscountedSupermartingale
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.InteriorRegularity
public import MathFinLib.Models.BlackScholes.American.Stopping.Classical.SmoothLocalization
public import MathFinLib.Probability.Brownian.BrownianExpMoment

/-!
# The rate at which waiting costs the American put

By dynamic programming the canonical price at remaining time `t` is at least the value of holding
the option for a time `ε` and then being worth the price at remaining time `t - ε`
(`canonicalPrice_putWaiting`). This file finds how much is lost by the wait, to first order in `ε`:

* at most `(k + max (-h) 0) ε`, uniformly in the spot: the interest on the strike, and the growth of
  the stock when the dividend rate is negative;
* `(k - h e^x) ε + o(ε)` at a spot below the exercise boundary, the interest on the strike less the
  dividends on the stock;
* `o(ε)` at a spot above it.

Nothing is needed at the boundary itself. The argument uses the pricing equation above the boundary
and the payoff below it, each in a neighbourhood of the point only; neither smooth fit nor
continuity of the boundary enters. The local step is `tendsto_rate_of_eventuallyEq`: Dynkin's
formula for a compactly supported test function that agrees with the price near the point, and the
fourth moment of Brownian motion for the paths that leave the neighbourhood.

## Main results

* `canonicalPrice_sub_evolution_le`: the uniform bound, for `0 ≤ k` and any `h`.
* `tendsto_rate_of_eventuallyEq`: the generator at the origin from one local test function.
* `canonicalPrice_tendsto_waitingRate`: where the price agrees with a smooth `F` at the present and
  smaller remaining times, the rate is `pricingOperator k h F`.
* `canonicalPrice_tendsto_waitingRate_of_ne`: the rate off the exercise boundary.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

American put, waiting, dynamic programming, infinitesimal generator, Dynkin formula, exercise
region, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

/-! ### The cost of waiting -/

/-- The discounted capped stock `exp(-k τ) (e^{X_τ} ∧ 1)` is worth at most its present value plus
`max (-h) 0 * τ`. -/
private theorem capped_evolution_le {k h τ : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ) (y : ℝ) :
    Real.exp (-k * τ) * brownianHeatFlow (fun z ↦ min (Real.exp z) 1) (2 * τ).toNNReal
      (y + (k - h - 1) * τ) ≤ min (Real.exp y) 1 + max (-h) 0 * τ := by
  set f : ℝ → ℝ := fun z ↦ min (Real.exp z) 1
  set v : ℝ≥0 := (2 * τ).toNNReal
  set m : ℝ := y + (k - h - 1) * τ
  have hv : (v : ℝ) = 2 * τ := Real.coe_toNNReal _ (by positivity)
  have hf0 (z : ℝ) : 0 ≤ f z := le_min (Real.exp_pos z).le zero_le_one
  have hf1 (z : ℝ) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hf0 z)]; exact min_le_right _ _
  have hfc : Continuous f := Real.continuous_exp.min continuous_const
  have h1 : brownianHeatFlow f v m ≤ 1 := (le_abs_self _).trans (brownianHeatFlow_bound hf1 v m)
  have h0 : 0 ≤ brownianHeatFlow f v m := integral_nonneg fun ω ↦ hf0 _
  have hB := isBrownianReal_brownian.toIsPreBrownianReal
  have hexpi : Integrable (fun ω ↦ Real.exp (m + brownian v ω)) gaussianLimit := by
    simpa only [one_mul, Real.exp_add] using
      (integrable_exp_mul_eval hB v 1).const_mul (Real.exp m)
  have he : ∫ ω, Real.exp (m + brownian v ω) ∂gaussianLimit = Real.exp (m + τ) := by
    have h := integral_exp_mul_eval hB v 1
    simp only [one_mul] at h
    simp only [Real.exp_add, integral_const_mul]
    rw [h, hv]
    congr 2
    ring
  have h2 : brownianHeatFlow f v m ≤ Real.exp (m + τ) := by
    rw [← he]
    exact integral_mono ((integrable_const (1 : ℝ)).mono'
      (hfc.measurable.comp (measurable_const.add (measurable_brownian v))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hf1 _)) hexpi fun ω ↦ min_le_left _ _
  set c : ℝ := max (-h) 0 * τ
  have hc : 0 ≤ c := mul_nonneg (le_max_right _ _) hτ
  have hck : -h * τ ≤ c := mul_le_mul_of_nonneg_right (le_max_left _ _) hτ
  have he1 : Real.exp (-k * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set A : ℝ := Real.exp (-k * τ) * brownianHeatFlow f v m
  have hA0 : 0 ≤ A := mul_nonneg (Real.exp_pos _).le h0
  have hA1 : A ≤ 1 := (mul_le_of_le_one_left h0 he1).trans h1
  have hAy : A ≤ Real.exp y * Real.exp c := by
    calc A ≤ Real.exp (-k * τ) * Real.exp (m + τ) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (y + -h * τ) := by rw [← Real.exp_add]; congr 1; simp only [m]; ring
      _ ≤ _ := by rw [← Real.exp_add]; gcongr
  rcases le_total 1 (Real.exp y) with hy | hy
  · rw [min_eq_right hy]; linarith
  · rw [min_eq_left hy]
    have h3 : A * Real.exp (-c) ≤ Real.exp y := by
      calc _ ≤ Real.exp y * Real.exp c * Real.exp (-c) := by gcongr
        _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    nlinarith [Real.add_one_le_exp (-c)]

/-- The discounted capped stock less its largest possible drift, frozen at a time `T`, is a
supermartingale. -/
private theorem cappedStock_supermartingale {k : ℝ} (hk : 0 ≤ k) (h x : ℝ) (T : ℝ≥0) :
    let N : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ Real.exp (-k * t) *
      min (Real.exp (logState brownian (k - h - 1) (Real.sqrt 2) x t ω)) 1 - max (-h) 0 * t
    Supermartingale (fun t ↦ N (min t T)) brownianFiltration gaussianLimit := by
  intro N
  suffices hN : Supermartingale N brownianFiltration gaussianLimit by
    refine ⟨fun t ↦ (hN.stronglyAdapted _).mono (brownianFiltration.mono (min_le_left t T)),
      fun i j hij ↦ ?_, fun t ↦ hN.integrable _⟩
    rcases le_total i T with hi | hi
    · simpa only [min_eq_left hi] using hN.condExp_ae_le (le_min hij hi)
    · simp only [min_eq_right hi, min_eq_right (hi.trans hij)]
      rw [condExp_of_stronglyMeasurable (brownianFiltration.le i)
        ((hN.stronglyAdapted T).mono (brownianFiltration.mono hi)) (hN.integrable T)]
  set L := logState brownian (k - h - 1) (Real.sqrt 2) x
  set f : ℝ → ℝ := fun z ↦ min (Real.exp z) 1
  have hfc : Continuous f := Real.continuous_exp.min continuous_const
  have hf1 (z : ℝ) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_min (Real.exp_pos z).le zero_le_one)]; exact min_le_right _ _
  have hL (t : ℝ≥0) : Measurable[brownianFiltration t] (L t) :=
    measurable_const.add (measurable_const.mul (brownian_adapted t))
  have hfi (t : ℝ≥0) : Integrable (fun ω ↦ f (L t ω)) gaussianLimit :=
    (integrable_const (1 : ℝ)).mono'
      (hfc.measurable.comp ((hL t).mono (brownianFiltration.le t) le_rfl)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hf1 _)
  have hci (t : ℝ≥0) : Integrable (fun _ : ℝ≥0 → ℝ ↦ max (-h) 0 * (t : ℝ)) gaussianLimit :=
    integrable_const _
  refine ⟨fun t ↦ ?_, fun i j hij ↦ ?_, fun t ↦ ((hfi t).const_mul _).sub (hci t)⟩
  · exact ((measurable_const.mul (hfc.measurable.comp (hL t))).sub
      measurable_const).stronglyMeasurable
  · have hτ : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
    filter_upwards [condExp_sub ((hfi j).const_mul (Real.exp (-k * j))) (hci j)
        (brownianFiltration i), condExp_smul (μ := gaussianLimit) (Real.exp (-k * j))
        (fun ω ↦ f (L j ω)) (brownianFiltration i),
      logState_isGaussianMarkov brownian_filtered (k - h - 1) (Real.sqrt 2) x hfc hf1 hij]
      with ω h1 h2 h3
    have h4 : (gaussianLimit[fun _ : ℝ≥0 → ℝ ↦ max (-h) 0 * (j : ℝ) | brownianFiltration i]) ω =
        max (-h) 0 * j := by
      rw [condExp_const (brownianFiltration.le i)]
    have hstep := capped_evolution_le (h := h) hk hτ (L i ω)
    have hexp : Real.exp (-k * j) = Real.exp (-k * i) * Real.exp (-k * ((j : ℝ) - i)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hei : Real.exp (-k * i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [i.coe_nonneg])
    rw [Real.sq_sqrt zero_le_two] at h3
    calc _ = Real.exp (-k * j) * brownianHeatFlow f (2 * ((j : ℝ) - i)).toNNReal
            (L i ω + (k - h - 1) * ((j : ℝ) - i)) - max (-h) 0 * j := by
          refine h1.trans ?_
          rw [Pi.sub_apply, h4]
          congr 1
          refine h2.trans ?_
          rw [Pi.smul_apply, h3, smul_eq_mul]
      _ ≤ Real.exp (-k * i) * (f (L i ω) + max (-h) 0 * ((j : ℝ) - i)) - max (-h) 0 * j := by
          rw [hexp, mul_assoc]; gcongr
      _ ≤ _ := by
          have : 0 ≤ max (-h) 0 * ((j : ℝ) - i) := mul_nonneg (le_max_right _ _) hτ
          nlinarith [Real.exp_pos (-k * i)]

/-- A bounded continuous adapted process is integrable at a stopping rule. -/
private theorem integrable_at_rule {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → ℝ} (hU : StronglyAdapted 𝓕 U)
    (hc : ∀ ω, Continuous fun t ↦ U t ω) {C : ℝ} (hb : ∀ t ω, ‖U t ω‖ ≤ C) {T : ℝ≥0}
    (θ : StoppingRule 𝓕 T) : Integrable (fun ω ↦ U (θ.time ω) ω) P :=
  (integrable_const C).mono' ((measurable_uncurry_of_continuous_of_measurable hc fun t ↦
    ((hU t).mono (𝓕.le t)).measurable).comp
      (θ.measurable_time.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun ω ↦ hb _ ω)

/-- **Waiting costs at most the interest on the strike.** The canonical price at remaining time `t`
exceeds the value of waiting until remaining time `a`, and then holding the option, by at most
`(k + max (-h) 0) (t - a)`. With `canonicalPrice_putWaiting` the difference lies between `0` and
this bound. The dividend rate `h` may have any sign. -/
theorem canonicalPrice_sub_evolution_le {k : ℝ} (hk : 0 ≤ k) (h : ℝ) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (x : ℝ) :
    canonicalPrice k h x t.toNNReal -
        linearPriceEvolution (fun y ↦ canonicalPrice k h y a.toNNReal) k h a x t ≤
      (k + max (-h) 0) * (t - a) := by
  lift t to ℝ≥0 using ha.trans hat
  lift a to ℝ≥0 using ha
  simp only [Real.toNNReal_coe]
  have hat' : a ≤ t := by exact_mod_cast hat
  set δ : ℝ≥0 := t - a
  have hδt : δ ≤ t := tsub_le_self
  have hδ : (δ : ℝ) = t - a := NNReal.coe_sub hat'
  set c : ℝ := max (-h) 0
  have hc : 0 ≤ c := le_max_right _ _
  set L := logState brownian (k - h - 1) (Real.sqrt 2) x
  set Y := canonicalDiscountedPrice k h x t
  set N : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun s ω ↦ Real.exp (-k * s) * min (Real.exp (L s ω)) 1 - c * s
  have hLc (ω : ℝ≥0 → ℝ) : Continuous fun s ↦ L s ω := by
    have := continuous_brownian ω
    simp only [L, logState]
    fun_prop
  have hY := canonicalDiscountedPrice_supermartingale (h := h) hk x t
  have hYc := canonicalDiscountedPrice_continuous (h := h) hk x t
  have hYb := canonicalDiscountedPrice_bound (h := h) hk x t
  have hN := cappedStock_supermartingale hk h x t
  have hNc (ω : ℝ≥0 → ℝ) : Continuous fun s ↦ N (min s t) ω := by
    have hN' : Continuous fun s ↦ N s ω := by
      have := hLc ω
      simp only [N]
      fun_prop
    exact hN'.comp (continuous_id.min continuous_const)
  have hNb (s : ℝ≥0) (ω : ℝ≥0 → ℝ) : ‖N (min s t) ω‖ ≤ 1 + c * t := by
    have h1 : Real.exp (-k * (min s t : ℝ≥0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(min s t).coe_nonneg])
    have h2 : 0 ≤ min (Real.exp (L (min s t) ω)) 1 := le_min (Real.exp_pos _).le zero_le_one
    have h3 : ((min s t : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast min_le_right s t
    have h4 := (mul_le_of_le_one_left h2 h1).trans (min_le_right _ _)
    have h5 := mul_nonneg (Real.exp_pos (-k * (min s t : ℝ≥0))).le h2
    have h6 := mul_le_mul_of_nonneg_left h3 hc
    have h7 := mul_nonneg hc (min s t).coe_nonneg
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> simp only [N] <;> linarith
  -- the value of holding the option after the wait
  have hwait : ∫ ω, Y δ ω ∂gaussianLimit =
      linearPriceEvolution (fun y ↦ canonicalPrice k h y a) k h a x t := by
    have ht : (t : ℝ) - δ = a := by rw [hδ]; ring
    have hY' (ω : ℝ≥0 → ℝ) : Y δ ω = Real.exp (-k * δ) * canonicalPrice k h (L δ ω) a := by
      simp only [Y, canonicalDiscountedPrice_apply, min_eq_left hδt, ht, L,
        Real.toNNReal_coe]
    simp only [hY', integral_const_mul]
    have hf : Continuous fun y ↦ canonicalPrice k h y a :=
      (canonicalPrice_continuous hk).comp (continuous_id.prodMk continuous_const)
    rw [brownianLogState_integral hf, Real.sq_sqrt zero_le_two, hδ]
    rfl
  have hki : Integrable (fun _ : ℝ≥0 → ℝ ↦ (k + c) * (δ : ℝ)) gaussianLimit := integrable_const _
  have hrule (θ : StoppingRule brownianFiltration t) :
      ∫ ω, putRewardAt brownian 1 k h (Real.sqrt 2) (Real.exp x) (θ.time ω) ω ∂gaussianLimit ≤
        linearPriceEvolution (fun y ↦ canonicalPrice k h y a) k h a x t + (k + c) * δ := by
    let η : StoppingRule brownianFiltration t :=
      { time := fun ω ↦ max (θ.time ω) δ
        stopping := by
          simpa only [WithTop.coe_max] using θ.stopping.max (isStoppingTime_const _ δ)
        le_horizon := fun ω ↦ max_le (θ.le_horizon ω) hδt }
    have hη (ω : ℝ≥0 → ℝ) : θ.time ω ≤ η.time ω := le_max_left _ _
    have hZ (s : ℝ≥0) (hs : s ≤ t) (ω : ℝ≥0 → ℝ) :
        putRewardAt brownian 1 k h (Real.sqrt 2) (Real.exp x) s ω =
          Real.exp (-k * s) - (N (min s t) ω + c * s) := by
      have hg : gbmValue (Real.exp x) (k - h) (Real.sqrt 2) s (brownian s ω) =
          Real.exp (L s ω) := by
        rw [gbmValue_eq_exp (Real.exp_pos x), Real.log_exp]
        simp only [L, logState, Real.sq_sqrt zero_le_two]
        congr 1; ring
      simp only [putRewardAt, putReward, hg, N, min_eq_left hs]
      rcases le_total (Real.exp (L s ω)) 1 with hl | hl
      · rw [max_eq_left (by linarith), min_eq_left hl]; ring
      · rw [max_eq_right (by linarith), min_eq_right hl]; ring
    have hpoint (ω : ℝ≥0 → ℝ) :
        putRewardAt brownian 1 k h (Real.sqrt 2) (Real.exp x) (θ.time ω) ω ≤
          Y (η.time ω) ω + (k + c) * δ + (N (min (η.time ω) t) ω - N (min (θ.time ω) t) ω) := by
      have h1 : putRewardAt brownian 1 k h (Real.sqrt 2) (Real.exp x) (η.time ω) ω ≤
          Y (η.time ω) ω :=
        classicalCandidate_dominates (canonicalPrice_putEnvelope hk) brownian one_pos
          (Real.exp_pos x) (η.le_horizon ω) ω
      rw [hZ _ (η.le_horizon ω)] at h1
      rw [hZ _ (θ.le_horizon ω)]
      have h2 : ((η.time ω : ℝ≥0) : ℝ) - θ.time ω ≤ δ := by
        have : η.time ω ≤ θ.time ω + δ := max_le le_self_add le_add_self
        have : (η.time ω : ℝ) ≤ θ.time ω + δ := by exact_mod_cast this
        linarith
      have h3 : (θ.time ω : ℝ) ≤ η.time ω := by exact_mod_cast hη ω
      have h4 : Real.exp (-k * θ.time ω) - Real.exp (-k * η.time ω) ≤
          k * ((η.time ω : ℝ) - θ.time ω) := by
        have h5 : Real.exp (-k * η.time ω) =
            Real.exp (-k * θ.time ω) * Real.exp (-(k * ((η.time ω : ℝ) - θ.time ω))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h6 : Real.exp (-k * θ.time ω) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [(θ.time ω).coe_nonneg])
        have h7 := Real.add_one_le_exp (-(k * ((η.time ω : ℝ) - θ.time ω)))
        have h8 : 0 ≤ k * ((η.time ω : ℝ) - θ.time ω) := mul_nonneg hk (by linarith)
        rw [h5]
        nlinarith [Real.exp_pos (-k * θ.time ω)]
      nlinarith
    have hYi : Integrable (fun ω ↦ Y (η.time ω) ω) gaussianLimit :=
      integrable_at_rule hY.stronglyAdapted hYc hYb η
    have hNη : Integrable (fun ω ↦ N (min (η.time ω) t) ω) gaussianLimit :=
      integrable_at_rule hN.stronglyAdapted hNc hNb η
    have hNθ : Integrable (fun ω ↦ N (min (θ.time ω) t) ω) gaussianLimit :=
      integrable_at_rule hN.stronglyAdapted hNc hNb θ
    have hYN : Integrable (fun ω ↦ Y (η.time ω) ω + (k + c) * (δ : ℝ)) gaussianLimit := hYi.add hki
    have hNN : Integrable (fun ω ↦ N (min (η.time ω) t) ω - N (min (θ.time ω) t) ω)
      gaussianLimit := hNη.sub hNθ
    have hN_le := expected_stoppedValue_le_of_le hN hNc hNb θ η hη
    have hY_le := expected_stoppedValue_le_of_le hY hYc hYb (StoppingRule.constant _ t δ hδt) η
      fun ω ↦ le_max_right _ _
    calc
      _ ≤ ∫ ω, (Y (η.time ω) ω + (k + c) * δ +
          (N (min (η.time ω) t) ω - N (min (θ.time ω) t) ω)) ∂gaussianLimit :=
          integral_mono_of_nonneg
            (ae_of_all _ fun ω ↦ putReward_nonneg brownian 1 k h _ _ (fun _ ↦ θ.time ω) ω)
            (hYN.add hNN) (ae_of_all _ hpoint)
      _ = (∫ ω, Y (η.time ω) ω ∂gaussianLimit) + (k + c) * δ +
          ((∫ ω, N (min (η.time ω) t) ω ∂gaussianLimit) -
            ∫ ω, N (min (θ.time ω) t) ω ∂gaussianLimit) := by
          rw [integral_add hYN hNN, integral_add hYi hki, integral_sub hNη hNθ]
          simp
      _ ≤ _ := by
          rw [← hwait]
          have : (∫ ω, Y (η.time ω) ω ∂gaussianLimit) ≤ ∫ ω, Y δ ω ∂gaussianLimit := hY_le
          linarith
  have hval : canonicalPrice k h x t =
      americanPutValue gaussianLimit brownianFiltration brownian 1 k h (Real.sqrt 2)
        (Real.exp x) t := by
    rw [canonicalPrice_eq_brownianUsualAmericanPut,
      brownianUsualAmericanPut_eq_raw_of_pos (Real.exp_pos x), brownianAmericanPut]
  have hle := stoppingValue_le (P := gaussianLimit) (𝓕 := brownianFiltration)
    (Z := putRewardAt brownian 1 k h (Real.sqrt 2) (Real.exp x)) univ_nonempty fun θ _ ↦ hrule θ
  rw [hval, ← hδ]
  linarith [show americanPutValue gaussianLimit brownianFiltration brownian 1 k h (Real.sqrt 2)
    (Real.exp x) t ≤ _ from hle]

/-! ### The rate of the waiting cost -/

/-- The mean generator integral over `[0, δ]`, divided by `δ`, tends to the generator at the
origin. -/
private theorem tendsto_integral_planeDrift {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hc : HasCompactSupport G) :
    Tendsto (fun δ : ℝ≥0 ↦ ∫ ω, (δ : ℝ)⁻¹ * planeDrift G δ ω ∂gaussianLimit) (𝓝[>] 0)
      (𝓝 (planeGenerator G (0, 0))) := by
  obtain ⟨C, hC⟩ := (planeGenerator_hasCompactSupport hc).exists_bound_of_continuous
    (planeGenerator_continuous hG)
  have hgoal : planeGenerator G (0, 0) = ∫ _, planeGenerator G (0, 0) ∂gaussianLimit := by simp
  rw [hgoal]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall fun δ ↦ ?_) ?_ (integrable_const C) ?_
  · exact ((planeDrift_stronglyAdapted hG δ).mono
      (brownianFiltration.le δ)).aestronglyMeasurable.const_mul _
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    refine ae_of_all _ fun ω ↦ ?_
    rw [norm_mul, norm_inv, Real.norm_of_nonneg hδ'.le, inv_mul_le_iff₀ hδ']
    exact planeDrift_norm_le (fun s _ w ↦ hC (s, w)) le_rfl ω
  · filter_upwards [isBrownianReal_brownian.eval_zero_ae_eq_zero] with ω hω
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont : Continuous fun s : ℝ≥0 ↦ planeGenerator G (s, brownian s ω) :=
      (planeGenerator_continuous hG).comp (NNReal.continuous_coe.prodMk (continuous_brownian ω))
    obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (ε / 2)
      (half_pos hε)
    refine ⟨ρ, hρ, fun δ hδ hδρ ↦ ?_⟩
    have hδ' : (0 : ℝ) < δ := hδ
    let ν := MathFinLib.ItoIntegralL2.timeMeasure.restrict (Ioc 0 δ)
    have hν : ν.real univ = δ := by
      simp [ν, Measure.real_def, MathFinLib.ItoIntegralL2.timeMeasure_Ioc]
    have hνf : IsFiniteMeasure ν := ⟨by
      simp only [ν, Measure.restrict_apply_univ, MathFinLib.ItoIntegralL2.timeMeasure_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hi : Integrable (fun s : ℝ≥0 ↦ planeGenerator G (s, brownian s ω)) ν :=
      (integrable_const C).mono' hcont.aestronglyMeasurable (ae_of_all _ fun s ↦ hC _)
    have hd : planeDrift G δ ω - δ * planeGenerator G (0, 0) =
        ∫ s, (planeGenerator G (s, brownian s ω) - planeGenerator G (0, 0)) ∂ν := by
      rw [integral_sub hi (integrable_const _), integral_const, hν, smul_eq_mul]
      rfl
    have hle : ‖planeDrift G δ ω - δ * planeGenerator G (0, 0)‖ ≤ ε / 2 * δ := by
      rw [hd, ← hν]
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsρ : dist s 0 < ρ := by
        refine lt_of_le_of_lt ?_ hδρ
        rw [NNReal.dist_eq, NNReal.dist_eq]
        simpa using hs.2
      have := hball hsρ
      rw [hω, NNReal.coe_zero, dist_eq_norm] at this
      exact this.le
    have heq : (δ : ℝ)⁻¹ * planeDrift G δ ω - planeGenerator G (0, 0) =
        (δ : ℝ)⁻¹ * (planeDrift G δ ω - δ * planeGenerator G (0, 0)) := by
      field_simp
    rw [dist_eq_norm, heq, norm_mul, norm_inv, Real.norm_of_nonneg hδ'.le, inv_mul_lt_iff₀ hδ']
    nlinarith

/-- **The generator from one local test function.** Let `U` be measurable and bounded on the slices
of small positive time, and let it agree near the origin, at times `t ≥ 0`, with a compactly
supported `C²` function `G`. Then `δ⁻¹ (E[U(δ, B_δ)] - U(0, 0))` tends to the generator of `G` at
the origin as `δ ↓ 0`. Away from the origin `U` need not even be continuous: a Brownian path leaves
a fixed ball before `δ` with probability `O(δ²)`. -/
theorem tendsto_rate_of_eventuallyEq {U G : ℝ × ℝ → ℝ} {C : ℝ} (hG : ContDiff ℝ 2 G)
    (hc : HasCompactSupport G)
    (hU : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, Measurable fun w ↦ U (δ, w))
    (hb : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, ∀ w, ‖U (δ, w)‖ ≤ C)
    (he : U =ᶠ[𝓝[{z | 0 ≤ z.1}] (0, 0)] G) :
    Tendsto (fun δ : ℝ≥0 ↦ (δ : ℝ)⁻¹ * ((∫ ω, U (δ, brownian δ ω) ∂gaussianLimit) - U (0, 0)))
      (𝓝[>] 0) (𝓝 (planeGenerator G (0, 0))) := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hG.continuous
  have h00 : U (0, 0) = G (0, 0) := he.self_of_nhdsWithin (show (0 : ℝ) ≤ 0 from le_rfl)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  -- the part of the expectation away from the origin is of order `δ²`
  have herr : Tendsto (fun δ : ℝ≥0 ↦ (δ : ℝ)⁻¹ *
      ∫ ω, (U (δ, brownian δ ω) - G (δ, brownian δ ω)) ∂gaussianLimit) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun δ : ℝ≥0 ↦ (C + A) * (ρ ^ 4)⁻¹ * 3 * (δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ≥0 ↦ (C + A) * (ρ ^ 4)⁻¹ * 3 * (δ : ℝ)) (𝓝 0)
          (𝓝 ((C + A) * (ρ ^ 4)⁻¹ * 3 * ((0 : ℝ≥0) : ℝ))) :=
        (continuous_const.mul NNReal.continuous_coe).tendsto 0
      rw [NNReal.coe_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hU, hb, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ≥0) hρ)] with δ hUδ hbδ hδ hδρ
    have hδ' : (0 : ℝ) < δ := hδ
    have hδρ' : (δ : ℝ) < ρ := by simpa [NNReal.dist_eq] using hδρ
    have hCA : 0 ≤ C + A := add_nonneg ((norm_nonneg _).trans (hbδ 0))
      ((norm_nonneg _).trans (hA (0, 0)))
    have h4 := hasLaw_brownian_eval (t := δ)
    have hi4 : Integrable (fun ω ↦ brownian δ ω ^ 4) gaussianLimit :=
      h4.integrable_fun_comp (integrable_pow4_gaussianReal δ)
    have hm4 : ∫ ω, brownian δ ω ^ 4 ∂gaussianLimit = 3 * (δ : ℝ) ^ 2 := by
      rw [← integral_pow4_gaussianReal δ]
      exact h4.integral_comp (f := fun z : ℝ ↦ z ^ 4) (by fun_prop)
    have hpt (ω : ℝ≥0 → ℝ) : ‖U (δ, brownian δ ω) - G (δ, brownian δ ω)‖ ≤
        (C + A) * (ρ ^ 4)⁻¹ * brownian δ ω ^ 4 := by
      rcases lt_or_ge |brownian δ ω| ρ with hw | hw
      · have hmem : ((δ : ℝ), brownian δ ω) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ ∩ {z | 0 ≤ z.1} := by
          refine ⟨?_, δ.coe_nonneg⟩
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          simpa [Real.dist_eq] using ⟨hδρ', hw⟩
        have : U (δ, brownian δ ω) = G (δ, brownian δ ω) := hball hmem
        rw [this, sub_self, norm_zero]
        positivity
      · have h1 : ρ ^ 4 ≤ brownian δ ω ^ 4 := by
          have := pow_le_pow_left₀ hρ.le hw 4
          rwa [pow_abs, abs_of_nonneg (by positivity)] at this
        calc _ ≤ C + A := (norm_sub_le _ _).trans (add_le_add (hbδ _) (hA _))
          _ = (C + A) * (ρ ^ 4)⁻¹ * ρ ^ 4 := by field_simp
          _ ≤ _ := by gcongr
    rw [norm_mul, norm_inv, Real.norm_of_nonneg hδ'.le, inv_mul_le_iff₀ hδ']
    calc _ ≤ ∫ ω, (C + A) * (ρ ^ 4)⁻¹ * brownian δ ω ^ 4 ∂gaussianLimit :=
          norm_integral_le_of_norm_le (hi4.const_mul _) (ae_of_all _ hpt)
      _ = _ := by rw [integral_const_mul, hm4]; ring
  have hsum := herr.add (tendsto_integral_planeDrift hG hc)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hU, hb] with δ hUδ hbδ
  have hUi : Integrable (fun ω ↦ U (δ, brownian δ ω)) gaussianLimit :=
    (integrable_const C).mono' (hUδ.comp (measurable_brownian δ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hbδ _)
  have hGi : Integrable (fun ω ↦ G (δ, brownian δ ω)) gaussianLimit :=
    (integrable_const A).mono' ((hG.continuous.comp
      (continuous_const.prodMk continuous_id)).measurable.comp
        (measurable_brownian δ)).aestronglyMeasurable (ae_of_all _ fun ω ↦ hA _)
  have hdyn : (∫ ω, G (δ, brownian δ ω) ∂gaussianLimit) =
      G (0, 0) + ∫ ω, planeDrift G δ ω ∂gaussianLimit :=
    plane_dynkin_compact hG hc (StoppingRule.constant brownianFiltration δ δ le_rfl)
  rw [integral_sub hUi hGi, integral_const_mul, hdyn, h00]
  ring

/-- **The rate of the waiting cost.** Let the canonical price agree near `(x, T)`, at remaining
times at most `T`, with a function `F` smooth at `(x, T)`. Then the cost of waiting a time `ε`,
divided by `ε`, tends to `pricingOperator k h F (x, T)` as `ε ↓ 0`. -/
theorem canonicalPrice_tendsto_waitingRate {k : ℝ} (hk : 0 ≤ k) (h x : ℝ) {T : ℝ≥0}
    {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (x, (T : ℝ)))
    (he : (fun z : ℝ × ℝ ↦ canonicalPrice k h z.1 z.2.toNNReal) =ᶠ[
      𝓝[{z | z.2 ≤ T}] (x, (T : ℝ))] F) :
    Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ * (canonicalPrice k h x T -
        linearPriceEvolution (fun y ↦ canonicalPrice k h y (T - ε)) k h (T - ε) x T))
      (𝓝[>] 0) (𝓝 (pricingOperator k h F (x, (T : ℝ)))) := by
  obtain ⟨F₁, hF₁, -, hF₁e⟩ := exists_compact_localization hF
  have hker := pricingTestKernel_contDiff hF₁ k h x T
  obtain ⟨G, hG, hGc, hGe⟩ := exists_compact_test hker (0, 0)
  have hmap : Tendsto (fun z : ℝ × ℝ ↦ (x + (k - h - 1) * z.1 + Real.sqrt 2 * z.2, (T : ℝ) - z.1))
      (𝓝 (0, 0)) (𝓝 (x, (T : ℝ))) := by
    have := (show Continuous (fun z : ℝ × ℝ ↦
      (x + (k - h - 1) * z.1 + Real.sqrt 2 * z.2, (T : ℝ) - z.1)) by fun_prop).tendsto (0, 0)
    simpa using this
  have hmap' : Tendsto (fun z : ℝ × ℝ ↦ (x + (k - h - 1) * z.1 + Real.sqrt 2 * z.2, (T : ℝ) - z.1))
      (𝓝[{z | 0 ≤ z.1}] (0, 0)) (𝓝[{z | z.2 ≤ T}] (x, (T : ℝ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmap.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_le_self _ hz⟩
  have hUG : canonicalDiscountedPlane k h x T =ᶠ[𝓝[{z | 0 ≤ z.1}] (0, 0)] G := by
    filter_upwards [hmap'.eventually he, hmap'.eventually (hF₁e.filter_mono nhdsWithin_le_nhds),
      hGe.filter_mono nhdsWithin_le_nhds] with z h1 h2 h3
    rw [h3, canonicalDiscountedPlane, pricingTestKernel, h1, h2]
  have hmeas (ε : ℝ) : Measurable fun w ↦ canonicalDiscountedPlane k h x T (ε, w) :=
    ((canonicalPrice_clamped_continuous (h := h) hk).comp
      (f := fun w ↦ (x + (k - h - 1) * ε + Real.sqrt 2 * w, (T : ℝ) - ε))
        (by fun_prop)).measurable.const_mul (Real.exp (-k * ε))
  have hbound (ε : ℝ≥0) (w : ℝ) : ‖canonicalDiscountedPlane k h x T (ε, w)‖ ≤ 1 := by
    obtain ⟨h1, h2⟩ := canonicalPrice_bounds (h := h) hk
      (x + (k - h - 1) * (ε : ℝ) + Real.sqrt 2 * w) ((T : ℝ) - ε).toNNReal
    have h3 : 0 ≤ canonicalPrice k h (x + (k - h - 1) * (ε : ℝ) + Real.sqrt 2 * w)
        ((T : ℝ) - ε).toNNReal :=
      (le_max_right _ _).trans h1
    have h4 : Real.exp (-k * (ε : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ε.coe_nonneg])
    rw [canonicalDiscountedPlane, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h3)]
    exact (mul_le_of_le_one_left h3 h4).trans h2
  have hlim := (tendsto_rate_of_eventuallyEq hG hGc (Eventually.of_forall fun ε ↦ hmeas ε)
    (Eventually.of_forall hbound) hUG).neg
  have hgen : -planeGenerator G (0, 0) = pricingOperator k h F (x, (T : ℝ)) := by
    have hx : (fun y ↦ F₁ (y, (T : ℝ))) =ᶠ[𝓝 x] fun y ↦ F (y, (T : ℝ)) :=
      (show Tendsto (fun y : ℝ ↦ (y, (T : ℝ))) (𝓝 x) (𝓝 (x, (T : ℝ))) from
        (Continuous.prodMk continuous_id continuous_const).tendsto x).eventually hF₁e
    have ht : (fun t ↦ F₁ (x, t)) =ᶠ[𝓝 (T : ℝ)] fun t ↦ F (x, t) :=
      (show Tendsto (fun t : ℝ ↦ (x, t)) (𝓝 (T : ℝ)) (𝓝 (x, (T : ℝ))) from
        (Continuous.prodMk continuous_const continuous_id).tendsto (T : ℝ)).eventually hF₁e
    rw [planeGenerator_congr hGe, pricingTestKernel_generator hF₁, hx.deriv.deriv_eq, hx.deriv_eq,
      ht.deriv_eq, hF₁e.self_of_nhds, pricingOperator]
    ring
  rw [hgen] at hlim
  refine hlim.congr' ?_
  filter_upwards with ε
  have hfc : Continuous fun y ↦ canonicalPrice k h y ((T : ℝ) - ε).toNNReal :=
    (canonicalPrice_clamped_continuous hk).comp (continuous_id.prodMk continuous_const)
  have h0 : canonicalDiscountedPlane k h x T (0, 0) = canonicalPrice k h x T := by
    simp [canonicalDiscountedPlane]
  have h1 : ∫ ω, canonicalDiscountedPlane k h x T (ε, brownian ε ω) ∂gaussianLimit =
      linearPriceEvolution (fun y ↦ canonicalPrice k h y (T - ε)) k h (T - ε) x T := by
    have := brownianLogState_integral hfc (k - h - 1) (Real.sqrt 2) x ε
    simp only [canonicalDiscountedPlane, integral_const_mul, linearPriceEvolution, sub_sub_cancel,
      NNReal.sub_def]
    simp only [logState, Real.sq_sqrt zero_le_two] at this
    rw [this]
  rw [h0, h1]
  ring

/-- **The waiting cost, region by region.** Off the exercise boundary, the cost of waiting a time
`ε`, divided by `ε`, tends to `k - h e^x` where the canonical price has been exercised, the interest
on the strike less the dividends on the stock, and to `0` where it has not. No smooth fit is used:
the point `e^x = canonicalStockBoundary k h T` is excluded. -/
theorem canonicalPrice_tendsto_waitingRate_of_ne {k : ℝ} (hk : 0 ≤ k) (h : ℝ) {x : ℝ} {T : ℝ≥0}
    (hT : 0 < T) (hx : Real.exp x ≠ canonicalStockBoundary k h T) :
    Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ * (canonicalPrice k h x T -
        linearPriceEvolution (fun y ↦ canonicalPrice k h y (T - ε)) k h (T - ε) x T))
      (𝓝[>] 0)
      (𝓝 (if Real.exp x ≤ canonicalStockBoundary k h T then k - h * Real.exp x else 0)) := by
  have hT' : (0 : ℝ) < T := hT
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [ite_eq_left hlt.le]
    let F : ℝ × ℝ → ℝ := fun z ↦ 1 - Real.exp z.1
    have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by fun_prop
    have hmono {s : ℝ} (hsT : s ≤ T) :
        canonicalStockBoundary k h T ≤ canonicalStockBoundary k h s :=
      brownianUsualExerciseBoundary_antitone zero_le_one hk (Real.toNNReal_le_toNNReal hsT)
    have he : (fun z : ℝ × ℝ ↦ canonicalPrice k h z.1 z.2.toNNReal) =ᶠ[
      𝓝[{z | z.2 ≤ T}] (x, (T : ℝ))] F := by
      have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, (T : ℝ)),
          Real.exp z.1 < canonicalStockBoundary k h T :=
        (Real.continuous_exp.comp continuous_fst).continuousAt.eventually_lt_const hlt
      have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, (T : ℝ)), 0 < z.2 :=
        continuous_snd.continuousAt.eventually_const_lt hT'
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
        with z hz1 hz2 hz3
      have hz4 := (canonicalPrice_contact_iff (h := h) hk z.1 hz2).mpr
        (hz1.le.trans (hmono hz3))
      have hz5 : Real.exp z.1 ≤ 1 :=
        (hz1.trans (canonicalStockBoundary_lt_one hk hT')).le
      rw [hz4, putPayoff, max_eq_left (sub_nonneg.mpr hz5)]
    have hlim := canonicalPrice_tendsto_waitingRate hk h x hF.contDiffAt he
    have hop : pricingOperator k h F (x, (T : ℝ)) = k - h * Real.exp x := by
      have hd (y : ℝ) : deriv (fun y ↦ 1 - Real.exp y) y = -Real.exp y := by simp
      have hd2 : deriv (deriv fun y ↦ 1 - Real.exp y) x = -Real.exp x := by
        rw [show deriv (fun y ↦ 1 - Real.exp y) = fun y ↦ -Real.exp y from funext hd]
        simp
      simp only [pricingOperator, F, deriv_const, hd, hd2]
      ring
    rwa [hop] at hlim
  · rw [ite_eq_right (not_le.mpr hgt)]
    have hmem : (x, (T : ℝ)) ∈ canonicalContinuationRegion k h := by
      rw [canonicalContinuationRegion_eq hk]; exact ⟨hT', hgt⟩
    obtain ⟨F, hF, hop, he⟩ := canonicalPrice_locally_eq_smooth_solution hk hmem
    have hlim := canonicalPrice_tendsto_waitingRate hk h x hF (nhdsWithin_le_nhds he)
    rwa [hop] at hlim

end MathFinLib.BlackScholes.AmericanPut.Stopping
