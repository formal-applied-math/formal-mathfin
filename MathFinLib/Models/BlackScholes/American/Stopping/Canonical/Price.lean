/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.JointPriceContinuity
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice
public import MathFinLib.Models.BlackScholes.American.Stopping.Canonical.SpotDecay
public import MathFinLib.Models.BlackScholes.American.Boundary.Problem.ContinuousBoundaryProblem

/-! # A canonical stopping-value candidate for the normalized classical price

Strike one and volatility sqrt(2) make physical time equal normalized time.
Time is clamped at zero only to define a total real-valued function. The
classical contract uses nonnegative times. No PDE or boundary is postulated.

## Main definitions

* `canonicalPrice`: the `Market.americanPrice` at strike `1`, rate `k`, dividend `h`, volatility
  `√2`, spot `exp x` and horizon `t.toNNReal`; negative `t` is clamped to zero.
* `canonicalStockPrice`: the same price in spot coordinates.

## Main results

* `canonicalPrice_eq_brownianUsualAmericanPut`: the corresponding Brownian stopping value.
* `canonicalPrice_continuous`: for `0 ≤ k`, `canonicalPrice k h` is jointly continuous.
* `canonicalPrice_initial`: for `0 ≤ k`, the price at time `0` is the put payoff.
* `canonicalPrice_bounds`: for `0 ≤ k`, the price lies between the put payoff and `1`.
* `canonicalPrice_putEnvelope`: for `0 ≤ k`, the price is a `PutEnvelope`.

## Tags

normalized American put, stopping value, canonical price, continuity, put envelope, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

open scoped TotalReturnMarket in
/-- The American market price at strike `1`, rate `k`, dividend `h`, volatility
`Real.sqrt 2`, spot `S` and horizon `t.toNNReal`. -/
noncomputable def canonicalStockPrice (k h S t : ℝ) : ℝ :=
  let M := brownianUsualTotalReturnMarket S k (Real.sqrt 2)
  M.americanPrice M.P (dividendPutExercisePayoff 1 h) t.toNNReal

/-- The normalized American market price in log spot coordinates. -/
noncomputable def canonicalPrice (k h x t : ℝ) : ℝ := canonicalStockPrice k h (Real.exp x) t

/-- The market price at any spot equals the Brownian stopping value. -/
theorem canonicalStockPrice_eq_brownianUsualAmericanPut (k h S t : ℝ) :
    canonicalStockPrice k h S t = brownianUsualAmericanPut 1 k h (Real.sqrt 2) S t.toNNReal :=
  (brownianUsualAmericanPut_market 1 k h (Real.sqrt 2) S t.toNNReal).2

/-- The normalized market price equals the value of its Brownian stopping problem. -/
theorem canonicalPrice_eq_brownianUsualAmericanPut (k h x t : ℝ) :
    canonicalPrice k h x t = brownianUsualAmericanPut 1 k h (Real.sqrt 2) (Real.exp x) t.toNNReal :=
  canonicalStockPrice_eq_brownianUsualAmericanPut k h (Real.exp x) t

/-- The canonical discounted put reward is integrable at any measurable time, for any process `W`
jointly measurable in time and sample. -/
theorem canonicalReward_integrable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hW : Measurable W.uncurry) (P : Measure Ω) [IsFiniteMeasure P] {k h : ℝ} (hk : 0 ≤ k) (x : ℝ)
    {θ : Ω → ℝ≥0} (hθ : Measurable θ) :
    Integrable (putReward W 1 k h (Real.sqrt 2) (Real.exp x) θ) P :=
  putReward_integrable hW P zero_le_one hk (Real.exp_pos x).le hθ

/-- No bounded rule on the usual Brownian filtration earns more than `canonicalPrice`. -/
theorem expectedReward_le_canonicalPrice {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0)
    (θ : @StoppingRule (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
      brownianUsualFiltration T) :
    (∫ ω, putReward brownian 1 k h (Real.sqrt 2) (Real.exp x)
      (@StoppingRule.time _ (completedMeasurableSpace gaussianLimit) _ _ _ _ θ) ω
        ∂completedMeasure gaussianLimit) ≤ canonicalPrice k h x (T : ℝ) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, Real.toNNReal_coe,
    brownianUsualAmericanPut] using
    expectedReward_le_value (P := μ) (q := h) (σ := Real.sqrt 2)
      brownian_completed_measurable zero_le_one hk (Real.exp_pos x).le θ

theorem canonicalPrice_continuous {k h : ℝ} (hk : 0 ≤ k) :
    Continuous (fun z : ℝ × ℝ => canonicalPrice k h z.1 z.2) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  apply continuous_iff_continuousAt.mpr
  intro z
  have hv := americanPutValue_joint_continuousAt (P := μ) (𝓕 := brownianUsualFiltration)
    (q := h) (σ := Real.sqrt 2) brownian_completed_measurable continuous_brownian
    (show (0 : ℝ) ≤ 1 by norm_num) hk (Real.exp_pos z.1) z.2.toNNReal
  have ht : Tendsto (fun z : ℝ × ℝ => (Real.exp z.1,z.2.toNNReal)) (𝓝 z)
      (𝓝 (Real.exp z.1,z.2.toNNReal)) :=
    (show Continuous (fun z : ℝ × ℝ => (Real.exp z.1,z.2.toNNReal)) by fun_prop).tendsto z
  have hh := Tendsto.comp
    (g := fun w : ℝ × ℝ≥0 => americanPutValue μ brownianUsualFiltration brownian
      1 k h (Real.sqrt 2) w.1 w.2)
    (f := fun w : ℝ × ℝ => (Real.exp w.1,w.2.toNNReal)) hv ht
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut,
    ContinuousAt, Function.comp_def] using hh

theorem canonicalPrice_initial {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    canonicalPrice k h x 0 = putPayoff x := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hh :=
      value_at_expiry (P := μ) (𝓕 := brownianUsualFiltration) (K := 1) (q := h) (σ := Real.sqrt 2)
    brownian_completed_measurable hz
    (by norm_num) hk (Real.exp_pos x).le
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut,
    putPayoff, Real.toNNReal_zero] using hh

theorem canonicalPrice_bounds {k h : ℝ} (hk : 0 ≤ k) (x t : ℝ) :
    putPayoff x ≤ canonicalPrice k h x t ∧ canonicalPrice k h x t ≤ 1 := by
  rw [canonicalPrice_eq_brownianUsualAmericanPut]
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact ⟨payoff_le_value (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable hz
    (by norm_num) hk (Real.exp_pos x).le,
    value_le_strike (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable
      (by norm_num) hk (Real.exp_pos x).le⟩

/-- The canonical price is a `PutEnvelope`, so the classical first-contact and verification
arguments apply to it at strike `1`, volatility `Real.sqrt 2` and spot `Real.exp x`. -/
theorem canonicalPrice_putEnvelope {k h : ℝ} (hk : 0 ≤ k) : PutEnvelope (canonicalPrice k h) where
  price_continuous := (canonicalPrice_continuous hk).continuousOn
  initial := canonicalPrice_initial hk
  dominates x t _ := (canonicalPrice_bounds hk x t).1
  bounded x t _ := (canonicalPrice_bounds hk x t).2

theorem canonicalPrice_decay {k h : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    Tendsto (fun x => canonicalPrice k h x t) atTop (𝓝 0) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hd := americanPutValue_spot_decay (P := μ) (𝓕 := brownianUsualFiltration)
    (q := h) (σ := Real.sqrt 2) (T := t.toNNReal)
    brownian_completed_measurable continuous_brownian (show (0 : ℝ) ≤ 1 by norm_num) hk
  have hh := hd.comp Real.tendsto_exp_atTop
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut,
    Function.comp_def] using hh

theorem canonicalPrice_decay_uniform {k h : ℝ} (hk : 0 ≤ k) (T : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ t : ℝ, t ≤ T →
      0 ≤ canonicalPrice k h x t ∧ canonicalPrice k h x t < ε := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hd := americanPutValue_spot_decay_uniform (P := μ) (𝓕 := brownianUsualFiltration)
    (q := h) (σ := Real.sqrt 2) brownian_completed_measurable continuous_brownian
    (show (0 : ℝ) ≤ 1 by norm_num) hk T.toNNReal hε
  filter_upwards [Real.tendsto_exp_atTop.eventually hd] with x hx
  intro t ht
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut] using
    hx t.toNNReal (Real.toNNReal_mono ht)

end MathFinLib.BlackScholes.AmericanPut.Stopping
