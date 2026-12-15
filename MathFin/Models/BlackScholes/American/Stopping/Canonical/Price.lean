/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.UsualFiltration.JointPriceContinuity
public import MathFin.Models.BlackScholes.American.Stopping.Canonical.SpotDecay
public import MathFin.Models.BlackScholes.American.Boundary.Problem.ContinuousBoundaryProblem

/-! # A canonical stopping-value candidate for the normalized classical price

Strike one and volatility sqrt(2) make physical time equal normalized time.
The horizon is a nonnegative real `T : ℝ≥0`, as in the grid rule. The
`PutEnvelope` statement uses the total companion that clamps its time argument
with `Real.toNNReal`. No PDE or boundary is postulated.

## Main definitions

* `canonicalPrice`: the `brownianUsualAmericanPut` value at strike `1`, rate `k`, dividend `h`,
  volatility `√2`, spot `exp x` and horizon `T : ℝ≥0`.

## Main results

* `canonicalPrice_continuous`: for `0 ≤ k`, `canonicalPrice k h` is jointly continuous in the
  spot and the nonnegative horizon.
* `canonicalPrice_clamped_continuous`: for `0 ≤ k`, the time-clamped price is continuous
  on the whole real time plane.
* `canonicalPrice_initial`: for `0 ≤ k`, the price at horizon `0` is the put payoff.
* `canonicalPrice_bounds`: for `0 ≤ k`, the price lies between the put payoff and `1`.
* `canonicalPrice_putEnvelope`: for `0 ≤ k`, the time-clamped price is a `PutEnvelope`.

## Tags

normalized American put, stopping value, canonical price, continuity, put envelope, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

/-- The `brownianUsualAmericanPut` value at strike `1`, rate `k`, dividend `h`, volatility
`Real.sqrt 2`, spot `Real.exp x` and horizon `T`. -/
noncomputable def canonicalPrice (k h x : ℝ) (T : ℝ≥0) : ℝ :=
  brownianUsualAmericanPut 1 k h (Real.sqrt 2) (Real.exp x) T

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
        ∂completedMeasure gaussianLimit) ≤ canonicalPrice k h x T := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  simpa only [canonicalPrice, brownianUsualAmericanPut] using
    expectedReward_le_value (P := μ) (q := h) (σ := Real.sqrt 2)
      brownian_completed_measurable zero_le_one hk (Real.exp_pos x).le θ

theorem canonicalPrice_continuous {k h : ℝ} (hk : 0 ≤ k) :
    Continuous (fun z : ℝ × ℝ≥0 => canonicalPrice k h z.1 z.2) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  apply continuous_iff_continuousAt.mpr
  intro z
  have hv := americanPutValue_joint_continuousAt (P := μ) (𝓕 := brownianUsualFiltration)
    (q := h) (σ := Real.sqrt 2) brownian_completed_measurable continuous_brownian
    (show (0 : ℝ) ≤ 1 by norm_num) hk (Real.exp_pos z.1) z.2
  have ht : Tendsto (fun z : ℝ × ℝ≥0 => (Real.exp z.1, z.2)) (𝓝 z)
      (𝓝 (Real.exp z.1, z.2)) :=
    (show Continuous (fun z : ℝ × ℝ≥0 => (Real.exp z.1, z.2)) by fun_prop).tendsto z
  have hh := Tendsto.comp
    (g := fun w : ℝ × ℝ≥0 => americanPutValue μ brownianUsualFiltration brownian
      1 k h (Real.sqrt 2) w.1 w.2)
    (f := fun w : ℝ × ℝ≥0 => (Real.exp w.1, w.2)) hv ht
  convert! hh using 1

theorem canonicalPrice_initial {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    canonicalPrice k h x 0 = putPayoff x := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hh :=
      value_at_expiry (P := μ) (𝓕 := brownianUsualFiltration) (K := 1) (q := h) (σ := Real.sqrt 2)
    brownian_completed_measurable hz
    (by norm_num) hk (Real.exp_pos x).le
  simpa only [canonicalPrice, brownianUsualAmericanPut, putPayoff] using hh

theorem canonicalPrice_bounds {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    putPayoff x ≤ canonicalPrice k h x T ∧ canonicalPrice k h x T ≤ 1 := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact ⟨payoff_le_value (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable hz
    (by norm_num) hk (Real.exp_pos x).le,
    value_le_strike (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable
      (by norm_num) hk (Real.exp_pos x).le⟩

/-- The time-clamped canonical price is continuous on the whole real time plane, the form the
`PutEnvelope` statement and real-time-plane domains use. -/
theorem canonicalPrice_clamped_continuous {k h : ℝ} (hk : 0 ≤ k) :
    Continuous (fun z : ℝ × ℝ => canonicalPrice k h z.1 z.2.toNNReal) :=
  (canonicalPrice_continuous hk).comp
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))

/-- The time-clamped canonical price is a `PutEnvelope`, so the classical first-contact and
verification arguments apply to it at strike `1`, volatility `Real.sqrt 2` and spot
`Real.exp x`. -/
theorem canonicalPrice_putEnvelope {k h : ℝ} (hk : 0 ≤ k) :
    PutEnvelope (fun x t => canonicalPrice k h x t.toNNReal) where
  price_continuous := (canonicalPrice_clamped_continuous hk).continuousOn
  initial := by simpa only [Real.toNNReal_zero] using canonicalPrice_initial hk
  dominates x t ht := by
    rw [Real.toNNReal_of_nonneg ht]
    exact (canonicalPrice_bounds hk x ⟨t, ht⟩).1
  bounded x t ht := by
    rw [Real.toNNReal_of_nonneg ht]
    exact (canonicalPrice_bounds hk x ⟨t, ht⟩).2

theorem canonicalPrice_decay {k h : ℝ} (hk : 0 ≤ k) (T : ℝ≥0) :
    Tendsto (fun x => canonicalPrice k h x T) atTop (𝓝 0) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hd := americanPutValue_spot_decay (P := μ) (𝓕 := brownianUsualFiltration)
    (q := h) (σ := Real.sqrt 2) (T := T)
    brownian_completed_measurable continuous_brownian (show (0 : ℝ) ≤ 1 by norm_num) hk
  have hh := hd.comp Real.tendsto_exp_atTop
  convert! hh using 1

theorem canonicalPrice_decay_uniform {k h : ℝ} (hk : 0 ≤ k) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ t : ℝ≥0, t ≤ T →
      0 ≤ canonicalPrice k h x t ∧ canonicalPrice k h x t < ε := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hd := americanPutValue_spot_decay_uniform (P := μ) (𝓕 := brownianUsualFiltration)
    (q := h) (σ := Real.sqrt 2) brownian_completed_measurable continuous_brownian
    (show (0 : ℝ) ≤ 1 by norm_num) hk T hε
  filter_upwards [Real.tendsto_exp_atTop.eventually hd] with x hx
  intro t ht
  exact hx t ht

end MathFin.BlackScholes.AmericanPut.Stopping
