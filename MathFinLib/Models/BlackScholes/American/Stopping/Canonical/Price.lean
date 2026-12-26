/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.JointPriceContinuity
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice
public import MathFinLib.Models.BlackScholes.American.Stopping.Canonical.SpotDecay
public import MathFinLib.Models.BlackScholes.American.Boundary.Problem.ContinuousBoundaryProblem

/-! # A canonical stopping-value candidate for the normalized classical price

Strike one and volatility `√2` make physical time equal normalized time. The horizon is a
nonnegative real, as in the market price and the grid rule. A statement on the real time axis (a
`PutEnvelope`, a time derivative) reads the price at `t.toNNReal`. No PDE or boundary is
postulated.

## Main definitions

* `canonicalStockPrice`: the `Market.americanPrice` at strike `1`, rate `k`, dividend `h`,
  volatility `√2`, spot `S` and horizon `T : ℝ≥0`.
* `canonicalPrice`: the same price at the spot `exp x`.
* `canonicalSurface`: `canonicalPrice` read at a real time to expiry.

## Main results

* `canonicalPrice_eq_brownianUsualAmericanPut`: the corresponding Brownian stopping value.
* `canonicalPrice_continuous`: for `0 ≤ k`, `canonicalPrice k h` is jointly continuous.
* `canonicalPrice_clamped_continuous`: for `0 ≤ k`, the price at `t.toNNReal` is jointly continuous
  in `x` and the real time `t`.
* `canonicalPrice_initial`: for `0 ≤ k`, the price at horizon `0` is the put payoff.
* `canonicalPrice_bounds`: for `0 ≤ k`, the price lies between the put payoff and `1`.
* `canonicalPrice_putEnvelope`: for `0 ≤ k`, the price at `t.toNNReal` is a `PutEnvelope`.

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
`Real.sqrt 2`, spot `S` and horizon `T`. -/
noncomputable def canonicalStockPrice (k h S : ℝ) (T : ℝ≥0) : ℝ :=
  let M := brownianUsualTotalReturnMarket S k (Real.sqrt 2)
  M.americanPrice M.P (dividendPutExercisePayoff 1 h) T

/-- The normalized American market price in log spot coordinates. -/
noncomputable def canonicalPrice (k h x : ℝ) (T : ℝ≥0) : ℝ :=
  canonicalStockPrice k h (Real.exp x) T

/-- The normalized price as a function of log spot and real time to expiry. The price is read at
`t.toNNReal`, so a negative time is read as expiry. -/
noncomputable abbrev canonicalSurface (k h x t : ℝ) : ℝ :=
  canonicalPrice k h x t.toNNReal

/-- The market price at any spot equals the Brownian stopping value. -/
theorem canonicalStockPrice_eq_brownianUsualAmericanPut (k h S : ℝ) (T : ℝ≥0) :
    canonicalStockPrice k h S T = brownianUsualAmericanPut 1 k h (Real.sqrt 2) S T :=
  (brownianUsualAmericanPut_market 1 k h (Real.sqrt 2) S T).2

/-- The normalized market price equals the value of its Brownian stopping problem. -/
theorem canonicalPrice_eq_brownianUsualAmericanPut (k h x : ℝ) (T : ℝ≥0) :
    canonicalPrice k h x T = brownianUsualAmericanPut 1 k h (Real.sqrt 2) (Real.exp x) T :=
  canonicalStockPrice_eq_brownianUsualAmericanPut k h (Real.exp x) T

/-- The canonical discounted put reward is integrable at any measurable time, for any process `W`
jointly measurable in time and sample. -/
theorem canonicalReward_integrable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hW : Measurable W.uncurry) (P : Measure Ω) [IsFiniteMeasure P] {k h : ℝ} (hk : 0 ≤ k) (x : ℝ)
    {θ : Ω → ℝ≥0} (hθ : Measurable θ) :
    Integrable (putReward W 1 k h (Real.sqrt 2) (Real.exp x) θ) P :=
  putReward_integrable hW P zero_le_one hk (Real.exp_pos x).le hθ

section CompletedPathSpace

local notation "μ" => completedMeasure gaussianLimit

private theorem brownian_zero_ae : ∀ᵐ ω ∂μ, brownian 0 ω = 0 :=
  isBrownianReal_brownian.eval_zero_ae_eq_zero

private noncomputable local instance : MeasurableSpace (ℝ≥0 → ℝ) :=
  completedMeasurableSpace gaussianLimit

/-- No bounded rule on the usual Brownian filtration earns more than `canonicalPrice`. -/
theorem expectedReward_le_canonicalPrice {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0)
    (θ : @StoppingRule (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
      brownianUsualFiltration T) :
    (∫ ω, putReward brownian 1 k h (Real.sqrt 2) (Real.exp x)
      (@StoppingRule.time _ (completedMeasurableSpace gaussianLimit) _ _ _ _ θ) ω
        ∂completedMeasure gaussianLimit) ≤ canonicalPrice k h x T := by
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut] using
    expectedReward_le_value (P := μ) (q := h) (σ := Real.sqrt 2)
      brownian_completed_measurable zero_le_one hk (Real.exp_pos x).le θ

theorem canonicalPrice_continuous {k h : ℝ} (hk : 0 ≤ k) :
    Continuous (fun z : ℝ × ℝ≥0 => canonicalPrice k h z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hv := americanPutValue_joint_continuousAt (P := μ) (𝓕 := brownianUsualFiltration)
    (q := h) (σ := Real.sqrt 2) brownian_completed_measurable continuous_brownian
    zero_le_one hk (Real.exp_pos z.1) z.2
  have ht : Continuous (fun z : ℝ × ℝ≥0 => (Real.exp z.1, z.2)) := by fun_prop
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut,
    ContinuousAt, Function.comp_def] using Tendsto.comp
      (g := fun w : ℝ × ℝ≥0 => americanPutValue μ brownianUsualFiltration brownian
        1 k h (Real.sqrt 2) w.1 w.2) hv (ht.tendsto z)

theorem canonicalPrice_initial {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    canonicalPrice k h x 0 = putPayoff x := by
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut,
    putPayoff] using value_at_expiry (P := μ) (𝓕 := brownianUsualFiltration) (K := 1) (q := h)
      (σ := Real.sqrt 2) brownian_completed_measurable brownian_zero_ae zero_le_one hk
      (Real.exp_pos x).le

theorem canonicalPrice_bounds {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    putPayoff x ≤ canonicalPrice k h x T ∧ canonicalPrice k h x T ≤ 1 := by
  rw [canonicalPrice_eq_brownianUsualAmericanPut]
  exact ⟨payoff_le_value (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable
    brownian_zero_ae zero_le_one hk (Real.exp_pos x).le,
    value_le_strike (P := μ) (𝓕 := brownianUsualFiltration) brownian_completed_measurable
      zero_le_one hk (Real.exp_pos x).le⟩

theorem canonicalPrice_decay {k h : ℝ} (hk : 0 ≤ k) (T : ℝ≥0) :
    Tendsto (fun x => canonicalPrice k h x T) atTop (𝓝 0) := by
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut,
    Function.comp_def] using (americanPutValue_spot_decay (P := μ) (𝓕 := brownianUsualFiltration)
      (q := h) (σ := Real.sqrt 2) (T := T) brownian_completed_measurable continuous_brownian
      zero_le_one hk).comp Real.tendsto_exp_atTop

theorem canonicalPrice_decay_uniform {k h : ℝ} (hk : 0 ≤ k) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ t ≤ T, 0 ≤ canonicalPrice k h x t ∧ canonicalPrice k h x t < ε := by
  simpa only [canonicalPrice_eq_brownianUsualAmericanPut, brownianUsualAmericanPut] using
    Real.tendsto_exp_atTop.eventually (americanPutValue_spot_decay_uniform (P := μ)
      (𝓕 := brownianUsualFiltration) (q := h) (σ := Real.sqrt 2) brownian_completed_measurable
      continuous_brownian zero_le_one hk T hε)

end CompletedPathSpace

/-- The canonical price is jointly continuous in log spot and real time, read at `t.toNNReal`. -/
theorem canonicalPrice_clamped_continuous {k h : ℝ} (hk : 0 ≤ k) :
    Continuous (fun z : ℝ × ℝ => canonicalPrice k h z.1 z.2.toNNReal) :=
  (canonicalPrice_continuous hk).comp
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))

/-- The canonical price, read at `t.toNNReal`, is a `PutEnvelope`, so the classical first-contact
and verification arguments apply to it at strike `1`, volatility `Real.sqrt 2` and spot
`Real.exp x`. -/
theorem canonicalPrice_putEnvelope {k h : ℝ} (hk : 0 ≤ k) :
    PutEnvelope (canonicalSurface k h) where
  price_continuous := (canonicalPrice_clamped_continuous hk).continuousOn
  initial x := by
    change canonicalPrice k h x (0 : ℝ).toNNReal = putPayoff x
    simpa only [Real.toNNReal_zero] using canonicalPrice_initial hk x
  dominates x t _ := (canonicalPrice_bounds hk x t.toNNReal).1
  bounded x t _ := (canonicalPrice_bounds hk x t.toNNReal).2

end MathFinLib.BlackScholes.AmericanPut.Stopping
