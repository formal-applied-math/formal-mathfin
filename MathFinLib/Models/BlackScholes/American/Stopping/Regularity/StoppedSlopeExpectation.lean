/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.PayoffSlope
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ContactTimeBoundary

/-! # Expected payoff slopes along canonical optimal rules

The time-zero boundary limit and the global log-payoff slope bound justify
dominated convergence of difference quotients along the canonical contact rules.

## Main definitions

* `canonicalContactSlope`: the discounted put slope between `b` and `x`, evaluated at the canonical
  contact time `s` of the path `ω` and at the displacement `(k-h-1)*s + √2 * brownian s ω`.

## Main results

* `normalized_putReward_eq_logPayoff`: for the Brownian motion with strike `1` and `σ = √2`, the
  put reward at spot `exp x` and any time `θ ω` is `exp (-k θ)` times `putPayoff` of
  `x + ((k-h-1) θ + √2 · brownian θ)`.
* `canonicalContactSlope_bound`, `canonicalContactSlope_measurable`,
  `canonicalContactSlope_integrable`: for `0 ≤ k`, the contact slope has norm at most `1`, is
  measurable for the completed Gaussian σ-algebra, and is integrable.
* `canonicalContactSlope_eq_rewards`: the contact slope is the difference quotient of the put
  rewards at spots `exp x` and `exp b` along the canonical contact time.
* `canonicalContactSlope_tendsto_ae`, `canonicalContactSlope_integral_tendsto`: for `0 < k`,
  `0 ≤ h ≤ k` and `0 < T`, as `x` decreases to the log-boundary at `T`, the contact slope
  converges almost surely, and in expectation, to `-exp` of the log-boundary.

## Tags

payoff slope, dominated convergence, difference quotient, optimal rule, contact rule, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

theorem normalized_putReward_eq_logPayoff (k h x : ℝ) (θ : (ℝ≥0 → ℝ) → ℝ≥0)
    (ω : ℝ≥0 → ℝ) :
    putReward brownian 1 k h (Real.sqrt 2) (Real.exp x) θ ω =
      Real.exp (-k*(θ ω : ℝ))*putPayoff
        (x+((k-h-1)*(θ ω : ℝ)+Real.sqrt 2*brownian (θ ω) ω)) := by
  unfold putReward MathFinLib.gbmValue putPayoff
  rw [Real.sq_sqrt zero_le_two,show (2 : ℝ)/2 = 1 by norm_num,
    Real.exp_add x]

/-- The discounted put slope between `b` and `x`, evaluated at the canonical contact time `s` of the
path `ω` and at the displacement `(k-h-1)*s + Real.sqrt 2*brownian s ω`. -/
noncomputable def canonicalContactSlope {k h : ℝ} (hk : 0 ≤ k) (b x : ℝ) (T : ℝ≥0)
    (ω : ℝ≥0 → ℝ) : ℝ :=
  let s := brownianUsualCanonicalContactTime (h := h) hk x T ω
  discountedPutSlope k b x (s : ℝ) ((k-h-1)*(s : ℝ)+Real.sqrt 2*brownian s ω)

theorem canonicalContactSlope_bound {k h : ℝ} (hk : 0 ≤ k) (b x : ℝ) (T : ℝ≥0)
    (ω : ℝ≥0 → ℝ) : ‖canonicalContactSlope (h := h) hk b x T ω‖ ≤ 1 :=
  discountedPutSlope_bound hk (brownianUsualCanonicalContactTime hk x T ω).coe_nonneg b x _

theorem canonicalContactSlope_measurable {k h : ℝ} (hk : 0 ≤ k) (b x : ℝ) (T : ℝ≥0) :
    @Measurable _ _ (completedMeasurableSpace gaussianLimit) inferInstance
      (canonicalContactSlope (h := h) hk b x T) := by
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hτ : Measurable (brownianUsualCanonicalContactTime (h := h) hk x T) :=
    (brownianUsualCanonicalContactRule (h := h) hk x T).measurable_time
  have hW : Measurable
      (fun ω => brownian (brownianUsualCanonicalContactTime (h := h) hk x T ω) ω) :=
    brownian_completed_measurable.comp (hτ.prodMk measurable_id)
  have hs : Measurable (fun ω => (brownianUsualCanonicalContactTime (h := h) hk x T ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp hτ
  unfold canonicalContactSlope discountedPutSlope putPayoff
  dsimp only
  fun_prop

theorem canonicalContactSlope_integrable {k h : ℝ} (hk : 0 ≤ k) (b x : ℝ) (T : ℝ≥0) :
    Integrable (canonicalContactSlope (h := h) hk b x T) (completedMeasure gaussianLimit) := by
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  exact (integrable_const (1 : ℝ)).mono'
    (canonicalContactSlope_measurable hk b x T).aestronglyMeasurable
    (Eventually.of_forall (canonicalContactSlope_bound hk b x T))

theorem canonicalContactSlope_eq_rewards {k h : ℝ} (hk : 0 ≤ k) (b x : ℝ) (T : ℝ≥0)
    (ω : ℝ≥0 → ℝ) :
    canonicalContactSlope (h := h) hk b x T ω =
      (putReward brownian 1 k h (Real.sqrt 2) (Real.exp x)
        (brownianUsualCanonicalContactTime (h := h) hk x T) ω -
       putReward brownian 1 k h (Real.sqrt 2) (Real.exp b)
        (brownianUsualCanonicalContactTime (h := h) hk x T) ω)/(x-b) := by
  rw [normalized_putReward_eq_logPayoff,normalized_putReward_eq_logPayoff]
  unfold canonicalContactSlope discountedPutSlope
  ring

theorem canonicalContactSlope_tendsto_ae {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ ω ∂completedMeasure gaussianLimit,
      Tendsto
        (fun x => canonicalContactSlope (h := h) hk.le (canonicalLogBoundary k h (T : ℝ)) x T ω)
        (𝓝[>] (canonicalLogBoundary k h (T : ℝ)))
        (𝓝 (-Real.exp (canonicalLogBoundary k h (T : ℝ)))) := by
  have hz : ∀ᵐ ω ∂completedMeasure gaussianLimit, brownian 0 ω = 0 :=
    isBrownianReal_brownian.eval_zero_ae_eq_zero
  filter_upwards [brownianUsualCanonicalContactTime_tendsto_boundary hk hh hhk hT,hz] with ω hτ hω
  have ht : Tendsto (fun x => (brownianUsualCanonicalContactTime (h := h) hk.le x T ω : ℝ))
      (𝓝 (canonicalLogBoundary k h (T : ℝ))) (𝓝 0) := by
    simpa only [Function.comp_def,NNReal.coe_zero] using (NNReal.continuous_coe.tendsto 0).comp hτ
  have hw : Tendsto (fun x => brownian (brownianUsualCanonicalContactTime (h := h) hk.le x T ω) ω)
      (𝓝 (canonicalLogBoundary k h (T : ℝ))) (𝓝 0) := by
    simpa only [Function.comp_def,hω] using ((continuous_brownian ω).tendsto 0).comp hτ
  have hD := (ht.const_mul (k-h-1)).add (hw.const_mul (Real.sqrt 2))
  simp only [mul_zero,add_zero] at hD
  exact discountedPutSlope_tendsto (canonicalLogBoundary_neg hk hh hhk (by exact_mod_cast hT)) ht hD

theorem canonicalContactSlope_integral_tendsto {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun x => ∫ ω, canonicalContactSlope (h := h) hk.le
      (canonicalLogBoundary k h (T : ℝ)) x T ω ∂completedMeasure gaussianLimit)
      (𝓝[>] (canonicalLogBoundary k h (T : ℝ)))
      (𝓝 (-Real.exp (canonicalLogBoundary k h (T : ℝ)))) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ : (ℝ≥0 → ℝ) => (1 : ℝ))
    (Eventually.of_forall (fun x => (canonicalContactSlope_measurable (h := h) hk.le
      (canonicalLogBoundary k h (T : ℝ)) x T).aestronglyMeasurable))
    (Eventually.of_forall (fun x => Eventually.of_forall
      (canonicalContactSlope_bound (h := h) hk.le (canonicalLogBoundary k h (T : ℝ)) x T)))
    (integrable_const 1) (canonicalContactSlope_tendsto_ae hk hh hhk hT)
  simpa only [integral_const,probReal_univ,one_smul] using hi

end MathFinLib.BlackScholes.AmericanPut.Stopping
