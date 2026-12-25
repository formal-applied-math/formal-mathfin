/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Optimality.ContactRuleMartingale
public import MathFinLib.Models.BlackScholes.American.Stopping.Canonical.ContinuationRectangles

/-! # Local rectangular mean-value property of the canonical American price

The exit rule is constructed from the log-price path, independently of any PDE.
For rectangles inside continuation it precedes contact, so the canonical-price
martingale gives an exact local exit representation.

## Main definitions

* `canonicalRectangleExitRule`: the exit rule from the rectangle of spatial half-width `R` and
  duration `δ` for the Brownian log-state started at `x`, on the completed usual filtration.
* `canonicalRectangleExitTime`: the stopping time of `canonicalRectangleExitRule`.

## Main results

* `canonicalRectangleExit_boundary_ae`: for `R > 0` and `δ > 0`, almost surely the exit time is
  positive, the log state at that time is within `R` of `x`, and either it is at distance `R`
  or the exit time is `δ`.
* `canonicalRectangleExit_le_contact`: for `0 ≤ k` and a rectangle inside the continuation region,
  the exit time is at most the first-contact time on every path.
* `canonicalPrice_rectangle_meanValue`: for `0 ≤ k`, `δ ≤ T` and a rectangle inside the
  continuation region, the expected discounted canonical price at the rectangle exit equals
  `canonicalPrice k h x T`.

## Tags

mean-value property, rectangle exit, local martingale, continuation region, stopping rule,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

theorem brownianLogState_continuous (β σ x : ℝ) (ω : ℝ≥0 → ℝ) :
    Continuous (fun t => logState brownian β σ x t ω) := by
  have hw := continuous_brownian ω
  unfold logState
  fun_prop

theorem brownianLogState_usual_adapted (β σ x : ℝ) :
    @Adapted _ _ (completedMeasurableSpace gaussianLimit) _ _ _ brownianUsualFiltration
      (logState brownian β σ x) := by
  intro t
  exact measurable_const.add (measurable_const.mul (brownianUsual_adapted t))

/-- Exit rule from the rectangle of spatial half-width `R` and duration `δ`, for the
Brownian log-state started at `x`, on the completed usual filtration: the exit from the ball of
radius `R` around `x`, capped at `δ`. -/
noncomputable def canonicalRectangleExitRule (k h x R : ℝ) (δ : ℝ≥0) :
    @StoppingRule (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
      brownianUsualFiltration δ :=
  exitRule (mΩ := completedMeasurableSpace gaussianLimit) (𝓕 := brownianUsualFiltration)
    (V := Metric.ball x R) Metric.isOpen_ball
    (brownianLogState_usual_adapted (k-h-1) (Real.sqrt 2) x)
    (brownianLogState_continuous (k-h-1) (Real.sqrt 2) x) δ

/-- The stopping time of `canonicalRectangleExitRule`. -/
noncomputable def canonicalRectangleExitTime (k h x R : ℝ) (δ : ℝ≥0) : (ℝ≥0 → ℝ) → ℝ≥0 :=
  @StoppingRule.time _ (completedMeasurableSpace gaussianLimit) ℝ≥0 _ brownianUsualFiltration δ
    (canonicalRectangleExitRule k h x R δ)

/-- If the driver starts at zero, the exit from the rectangle is at a positive time, and the
log-state is within `R` of its start up to that time, the time itself included. -/
theorem canonicalRectangleExit_of_brownian_zero (k h x : ℝ) {R : ℝ} (hR : 0 < R)
    {δ : ℝ≥0} (hδ : 0 < δ) {ω : ℝ≥0 → ℝ} (hω : brownian 0 ω = 0) :
    0 < canonicalRectangleExitTime k h x R δ ω ∧
      ∀ s ≤ canonicalRectangleExitTime k h x R δ ω,
        |logState brownian (k-h-1) (Real.sqrt 2) x s ω-x| ≤ R := by
  have hc := brownianLogState_continuous (k-h-1) (Real.sqrt 2) x ω
  have hs : logState brownian (k-h-1) (Real.sqrt 2) x 0 ω ∈ Metric.ball x R := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa only [logState,NNReal.coe_zero,mul_zero,add_zero,hω,sub_self,abs_zero] using hR
  refine ⟨exitCap_pos Metric.isOpen_ball hc hδ hs, fun s hst ↦ ?_⟩
  have hb := Metric.mem_closedBall.1 (mem_of_le_exitCap (T := δ) (V := Metric.ball x R) hc
    Metric.isClosed_closedBall Metric.ball_subset_closedBall (Metric.ball_subset_closedBall hs) hst)
  rwa [Real.dist_eq] at hb

theorem canonicalRectangleExit_boundary_ae (k h x : ℝ) {R : ℝ} (hR : 0 < R)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᵐ ω ∂completedMeasure gaussianLimit,
      let s := canonicalRectangleExitTime k h x R δ ω
      0 < s ∧ |logState brownian (k-h-1) (Real.sqrt 2) x s ω-x| ≤ R ∧
        (|logState brownian (k-h-1) (Real.sqrt 2) x s ω-x| = R ∨ s = δ) := by
  let μ := completedMeasure gaussianLimit
  have hz : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  filter_upwards [hz] with ω hω
  obtain ⟨hpos, hb⟩ := canonicalRectangleExit_of_brownian_zero k h x hR hδ hω
  refine ⟨hpos, hb _ le_rfl, ?_⟩
  rcases exitCap_cases (T := δ) (V := Metric.ball x R) Metric.isOpen_ball
    (brownianLogState_continuous (k-h-1) (Real.sqrt 2) x ω) with h | h
  · exact Or.inr h.1
  · rw [Metric.mem_ball, Real.dist_eq, not_lt] at h
    exact Or.inl ((hb _ le_rfl).antisymm h)

theorem canonicalRectangleExit_le_contact {k h : ℝ} (hk : 0 ≤ k) {x R : ℝ} {T δ : ℝ≥0}
    (hrect : InContinuationRectangle k h x T R δ) (ω : ℝ≥0 → ℝ) :
    canonicalRectangleExitTime k h x R δ ω ≤
      brownianUsualCanonicalContactTime (h := h) hk x T ω := by
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  let τ := brownianUsualCanonicalContactRule (h := h) hk x T
  let ρ := canonicalRectangleExitRule k h x R δ
  change ρ.time ω ≤ τ.time ω
  by_contra! hlt
  have hs := Metric.mem_ball.1 (mem_of_lt_exitCap (T := δ)
    (X := logState brownian (k-h-1) (Real.sqrt 2) x) (V := Metric.ball x R) hlt)
  rw [Real.dist_eq] at hs
  have hp := hrect (τ.time ω) (hlt.le.trans (ρ.le_horizon ω))
    (logState brownian (k-h-1) (Real.sqrt 2) x (τ.time ω) ω) hs.le
  have hz := canonicalContactRule_price_eq (h := h) hk brownianUsual_adapted
    continuous_brownian x T ω
  exact hp.2.ne' hz

theorem canonicalPrice_rectangle_meanValue {k h : ℝ} (hk : 0 ≤ k) {x R : ℝ} {T δ : ℝ≥0}
    (hδT : δ ≤ T) (hrect : InContinuationRectangle k h x T R δ) :
    (∫ ω, Real.exp (-k*(canonicalRectangleExitTime k h x R δ ω : ℝ))*
      canonicalPrice k h
        (logState brownian (k-h-1) (Real.sqrt 2) x (canonicalRectangleExitTime k h x R δ ω) ω)
        ((T : ℝ)-(canonicalRectangleExitTime k h x R δ ω : ℝ)).toNNReal
        ∂completedMeasure gaussianLimit) =
      canonicalPrice k h x T := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  let ρ := canonicalRectangleExitRule k h x R δ
  let η := ρ.extend hδT
  have he := canonicalPrice_contact_meanValue (h := h) hk x T η
  have hfun : (fun ω => canonicalDiscountedPrice k h x T
      (min (η.time ω) (brownianUsualCanonicalContactTime (h := h) hk x T ω)) ω) =
      fun ω => Real.exp (-k*(canonicalRectangleExitTime k h x R δ ω : ℝ))*
        canonicalPrice k h
          (logState brownian (k-h-1) (Real.sqrt 2) x (canonicalRectangleExitTime k h x R δ ω) ω)
          ((T : ℝ)-(canonicalRectangleExitTime k h x R δ ω : ℝ)).toNNReal := by
    funext ω
    have hle := canonicalRectangleExit_le_contact hk hrect ω
    change canonicalDiscountedPrice k h x T
      (min (canonicalRectangleExitTime k h x R δ ω)
        (brownianUsualCanonicalContactTime (h := h) hk x T ω))
          ω = _
    rw [min_eq_left hle]
    have ht : canonicalRectangleExitTime k h x R δ ω ≤ T := (ρ.le_horizon ω).trans hδT
    simp only [canonicalDiscountedPrice_apply,min_eq_left ht]
  rw [hfun] at he
  exact he

end MathFinLib.BlackScholes.AmericanPut.Stopping
