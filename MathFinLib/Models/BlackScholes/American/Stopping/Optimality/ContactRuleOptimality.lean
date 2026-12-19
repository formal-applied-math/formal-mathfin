/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Verification.FirstContactOptimality
public import MathFinLib.Models.BlackScholes.American.Stopping.Optimality.DiscountedSupermartingale

/-! # Optimality of first contact for the canonical usual-filtration American price

No PDE, smooth-fit or boundary-regularity premise is used. The nearly optimal
sequence consists of the already constructed optimal physical-grid rules.

## Main definitions

* `brownianUsualCanonicalContactTime`: the stopping time of `brownianUsualCanonicalContactRule`.

## Main results

* `brownianUsualCanonicalContactRule_optimal`: for `0 ≤ k`, the expected discounted put reward at
  the first-contact time equals `canonicalPrice k h x T`.

## Tags

optimal first contact, optimal stopping rule, usual filtration, American put, contact time,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

/-- The stopping time of `brownianUsualCanonicalContactRule`. -/
noncomputable def brownianUsualCanonicalContactTime {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    (ℝ≥0 → ℝ) → ℝ≥0 :=
  @StoppingRule.time (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
    brownianUsualFiltration T
    (brownianUsualCanonicalContactRule (h := h) hk x T)

theorem brownianUsualCanonicalContactRule_optimal {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    (∫ ω, putReward brownian 1 k h (Real.sqrt 2) (Real.exp x)
      (brownianUsualCanonicalContactTime (h := h) hk x T) ω ∂completedMeasure gaussianLimit) =
      canonicalPrice k h x (T : ℝ) := by
  let μ := completedMeasure gaussianLimit
  have hinit : canonicalDiscountedPrice k h x T 0 =ᵐ[μ] fun _ => canonicalPrice k h x (T : ℝ) :=
    canonicalDiscountedPrice_initial k h x T
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  let U := canonicalDiscountedPrice k h x T
  let Z := canonicalFrozenReward k h x T
  let τ : StoppingRule brownianUsualFiltration T :=
    canonicalContactRule (h := h) hk brownianUsual_adapted continuous_brownian x T
  let θ : ℕ → StoppingRule brownianUsualFiltration T := canonicalOptimalGridRule k h x T
  have hU := canonicalDiscountedPrice_usual_supermartingale (h := h) hk x T
  have hUc := canonicalDiscountedPrice_continuous (h := h) hk x T
  have hUb := canonicalDiscountedPrice_bound (h := h) hk x T
  have hZc := canonicalFrozenReward_continuous k h x T
  have hZm : Measurable Z.uncurry := measurable_uncurry_of_continuous_of_measurable hZc
    (fun t =>
        putReward_measurable brownian_completed_measurable 1 k h (Real.sqrt 2) (Real.exp x)
        measurable_const)
  have hZb := canonicalFrozenReward_norm_le hk h x T
  have hdom (t : ℝ≥0) (_ : t ≤ T) (ω : ℝ≥0 → ℝ) : Z t ω ≤ U t ω :=
    canonicalDiscountedPrice_dominates hk x T t ω
  have hbefore (ω : ℝ≥0 → ℝ) (t : ℝ≥0) (ht : t < τ.time ω) : Z t ω < U t ω := by
    change Z t ω < canonicalDiscountedPrice k h x T t ω
    exact canonicalContactRule_reward_lt hk brownianUsual_adapted continuous_brownian x T ω ht
  have hZrule (η : StoppingRule brownianUsualFiltration T) :
      (fun ω => Z (η.time ω) ω) = putReward brownian 1 k h (Real.sqrt 2) (Real.exp x) η.time := by
    funext ω
    unfold Z canonicalFrozenReward frozenPutReward putReward
    simp only [min_eq_left (η.le_horizon ω)]
  have hcontact : ∀ᵐ ω ∂μ, U (τ.time ω) ω = Z (τ.time ω) ω := by
    refine Eventually.of_forall fun ω => ?_
    change canonicalDiscountedPrice k h x T (τ.time ω) ω = Z (τ.time ω) ω
    exact (canonicalContactRule_contact hk brownianUsual_adapted continuous_brownian x T ω).trans
      (congrFun (hZrule τ) ω).symm
  have hI0 : (∫ ω, U 0 ω ∂μ) = canonicalPrice k h x (T : ℝ) := by
    rw [integral_congr_ae hinit]
    simp
  have happrox : Tendsto (fun n => ∫ ω, Z ((θ n).time ω) ω ∂μ) atTop (𝓝 (∫ ω, U 0 ω ∂μ)) := by
    simp only [hZrule,hI0]
    exact canonicalOptimalGridRule_payoffs_tendsto hk x T
  have he :=
      firstContact_expectedReward_eq_initial hU hUc hUb hZm hZc hZb hdom τ hbefore
      hcontact θ happrox
  rw [hZrule,hI0] at he
  convert! he using 1

end MathFinLib.BlackScholes.AmericanPut.Stopping
