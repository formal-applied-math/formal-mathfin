/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Canonical.StrictExerciseGeometry
public import MathFin.Models.BlackScholes.American.Stopping.Classical.ClassicalContact

/-! # A first-contact rule constructed from the canonical stopping price

The canonical price `canonicalPrice` is a `PutEnvelope`, so the classical first-contact rule
`classicalContactRule` applies to it at strike `1`, rate `k`, dividend `h`, volatility
`Real.sqrt 2` and spot `Real.exp x`: the rule stopping at the first zero of the gap between the
discounted price and the discounted payoff is admissible and exercises at payoff contact. The
lemmas here only restate the classical ones in the normalized conventions
(`x + (k-h-1)*t + Real.sqrt 2 * W t` for the log spot, remaining time `T - t`).
Optimality and the dynamic programming principle are not assumed.

## Main definitions

* `canonicalContactRule`: the first-contact rule for the canonical price `canonicalPrice` at strike
  `1`, rate `k`, dividend `h`, volatility `√2` and spot `eˣ`: it stops at the first zero of the
  gap between the discounted price and the discounted payoff.
* `canonicalDiscountedPrice`: the discounted canonical price along the Brownian log-state.
* `canonicalFrozenReward`: the discounted put reward of the canonical model frozen at the horizon,
  with `canonicalFrozenReward_continuous` and, for `0 ≤ k`, `canonicalFrozenReward_norm_le`
  (norm at most `1`).
* `brownianUsualCanonicalContactRule`: `canonicalContactRule` for the Brownian motion on the
  completed usual Brownian space.

## Main results

* `classicalLogSpot_canonical`: at strike `1`, volatility `√2` and spot `eˣ`, the classical log
  spot is `x + (k-h-1) t + √2 W t`.
* `canonicalContactRule_price_eq`: for `0 ≤ k` and a continuous-path adapted `W`, at the rule's
  stopping time the canonical price at the log state and remaining time equals the put payoff.
* `canonicalContactRule_continuation_before`: before the stopping time, the log state with
  remaining time lies in `canonicalContinuationRegion`.
* `canonicalContactRule_exercise_before_expiry`: if the rule stops before `T`, the spot at the
  stopping time is at most the stock boundary at the remaining time.
* `canonicalContactRule_contact`, `canonicalContactRule_reward_lt`: for the Brownian motion,
  the discounted canonical price equals the discounted reward at the stopping time, and strictly
  exceeds it before then.

## Tags

first contact, contact rule, stopping rule, payoff contact, American put, MSC 60G40, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

variable {Ω : Type*}

/-- At strike `1`, spot `Real.exp x` and volatility `Real.sqrt 2` the strike-normalized log spot
is `x + (k-h-1)*t + Real.sqrt 2 * W t`. -/
@[simp] theorem classicalLogSpot_canonical (W : ℝ≥0 → Ω → ℝ) (k h x : ℝ) (t : ℝ≥0) (ω : Ω) :
    classicalLogSpot W 1 k h (Real.sqrt 2) (Real.exp x) t ω =
      x+(k-h-1)*(t : ℝ)+Real.sqrt 2*W t ω := by
  simp only [classicalLogSpot,div_one,Real.log_exp,Real.sq_sqrt zero_le_two]
  ring

variable [MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {W : ℝ≥0 → Ω → ℝ} {k h : ℝ}

/-- The rule stopping at the first zero of the gap between the discounted price and the
discounted payoff, that is, at first contact of the price with the payoff: the classical
first-contact rule for the canonical price. -/
noncomputable abbrev canonicalContactRule (hk : 0 ≤ k) (hW : Adapted 𝓕 W)
    (hpaths : ∀ ω, Continuous (fun t => W t ω)) (x : ℝ) (T : ℝ≥0) : StoppingRule 𝓕 T :=
  classicalContactRule k h (Real.sqrt 2)
    (canonicalPrice_putEnvelope (h := h) hk) hW hpaths one_pos (Real.exp_pos x) T

theorem canonicalContactRule_price_eq (hk : 0 ≤ k) (hW : Adapted 𝓕 W)
    (hpaths : ∀ ω, Continuous (fun t => W t ω)) (x : ℝ) (T : ℝ≥0) (ω : Ω) :
    let s := (canonicalContactRule (h := h) hk hW hpaths x T).time ω
    canonicalPrice k h (x+(k-h-1)*(s : ℝ)+Real.sqrt 2*W s ω) ((T : ℝ)-(s : ℝ)).toNNReal =
      putPayoff (x+(k-h-1)*(s : ℝ)+Real.sqrt 2*W s ω) := by
  have he := classicalContactRule_price_eq (r := k) (q := h) (σ := Real.sqrt 2)
    (canonicalPrice_putEnvelope (h := h) hk) hW hpaths one_pos (Real.exp_pos x) T ω
  simpa using he

theorem canonicalContactRule_continuation_before (hk : 0 ≤ k) (hW : Adapted 𝓕 W)
    (hpaths : ∀ ω, Continuous (fun t => W t ω)) (x : ℝ) (T : ℝ≥0) (ω : Ω)
    {t : ℝ≥0} (ht : t < (canonicalContactRule (h := h) hk hW hpaths x T).time ω) :
    (x+(k-h-1)*(t : ℝ)+Real.sqrt 2*W t ω, (T : ℝ)-(t : ℝ)) ∈ canonicalContinuationRegion k h := by
  obtain ⟨htT,hlt⟩ := classicalContactRule_payoff_lt (r := k) (q := h)
    (σ := Real.sqrt 2) (canonicalPrice_putEnvelope (h := h) hk) hW hpaths one_pos
    (Real.exp_pos x) ω ht
  refine ⟨sub_pos.mpr (by exact_mod_cast htT),?_⟩
  simpa using hlt

theorem canonicalContactRule_exercise_before_expiry (hk : 0 ≤ k) (hW : Adapted 𝓕 W)
    (hpaths : ∀ ω, Continuous (fun t => W t ω)) (x : ℝ) (T : ℝ≥0) (ω : Ω)
    (ht : (canonicalContactRule (h := h) hk hW hpaths x T).time ω < T) :
    let s := (canonicalContactRule (h := h) hk hW hpaths x T).time ω
    Real.exp (x+(k-h-1)*(s : ℝ)+Real.sqrt 2*W s ω) ≤
      canonicalStockBoundary k h ((T : ℝ)-(s : ℝ)) := by
  intro s
  have hpos : 0 < (T : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast ht)
  have hnn : 0 ≤ (T : ℝ) - (s : ℝ) := hpos.le
  have he := canonicalPrice_contact_iff (h := h) hk
    (x+(k-h-1)*(s : ℝ)+Real.sqrt 2*W s ω)
    (T := ((T : ℝ)-(s : ℝ)).toNNReal) (Real.toNNReal_pos.mpr hpos)
  rw [Real.coe_toNNReal _ hnn] at he
  exact he.mp (canonicalContactRule_price_eq hk hW hpaths x T ω)

/-- The discounted canonical price along the Brownian log-state: the classical candidate of the
canonical price `canonicalPrice k h`, at strike `1`, rate `k`, dividend `h`, volatility
`Real.sqrt 2` and spot `Real.exp x`. -/
noncomputable abbrev canonicalDiscountedPrice (k h x : ℝ) (T : ℝ≥0) :=
  classicalCandidate brownian 1 k h (Real.sqrt 2) (Real.exp x)
    (fun x t => canonicalPrice k h x t.toNNReal) T

/-- The discounted put reward of the canonical model frozen at the horizon `T`: strike `1`, rate
`k`, dividend `h`, volatility `Real.sqrt 2`, spot `Real.exp x`. -/
noncomputable abbrev canonicalFrozenReward (k h x : ℝ) (T : ℝ≥0) :=
  frozenPutReward brownian 1 k h (Real.sqrt 2) (Real.exp x) T

theorem canonicalFrozenReward_continuous (k h x : ℝ) (T : ℝ≥0) (ω : ℝ≥0 → ℝ) :
    Continuous (fun t => canonicalFrozenReward k h x T t ω) :=
  frozenPutReward_continuous continuous_brownian T ω

theorem canonicalFrozenReward_norm_le {k : ℝ} (hk : 0 ≤ k) (h x : ℝ) (T t : ℝ≥0)
    (ω : ℝ≥0 → ℝ) : ‖canonicalFrozenReward k h x T t ω‖ ≤ 1 :=
  frozenPutReward_norm_le zero_le_one hk (Real.exp_pos x).le T t ω

section Brownian

variable [MeasurableSpace (ℝ≥0 → ℝ)] {𝓖 : Filtration ℝ≥0 ‹MeasurableSpace (ℝ≥0 → ℝ)›}

/-- At first contact the discounted canonical price equals the discounted reward. -/
theorem canonicalContactRule_contact (hk : 0 ≤ k) (hW : Adapted 𝓖 brownian)
    (hpaths : ∀ ω, Continuous (fun t => brownian t ω)) (x : ℝ) (T : ℝ≥0) (ω : ℝ≥0 → ℝ) :
    let θ := canonicalContactRule (h := h) hk hW hpaths x T
    canonicalDiscountedPrice k h x T (θ.time ω) ω =
      putReward brownian 1 k h (Real.sqrt 2) (Real.exp x) θ.time ω :=
  classicalContactRule_contact
    (canonicalPrice_putEnvelope (h := h) hk) hW hpaths one_pos (Real.exp_pos x) T ω

/-- Before first contact the discounted canonical price strictly exceeds the discounted reward. -/
theorem canonicalContactRule_reward_lt (hk : 0 ≤ k) (hW : Adapted 𝓖 brownian)
    (hpaths : ∀ ω, Continuous (fun t => brownian t ω)) (x : ℝ) (T : ℝ≥0) (ω : ℝ≥0 → ℝ)
    {t : ℝ≥0} (ht : t < (canonicalContactRule (h := h) hk hW hpaths x T).time ω) :
    canonicalFrozenReward k h x T t ω < canonicalDiscountedPrice k h x T t ω :=
  classicalContactRule_reward_lt
    (canonicalPrice_putEnvelope (h := h) hk) hW hpaths one_pos (Real.exp_pos x) ω ht

end Brownian

theorem brownianUsual_adapted :
    @Adapted _ _ (completedMeasurableSpace gaussianLimit) _ _ _
        brownianUsualFiltration brownian := by
  intro t
  exact (brownian_adapted t).mono (brownian_completedRaw_le_usual t) le_rfl

/-- Concrete admissible rule on the completed usual Brownian space. -/
noncomputable def brownianUsualCanonicalContactRule {k h : ℝ} (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    @StoppingRule (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit) ℝ≥0 _
      brownianUsualFiltration T :=
  @canonicalContactRule _ (completedMeasurableSpace gaussianLimit) brownianUsualFiltration
    brownian k h hk brownianUsual_adapted continuous_brownian x T

end MathFin.BlackScholes.AmericanPut.Stopping
