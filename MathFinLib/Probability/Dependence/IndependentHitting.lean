/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.ExitTime
public import Mathlib.Probability.Independence.Integration

/-!
# Integrating over paths that avoid a closed set

A random variable independent of a continuous process is independent of the information
in its coordinates. Hitting a closed set can involve uncountably many times. The
rational-time description of hitting gives an event in the coordinate σ-algebra
that agrees with it on all continuous paths.

## Main results

* `integral_indicator_avoid_of_indepFun` factors the expectation on the survival event.

## Tags

independence, hitting time, continuous process, MSC 60G40
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- An independent integrable variable restricted to paths avoiding a closed set
has expectation equal to its mean times the probability of survival. -/
theorem integral_indicator_avoid_of_indepFun {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {s : Set E} (hs : IsClosed s) (hne : s.Nonempty) (T : ℝ≥0)
    {f : Ω → ℝ} (hf : Integrable f P)
    (hi : IndepFun f (fun ω t ↦ X t ω) P) :
    ∫ ω, {ω | ∃ t ≤ T, X t ω ∈ s}ᶜ.indicator f ω ∂P =
      (∫ ω, f ω ∂P) * (1 - P.real {ω | ∃ t ≤ T, X t ω ∈ s}) := by
  let B := {ω | ∀ m : ℕ, ∃ q : ℚ, Real.toNNReal q ≤ T ∧
    Metric.infDist (X (Real.toNNReal q) ω) s < 1 / (m + 1)}
  have hBm : MeasurableSet[mΩ] B := measurableSet_forall_infDist_lt s T fun t _ ↦ hm t
  have he : {ω | ∃ t ≤ T, X t ω ∈ s} =ᵐ[P] B := by
    filter_upwards [hc] with ω hω
    have h := hittingAfter_le_iff_forall_infDist_lt hs hne hω T
    rw [hittingAfter_le_iff_of_isClosed hs hω] at h
    simpa only [B, mem_ofPred_eq, mem_Icc, zero_le, true_and] using h
  have hind : IndepFun f (Bᶜ.indicator (1 : Ω → ℝ)) P := by
    let F := MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance
    have hpath : Measurable[F] (fun ω t ↦ X t ω) := measurable_iff_comap_le.mpr le_rfl
    have hB : MeasurableSet[F] B :=
      measurableSet_forall_infDist_lt s T fun t _ ↦ (measurable_pi_apply t).comp hpath
    exact indep_of_indep_of_le_right hi
      (measurable_iff_comap_le.mp (measurable_one.indicator hB.compl))
  rw [measureReal_congr he, ← probReal_compl_eq_one_sub hBm, ← integral_indicator_one hBm.compl,
    ← hind.integral_mul_eq_mul_integral hf.aestronglyMeasurable
      (measurable_one.indicator hBm.compl).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  by_cases h : ω ∈ B
  · rw [Pi.mul_apply, indicator_of_notMem (not_not.mpr (hω.mpr h)),
      indicator_of_notMem (not_not.mpr h), mul_zero]
  · rw [Pi.mul_apply, indicator_of_mem (mt hω.mp h), indicator_of_mem h, Pi.one_apply, mul_one]

end MathFinLib
