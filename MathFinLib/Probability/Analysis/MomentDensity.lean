/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.MomentPerturbation

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Density of cash and test payoffs in `L¹`

A probability is extreme under linear moment restrictions if it admits no nontrivial
midpoint decomposition by probabilities satisfying those restrictions. This is
equivalent to `L¹` density of cash and the test payoffs. The test family can be
infinite and the tests need only be integrable.

## Main results

* `dense_momentSpan_iff` is the midpoint form of the extremality criterion.
* `eq_of_dense_momentSpan` gives uniqueness among probabilities with bounded density.
* `dense_momentSpan_of_unique` only requires uniqueness among equivalent probabilities.

## References

* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]

## Tags

extremal measure, moments, density, MSC 46E30
-/

@[expose] public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω J : Type*} [MeasurableSpace Ω] {Q R : Measure Ω} {Y : J → Ω → ℝ}

/-- Under a law `R ≤ c • Q` with `c ≠ ∞`, integration is a continuous linear functional on
`L¹(Q)`: Mathlib's inclusion `Lp.LpToLpOfMeasureLeSMul` followed by the integral on `L¹(R)`. -/
lemma Lp.integral_of_le_smul {c : ℝ≥0∞} (hc : c ≠ ∞) (hr : R ≤ c • Q) :
    ∃ F : Lp ℝ 1 Q →L[ℝ] ℝ, ∀ f : Lp ℝ 1 Q, F f = ∫ ω, f ω ∂R := by
  refine ⟨L1.integralCLM.comp (Lp.LpToLpOfMeasureLeSMul hc hr), fun f ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc hr f)

lemma integral_indicatorConstLp_of_ac {s : Set Ω} (hs : MeasurableSet s)
    [IsFiniteMeasure Q] (hr : R ≪ Q) :
    (∫ ω, (indicatorConstLp 1 hs (measure_ne_top Q s) (1 : ℝ) : Lp ℝ 1 Q) ω ∂R) =
      (R s).toReal := by
  rw [integral_congr_ae (hr.ae_le (indicatorConstLp_coeFn (p := 1) (hs := hs)
      (hμs := measure_ne_top Q s) (c := (1 : ℝ)))),
    integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rfl

variable [IsProbabilityMeasure Q]

/-- Bounded changes of law that preserve test means also preserve the mean of
each element of the closed span of cash and the tests. -/
theorem integral_eq_of_mem_closure_momentSpan [IsProbabilityMeasure R]
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hr : R ≤ c • Q)
    (he : ∀ j, (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q)
    {g : Lp ℝ 1 Q} (hg : g ∈ closure (momentSpan Q Y : Set (Lp ℝ 1 Q))) :
    (∫ ω, g ω ∂R) = ∫ ω, g ω ∂Q := by
  have h := (Measure.absolutelyContinuous_of_le hr).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left c)
  obtain ⟨F, hF⟩ := Lp.integral_of_le_smul hc hr
  obtain ⟨G, hG⟩ := Lp.integral_of_le_smul (R := Q) (Q := Q) ENNReal.one_ne_top (by simp)
  have hagree (f : Lp ℝ 1 Q) (y : Ω → ℝ) (hy : f =ᵐ[Q] y)
      (h' : (∫ ω, y ω ∂R) = ∫ ω, y ω ∂Q) : F f = G f := by
    rw [hF, hG, integral_congr_ae (h.ae_le hy), integral_congr_ae hy, h']
  have hall : EqOn F G (momentSpan Q Y : Set (Lp ℝ 1 Q)) := by
    apply LinearMap.eqOn_span' (f := F.toLinearMap) (g := G.toLinearMap)
    rintro f (rfl | ⟨j, hj⟩)
    · exact hagree _ _ (Lp.coeFn_const 1 Q (1 : ℝ)) (by simp [Function.const])
    · exact hagree _ _ hj (he j)
  rw [← hF, ← hG]
  exact hall.closure F.continuous G.continuous hg

/-- A dense span identifies the law among probabilities with bounded density
relative to `Q`. -/
theorem eq_of_dense_momentSpan (hd : Dense (momentSpan Q Y : Set (Lp ℝ 1 Q)))
    [IsProbabilityMeasure R] {c : ℝ≥0∞} (hc : c ≠ ∞) (hr : R ≤ c • Q)
    (he : ∀ j, (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) : R = Q := by
  have h := (Measure.absolutelyContinuous_of_le hr).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left c)
  refine Measure.ext fun s hs ↦ (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top R s) (measure_ne_top Q s)).mp ?_
  rw [← integral_indicatorConstLp_of_ac hs h, ← integral_indicatorConstLp_of_ac hs
    (Measure.AbsolutelyContinuous.rfl : Q ≪ Q)]
  exact integral_eq_of_mem_closure_momentSpan hc hr he (hd _)

/-- **Douglas' extremality criterion.** Cash and the tests span a dense subspace of
`L¹(Q)` exactly when every midpoint decomposition into probabilities with the same
moments is trivial. The component laws in the test need not be equivalent to `Q`. -/
theorem dense_momentSpan_iff (hi : ∀ j, Integrable (Y j) Q) :
    Dense (momentSpan Q Y : Set (Lp ℝ 1 Q)) ↔
      ∀ R S : Measure Ω, IsProbabilityMeasure R → IsProbabilityMeasure S →
        R + S = (2 : ℝ≥0∞) • Q →
        (∀ j, (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) →
        (∀ j, (∫ ω, Y j ω ∂S) = ∫ ω, Y j ω ∂Q) → R = Q ∧ S = Q := by
  constructor
  · intro hd R S hR hS he h₁ h₂
    have hr : R ≤ (2 : ℝ≥0∞) • Q := he ▸ Measure.le_add_right le_rfl
    have hs : S ≤ (2 : ℝ≥0∞) • Q := he ▸ Measure.le_add_left le_rfl
    exact ⟨eq_of_dense_momentSpan hd (by norm_num) hr h₁,
      eq_of_dense_momentSpan hd (by norm_num) hs h₂⟩
  · intro h
    by_contra hd
    obtain ⟨R, S, hR, hS, hn, he, hy⟩ := exists_tilt_of_not_dense_momentSpan hi hd
    exact hn (h R S hR.isProb hS.isProb he (fun j ↦ (hy j).1.2) (fun j ↦ (hy j).2.2)).1

/-- Uniqueness among equivalent laws already implies density. -/
theorem dense_momentSpan_of_unique (hi : ∀ j, Integrable (Y j) Q)
    (hu : ∀ R : Measure Ω, IsProbabilityMeasure R → R ≪ Q → Q ≪ R →
      (∀ j, Integrable (Y j) R ∧ (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) → R = Q) :
    Dense (momentSpan Q Y : Set (Lp ℝ 1 Q)) := by
  by_contra hd
  obtain ⟨R, _, hR, _, hn, _, hy⟩ := exists_tilt_of_not_dense_momentSpan hi hd
  exact hn (hu R hR.isProb hR.ac hR.ac' fun j ↦ (hy j).1)

end MeasureTheory
