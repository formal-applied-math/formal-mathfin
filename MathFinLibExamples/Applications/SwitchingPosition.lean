/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Switching sides does not change the law of the gains

A trader holds one unit of a Brownian price until time `1`. At time `1` they look at the price and,
if it has fallen, turn the position short for the rest of the horizon; otherwise they stay long.
The position is always one unit, long or short, and chosen from the past, so the gains
`∫₀ᵀ ψ dB` have the law `N(0, T)` of the price itself: the rule changes neither their mean, their
variance, nor any tail probability.

## Main results

* `hasLaw_gain_of_sq_eq_one`: any predictable position with `φ² = 1` has gains of law `N(0, T)`.
* `position_predictable`: the rule above is predictable.
* `hasLaw_switching_gain`: its gains have law `N(0, T)`.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Theorem IV.3.6

## Tags

Lévy characterisation, trading strategy, gains, reflection, worked example, MSC 60J65, MSC 91G10
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM_terminal_eq)

open MeasureTheory ProbabilityTheory MathFinLib
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal

namespace MathFinLib.Examples.SwitchingPosition

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **Gains of a unit position.** If `φ² = 1` then `∫₀ᵀ φ dB` has law `N(0, T)`. -/
theorem hasLaw_gain_of_sq_eq_one (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), φ z ^ 2 = 1) :
    HasLaw (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) (gaussianReal 0 T) μ := by
  obtain ⟨W, -, hW, hae⟩ :=
    exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one
      (hB.isFilteredPreBrownian hBmeas) T hBcont φ hφ
  have h := (hW.toIsPreBrownianReal.hasLaw_eval T).congr (hae T le_rfl).symm
  rwa [itoProcessCLM_terminal_eq] at h

/-- The position: long, turned short after time `1` if the price is then below its start. -/
noncomputable def position (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if 1 < s ∧ B 1 ω < 0 then -1 else 1

omit mΩ in
theorem abs_position (s : ℝ≥0) (ω : Ω) : |position B s ω| ≤ 1 := by
  unfold position
  split_ifs <;> norm_num

omit [IsProbabilityMeasure μ] in
/-- The position is decided by the past: it is predictable. -/
theorem position_predictable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t)) :
    IsStronglyPredictable (natFiltration hBmeas) (position B) := by
  classical
  have h1 : MeasurableSet[natFiltration hBmeas 1] {ω | B 1 ω < 0} :=
    ((hB.isFilteredPreBrownian hBmeas).stronglyAdapted 1).measurable measurableSet_Iio
  have hS := measurableSet_predictable_Ioi_prod (𝓕 := natFiltration hBmeas) h1
  have he : Function.uncurry (position B) = fun p : ℝ≥0 × Ω ↦
      if p ∈ Set.Ioi (1 : ℝ≥0) ×ˢ {ω | B 1 ω < 0} then (-1 : ℝ) else 1 := by
    funext p
    simp only [Function.uncurry, position, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq]
  unfold IsStronglyPredictable
  rw [he]
  exact StronglyMeasurable.ite hS stronglyMeasurable_const stronglyMeasurable_const

/-- **The switching rule leaves the law of the gains alone**: they are `N(0, T)`. -/
theorem hasLaw_switching_gain (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) :
    HasLaw (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T (processToLpPredictable (μ := μ) T
      (position_predictable hB hBmeas) abs_position)) (gaussianReal 0 T) μ := by
  refine hasLaw_gain_of_sq_eq_one hB hBmeas hBcont T _ ?_
  filter_upwards [processToLpPredictable_coeFn (μ := μ) T
    (position_predictable hB hBmeas) abs_position] with z hz
  rw [hz]
  simp only [Function.uncurry, position]
  split_ifs <;> norm_num

end MathFinLib.Examples.SwitchingPosition
