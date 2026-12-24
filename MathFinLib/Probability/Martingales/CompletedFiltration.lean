/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

/-! # Completing the ambient probability space

The completed σ-algebra has the sets that agree almost everywhere with a measurable set. Original
measurable integrals are unchanged, a filtration is also one of the completed ambient space, and a
supermartingale stays one there.

## Main definitions

* `completedMeasurableSpace`: the `P`-completion of the ambient σ-algebra: the sets that agree
  `P`-almost everywhere with a measurable set.
* `completedMeasure`: the completion of `P`, read as a measure on the completed σ-algebra.
* `completedAmbientFiltration`: the same filtration `𝓕`, regarded as a filtration of the completed
  ambient σ-algebra.

## Main results

* `ambient_le_completion`: the ambient σ-algebra is contained in the completed one.
* `completion_trim_original`: restricting the completed measure to the ambient σ-algebra
  gives back `P`.
* `integral_completion_original`: a strongly measurable `f` has the same integral against the
  completed measure as against `P`.
* `completedMeasure_apply_of_measurableSet`: the completed measure agrees with `P` on ambient
  measurable sets.
* `hasLaw_completion`, `indep_completion`: a law, and an independence of ambient σ-algebras,
  holding under `P` also hold under the completed measure.
* `supermartingale_completion`: a supermartingale stays one on the completed space.

## Tags

completion of probability space, null sets, ambient measure, filtration, MSC 60G05, MSC 28A12
-/

@[expose] public section

namespace MathFinLib

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)

/-- The `P`-completion of the ambient σ-algebra: the sets that agree `P`-almost everywhere
with an `mΩ`-measurable set. -/
@[reducible] noncomputable def completedMeasurableSpace : MeasurableSpace Ω :=
  eventuallyMeasurableSpace mΩ (ae P)

/-- The completion of `P`, read as a measure on the completed σ-algebra. -/
noncomputable def completedMeasure : @Measure Ω (completedMeasurableSpace P) := P.completion

theorem ambient_le_completion : mΩ ≤ completedMeasurableSpace P :=
  fun _ hs => hs.nullMeasurableSet

theorem completion_trim_original : (completedMeasure P).trim (ambient_le_completion P) = P := by
  ext s hs
  rw [trim_measurableSet_eq (ambient_le_completion P) hs]
  rfl

theorem integral_completion_original {f : Ω → ℝ} (hf : StronglyMeasurable f) :
    (∫ ω, f ω ∂completedMeasure P) = ∫ ω, f ω ∂P := by
  rw [integral_trim (ambient_le_completion P) hf,completion_trim_original]

/-- The same filtration `𝓕`, regarded as a filtration of the completed ambient σ-algebra. -/
noncomputable def completedAmbientFiltration (𝓕 : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (completedMeasurableSpace P) where
  seq := fun t => 𝓕 t
  mono' := fun _ _ h => 𝓕.mono h
  le' := fun t => (𝓕.le t).trans (ambient_le_completion P)

instance completion_isProbabilityMeasure [IsProbabilityMeasure P] : IsProbabilityMeasure
    (completedMeasure P) :=
  ⟨by change P Set.univ = 1; exact measure_univ⟩

instance completedMeasure_isComplete : (completedMeasure P).IsComplete :=
  ⟨fun _ hs => NullMeasurableSet.of_null hs⟩

theorem completedMeasure_apply_of_measurableSet {s : Set Ω} (hs : MeasurableSet s) :
    completedMeasure P s = P s := by
  rw [← trim_measurableSet_eq (ambient_le_completion P) hs, completion_trim_original]

/-- A law under `P` of an ambient measurable map is the same law under the completed measure. -/
theorem hasLaw_completion {β : Type*} [MeasurableSpace β] {f : Ω → β} {ν : Measure β}
    (h : HasLaw f ν P) (hf : Measurable f) :
    @HasLaw Ω β (completedMeasurableSpace P) _ f ν (completedMeasure P) := by
  have hf' : @Measurable _ _ (completedMeasurableSpace P) _ f :=
    hf.mono (ambient_le_completion P) le_rfl
  refine @HasLaw.mk Ω β (completedMeasurableSpace P) _ _ _ _ hf'.aemeasurable ?_
  ext s hs
  rw [Measure.map_apply hf' hs, completedMeasure_apply_of_measurableSet P (hf hs),
    ← Measure.map_apply hf hs, h.map_eq]

/-- Independence of two ambient σ-algebras under `P` is independence under the completed
measure. -/
theorem indep_completion {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    (h : @Indep Ω m₁ m₂ mΩ P) :
    @Indep Ω m₁ m₂ (completedMeasurableSpace (mΩ := mΩ) P) (completedMeasure (mΩ := mΩ) P) := by
  rw [Indep_iff] at h ⊢
  intro a b (ha : MeasurableSet[m₁] a) (hb : MeasurableSet[m₂] b)
  have ha' : MeasurableSet[mΩ] a := h₁ _ ha
  have hb' : MeasurableSet[mΩ] b := h₂ _ hb
  rw [completedMeasure_apply_of_measurableSet (mΩ := mΩ) P ha',
    completedMeasure_apply_of_measurableSet (mΩ := mΩ) P hb',
    completedMeasure_apply_of_measurableSet (mΩ := mΩ) P (ha'.inter hb')]
  exact h a b ha hb

/-- A supermartingale stays one on the completed probability space: the sets of `𝓕 i` and the
integrals over them are the same. -/
theorem supermartingale_completion [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {U : ℝ≥0 → Ω → ℝ} (hU : Supermartingale U 𝓕 P) :
    Supermartingale U (completedAmbientFiltration P 𝓕) (completedMeasure P) := by
  have hi (i : ℝ≥0) : Integrable (U i) (completedMeasure P) :=
    integrable_of_integrable_trim (ambient_le_completion P)
      ((completion_trim_original P).symm ▸ hU.integrable i)
  have he (i : ℝ≥0) {s : Set Ω} (hs : MeasurableSet s) :
      ∫ ω in s, U i ω ∂completedMeasure P = ∫ ω in s, U i ω ∂P := by
    rw [← integral_indicator (ambient_le_completion P s hs), ← integral_indicator hs]
    exact integral_completion_original P (((hU.stronglyAdapted i).mono (𝓕.le i)).indicator hs)
  have h : Submartingale (-U) (completedAmbientFiltration P 𝓕) (completedMeasure P) :=
    submartingale_of_setIntegral_le hU.stronglyAdapted.neg (fun i ↦ (hi i).neg)
      fun i j hij s hs ↦ by
        simpa only [Pi.neg_apply, integral_neg, he _ (𝓕.le i s hs), neg_le_neg_iff]
          using hU.setIntegral_le hij hs
  simpa only [neg_neg] using h.neg

end MathFinLib
