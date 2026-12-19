/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Brownian.FiltrationExtension
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Completing the ambient probability space

Original measurable integrals are unchanged, and bounded supermartingales lift
to the same filtration regarded inside the completed ambient space.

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

## Tags

completion of probability space, null sets, supermartingale lifting, ambient measure, filtration,
MSC 60G40, MSC 60G44
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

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

theorem bounded_supermartingale_completion [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → ℝ}
    (hU : Supermartingale U 𝓕 P) {C : ℝ} (hb : ∀ t ω, ‖U t ω‖ ≤ C) :
    Supermartingale U (completedAmbientFiltration P 𝓕) (completedMeasure P) := by
  have hA := hU.stronglyAdapted
  apply supermartingale_of_setIntegral_ge (mΩ := completedMeasurableSpace P)
    (𝓕 := completedAmbientFiltration P 𝓕)
    (P := completedMeasure P) (fun t => hA t)
    (fun t => (integrable_const C).mono'
      ((hA t).mono (((𝓕.le t).trans (ambient_le_completion P)))).aestronglyMeasurable
      (Eventually.of_forall (hb t)))
  intro i j hij s hs
  have hs0 : MeasurableSet[mΩ] s := 𝓕.le i s hs
  have hs1 : MeasurableSet[completedMeasurableSpace P] s :=
    ambient_le_completion P s hs0
  have he (t : ℝ≥0) : (∫ ω in s, U t ω ∂completedMeasure P) = ∫ ω in s, U t ω ∂P := by
    rw [← integral_indicator hs1,← integral_indicator hs0]
    exact integral_completion_original P (((hA t).mono (𝓕.le t)).indicator hs0)
  rw [he j,he i]
  exact hU.setIntegral_le hij hs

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

end MathFinLib.BlackScholes.AmericanPut.Stopping
