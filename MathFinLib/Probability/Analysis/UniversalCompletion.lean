/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# The completion of a σ-algebra for a family of measures

A set is measurable for the completion of a σ-algebra under a family `𝒬` of measures if it is
measurable up to a null set for every measure in `𝒬`. So it is the intersection of the completions
for the single measures. For the family of all probability measures it is the σ-algebra of the
universally measurable sets. Each measure in `𝒬` has exactly one extension to the completion, the
restriction of Mathlib's `Measure.completion`.

## Main definitions

* `familyCompletion 𝒬`: the completion for the family `𝒬`.
* `universalCompletion Ω`: the σ-algebra of the universally measurable sets.
* `extendMeasure m' P h`: the extension of `P` to a σ-algebra `m'` of sets that are measurable up
  to null sets for `P`: the restriction of `P.completion` to `m'`.

## Main results

* `eq_extendMeasure_of_trim_eq`: the extension is unique.
* `nullMeasurableSet_of_universalCompletion`: a universally measurable set is measurable up to a
  null set for every s-finite measure.
* `measurable_universalCompletion`: a measurable map is measurable between the universal
  completions.
* `ae_extendMeasure_iff`, `integrable_extendMeasure_iff`, `integral_extendMeasure`: the extension
  has the null sets, the integrable functions and the integrals of the original measure.

## References

* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995], §17.A and §21.D

## Tags

completion, universally measurable set, null set, MSC 28A12
-/

@[expose] public section

open MeasureTheory Set

namespace MathFinLib

variable {Ω β : Type*} {m' m : MeasurableSpace Ω} {mβ : MeasurableSpace β}

/-! ### Definitions -/

/-- The extension of a measure to a σ-algebra `m'` of sets that are measurable up to null sets: the
restriction of its completion to `m'`. Its value at a set of `m'` is the outer measure of the set
(`extendMeasure_apply`). -/
noncomputable def extendMeasure (m' : MeasurableSpace Ω) {m : MeasurableSpace Ω} (P : Measure Ω)
    (h : ∀ s, MeasurableSet[m'] s → NullMeasurableSet s P) : Measure[m'] Ω :=
  @Measure.trim Ω m' (eventuallyMeasurableSpace m (ae P)) P.completion h

/-- The `𝒬`-completion of the σ-algebra: the sets that are measurable up to a null set for every
measure in `𝒬` (`measurableSet_familyCompletion`). -/
@[instance_reducible]
def familyCompletion (𝒬 : Set (Measure Ω)) : MeasurableSpace Ω :=
  ⨅ P ∈ 𝒬, eventuallyMeasurableSpace m (ae P)

/-- The universal completion: the sets that are measurable up to a null set for every probability
measure. -/
@[instance_reducible]
def universalCompletion (Ω : Type*) [MeasurableSpace Ω] : MeasurableSpace Ω :=
  familyCompletion {P : Measure Ω | IsProbabilityMeasure P}

/-- A set is measurable for the `𝒬`-completion if and only if it is measurable up to a null set for
every measure in `𝒬`. -/
theorem measurableSet_familyCompletion {𝒬 : Set (Measure Ω)} {s : Set Ω} :
    MeasurableSet[familyCompletion 𝒬] s ↔ ∀ P ∈ 𝒬, NullMeasurableSet s P := by
  simp only [MeasurableSpace.measurableSet_iInf]
  rfl

/-! ### Extensions -/

/-- On a set of `m'`, the extended measure is the outer measure of the original one. -/
theorem extendMeasure_apply (P : Measure Ω)
    (h : ∀ s, MeasurableSet[m'] s → NullMeasurableSet s P) {s : Set Ω} (hs : MeasurableSet[m'] s) :
    extendMeasure m' P h s = P s :=
  @trim_measurableSet_eq Ω m' (eventuallyMeasurableSpace m (ae P)) P.completion s h hs

/-- The extended measure restricts to the original one. -/
theorem trim_extendMeasure (P : Measure Ω) (hle : m ≤ m')
    (h : ∀ s, MeasurableSet[m'] s → NullMeasurableSet s P) :
    (extendMeasure m' P h).trim hle = P := by
  ext s hs
  rw [trim_measurableSet_eq hle hs, extendMeasure_apply P h (hle s hs)]

/-- A measure has only one extension to a σ-algebra of sets that are measurable up to null sets. -/
theorem eq_extendMeasure_of_trim_eq (P : Measure Ω) (hle : m ≤ m')
    (h : ∀ s, MeasurableSet[m'] s → NullMeasurableSet s P) {P' : Measure[m'] Ω}
    (hP' : P'.trim hle = P) : P' = extendMeasure m' P h := by
  refine @Measure.ext _ m' _ _ fun s hs ↦ ?_
  rw [extendMeasure_apply P h hs]
  have key : ∀ t, MeasurableSet t → P' t = P t := fun t ht ↦ by
    rw [← hP', trim_measurableSet_eq hle ht]
  obtain ⟨t, hts, ht, hPt⟩ := (h s hs).exists_measurable_subset_ae_eq
  have hd : P (s \ t) = 0 := (ae_eq_set.1 hPt).2
  have hd' : P' (s \ t) = 0 := by
    rw [← nonpos_iff_eq_zero, ← hd, ← hP']
    exact le_trim hle
  rw [← measure_congr hPt, ← key t ht]
  refine le_antisymm ?_ (measure_mono hts)
  calc P' s ≤ P' (t ∪ s \ t) := measure_mono (by simp)
    _ ≤ P' t + P' (s \ t) := measure_union_le _ _
    _ = P' t := by rw [hd', add_zero]

/-- The completion for a family contains the original σ-algebra. -/
theorem le_familyCompletion (𝒬 : Set (Measure Ω)) : m ≤ familyCompletion 𝒬 :=
  le_iInf₂ fun _ _ ↦ le_eventuallyMeasurableSpace

/-- Measurable sets are universally measurable. -/
theorem le_universalCompletion : m ≤ universalCompletion Ω := le_familyCompletion _

/-! ### Maps -/

/-- A map into a countably generated space that is measurable for a σ-algebra of sets that are
measurable up to null sets is almost everywhere equal to a measurable map. -/
theorem aemeasurable_of_nullMeasurableSet {γ : Type*} [MeasurableSpace γ]
    [MeasurableSpace.CountablyGenerated γ] {P : Measure Ω} {f : Ω → γ}
    (h : ∀ s, MeasurableSet[m'] s → NullMeasurableSet s P) (hf : Measurable[m'] f) :
    AEMeasurable f P :=
  NullMeasurable.aemeasurable fun _ hs ↦ h _ (hf hs)

/-- A universally measurable set is measurable up to a null set for every s-finite measure, because
such a measure has the null sets of a probability measure or is zero. -/
theorem nullMeasurableSet_of_universalCompletion {P : Measure Ω} [SFinite P]
    {s : Set Ω} (hs : MeasurableSet[universalCompletion Ω] s) : NullMeasurableSet s P := by
  rcases eq_zero_or_neZero P with rfl | _
  · exact .of_null rfl
  · exact (measurableSet_familyCompletion.1 hs P.toFinite
      (inferInstance : IsProbabilityMeasure P.toFinite)).mono_ac (absolutelyContinuous_toFinite P)

/-- A measurable map is measurable between the universal completions. -/
theorem measurable_universalCompletion {f : Ω → β} (hf : Measurable f) :
    Measurable[universalCompletion Ω, universalCompletion β] f := fun _ hs ↦
  measurableSet_familyCompletion.2 fun P (_ : IsProbabilityMeasure P) ↦
    (nullMeasurableSet_of_universalCompletion hs).preimage
      (hf.measurePreserving P).quasiMeasurePreserving

/-! ### Null sets and integrals of the extension -/

section Integral

variable {P : Measure Ω} (hle : m ≤ m') (h : ∀ s, MeasurableSet[m'] s → NullMeasurableSet s P)

/-- The extension of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_extendMeasure [IsProbabilityMeasure P] :
    IsProbabilityMeasure (extendMeasure m' P h) :=
  ⟨by rw [extendMeasure_apply P h MeasurableSet.univ, measure_univ]⟩

include hle

/-- The extension has the null sets of the original measure. -/
theorem ae_extendMeasure_iff {p : Ω → Prop} :
    (∀ᵐ ω ∂extendMeasure m' P h, p ω) ↔ ∀ᵐ ω ∂P, p ω := by
  constructor
  · intro hp
    obtain ⟨t, ht, htm, ht0⟩ :=
      @exists_measurable_superset_of_null Ω m' _ _ (ae_iff.1 hp)
    rw [extendMeasure_apply P h htm] at ht0
    exact measure_mono_null ht ht0
  · intro hp
    rw [← trim_extendMeasure P hle h] at hp
    exact ae_of_ae_trim hle hp

/-- The extension has the almost everywhere measurable functions of the original measure. -/
theorem aemeasurable_extendMeasure_iff [MeasurableSpace.CountablyGenerated β] {f : Ω → β} :
    AEMeasurable f (extendMeasure m' P h) ↔ AEMeasurable f P :=
  ⟨fun ⟨g, hg, hfg⟩ ↦ (aemeasurable_of_nullMeasurableSet h hg).congr
    (show f =ᵐ[P] g from (ae_extendMeasure_iff hle h).1 hfg).symm,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg.mono hle le_rfl, (ae_extendMeasure_iff hle h).2 hfg⟩⟩

/-- The extension has the integrable functions of the original measure. -/
theorem integrable_extendMeasure_iff {f : Ω → ℝ} :
    Integrable f (extendMeasure m' P h) ↔ Integrable f P := by
  constructor
  · intro hf
    obtain ⟨g, hg, hfg⟩ := (aemeasurable_extendMeasure_iff hle h).1 hf.aemeasurable
    have hgi := (hf.congr ((ae_extendMeasure_iff hle h).2 hfg)).trim hle hg.stronglyMeasurable
    rw [trim_extendMeasure P hle h] at hgi
    exact hgi.congr hfg.symm
  · intro hf
    rw [← trim_extendMeasure P hle h] at hf
    exact integrable_of_integrable_trim hle hf

/-- The extension has the integrals of the original measure. -/
theorem integral_extendMeasure (f : Ω → ℝ) : ∫ ω, f ω ∂extendMeasure m' P h = ∫ ω, f ω ∂P := by
  by_cases hf : AEMeasurable f P
  · conv_rhs => rw [← trim_extendMeasure P hle h]
    exact integral_trim_ae hle (by rw [trim_extendMeasure P hle h]; exact hf.aestronglyMeasurable)
  · rw [integral_non_aestronglyMeasurable fun hf' ↦ hf hf'.aemeasurable,
      integral_non_aestronglyMeasurable fun hf' ↦
        hf ((aemeasurable_extendMeasure_iff hle h).1 hf'.aemeasurable)]

/-- The extension has the integrals of the original measure over each set of `m'`. -/
theorem setIntegral_extendMeasure (f : Ω → ℝ) {s : Set Ω} (hs : MeasurableSet[m'] s) :
    ∫ ω in s, f ω ∂extendMeasure m' P h = ∫ ω in s, f ω ∂P := by
  rw [← integral_indicator hs, integral_extendMeasure hle h, integral_indicator₀ (h s hs)]

end Integral

end MathFinLib
