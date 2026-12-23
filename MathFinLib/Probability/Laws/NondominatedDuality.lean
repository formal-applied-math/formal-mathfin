/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Analysis.UniversalCompletion
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The duality `l(L^∞) = E'` for a family of probability laws

Let `𝒬` be a set of probability laws on `Ω`. Two spaces replace `L¹` and `L^∞` when no single law
dominates `𝒬`: the space `E` of the signed measures dominated by a law in `𝒬`, with the total
variation norm, and the bounded measurable functions. A bounded measurable `h` acts on `E` by
`μ ↦ ∫ h dμ`. The duality says that every bounded linear functional on `E` is of this form.

The answer depends on the σ-algebra, so the statements compare `𝒬` with its extensions: a larger
σ-algebra, and a set of measures on it whose restrictions are exactly the laws in `𝒬`.

Call a point *charged* if some law in `𝒬` gives it positive mass. Assume that singletons are
measurable and that every law in `𝒬` gives full mass to the charged points. The theorems need no
more than finite measures in the place of laws.

* If every law in `𝒬` is purely atomic, every set is measurable for the `𝒬`-completion and the
  duality holds there. The representing function is `h ω = F δ_ω` at the charged points.
* If the duality holds on some extension, every law in `𝒬` is purely atomic. The functional is
  `F μ = μ(Ω) - ∑ μ{ω}`, the mass that `μ` does not put on points. It vanishes on Dirac masses, so
  `h` vanishes at the charged points and `F P = 0` for `P ∈ 𝒬`.
* The same equivalence holds on every single extension in which all sets of charged points are
  measurable.
* Let `Ω` be a standard Borel space and let the set of charged points be Borel. On the original
  σ-algebra, and on any extension inside the universal completion, the duality holds exactly when
  the set of charged points is countable. If it is uncountable, it has a subset `B` that is not
  universally measurable, and `F μ = ∑_{ω ∈ B} μ{ω}` is not represented.

## Main definitions

* `IsPurelyAtomic P`: a countable set carries `P`.
* `dominatedSpace 𝒬`: the space `E`. For a convex `𝒬` it is the set of signed measures dominated by
  a law in `𝒬` (`mem_dominatedSpace`).
* `HasLInftyDuality 𝒬`: every bounded linear functional on `dominatedSpace 𝒬` is `μ ↦ ∫ h dμ` for a
  bounded measurable `h`.
* `IsExtension 𝒬 𝒬'`: `𝒬'` lives on a larger σ-algebra and restricts to `𝒬`.
* `completedFamily 𝒬`: the family `𝒬` on the `𝒬`-completion of the σ-algebra.
* `chargedPoints 𝒬`: the points to which some law in `𝒬` gives positive mass.

## Main results

* `hasLInftyDuality_tfae`: duality on some extension, duality on the `𝒬`-completion, and pure
  atomicity of all laws are equivalent.
* `hasLInftyDuality_iff_isPurelyAtomic`: on an extension in which every set of charged points is
  measurable, duality is equivalent to pure atomicity of all laws.
* `hasLInftyDuality_iff_countable`: on every extension inside the universal completion, duality is
  equivalent to countability of the set of charged points.
* `not_hasLInftyDuality_of_uncountable`: the failure for an uncountable Borel set of charged
  points.
* `exists_subset_not_universallyMeasurable`: an uncountable Borel subset of a standard Borel space
  has a subset that is not universally measurable.

## References

* [C. Cuchiero, I. Klein, G. Köstenberger and T. Schmidt, *Quantitative Halmos-Savage theorems and
  robust large financial markets*][CuchieroKleinKostenbergerSchmidt2026], §2
* [I. Klein and G. Köstenberger, *Can the L¹-L^∞ duality be restored for non-dominated families of
  probability measures?*][KleinKostenberger2026], §1, §4. For point masses on the charged points as
  the localization (Example 30), their Theorem 4 gives the duality for purely atomic laws. The proof
  here does not use localizations: it approximates the measures in `E` by combinations of Dirac
  masses.

## Tags

quasi-sure analysis, nondominated family, duality, purely atomic law, universal completion,
JEL D81, MSC 28A33
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace MathFinLib

variable {Ω : Type*}

/-! ### Definitions -/

section Definitions

variable {m' m : MeasurableSpace Ω}

/-- A measure is *purely atomic* if a countable set carries it. When singletons are measurable and
the measure is s-finite, this says that every measurable set of positive measure contains a point of
positive mass (`isPurelyAtomic_iff`). -/
def IsPurelyAtomic (P : Measure Ω) : Prop := ∃ C : Set Ω, C.Countable ∧ P Cᶜ = 0

/-- The image of a purely atomic measure is purely atomic. -/
theorem IsPurelyAtomic.map {Ω' : Type*} [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    {P : Measure Ω} (h : IsPurelyAtomic P) {f : Ω → Ω'} (hf : Measurable f) :
    IsPurelyAtomic (P.map f) := by
  obtain ⟨C, hC, h0⟩ := h
  refine ⟨f '' C, hC.image f, ?_⟩
  rw [Measure.map_apply hf (hC.image f).measurableSet.compl]
  exact measure_mono_null
    (show f ⁻¹' (f '' C)ᶜ ⊆ Cᶜ from fun ω hω hωC ↦ hω (mem_image_of_mem f hωC)) h0

/-- The space `E` of a family of laws: the linear span of the signed measures `μ` with `μ ≪ P` for
some `P ∈ 𝒬`. For a convex `𝒬` the span adds nothing (`mem_dominatedSpace`). -/
def dominatedSpace (𝒬 : Set (Measure Ω)) : Submodule ℝ (SignedMeasure Ω) :=
  Submodule.span ℝ {μ | ∃ P ∈ 𝒬, μ.totalVariation ≪ P}

/-- The duality `l(L^∞) = E'`. Every linear functional `F` on `E = dominatedSpace 𝒬` that is
bounded for the total variation norm is `μ ↦ ∫ h dμ` for a bounded measurable function `h`. -/
def HasLInftyDuality (𝒬 : Set (Measure Ω)) : Prop :=
  ∀ F : dominatedSpace 𝒬 →ₗ[ℝ] ℝ,
    (∃ C : ℝ, ∀ μ, |F μ| ≤ C * (μ : SignedMeasure Ω).totalVariation.real univ) →
    ∃ h : Ω → ℝ, Measurable h ∧ (∃ C : ℝ, ∀ ω, |h ω| ≤ C) ∧
      ∀ μ, F μ = ∫ᵛ ω, h ω ∂•(μ : SignedMeasure Ω)

/-- `𝒬'` is an *extension* of `𝒬`: its σ-algebra `m'` contains the σ-algebra `m` of `𝒬`, and the
restrictions to `m` of the measures in `𝒬'` are exactly the measures in `𝒬`. -/
structure IsExtension (𝒬 : Set (Measure[m] Ω)) (𝒬' : Set (Measure[m'] Ω)) : Prop where
  /-- The σ-algebra grows. -/
  le : m ≤ m'
  /-- The restrictions of the measures in `𝒬'` are the measures in `𝒬`. -/
  image_trim : (fun P ↦ P.trim le) '' 𝒬' = 𝒬

/-- The laws in `𝒬`, each extended to the `𝒬`-completion. -/
def completedFamily (𝒬 : Set (Measure Ω)) : Set (Measure[familyCompletion 𝒬] Ω) :=
  {P' | ∃ (P : Measure Ω) (hP : P ∈ 𝒬),
    P' = extendMeasure (familyCompletion 𝒬) P fun _ hs ↦ measurableSet_familyCompletion.1 hs P hP}

/-- The points to which some law in `𝒬` gives positive mass. -/
def chargedPoints (𝒬 : Set (Measure Ω)) : Set Ω := {ω | ∃ P ∈ 𝒬, P {ω} ≠ 0}

end Definitions

/-! ### First properties -/

section Basic

variable {m' m : MeasurableSpace Ω}

/-- For a convex family, `E` is the set of the signed measures dominated by a law of the family. -/
theorem mem_dominatedSpace {𝒬 : Set (Measure Ω)} (h𝒬 : Convex ℝ≥0∞ 𝒬) (hne : 𝒬.Nonempty)
    {μ : SignedMeasure Ω} :
    μ ∈ dominatedSpace 𝒬 ↔ ∃ P ∈ 𝒬, μ.totalVariation ≪ P := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem μ h => exact h
  | zero =>
    obtain ⟨P, hP⟩ := hne
    exact ⟨P, hP, by simp [SignedMeasure.totalVariation_zero, Measure.AbsolutelyContinuous.zero]⟩
  | add μ ν _ _ hμ hν =>
    obtain ⟨P, hP, hμP⟩ := hμ
    obtain ⟨Q, hQ, hνQ⟩ := hν
    refine ⟨(2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q,
      h𝒬 hP hQ zero_le zero_le ENNReal.inv_two_add_inv_two, ?_⟩
    simp only [SignedMeasure.totalVariation_eq_variation] at hμP hνQ ⊢
    refine (Measure.absolutelyContinuous_of_le VectorMeasure.variation_add_le).trans ?_
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_eq_zero, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hs ⊢
    exact ⟨hμP hs.1, hνQ hs.2⟩
  | smul c μ _ hμ =>
    obtain ⟨P, hP, hμP⟩ := hμ
    refine ⟨P, hP, ?_⟩
    simp only [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul] at hμP ⊢
    exact hμP.smul_left _

/-- The integral in `HasLInftyDuality` is the difference of the integrals against the two parts of
the Jordan decomposition. -/
theorem integral_signedMeasure_eq (μ : SignedMeasure Ω) {h : Ω → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ ω, |h ω| ≤ C) :
    ∫ᵛ ω, h ω ∂•μ = ∫ ω, h ω ∂μ.toJordanDecomposition.posPart -
      ∫ ω, h ω ∂μ.toJordanDecomposition.negPart := by
  have hflip : ContinuousLinearMap.lsmul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
    ext; simp
  have hint : ∀ P : Measure Ω, ∀ _ : IsFiniteMeasure P, P.toSignedMeasure.Integrable h :=
    fun P _ ↦ by
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.integral_sub_vectorMeasure (hint _ inferInstance) (hint _ inferInstance),
    hflip, VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

/-- When singletons are measurable, an s-finite measure has countably many points of positive
mass. -/
theorem countable_setOf_measure_singleton_ne_zero [MeasurableSingletonClass Ω] (P : Measure Ω)
    [SFinite P] : {ω | P {ω} ≠ 0}.Countable := by
  simpa [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := P) (As := fun ω : Ω ↦ {ω}) (fun ω ↦ measurableSet_singleton ω)
    (fun a b hab ↦ by simpa using hab)

/-- When singletons are measurable, an s-finite measure is purely atomic exactly when every
measurable set of positive measure contains a point of positive mass. -/
theorem isPurelyAtomic_iff [MeasurableSingletonClass Ω] {P : Measure Ω} [SFinite P] :
    IsPurelyAtomic P ↔ ∀ s, MeasurableSet s → P s ≠ 0 → ∃ ω ∈ s, P {ω} ≠ 0 := by
  constructor
  · rintro ⟨C, hC, hPC⟩ s _ hPs
    by_contra! h
    refine hPs (measure_mono_null (t := (s ∩ C) ∪ Cᶜ) (fun ω hω ↦ ?_) ?_)
    · by_cases hωC : ω ∈ C <;> simp [hω, hωC]
    · refine measure_union_null ?_ hPC
      rw [measure_null_iff_singleton (hC.mono inter_subset_right)]
      exact fun ω hω ↦ h ω hω.1
  · intro h
    have hC := countable_setOf_measure_singleton_ne_zero P
    refine ⟨_, hC, ?_⟩
    by_contra hne
    obtain ⟨ω, hω, hPω⟩ := h _ hC.measurableSet.compl hne
    exact hω hPω

/-! ### Extensions -/

/-- The completed family is an extension of the family. -/
theorem isExtension_completedFamily (𝒬 : Set (Measure Ω)) :
    IsExtension 𝒬 (completedFamily 𝒬) where
  le := le_familyCompletion 𝒬
  image_trim := by
    ext P
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      simpa only [trim_extendMeasure] using hP
    · intro hP
      exact ⟨_, ⟨P, hP, rfl⟩, trim_extendMeasure P (le_familyCompletion 𝒬) _⟩

/-- Every family is an extension of itself. -/
theorem isExtension_refl (𝒬 : Set (Measure Ω)) : IsExtension 𝒬 𝒬 where
  le := le_rfl
  image_trim := by simp

/-- Every family of s-finite measures has an extension to the universal completion. -/
theorem exists_isExtension_universalCompletion {𝒬 : Set (Measure Ω)} (h : ∀ P ∈ 𝒬, SFinite P) :
    ∃ 𝒬' : Set (Measure[universalCompletion Ω] Ω), IsExtension 𝒬 𝒬' := by
  have hn : ∀ P ∈ 𝒬, ∀ s, MeasurableSet[universalCompletion Ω] s → NullMeasurableSet s P :=
    fun P hP _ hs ↦ have := h P hP; nullMeasurableSet_of_universalCompletion hs
  refine ⟨{P' | ∃ (P : Measure Ω) (hP : P ∈ 𝒬), P' = extendMeasure _ P (hn P hP)},
    le_universalCompletion, ?_⟩
  ext P
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    simpa only [trim_extendMeasure] using hP
  · intro hP
    exact ⟨_, ⟨P, hP, rfl⟩, trim_extendMeasure P le_universalCompletion (hn P hP)⟩

/-- The completion of a convex family is convex. So `mem_dominatedSpace` applies to it as well. -/
theorem convex_completedFamily {𝒬 : Set (Measure Ω)} (h𝒬 : Convex ℝ≥0∞ 𝒬) :
    Convex ℝ≥0∞ (completedFamily 𝒬) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ a b ha hb hab
  refine ⟨a • P + b • Q, h𝒬 hP hQ ha hb hab, @Measure.ext _ (familyCompletion 𝒬) _ _ fun s hs ↦ ?_⟩
  rw [extendMeasure_apply _ _ hs]
  simp [extendMeasure_apply _ _ hs]

namespace IsExtension

variable {𝒬 : Set (Measure[m] Ω)} {𝒬' : Set (Measure[m'] Ω)}

theorem trim_mem (hext : IsExtension 𝒬 𝒬') {P' : Measure[m'] Ω} (hP' : P' ∈ 𝒬') :
    P'.trim hext.le ∈ 𝒬 := hext.image_trim.le (mem_image_of_mem _ hP')

theorem exists_trim_eq (hext : IsExtension 𝒬 𝒬') {P : Measure[m] Ω} (hP : P ∈ 𝒬) :
    ∃ P' ∈ 𝒬', P'.trim hext.le = P := by rwa [← hext.image_trim] at hP

theorem isFiniteMeasure (hext : IsExtension 𝒬 𝒬') (h : ∀ P ∈ 𝒬, IsFiniteMeasure P) :
    ∀ P' ∈ 𝒬', IsFiniteMeasure P' := fun P' hP' ↦ by
  have := h _ (hext.trim_mem hP')
  exact ⟨by simpa [trim_measurableSet_eq hext.le MeasurableSet.univ] using
    measure_lt_top (P'.trim hext.le) univ⟩

variable [MeasurableSingletonClass Ω]

theorem measurableSingletonClass (hext : IsExtension 𝒬 𝒬') : @MeasurableSingletonClass Ω m' :=
  @MeasurableSingletonClass.mk Ω m' fun ω ↦ hext.le _ (measurableSet_singleton ω)

/-- An extension charges the same points. -/
theorem chargedPoints_eq (hext : IsExtension 𝒬 𝒬') : chargedPoints 𝒬' = chargedPoints 𝒬 := by
  ext ω
  constructor
  · rintro ⟨P', hP', h⟩
    exact ⟨_, hext.trim_mem hP', by
      rwa [trim_measurableSet_eq hext.le (measurableSet_singleton ω)]⟩
  · rintro ⟨P, hP, h⟩
    obtain ⟨P', hP', rfl⟩ := hext.exists_trim_eq hP
    exact ⟨P', hP', by rwa [trim_measurableSet_eq hext.le (measurableSet_singleton ω)] at h⟩

theorem ae_mem_chargedPoints (hext : IsExtension 𝒬 𝒬')
    (h : ∀ P ∈ 𝒬, ∀ᵐ ω ∂P, ω ∈ chargedPoints 𝒬) :
    ∀ P' ∈ 𝒬', ∀ᵐ ω ∂P', ω ∈ chargedPoints 𝒬' := fun P' hP' ↦ by
  rw [hext.chargedPoints_eq]
  exact ae_of_ae_trim hext.le (h _ (hext.trim_mem hP'))

/-- An extension has purely atomic laws exactly when the family has. -/
theorem forall_isPurelyAtomic_iff (hext : IsExtension 𝒬 𝒬') :
    (∀ P' ∈ 𝒬', IsPurelyAtomic P') ↔ ∀ P ∈ 𝒬, IsPurelyAtomic P := by
  constructor
  · intro h P hP
    obtain ⟨P', hP', rfl⟩ := hext.exists_trim_eq hP
    obtain ⟨C, hC, h0⟩ := h P' hP'
    exact ⟨C, hC, by rwa [trim_measurableSet_eq hext.le hC.measurableSet.compl]⟩
  · intro h P' hP'
    obtain ⟨C, hC, h0⟩ := h _ (hext.trim_mem hP')
    exact ⟨C, hC, by rwa [trim_measurableSet_eq hext.le hC.measurableSet.compl] at h0⟩

end IsExtension

end Basic

/-! ### Dirac masses and the functionals `μ ↦ ∑_{ω ∈ B} μ{ω}` -/

section Functionals

variable {m : MeasurableSpace Ω}

theorem dirac_mem_dominatedSpace {𝒬 : Set (Measure Ω)} {P : Measure Ω} (hP : P ∈ 𝒬) {ω : Ω}
    (hω : P {ω} ≠ 0) : VectorMeasure.dirac ω (1 : ℝ) ∈ dominatedSpace 𝒬 := by
  refine Submodule.subset_span ⟨P, hP, ?_⟩
  rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_dirac]
  refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
  have : ω ∉ s := fun h ↦ hω (measure_mono_null (singleton_subset_iff.2 h) hPs)
  simp [hs, this]

/-- The easy inclusion `l(L^∞) ⊆ E'`: a function bounded by `C` gives a functional bounded by `C`.
The duality asks for the other inclusion. -/
theorem abs_integral_signedMeasure_le {h : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |h ω| ≤ C)
    (μ : SignedMeasure Ω) :
    |∫ᵛ ω, h ω ∂•μ| ≤ C * μ.totalVariation.real univ := by
  have : IsFiniteMeasure μ.variation := μ.totalVariation_eq_variation ▸ inferInstance
  have h2 := VectorMeasure.norm_integral_le_of_norm_le_const (f := h) (C := C)
    (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (ae_of_all _ hC)
  rwa [ContinuousLinearMap.opNorm_lsmul, mul_one, ← μ.totalVariation_eq_variation] at h2

variable [MeasurableSingletonClass Ω]

/-- The point masses of a measure add up to at most its total mass. -/
theorem tsum_measure_singleton_le (P : Measure Ω) : ∑' ω : Ω, P {ω} ≤ P univ :=
  (tsum_meas_le_meas_iUnion_of_disjoint P (fun ω ↦ measurableSet_singleton ω)
    fun a b hab ↦ by simpa using hab).trans (measure_mono (subset_univ _))

/-- The point masses of a signed measure on any set, measurable or not, are summable. -/
theorem summable_signedMeasure_singleton (μ : SignedMeasure Ω) (B : Set Ω) :
    Summable fun ω : B ↦ μ {(ω : Ω)} :=
  have h : Summable fun ω : Ω ↦ μ.totalVariation.real {ω} :=
    ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top _ univ)
      (tsum_measure_singleton_le μ.totalVariation))
  .of_norm_bounded (h.comp_injective Subtype.val_injective)
    fun ω ↦ μ.norm_le_totalVariation {(ω : Ω)}

/-- The mass that a signed measure puts on the points of `B`, as a linear functional. The set `B`
need not be measurable. -/
noncomputable def pointMass (B : Set Ω) : SignedMeasure Ω →ₗ[ℝ] ℝ where
  toFun μ := ∑' ω : B, μ {(ω : Ω)}
  map_add' μ ν := by
    simpa using (summable_signedMeasure_singleton μ B).tsum_add
      (summable_signedMeasure_singleton ν B)
  map_smul' c μ := by simp [tsum_mul_left]

theorem abs_pointMass_le (B : Set Ω) (μ : SignedMeasure Ω) :
    |pointMass B μ| ≤ μ.totalVariation.real univ := by
  have hle := tsum_measure_singleton_le μ.totalVariation
  have hs : Summable fun ω : Ω ↦ μ.totalVariation.real {ω} :=
    ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top _ univ) hle)
  have hsum : ∑' ω : Ω, μ.totalVariation.real {ω} ≤ μ.totalVariation.real univ := by
    simp only [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq fun ω ↦ measure_ne_top _ _]
    exact ENNReal.toReal_mono (measure_ne_top _ univ) hle
  have hsB : Summable fun ω : B ↦ μ.totalVariation.real {(ω : Ω)} :=
    hs.comp_injective Subtype.val_injective
  have h1 : ‖∑' ω : B, μ {(ω : Ω)}‖ ≤ ∑' ω : B, μ.totalVariation.real {(ω : Ω)} :=
    tsum_of_norm_bounded hsB.hasSum fun ω ↦ μ.norm_le_totalVariation {(ω : Ω)}
  exact (h1.trans (hs.tsum_subtype_le _ B fun _ ↦ measureReal_nonneg)).trans hsum

theorem pointMass_dirac_of_mem {B : Set Ω} {ω : Ω} (hω : ω ∈ B) :
    pointMass B (VectorMeasure.dirac ω (1 : ℝ)) = 1 := by
  change ∑' ω' : B, VectorMeasure.dirac ω (1 : ℝ) {(ω' : Ω)} = 1
  rw [tsum_eq_single ⟨ω, hω⟩]
  · simp
  · intro b hb
    have : ω ≠ b := fun h ↦ hb (Subtype.ext h.symm)
    simp [this]

theorem pointMass_dirac_of_notMem {B : Set Ω} {ω : Ω} (hω : ω ∉ B) :
    pointMass B (VectorMeasure.dirac ω (1 : ℝ)) = 0 := by
  change ∑' ω' : B, VectorMeasure.dirac ω (1 : ℝ) {(ω' : Ω)} = 0
  rw [← tsum_zero (β := B)]
  congr with b
  have : ω ≠ b := fun h ↦ hω (h ▸ b.2)
  simp [this]

end Functionals

/-! ### Purely atomic laws: the duality holds -/

section Atomic

variable {m : MeasurableSpace Ω} [MeasurableSingletonClass Ω]

/-- A signed measure restricted to a finite set is a combination of Dirac masses. -/
theorem restrict_finset_eq_sum_dirac (μ : SignedMeasure Ω) (S : Finset Ω) :
    μ.restrict S = ∑ ω ∈ S, μ {ω} • VectorMeasure.dirac ω (1 : ℝ) := by
  classical
  ext s hs
  have h1 : s ∩ (S : Set Ω) = ⋃ ω ∈ S.filter (· ∈ s), {ω} := by ext; simp [and_comm]
  rw [VectorMeasure.restrict_apply _ S.measurableSet hs, h1,
    VectorMeasure.of_biUnion_finset _ fun ω _ ↦ measurableSet_singleton ω]
  · rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : ω ∈ s <;> simp [hs, h]
  · exact fun a _ b _ hab ↦ by simpa using hab

/-- A finite measure carried by a countable set is carried by a finite subset up to `ε`. -/
theorem exists_finset_measureReal_compl_lt (P : Measure Ω) [IsFiniteMeasure P] {C : Set Ω}
    (hC : C.Countable) (hPC : P Cᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Ω, ↑S ⊆ C ∧ P.real (S : Set Ω)ᶜ < ε := by
  classical
  have := hC.to_subtype
  let s : Finset C → Set Ω := fun S ↦ (Subtype.val '' (S : Set C))ᶜ
  have hs : ∀ S, MeasurableSet (s S) := fun S ↦
    ((S.finite_toSet.image _).measurableSet).compl
  have hanti : Antitone s := fun S T hST ↦
    compl_subset_compl.2 (image_mono (Finset.coe_subset.2 hST))
  have hInter : ⋂ S, s S = Cᶜ := by
    ext ω
    simp only [s, mem_iInter, mem_compl_iff, mem_image, SetLike.mem_coe, Subtype.exists,
      exists_and_right, exists_eq_right, not_exists]
    exact ⟨fun h hω ↦ h {⟨ω, hω⟩} hω (by simp), fun h _ hω ↦ absurd hω h⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun S ↦ (hs S).nullMeasurableSet) hanti
    ⟨∅, measure_ne_top P _⟩
  rw [hInter, hPC] at hlim
  obtain ⟨S, hS⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨S.image Subtype.val, by simp, ?_⟩
  rw [measureReal_def, Finset.coe_image]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)).1 hS

/-- For purely atomic laws, a bounded functional on `E` that vanishes at the Dirac masses of the
charged points is zero, because every `μ ∈ E` is a norm limit of combinations of them. -/
private theorem eq_zero_of_dirac_eq_zero {𝒬 : Set (Measure Ω)}
    (hat : ∀ P ∈ 𝒬, IsPurelyAtomic P) (F : dominatedSpace 𝒬 →ₗ[ℝ] ℝ)
    (hF : ∃ C : ℝ, ∀ μ, |F μ| ≤ C * (μ : SignedMeasure Ω).totalVariation.real univ)
    (hzero : ∀ P, ∀ hP : P ∈ 𝒬, ∀ ω, ∀ hω : P {ω} ≠ 0,
      F ⟨VectorMeasure.dirac ω (1 : ℝ), dirac_mem_dominatedSpace hP hω⟩ = 0) : F = 0 := by
  obtain ⟨C, hC⟩ := hF
  suffices h : ∀ μ, ∀ hμ : μ ∈ dominatedSpace 𝒬, F ⟨μ, hμ⟩ = 0 from
    LinearMap.ext fun μ ↦ h μ.1 μ.2
  intro μ hμ
  induction hμ using Submodule.span_induction with
  | zero => exact map_zero F
  | add μ ν hμ hν h1 h2 => exact (map_add F ⟨μ, hμ⟩ ⟨ν, hν⟩).trans (by rw [h1, h2, add_zero])
  | smul c μ hμ h1 => exact (map_smul F c ⟨μ, hμ⟩).trans (by rw [h1, smul_zero])
  | mem μ hμ =>
    obtain ⟨P, hP, hμP⟩ := hμ
    obtain ⟨D, hD, hPD⟩ := hat P hP
    set D' := D ∩ {ω | P {ω} ≠ 0}
    have hD' : D'.Countable := hD.mono inter_subset_left
    have hμD' : μ.totalVariation D'ᶜ = 0 := by
      refine hμP (measure_mono_null (t := Dᶜ ∪ (D ∩ {ω | P {ω} = 0})) (fun ω hω ↦ ?_)
        (measure_union_null hPD ?_))
      · by_cases h : ω ∈ D
        · have : P {ω} = 0 := by_contra fun h' ↦ hω ⟨h, h'⟩
          exact .inr ⟨h, this⟩
        · exact .inl h
      · rw [measure_null_iff_singleton (hD.mono inter_subset_left)]
        exact fun ω hω ↦ hω.2
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (abs_nonneg _))
    obtain ⟨S, hSD, hS⟩ := exists_finset_measureReal_compl_lt μ.totalVariation hD' hμD'
      (div_pos hε (by positivity : (0 : ℝ) < |C| + 1))
    have hac : ∀ s : Set Ω, (μ.restrict s : SignedMeasure Ω) ∈ dominatedSpace 𝒬 := fun s ↦ by
      refine Submodule.subset_span ⟨P, hP, ?_⟩
      rw [SignedMeasure.totalVariation_eq_variation] at hμP ⊢
      exact (Measure.absolutelyContinuous_of_le VectorMeasure.variation_restrict_le).trans
        (Measure.restrict_le_self.absolutelyContinuous.trans hμP)
    have hsplit : F ⟨μ, Submodule.subset_span ⟨P, hP, hμP⟩⟩ =
        F ⟨μ.restrict (S : Set Ω), hac _⟩ + F ⟨μ.restrict (S : Set Ω)ᶜ, hac _⟩ := by
      rw [← map_add]
      congr 1
      exact Subtype.ext (VectorMeasure.restrict_add_restrict_compl S.measurableSet).symm
    have hzS : F ⟨μ.restrict (S : Set Ω), hac _⟩ = 0 := by
      have hSP : ∀ ω : S, P {ω.1} ≠ 0 := fun ω ↦ (hSD ω.2).2
      have : (⟨μ.restrict (S : Set Ω), hac _⟩ : dominatedSpace 𝒬) =
          ∑ ω ∈ S.attach, μ {ω.1} • (⟨VectorMeasure.dirac ω.1 (1 : ℝ),
            dirac_mem_dominatedSpace hP (hSP ω)⟩ : dominatedSpace 𝒬) := by
        refine Subtype.ext ((restrict_finset_eq_sum_dirac μ S).trans ?_)
        rw [Submodule.coe_sum, ← Finset.sum_attach]
        rfl
      rw [this, map_sum]
      exact Finset.sum_eq_zero fun ω _ ↦ by rw [map_smul, hzero P hP ω.1 (hSP ω), smul_zero]
    rw [hsplit, hzS, zero_add, zero_add]
    refine (hC _).trans_lt ?_
    have hle : (SignedMeasure.totalVariation (μ.restrict (S : Set Ω)ᶜ)).real univ =
        μ.totalVariation.real (S : Set Ω)ᶜ := by
      rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
        VectorMeasure.variation_restrict S.measurableSet.compl, measureReal_restrict_apply_univ]
    rw [hle]
    calc _ ≤ |C| * μ.totalVariation.real (S : Set Ω)ᶜ := by gcongr; exact le_abs_self C
      _ ≤ |C| * (ε / (|C| + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]

/-- The duality for purely atomic laws, when every function that vanishes off the charged points is
measurable. -/
theorem hasLInftyDuality_of_isPurelyAtomic {𝒬 : Set (Measure Ω)}
    (hat : ∀ P ∈ 𝒬, IsPurelyAtomic P)
    (hmeas : ∀ h : Ω → ℝ, h.support ⊆ chargedPoints 𝒬 → Measurable h) : HasLInftyDuality 𝒬 := by
  classical
  rintro F ⟨C, hC⟩
  let h : Ω → ℝ := fun ω ↦ if hω : ω ∈ chargedPoints 𝒬 then
    F ⟨VectorMeasure.dirac ω (1 : ℝ), dirac_mem_dominatedSpace hω.choose_spec.1
      hω.choose_spec.2⟩ else 0
  have hh : ∀ P, ∀ hP : P ∈ 𝒬, ∀ ω, ∀ hω : P {ω} ≠ 0,
      h ω = F ⟨VectorMeasure.dirac ω (1 : ℝ), dirac_mem_dominatedSpace hP hω⟩ :=
    fun P hP ω hω ↦ dite_eq_left ⟨P, hP, hω⟩
  have hhm : Measurable h := hmeas h fun ω hω ↦ by
    by_contra hne
    exact hω (dite_eq_right hne)
  have hhC : ∀ ω, |h ω| ≤ |C| := fun ω ↦ by
    by_cases hω : ω ∈ chargedPoints 𝒬
    · obtain ⟨P, hP, hPω⟩ := hω
      rw [hh P hP ω hPω]
      refine (hC _).trans ?_
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_dirac]
      simpa using le_abs_self C
    · simp [h, hω]
  refine ⟨h, hhm, ⟨|C|, hhC⟩, ?_⟩
  have hint : ∀ μ : SignedMeasure Ω, μ.Integrable h := fun μ ↦ by
    have : IsFiniteMeasure μ.variation := μ.totalVariation_eq_variation ▸ inferInstance
    exact Integrable.of_bound hhm.aestronglyMeasurable |C| (ae_of_all _ hhC)
  let G : dominatedSpace 𝒬 →ₗ[ℝ] ℝ :=
    { toFun := fun μ ↦ F μ - ∫ᵛ ω, h ω ∂•(μ : SignedMeasure Ω)
      map_add' := fun μ ν ↦ by
        rw [Submodule.coe_add, VectorMeasure.integral_add_vectorMeasure
          (hint _) (hint _), map_add]
        ring
      map_smul' := fun c μ ↦ by
        rw [Submodule.coe_smul, VectorMeasure.integral_smul_vectorMeasure, map_smul]
        simp [mul_sub] }
  have hG : G = 0 := by
    refine eq_zero_of_dirac_eq_zero hat G ⟨C + |C|, fun μ ↦ ?_⟩ fun P hP ω hω ↦ ?_
    · calc |F μ - ∫ᵛ ω, h ω ∂•(μ : SignedMeasure Ω)|
          ≤ |F μ| + |∫ᵛ ω, h ω ∂•(μ : SignedMeasure Ω)| := abs_sub _ _
        _ ≤ _ := by rw [add_mul]; exact add_le_add (hC μ) (abs_integral_signedMeasure_le hhC _)
    · change F _ - ∫ᵛ x, h x ∂•(VectorMeasure.dirac ω (1 : ℝ)) = 0
      rw [VectorMeasure.integral_dirac, ← hh P hP ω hω]
      simp
  exact fun μ ↦ sub_eq_zero.1 (LinearMap.congr_fun hG μ)

/-- When singletons are measurable and every measure in `𝒬` is purely atomic, the `𝒬`-completion is
the power set. -/
theorem familyCompletion_eq_top {𝒬 : Set (Measure Ω)} (h : ∀ P ∈ 𝒬, IsPurelyAtomic P) :
    familyCompletion 𝒬 = ⊤ := by
  refine top_unique fun s _ ↦ measurableSet_familyCompletion.2 fun P hP ↦ ?_
  obtain ⟨C, hC, h0⟩ := h P hP
  rw [← inter_union_sdiff s C]
  exact (hC.mono inter_subset_right).measurableSet.nullMeasurableSet.union
    (.of_null (measure_mono_null (fun ω hω ↦ hω.2) h0))

/-- When singletons are measurable and every measure in `𝒬` is purely atomic, the duality holds on
every extension in which each set of charged points is measurable. -/
theorem IsExtension.hasLInftyDuality {𝒬 : Set (Measure Ω)} {m' : MeasurableSpace Ω}
    {𝒬' : Set (Measure[m'] Ω)} (hext : IsExtension 𝒬 𝒬') (hat : ∀ P ∈ 𝒬, IsPurelyAtomic P)
    (hsub : ∀ B ⊆ chargedPoints 𝒬, MeasurableSet[m'] B) : HasLInftyDuality 𝒬' := by
  have := hext.measurableSingletonClass
  refine hasLInftyDuality_of_isPurelyAtomic (hext.forall_isPurelyAtomic_iff.2 hat) fun h hh U _ ↦ ?_
  rw [hext.chargedPoints_eq] at hh
  by_cases h0 : (0 : ℝ) ∈ U
  · rw [← compl_compl (h ⁻¹' U)]
    exact (hsub (h ⁻¹' U)ᶜ fun ω hω ↦ hh fun hz ↦ hω (by rwa [mem_preimage, hz])).compl
  · exact hsub (h ⁻¹' U) fun ω hω ↦ hh fun hz ↦ h0 (by rwa [mem_preimage, hz] at hω)

/-- When singletons are measurable and every measure in `𝒬` is purely atomic, the duality holds on
the `𝒬`-completion. -/
theorem hasLInftyDuality_completedFamily {𝒬 : Set (Measure Ω)}
    (h : ∀ P ∈ 𝒬, IsPurelyAtomic P) : HasLInftyDuality (completedFamily 𝒬) :=
  (isExtension_completedFamily 𝒬).hasLInftyDuality h fun B _ ↦ by
    rw [familyCompletion_eq_top h]
    trivial

end Atomic

/-! ### What the duality implies -/

section Necessary

variable {m : MeasurableSpace Ω} [MeasurableSingletonClass Ω]

private theorem isPurelyAtomic_of_tsum {P : Measure Ω} [IsFiniteMeasure P]
    (h : P.real univ = ∑' ω : Ω, P.real {ω}) : IsPurelyAtomic P := by
  have hC := countable_setOf_measure_singleton_ne_zero P
  refine ⟨_, hC, ?_⟩
  rw [measure_compl hC.measurableSet (measure_ne_top P _), tsub_eq_zero_iff_le]
  have h1 : P univ = ∑' ω : Ω, P {ω} := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top P univ)
      (ne_top_of_le_ne_top (measure_ne_top P univ) (tsum_measure_singleton_le P)),
      ENNReal.tsum_toReal_eq fun ω ↦ measure_ne_top P _]
    exact h
  rw [h1, ← tsum_subtype_eq_of_support_subset (s := {ω | P {ω} ≠ 0}) fun ω hω ↦ hω,
    ← measure_biUnion hC (fun a _ b _ hab ↦ by simpa using hab)
      fun ω _ ↦ measurableSet_singleton ω, biUnion_of_singleton]

private theorem eq_dirac_of_mem_chargedPoints {𝒬 : Set (Measure Ω)} {h : Ω → ℝ}
    {F : SignedMeasure Ω →ₗ[ℝ] ℝ}
    (hF : ∀ μ : dominatedSpace 𝒬, F μ = ∫ᵛ ω, h ω ∂•(μ : SignedMeasure Ω)) {ω : Ω}
    (hω : ω ∈ chargedPoints 𝒬) : h ω = F (VectorMeasure.dirac ω (1 : ℝ)) := by
  obtain ⟨P, hP, hPω⟩ := hω
  rw [hF ⟨_, dirac_mem_dominatedSpace hP hPω⟩, VectorMeasure.integral_dirac]
  simp

/-- Let singletons be measurable. If the duality holds and every measure in `𝒬` gives full mass to
the charged points, then every finite measure in `𝒬` is purely atomic. -/
theorem HasLInftyDuality.isPurelyAtomic {𝒬 : Set (Measure Ω)} (hd : HasLInftyDuality 𝒬)
    (hcharged : ∀ P ∈ 𝒬, ∀ᵐ ω ∂P, ω ∈ chargedPoints 𝒬) {P : Measure Ω} [IsFiniteMeasure P]
    (hP : P ∈ 𝒬) : IsPurelyAtomic P := by
  let F : SignedMeasure Ω →ₗ[ℝ] ℝ :=
    { toFun := fun μ ↦ μ univ - pointMass univ μ
      map_add' := fun μ ν ↦ by simp only [map_add, FunLike.coe_add, Pi.add_apply]; ring
      map_smul' := fun c μ ↦ by simp [mul_sub] }
  obtain ⟨h, -, -, hF⟩ := hd (F ∘ₗ (dominatedSpace 𝒬).subtype) ⟨2, fun μ ↦ by
    have h1 := (μ : SignedMeasure Ω).norm_le_totalVariation univ
    have h2 := abs_pointMass_le univ (μ : SignedMeasure Ω)
    calc |(μ : SignedMeasure Ω) univ - pointMass univ (μ : SignedMeasure Ω)|
        ≤ |(μ : SignedMeasure Ω) univ| + |pointMass univ (μ : SignedMeasure Ω)| := abs_sub _ _
      _ ≤ _ := by rw [two_mul]; exact add_le_add h1 h2⟩
  have hzero : ∀ ω ∈ chargedPoints 𝒬, h ω = 0 := fun ω hω ↦ by
    rw [eq_dirac_of_mem_chargedPoints (F := F) hF hω]
    change VectorMeasure.dirac ω (1 : ℝ) univ - pointMass univ (VectorMeasure.dirac ω (1 : ℝ)) = 0
    rw [pointMass_dirac_of_mem (mem_univ ω)]
    simp
  have hPE : P.toSignedMeasure ∈ dominatedSpace 𝒬 := by
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  have h0 : F P.toSignedMeasure = 0 := by
    refine (hF ⟨_, hPE⟩).trans (VectorMeasure.integral_eq_zero_of_ae ?_)
    rw [Measure.variation_toSignedMeasure]
    filter_upwards [hcharged P hP] with ω hω using hzero ω hω
  refine isPurelyAtomic_of_tsum ?_
  have h1 : P.toSignedMeasure univ - ∑' ω : (univ : Set Ω), P.toSignedMeasure {(ω : Ω)} = 0 := h0
  rw [tsum_univ (fun ω : Ω ↦ P.toSignedMeasure {ω})] at h1
  simpa [sub_eq_zero] using h1

/-- If the duality holds, every set of charged points is the trace of a measurable set. -/
theorem HasLInftyDuality.exists_measurableSet_inter_eq {𝒬 : Set (Measure Ω)}
    (hd : HasLInftyDuality 𝒬) {B : Set Ω} (hB : B ⊆ chargedPoints 𝒬) :
    ∃ s, MeasurableSet s ∧ s ∩ chargedPoints 𝒬 = B := by
  obtain ⟨h, hm, -, hF⟩ := hd (pointMass B ∘ₗ (dominatedSpace 𝒬).subtype) ⟨1, fun μ ↦ by
    rw [one_mul]; exact abs_pointMass_le B (μ : SignedMeasure Ω)⟩
  refine ⟨h ⁻¹' {1}, hm (measurableSet_singleton 1), ?_⟩
  ext ω
  constructor
  · rintro ⟨h1, hω⟩
    by_contra hωB
    rw [mem_preimage, eq_dirac_of_mem_chargedPoints (F := pointMass B) hF hω,
      pointMass_dirac_of_notMem hωB] at h1
    simp at h1
  · intro hωB
    refine ⟨?_, hB hωB⟩
    rw [mem_preimage, eq_dirac_of_mem_chargedPoints (F := pointMass B) hF (hB hωB),
      pointMass_dirac_of_mem hωB]
    rfl

end Necessary

/-! ### Sets that are not universally measurable -/

section NotUniversallyMeasurable

/-- There is a set of real numbers that is not Lebesgue measurable, not even up to a null set. The
set contains one point of each class of `ℝ / ℚ` (Vitali). -/
theorem exists_not_nullMeasurableSet_real : ∃ N : Set ℝ, ¬ NullMeasurableSet N volume := by
  let r : Setoid ℝ := QuotientAddGroup.leftRel (Rat.castHom ℝ).toAddMonoidHom.range
  have hr : ∀ x y : ℝ, r x y ↔ ∃ q : ℚ, (q : ℝ) = -x + y := fun x y ↦
    QuotientAddGroup.leftRel_apply
  let N : Set ℝ := range (Quotient.out : Quotient r → ℝ)
  refine ⟨N, fun hN ↦ ?_⟩
  have hN0 : volume N = 0 := by
    by_contra hne
    obtain ⟨t, htN, ht, hNt⟩ := hN.exists_measurable_subset_ae_eq
    have htpos : 0 < volume t := by rwa [measure_congr hNt, pos_iff_ne_zero]
    have h0 := Measure.sub_mem_nhds_zero_of_addHaar_pos volume t ht htpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    obtain ⟨_, hx, _, hy, hxy⟩ := hball (show (q : ℝ) ∈ Metric.ball 0 ε by
      simpa [← Rat.norm_cast_real, abs_of_pos hq0] using hqε)
    obtain ⟨a, rfl⟩ := htN hx
    obtain ⟨b, rfl⟩ := htN hy
    have hab : b = a := by
      rw [← Quotient.out_eq b, ← Quotient.out_eq a]
      exact Quotient.sound ((hr _ _).2 ⟨q, by simp only at hxy; linarith⟩)
    subst hab
    simp only [sub_self] at hxy
    exact hq0.ne hxy
  have hcover : (univ : Set ℝ) ⊆ ⋃ q : ℚ, (fun x ↦ x + (q : ℝ)) ⁻¹' N := fun x _ ↦ by
    obtain ⟨q, hq⟩ := (hr x _).1 (Setoid.symm (Quotient.mk_out (s := r) x))
    exact mem_iUnion.2 ⟨q, ⟨Quotient.mk r x, by simp only [hq]; ring⟩⟩
  have : volume (univ : Set ℝ) = 0 := measure_mono_null hcover
    (measure_iUnion_null fun q ↦ by rw [measure_preimage_add_right]; exact hN0)
  simp at this

/-- An uncountable Borel subset of a standard Borel space contains a Borel copy of the real line. -/
theorem exists_measurable_injective_forall_mem [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {A : Set Ω} (hA : MeasurableSet A) (hunc : ¬ A.Countable) :
    ∃ f : ℝ → Ω, Measurable f ∧ Function.Injective f ∧ ∀ x, f x ∈ A := by
  have : StandardBorelSpace A := hA.standardBorel
  let e : A ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable (by simpa using hunc) (by simp)
  exact ⟨fun x ↦ e.symm x, measurable_subtype_coe.comp e.symm.measurable,
    Subtype.val_injective.comp e.symm.injective, fun x ↦ (e.symm x).2⟩

/-- An uncountable Borel set carries a probability measure without point masses. -/
theorem exists_isProbabilityMeasure_null_singletons [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {A : Set Ω} (hA : MeasurableSet A) (hunc : ¬ A.Countable) :
    ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ ν Aᶜ = 0 ∧ ∀ ω, ν {ω} = 0 := by
  obtain ⟨f, hf, hfi, hfA⟩ := exists_measurable_injective_forall_mem hA hunc
  refine ⟨(volume : Measure ℝ).toFinite.map f, inferInstance, ?_, fun ω ↦ ?_⟩
  · rw [Measure.map_apply hf hA.compl, show f ⁻¹' Aᶜ = ∅ from
      eq_empty_of_forall_notMem fun x hx ↦ hx (hfA x), measure_empty]
  · rw [Measure.map_apply hf (measurableSet_singleton ω)]
    exact toFinite_absolutelyContinuous _ ((subsingleton_singleton.preimage hfi).measure_zero _)

/-- An uncountable Borel subset of a standard Borel space has a subset that is not universally
measurable. -/
theorem exists_subset_not_universallyMeasurable [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {A : Set Ω} (hA : MeasurableSet A) (hunc : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ MeasurableSet[universalCompletion Ω] B := by
  obtain ⟨N, hN⟩ := exists_not_nullMeasurableSet_real
  obtain ⟨f, hf, hfi, hfA⟩ := exists_measurable_injective_forall_mem hA hunc
  refine ⟨f '' N, image_subset_iff.2 fun x _ ↦ hfA x, fun h ↦ hN ?_⟩
  have := (nullMeasurableSet_of_universalCompletion (P := (volume : Measure ℝ).map f) h).preimage
    (hf.measurePreserving _).quasiMeasurePreserving
  rwa [preimage_image_eq _ hfi] at this

end NotUniversallyMeasurable

/-! ### Main theorems -/

section Main

variable {m' m : MeasurableSpace Ω} {𝒬 : Set (Measure Ω)}

/-- Let `𝒬` be a set of finite measures on a space with measurable singletons, each of which gives
full mass to the charged points. If the duality holds on some extension of `𝒬`, then every measure
in `𝒬` is purely atomic. -/
theorem isPurelyAtomic_of_isExtension [MeasurableSingletonClass Ω] {𝒬' : Set (Measure[m'] Ω)}
    (hfin : ∀ P ∈ 𝒬, IsFiniteMeasure P)
    (hcharged : ∀ P ∈ 𝒬, ∀ᵐ ω ∂P, ω ∈ chargedPoints 𝒬)
    (hext : IsExtension 𝒬 𝒬') (hd : HasLInftyDuality 𝒬') : ∀ P ∈ 𝒬, IsPurelyAtomic P := by
  have := hext.measurableSingletonClass
  refine hext.forall_isPurelyAtomic_iff.1 fun P' hP' ↦ ?_
  have := hext.isFiniteMeasure hfin P' hP'
  exact hd.isPurelyAtomic (hext.ae_mem_chargedPoints hcharged) hP'

/-- **Duality and atomic laws.** Let `𝒬` be a set of finite measures on a space with measurable
singletons, each of which gives full mass to the charged points. Then the duality holds on some
extension of `𝒬` if and only if it holds on the `𝒬`-completion, if and only if every measure in `𝒬`
is purely atomic. -/
theorem hasLInftyDuality_tfae [MeasurableSingletonClass Ω] (hfin : ∀ P ∈ 𝒬, IsFiniteMeasure P)
    (hcharged : ∀ P ∈ 𝒬, ∀ᵐ ω ∂P, ω ∈ chargedPoints 𝒬) :
    List.TFAE [∃ (m' : MeasurableSpace Ω) (𝒬' : Set (Measure[m'] Ω)),
        IsExtension 𝒬 𝒬' ∧ HasLInftyDuality 𝒬',
      HasLInftyDuality (completedFamily 𝒬),
      ∀ P ∈ 𝒬, IsPurelyAtomic P] := by
  tfae_have 3 → 2 := hasLInftyDuality_completedFamily
  tfae_have 2 → 1 := fun h ↦ ⟨_, _, isExtension_completedFamily 𝒬, h⟩
  tfae_have 1 → 3 := fun ⟨_, _, hext, hd⟩ ↦ isPurelyAtomic_of_isExtension hfin hcharged hext hd
  tfae_finish

/-- **Duality on an extension with all sets of charged points.** Let `𝒬` be a set of finite measures
on a space with measurable singletons, each of which gives full mass to the charged points, and let
`𝒬'` be an extension in which every set of charged points is measurable. The duality holds for `𝒬'`
if and only if every measure in `𝒬` is purely atomic. -/
theorem hasLInftyDuality_iff_isPurelyAtomic [MeasurableSingletonClass Ω] {𝒬' : Set (Measure[m'] Ω)}
    (hfin : ∀ P ∈ 𝒬, IsFiniteMeasure P) (hcharged : ∀ P ∈ 𝒬, ∀ᵐ ω ∂P, ω ∈ chargedPoints 𝒬)
    (hext : IsExtension 𝒬 𝒬') (hsub : ∀ B ⊆ chargedPoints 𝒬, MeasurableSet[m'] B) :
    HasLInftyDuality 𝒬' ↔ ∀ P ∈ 𝒬, IsPurelyAtomic P :=
  ⟨isPurelyAtomic_of_isExtension hfin hcharged hext, fun hat ↦ hext.hasLInftyDuality hat hsub⟩

/-- If the measures in `𝒬` charge every point of an uncountable Borel set in a standard Borel space,
the duality fails on the original σ-algebra and on every extension inside the universal
completion. -/
theorem not_hasLInftyDuality_of_uncountable [StandardBorelSpace Ω] {𝒬' : Set (Measure[m'] Ω)}
    (hext : IsExtension 𝒬 𝒬') (hle : m' ≤ universalCompletion Ω)
    {A : Set Ω} (hA : MeasurableSet A) (hunc : ¬ A.Countable) (hAc : A ⊆ chargedPoints 𝒬) :
    ¬ HasLInftyDuality 𝒬' := fun hd ↦ by
  have := hext.measurableSingletonClass
  obtain ⟨B, hBA, hB⟩ := exists_subset_not_universallyMeasurable hA hunc
  rw [← hext.chargedPoints_eq] at hAc
  obtain ⟨s, hs, hsB⟩ := hd.exists_measurableSet_inter_eq (hBA.trans hAc)
  refine hB ?_
  have : B = s ∩ A := by
    rw [← inter_eq_self_of_subset_left hBA, ← hsB, inter_assoc, inter_eq_self_of_subset_right hAc]
  rw [this]
  exact hle _ (hs.inter (hext.le _ hA))

/-- **Duality inside the universal completion.** Let the space be standard Borel, and let the set of
charged points be Borel and carry every measure in `𝒬`. On the original σ-algebra, and on every
extension inside the universal completion, the duality holds if and only if the set of charged
points is countable. -/
theorem hasLInftyDuality_iff_countable [StandardBorelSpace Ω] {𝒬' : Set (Measure[m'] Ω)}
    (hext : IsExtension 𝒬 𝒬') (hle : m' ≤ universalCompletion Ω)
    (hA : MeasurableSet (chargedPoints 𝒬))
    (hcharged : ∀ P ∈ 𝒬, ∀ᵐ ω ∂P, ω ∈ chargedPoints 𝒬) :
    HasLInftyDuality 𝒬' ↔ (chargedPoints 𝒬).Countable :=
  ⟨fun hd ↦ by_contra fun hunc ↦
    not_hasLInftyDuality_of_uncountable hext hle hA hunc subset_rfl hd, fun hc ↦
    hext.hasLInftyDuality (fun P hP ↦ ⟨_, hc, hcharged P hP⟩) fun _ hB ↦
      hext.le _ (hc.mono hB).measurableSet⟩

end Main

end MathFinLib
