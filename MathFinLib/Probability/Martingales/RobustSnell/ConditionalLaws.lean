/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.AtomLaws
public import MathFinLib.Probability.Brownian.PathFiltration
public import MathFinLib.Probability.Martingales.OptionalSection
import MathFinLib.Probability.Analysis.SemianalyticIntegral
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Families of laws with conditional laws

Let `𝒫` be a set of probability laws on a standard Borel space `Ω` with a filtration `𝓕`. No law
need dominate `𝒫`. To optimise over `𝒫` in time, one needs for each time `t` and each `ω` the set
`𝒫(t, ω)` of the laws that are still possible at time `t`. `ConditionalLaws 𝓕` is such a family with
the three conditions of measurable dynamic programming: the graph of `𝒫(t, ·)` is analytic, `𝒫` is
stable under conditioning, and `𝒫` is stable under pasting.

In the literature `Ω` is a space of paths, `𝒫(t, ω)` consists of laws of the path *after* `t`,
shifted back to time zero, and laws are pasted by concatenation of paths. Here a conditional law is
a law on `Ω` itself that is carried by the atom of `𝓕 t`, that is by the paths with the given past.
Concatenation then disappears: the paste of `P` with a kernel `κ` at time `t` is the mixture
`P.bind κ`. `ShiftedLaws.toConditionalLaws` shows that nothing is lost: a family of shifted laws
gives a `ConditionalLaws`, for any space with a concatenation and a shift that satisfy five rules.
The space of the continuous paths that start at zero satisfies them (`Concatenation.startedPath`).

A single law is a family too (`ConditionalLaws.ofMeasure`), and so is the set of all martingale laws
of a nonnegative right-continuous price (`ConditionalLaws.ofMartingale`, in a file of its own).

The filtration of the nondominated theory is `𝓖 t = 𝓕 t* ∨ 𝒩`, where `𝓕 t*` is the universal
completion of `𝓕 t` and `𝒩` the collection of the sets that are null for every law in `𝒫`. Its
events need not be Borel. Under one law `P ∈ 𝒫` each event of `𝓖 t` is almost surely an event of
`𝓕 t`.

## Main definitions

* `ConditionalLaws 𝓕`: a family `𝒫` with its conditional laws `𝒫(t, ω)`.
* `ConditionalLaws.completedFiltration`: the filtration `𝓖`.
* `ConditionalLaws.completedLaw`: a law of the family, extended to the `𝒫`-completion.
* `ConditionalLaws.ofMeasure`: the family with a single law.
* `Concatenation 𝓕`: two operations on `Ω`, the concatenation `ω ⊗_t ω'` and the shift by `t`.
* `Concatenation.startedPath`: the two operations on the continuous paths that start at zero.
* `ShiftedLaws C`: a family of laws of shifted paths, for a concatenation `C`.
* `ShiftedLaws.all C`: the family of all probability laws.
* `ConditionalLaws.allStartedPath`: this family on the continuous paths that start at zero.
* `ShiftedLaws.toConditionalLaws`: the family `𝒫(t, ω)` is replaced by the laws of `ω ⊗_t ω'`, where
  `ω'` has a law in `𝒫(t, ω)`.

## Main results

* `ConditionalLaws.rightCont_le_completedFiltration`: `𝓕₊` is smaller than `𝓖₊`.
* `ConditionalLaws.completedFiltration_le_eventuallyMeasurableSpace`: an event of `𝓖 t` is almost
  surely an event of `𝓕 t`, for any law that does not charge the sets in `𝒩`.

## References

* [M. Rodrigues, *arXiv:2506.14553*][Rodrigues2025], Assumption 2.2
* [A. Neufeld and M. Nutz, *Superreplication under volatility uncertainty for measurable
  claims*][NeufeldNutz2013]

## Tags

nondominated model, family of priors, regular conditional probability, pasting, measurable dynamic
programming, volatility uncertainty, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- A family `𝒫 = laws` of probability laws on `Ω`, and for each time `t` and each `ω` the set
`𝒫(t, ω) = condLaws t ω` of the laws that are still possible at time `t` on the path `ω`.

The fields `apply_eq_one` and `condLaws_congr` hold automatically on a space of paths with
`𝒫(t, ω)` built from concatenation (`ShiftedLaws.toConditionalLaws`). The other three are
Assumption 2.2 of Rodrigues, written for laws of the whole path. -/
structure ConditionalLaws (𝓕 : Filtration ℝ≥0 mΩ) where
  /-- The laws in `𝒫`. -/
  laws : Set (Measure Ω)
  /-- The laws in `𝒫(t, ω)`. -/
  condLaws : ℝ≥0 → Ω → Set (Measure Ω)
  isProbabilityMeasure {P : Measure Ω} : P ∈ laws → IsProbabilityMeasure P
  /-- A law in `𝒫(t, ω)` knows the past: each event of `𝓕 t` that contains `ω` has probability
  one. -/
  apply_eq_one {t : ℝ≥0} {ω : Ω} {Q : Measure Ω} {A : Set Ω} :
    Q ∈ condLaws t ω → MeasurableSet[𝓕 t] A → ω ∈ A → Q A = 1
  /-- `𝒫(t, ω)` depends on `ω` only through the past up to `t`. -/
  condLaws_congr {t : ℝ≥0} {ω ω' : Ω} :
    ω' ∈ @measurableAtom Ω (𝓕 t) ω → condLaws t ω = condLaws t ω'
  /-- The graph of `𝒫(t, ·)` is analytic. -/
  isMeasurableAnalytic (t : ℝ≥0) : IsMeasurableAnalytic {p : Ω × Measure Ω | p.2 ∈ condLaws t p.1}
  /-- Stability under conditioning: for `P ∈ 𝒫` the regular conditional law of `P`
  given `𝓕 t` lies in `𝒫(t, ω)` for almost every `ω`. -/
  condExpKernel_mem (t : ℝ≥0) {P : Measure Ω} [IsFiniteMeasure P] :
    P ∈ laws → ∀ᵐ ω ∂P, condExpKernel P (𝓕 t) ω ∈ condLaws t ω
  /-- Stability under pasting: if `P ∈ 𝒫` and `κ` is an `𝓕 t`-measurable kernel
  with `κ ω ∈ 𝒫(t, ω)` for almost every `ω`, then the law that follows `P` up to `t` and `κ`
  afterwards is in `𝒫`. -/
  bind_mem (t : ℝ≥0) {P : Measure Ω} {κ : Ω → Measure Ω} :
    P ∈ laws → Measurable[𝓕 t] κ → (∀ᵐ ω ∂P, κ ω ∈ condLaws t ω) → P.bind κ ∈ laws

namespace ConditionalLaws

variable {𝓕 : Filtration ℝ≥0 mΩ} (M : ConditionalLaws 𝓕)

/-- A law in `𝒫(t, ω)` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_condLaws {t : ℝ≥0} {ω : Ω} {Q : Measure Ω}
    (hQ : Q ∈ M.condLaws t ω) : IsProbabilityMeasure Q :=
  ⟨M.apply_eq_one hQ MeasurableSet.univ (mem_univ ω)⟩

/-! ### The completed filtration -/

/-- The filtration `𝓖` of the nondominated theory, `𝓖 t = 𝓕 t* ∨ 𝒩`, where `𝓕 t*` is the universal
completion of `𝓕 t` and `𝒩` the collection of the sets that are null for every law in `𝒫`. Its
events need not be Borel, so the ambient σ-algebra is the `𝒫`-completion of the Borel sets. -/
def completedFiltration : Filtration ℝ≥0 (familyCompletion M.laws) where
  seq t := @universalCompletion Ω (𝓕 t) ⊔ MeasurableSpace.generateFrom {N | ∀ P ∈ M.laws, P N = 0}
  mono' s t hst := sup_le_sup_right (universalCompletion_mono (𝓕.mono hst)) _
  le' t := by
    refine sup_le (fun A hA ↦ measurableSet_familyCompletion.2 fun P hP ↦ ?_)
      (MeasurableSpace.generateFrom_le fun N hN ↦ measurableSet_familyCompletion.2 fun P hP ↦
        NullMeasurableSet.of_null (hN P hP))
    have := M.isProbabilityMeasure hP
    exact nullMeasurableSet_of_universalCompletion (universalCompletion_mono (𝓕.le t) _ hA)

/-- `𝓕` is smaller than `𝓖`. -/
theorem le_completedFiltration (t : ℝ≥0) : 𝓕 t ≤ M.completedFiltration t :=
  (@le_universalCompletion Ω (𝓕 t)).trans le_sup_left

/-- `𝓕₊` is smaller than `𝓖₊`. -/
theorem rightCont_le_completedFiltration (t : ℝ≥0) : 𝓕₊ t ≤ M.completedFiltration₊ t := by
  rw [Filtration.rightCont_eq, Filtration.rightCont_eq]
  exact iInf₂_mono fun s _ ↦ M.le_completedFiltration s

/-- A stopping time of `𝓕₊` is one of `𝓖₊`. -/
theorem isStoppingTime_completedFiltration {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕₊ τ) :
    IsStoppingTime M.completedFiltration₊ τ :=
  fun r ↦ M.rightCont_le_completedFiltration r _ (hτ r)

/-- A stopping time of `𝓕₊` with values in `[s, T]` is one of `𝓖₊`. -/
theorem mem_stoppingTimes_completedFiltration {s T : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes 𝓕₊ s T) : τ ∈ stoppingTimes M.completedFiltration₊ s T :=
  ⟨M.isStoppingTime_completedFiltration hτ.1, hτ.2⟩

/-- An event of `𝓖 t` is almost surely an event of `𝓕 t`, for any law `R` that does not charge the
sets that are null for every law in `𝒫`. -/
theorem completedFiltration_le_eventuallyMeasurableSpace {R : Measure Ω} [IsProbabilityMeasure R]
    (hR : ∀ N, (∀ P ∈ M.laws, P N = 0) → R N = 0) (t : ℝ≥0) :
    M.completedFiltration t ≤ eventuallyMeasurableSpace (𝓕 t) (ae R) :=
  sup_le (fun _ hA ↦ exists_measurableSet_ae_eq_of_universalCompletion (𝓕.le t) R hA)
    (MeasurableSpace.generateFrom_le fun N hN ↦
      ⟨∅, @MeasurableSet.empty _ (𝓕 t), ae_eq_empty.2 (hR N hN)⟩)

/-- Under a law of the family an event of `𝓖 t` is almost surely an event of `𝓕 t`. -/
theorem completedFiltration_le_of_mem {P : Measure Ω} (hP : P ∈ M.laws) (t : ℝ≥0) :
    M.completedFiltration t ≤ eventuallyMeasurableSpace (𝓕 t) (ae P) :=
  have := M.isProbabilityMeasure hP
  M.completedFiltration_le_eventuallyMeasurableSpace (fun _ hN ↦ hN P hP) t

/-- A law of the family, extended to the `𝒫`-completion of the Borel sets. It has the null sets,
the integrable functions and the integrals of the original law (`ae_extendMeasure_iff`,
`integrable_extendMeasure_iff`, `integral_extendMeasure`). -/
noncomputable abbrev completedLaw {P : Measure Ω} (hP : P ∈ M.laws) :
    Measure[familyCompletion M.laws] Ω :=
  extendMeasure (familyCompletion M.laws) P fun _ hs ↦ measurableSet_familyCompletion.1 hs P hP

/-! ### A single law -/

/-- The family with the single law `P`. At time `t` the only possible law is the regular conditional
law of `P` given `𝓕 t`, as long as it is carried by the atom of `ω`; this holds for almost every
`ω`. -/
def ofMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) : ConditionalLaws 𝓕 where
  laws := {P}
  condLaws t ω :=
    {Q | Q = condExpKernel P (𝓕 t) ω ∧ ∀ A, MeasurableSet[𝓕 t] A → ω ∈ A → Q A = 1}
  isProbabilityMeasure := by
    rintro _ rfl
    infer_instance
  apply_eq_one hQ hA hω := hQ.2 _ hA hω
  condLaws_congr {t ω ω'} h := by
    have h1 : condExpKernel P (𝓕 t) ω = condExpKernel P (𝓕 t) ω' :=
      Measure.ext fun A hA ↦ eq_of_mem_measurableAtom (m := 𝓕 t) (measurable_condExpKernel hA) h
    ext Q
    simp only [mem_ofPred_eq, h1]
    exact and_congr_right fun _ ↦ forall₂_congr fun A hA ↦ by
      rw [mem_iff_of_mem_measurableAtom (m := 𝓕 t) h hA]
  isMeasurableAnalytic t := by
    have hcar := isMeasurableAnalytic_setOf_forall_apply_eq_one (𝓕.le t) (h𝓕 t)
    refine isMeasurableAnalytic_of_probabilityMeasure
      (fun p hp ↦ ⟨hp.2 univ .univ (mem_univ _)⟩) ?_
    let κ : Ω × ProbabilityMeasure Ω → ProbabilityMeasure Ω :=
      fun p ↦ ⟨condExpKernel P (𝓕 t) p.1, inferInstance⟩
    have hκ : Measurable κ :=
      (((condExpKernel P (𝓕 t)).measurable.mono (𝓕.le t) le_rfl).comp measurable_fst).subtype_mk
    convert (measurableSet_eq_fun (f := Prod.snd) measurable_snd hκ).isMeasurableAnalytic.inter
      (hcar.preimage (f := fun p : Ω × ProbabilityMeasure Ω ↦ (p.1, (p.2 : Measure Ω)))
        (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))) using 1
    ext p
    exact and_congr_left fun _ ↦ (Subtype.ext_iff (a1 := p.2) (a2 := κ p)).symm
  condExpKernel_mem t := by
    intro P' _ (hP' : P' = P)
    subst P'
    filter_upwards [ae_condExpKernel_mem_measurableAtom (𝓕.le t) (h𝓕 t) P] with ω h
    exact ⟨rfl, (forall_apply_eq_one_iff (𝓕.le t) (h𝓕 t)).2 h⟩
  bind_mem t := by
    intro P' κ (hP' : P' = P) hκ h
    subst P'
    refine mem_singleton_iff.2 (Measure.ext fun A hA ↦ ?_)
    rw [Measure.bind_apply hA (hκ.mono (𝓕.le t) le_rfl).aemeasurable,
      lintegral_congr_ae (h.mono fun ω hω ↦ congrArg (· A) hω.1)]
    simpa using setLIntegral_condExpKernel (𝓕.le t) P hA (@MeasurableSet.univ Ω (𝓕 t))

end ConditionalLaws

/-! ### Laws of shifted paths -/

/-- Concatenation and shift on a space of paths that start at zero: `concat t ω ω'` follows `ω` up
to time `t` and then the increments of `ω'`, and `shift t ω` is the path `s ↦ ω (t + s) - ω t`. Only
these five rules are used. -/
structure Concatenation {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ) where
  /-- The path `ω ⊗_t ω'`. -/
  concat : ℝ≥0 → Ω → Ω → Ω
  /-- The path after `t`, moved to time zero. -/
  shift : ℝ≥0 → Ω → Ω
  measurable_concat (t : ℝ≥0) :
    Measurable[(𝓕 t).prod mΩ] fun p : Ω × Ω ↦ concat t p.1 p.2
  measurable_shift (t : ℝ≥0) : Measurable (shift t)
  shift_concat (t : ℝ≥0) (ω ω' : Ω) : shift t (concat t ω ω') = ω'
  concat_shift (t : ℝ≥0) (ω : Ω) : concat t ω (shift t ω) = ω
  concat_mem_iff {t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) (ω ω' : Ω) :
    concat t ω ω' ∈ A ↔ ω ∈ A

variable {𝓕 : Filtration ℝ≥0 mΩ}

/-- The model of the literature (Assumption 2.2 of Rodrigues): a family `𝒫 = laws` and sets
`𝒫(t, ω) = condLaws t ω` of laws of the shifted path. -/
structure ShiftedLaws (C : Concatenation 𝓕) where
  /-- The laws in `𝒫`. -/
  laws : Set (Measure Ω)
  /-- The laws in `𝒫(t, ω)`. -/
  condLaws : ℝ≥0 → Ω → Set (Measure Ω)
  isProbabilityMeasure {P : Measure Ω} : P ∈ laws → IsProbabilityMeasure P
  isProbabilityMeasure_condLaws {t : ℝ≥0} {ω : Ω} {Q : Measure Ω} :
    Q ∈ condLaws t ω → IsProbabilityMeasure Q
  /-- `𝒫(t, ω)` depends on `ω` only through the past up to `t`. -/
  condLaws_congr {t : ℝ≥0} {ω ω' : Ω} :
    ω' ∈ @measurableAtom Ω (𝓕 t) ω → condLaws t ω = condLaws t ω'
  /-- The graph of `𝒫(t, ·)` is analytic. -/
  isMeasurableAnalytic (t : ℝ≥0) : IsMeasurableAnalytic {p : Ω × Measure Ω | p.2 ∈ condLaws t p.1}
  /-- Stability under conditioning: for almost every `ω`, the law of the shifted path under the
  regular conditional law of `P` given `𝓕 t` is in `𝒫(t, ω)`. -/
  condExpKernel_map_mem (t : ℝ≥0) {P : Measure Ω} [IsFiniteMeasure P] :
    P ∈ laws → ∀ᵐ ω ∂P, (condExpKernel P (𝓕 t) ω).map (C.shift t) ∈ condLaws t ω
  /-- Stability under pasting: `A ↦ ∫∫ 1_A(ω ⊗_t ω') κ(ω, dω') P(dω)` is in `𝒫`. -/
  bind_map_mem (t : ℝ≥0) {P : Measure Ω} {κ : Ω → Measure Ω} :
    P ∈ laws → Measurable[𝓕 t] κ → (∀ᵐ ω ∂P, κ ω ∈ condLaws t ω) →
      P.bind (fun ω ↦ (κ ω).map (C.concat t ω)) ∈ laws

namespace Concatenation

variable (C : Concatenation 𝓕)

omit [StandardBorelSpace Ω] in
theorem measurable_concat_right (t : ℝ≥0) (ω : Ω) : Measurable (C.concat t ω) :=
  (C.measurable_concat t).comp (@measurable_prodMk_left Ω Ω (𝓕 t) mΩ ω)

theorem concat_congr {t : ℝ≥0} {ω ω' : Ω} (h : ω' ∈ @measurableAtom Ω (𝓕 t) ω) :
    C.concat t ω = C.concat t ω' := by
  ext1 ω''
  exact eq_of_mem_measurableAtom (m := 𝓕 t)
    ((C.measurable_concat t).comp (@measurable_prodMk_right Ω Ω (𝓕 t) mΩ ω'')) h

omit [StandardBorelSpace Ω] in
theorem map_shift_map_concat (t : ℝ≥0) (ω : Ω) (Q : Measure Ω) :
    (Q.map (C.concat t ω)).map (C.shift t) = Q := by
  rw [Measure.map_map (C.measurable_shift t) (C.measurable_concat_right t ω)]
  convert Q.map_id
  ext1 ω'
  exact C.shift_concat t ω ω'

/-- A law that is carried by the atom of `ω` is the law of `ω ⊗_t ω'` for the shifted path `ω'`. -/
theorem map_concat_map_shift {t : ℝ≥0} {ω : Ω} {Q : Measure Ω}
    (hQ : ∀ᵐ ω' ∂Q, ω' ∈ @measurableAtom Ω (𝓕 t) ω) :
    (Q.map (C.shift t)).map (C.concat t ω) = Q := by
  rw [Measure.map_map (C.measurable_concat_right t ω) (C.measurable_shift t)]
  conv_rhs => rw [← Q.map_id]
  refine Measure.map_congr (hQ.mono fun ω' h ↦ ?_)
  rw [Function.comp_apply, C.concat_congr h]
  exact C.concat_shift t ω'

/-- The laws of `ω ⊗_t ω'`, seen as a condition on the pair `(ω, Q)`, form a measurable set: `Q` is
the law of `ω ⊗_t ω'` when `ω'` has the law of the shifted path. -/
theorem measurableSet_map_concat_map_shift_eq (t : ℝ≥0) :
    MeasurableSet {p : Ω × ProbabilityMeasure Ω |
      ((p.2 : Measure Ω).map (C.shift t)).map (C.concat t p.1) = p.2} := by
  obtain ⟨b, hb, hbm⟩ := (inferInstance : MeasurableSpace.CountablyGenerated Ω).isCountablyGenerated
  have hgen : mΩ = MeasurableSpace.generateFrom (generateSetAlgebra b) := by
    rw [generateFrom_generateSetAlgebra_eq, hbm]
  have hc : Measurable fun q : Ω × Ω ↦ C.concat t q.1 (C.shift t q.2) :=
    ((C.measurable_concat t).mono (MeasurableSpace.prod_mono (𝓕.le t) le_rfl) le_rfl).comp
      (measurable_fst.prodMk ((C.measurable_shift t).comp measurable_snd))
  have hset : {p : Ω × ProbabilityMeasure Ω |
      ((p.2 : Measure Ω).map (C.shift t)).map (C.concat t p.1) = p.2} =
      ⋂ B ∈ generateSetAlgebra b, {p | ∫⁻ ω', (B.indicator 1 (C.concat t p.1 (C.shift t ω')) : ℝ≥0∞)
        ∂(p.2 : Measure Ω) = ∫⁻ ω', B.indicator 1 ω' ∂(p.2 : Measure Ω)} := by
    ext p
    have hm := (C.measurable_concat_right t p.1).comp (C.measurable_shift t)
    have key {B : Set Ω} (hB : MeasurableSet B) :
        ∫⁻ ω', (B.indicator 1 (C.concat t p.1 (C.shift t ω')) : ℝ≥0∞) ∂(p.2 : Measure Ω) =
          ((p.2 : Measure Ω).map (C.shift t)).map (C.concat t p.1) B := by
      rw [Measure.map_map (C.measurable_concat_right t p.1) (C.measurable_shift t),
        ← lintegral_indicator_one hB, lintegral_map (measurable_one.indicator hB) hm]
      rfl
    have hBm {B : Set Ω} (hB : B ∈ generateSetAlgebra b) : MeasurableSet B := by
      rw [hgen]
      exact MeasurableSpace.measurableSet_generateFrom hB
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h B hB ↦ ?_, fun h ↦ ?_⟩
    · rw [key (hBm hB), h, lintegral_indicator_one (hBm hB)]
    · have : IsProbabilityMeasure
          (((p.2 : Measure Ω).map (C.shift t)).map (C.concat t p.1)) := by
        rw [Measure.map_map (C.measurable_concat_right t p.1) (C.measurable_shift t)]
        infer_instance
      refine ext_of_generate_finite _ hgen (isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring
        ).isPiSystem (fun B hB ↦ ?_) (by simp)
      rw [← key (hBm hB), h B hB, lintegral_indicator_one (hBm hB)]
  rw [hset]
  refine MeasurableSet.biInter (countable_generateSetAlgebra hb) fun B hB ↦ ?_
  have hBm : MeasurableSet B := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  exact measurableSet_eq_fun
    (((measurable_one.indicator hBm).comp hc).lintegral_probabilityMeasure)
    (((measurable_one.indicator hBm).comp measurable_snd).lintegral_probabilityMeasure)

end Concatenation

section StartedPath

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [PolishSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The continuous paths that start at zero have a concatenation.** The path `ω ⊗_t ω'` is
`s ↦ ω' (s - t) + ω (min s t)`, with the difference `s - t` cut at zero, and the shift of `ω` by `t`
is `s ↦ ω (t + s) - ω t`. The group need not be commutative. -/
def Concatenation.startedPath : Concatenation (startedPathFiltration E) where
  concat t ω ω' := ⟨⟨fun s ↦ ω'.1 (s - t) + ω.1 (min s t), by fun_prop⟩, by simp [ω.2, ω'.2]⟩
  shift t ω := ⟨pathAfter t ω.1 - .const _ (ω.1 t), by simp⟩
  measurable_concat t := by
    refine measurable_startedPath_iff.2 fun s ↦ ?_
    have h1 : Measurable[startedPathFiltration E t] fun ω : StartedPath E ↦ ω.1 (min s t) :=
      measurable_startedPathFiltration_iff.1 measurable_id _ (min_le_right s t)
    have h2 : Measurable fun ω : StartedPath E ↦ ω.1 (s - t) :=
      measurable_startedPath_iff.1 measurable_id _
    exact (h2.comp (@measurable_snd _ _ (startedPathFiltration E t) _)).add
      (h1.comp (@measurable_fst _ _ (startedPathFiltration E t) _))
  measurable_shift t := measurable_startedPath_iff.2 fun s ↦
    (measurable_startedPath_iff.1 measurable_id (t + s)).sub
      (measurable_startedPath_iff.1 measurable_id t)
  shift_concat t ω ω' := by
    ext s
    simp [ω'.2]
  concat_shift t ω := by
    ext s
    obtain h | h := le_total s t
    · simp [h, tsub_eq_zero_of_le h]
    · simp [h, add_tsub_cancel_of_le h]
  concat_mem_iff {t A} hA ω ω' := by
    obtain ⟨B, hB, rfl⟩ := hA
    rw [pathFiltration, Filtration.natural_eq_comap] at hB
    obtain ⟨C, -, rfl⟩ := hB
    -- the two paths agree up to `t`
    refine iff_of_eq (congrArg (· ∈ C) (funext fun s ↦ ?_))
    have hs : (s : ℝ≥0) ≤ t := s.2
    simp [min_eq_left hs, tsub_eq_zero_of_le hs, ω'.2]

end StartedPath

namespace ShiftedLaws

variable {C : Concatenation 𝓕} (M : ShiftedLaws C)

/-- The laws of `ω ⊗_t ω'`, where `ω'` has a law in `𝒫(t, ω)`. -/
noncomputable def fullCondLaws (t : ℝ≥0) (ω : Ω) : Set (Measure Ω) :=
  (fun Q ↦ Q.map (C.concat t ω)) '' M.condLaws t ω

theorem mem_fullCondLaws_iff {t : ℝ≥0} {ω : Ω} {Q : Measure Ω} :
    Q ∈ M.fullCondLaws t ω ↔
      Q.map (C.shift t) ∈ M.condLaws t ω ∧ (Q.map (C.shift t)).map (C.concat t ω) = Q := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    dsimp only
    rw [C.map_shift_map_concat]
    exact ⟨hQ, rfl⟩
  · rintro ⟨h, h'⟩
    exact ⟨_, h, h'⟩

/-- The graph of the laws of the whole path is analytic. -/
theorem isMeasurableAnalytic_fullCondLaws (t : ℝ≥0) :
    IsMeasurableAnalytic {p : Ω × Measure Ω | p.2 ∈ M.fullCondLaws t p.1} := by
  refine isMeasurableAnalytic_of_probabilityMeasure ?_ ?_
  · intro p hp
    obtain ⟨Q, hQ, h⟩ : p.2 ∈ M.fullCondLaws t p.1 := hp
    have := M.isProbabilityMeasure_condLaws hQ
    rw [← h]
    exact inferInstanceAs (IsProbabilityMeasure (Q.map _))
  · simp only [mem_ofPred_eq, mem_fullCondLaws_iff]
    refine ((M.isMeasurableAnalytic t).preimage (f := fun p : Ω × ProbabilityMeasure Ω ↦
      (p.1, (p.2 : Measure Ω).map (C.shift t))) ?_).inter
      (C.measurableSet_map_concat_map_shift_eq t).isMeasurableAnalytic
    exact measurable_fst.prodMk ((Measure.measurable_map _ (C.measurable_shift t)).comp
      (measurable_subtype_coe.comp measurable_snd))

/-- **The model of the literature is an instance.** A family of laws of shifted paths gives a family
of conditional laws in the sense of `ConditionalLaws`, with the same `𝒫`, for a concatenation and a
shift that satisfy the five rules of `Concatenation`. For continuous paths that start at zero see
`ConditionalLaws.allStartedPath`. -/
noncomputable def toConditionalLaws (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) :
    ConditionalLaws 𝓕 where
  laws := M.laws
  condLaws := M.fullCondLaws
  isProbabilityMeasure := M.isProbabilityMeasure
  apply_eq_one := by
    rintro t ω _ A ⟨Q, hQ, rfl⟩ hA hω
    have := M.isProbabilityMeasure_condLaws hQ
    dsimp only
    rw [Measure.map_apply (C.measurable_concat_right t ω) (𝓕.le t _ hA)]
    have : C.concat t ω ⁻¹' A = univ := eq_univ_of_forall fun ω' ↦ (C.concat_mem_iff hA ω ω').2 hω
    rw [this, measure_univ]
  condLaws_congr h := by
    rw [fullCondLaws, fullCondLaws, M.condLaws_congr h, C.concat_congr h]
  isMeasurableAnalytic := M.isMeasurableAnalytic_fullCondLaws
  condExpKernel_mem t P _ hP := by
    filter_upwards [M.condExpKernel_map_mem t hP,
      ae_condExpKernel_mem_measurableAtom (𝓕.le t) (h𝓕 t) P] with ω h1 h2
    exact M.mem_fullCondLaws_iff.2 ⟨h1, C.map_concat_map_shift h2⟩
  bind_mem t P κ hP hκ h := by
    have h' : ∀ᵐ ω ∂P, (κ ω).map (C.shift t) ∈ M.condLaws t ω ∧
        ((κ ω).map (C.shift t)).map (C.concat t ω) = κ ω :=
      h.mono fun ω hω ↦ M.mem_fullCondLaws_iff.1 hω
    have := M.bind_map_mem t (κ := fun ω ↦ (κ ω).map (C.shift t)) hP
      ((Measure.measurable_map _ (C.measurable_shift t)).comp hκ) (h'.mono fun ω hω ↦ hω.1)
    rwa [Measure.bind_congr_right (h'.mono fun ω hω ↦ hω.2)] at this

/-- The family of all probability laws, for any concatenation: at each time every law of the
shifted path is still possible. -/
def all (C : Concatenation 𝓕) : ShiftedLaws C where
  laws := {P | IsProbabilityMeasure P}
  condLaws _ _ := {Q | IsProbabilityMeasure Q}
  isProbabilityMeasure h := h
  isProbabilityMeasure_condLaws h := h
  condLaws_congr _ := rfl
  isMeasurableAnalytic t := by
    have h : {p : Ω × Measure Ω | IsProbabilityMeasure p.2} = {p | p.2 univ = 1} :=
      Set.ext fun p ↦ isProbabilityMeasure_iff
    exact h ▸ (measurableSet_eq_fun ((Measure.measurable_coe .univ).comp measurable_snd)
      measurable_const).isMeasurableAnalytic
  condExpKernel_map_mem t P _ _ := ae_of_all _ fun ω ↦
    inferInstanceAs (IsProbabilityMeasure ((condExpKernel P (𝓕 t) ω).map _))
  bind_map_mem t P κ (hP : IsProbabilityMeasure P) hκ h := by
    classical
    -- a Markov kernel that agrees with `κ` almost surely
    have hs : MeasurableSet {ω | κ ω univ = 1} :=
      (Measure.measurable_coe .univ).comp (hκ.mono (𝓕.le t) le_rfl) (measurableSet_singleton 1)
    let K : Kernel Ω Ω := ⟨fun ω ↦ if κ ω univ = 1 then κ ω else Measure.dirac ω,
      Measurable.ite hs (hκ.mono (𝓕.le t) le_rfl) Measure.measurable_dirac⟩
    have hK : IsMarkovKernel K := ⟨fun ω ↦ by
      change IsProbabilityMeasure (if κ ω univ = 1 then κ ω else Measure.dirac ω)
      split_ifs with h1
      · exact ⟨h1⟩
      · infer_instance⟩
    have hc : Measurable fun p : Ω × Ω ↦ C.concat t p.1 p.2 :=
      (C.measurable_concat t).mono (MeasurableSpace.prod_mono (𝓕.le t) le_rfl) le_rfl
    have h2 : (fun ω ↦ (κ ω).map (C.concat t ω)) =ᵐ[P]
        ((Kernel.id ×ₖ K).map fun p ↦ C.concat t p.1 p.2) := by
      filter_upwards [h] with ω hω
      have h3 : K ω = κ ω := ite_eq_left (isProbabilityMeasure_iff.1 hω)
      rw [Kernel.map_apply _ hc, Kernel.prod_apply, h3, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hc measurable_prodMk_left]
      rfl
    change IsProbabilityMeasure _
    rw [Measure.bind_congr_right h2]
    have := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ K) hc
    infer_instance

end ShiftedLaws

/-- All probability laws on the continuous paths that start at zero, with values in a Polish group.
At time `t` every law is still possible that is carried by the paths with the given past. -/
noncomputable def ConditionalLaws.allStartedPath (E : Type*) [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    ConditionalLaws (startedPathFiltration E) :=
  (ShiftedLaws.all .startedPath).toConditionalLaws countablyGenerated_startedPathFiltration

end MathFinLib
