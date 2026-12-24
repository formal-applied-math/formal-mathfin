/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.AeTrim
public import MathFinLib.Probability.Analysis.AnalyticSelection
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Condexp
import BrownianMotion.Choquet.MeasurableSection
import MathFinLib.Probability.Analysis.CondExpAgree
import MathFinLib.Probability.Analysis.SemianalyticIntegral

/-!
# Conditional laws carried by the atoms of a σ-algebra

Let `m` be a countably generated σ-algebra on a standard Borel space `Ω`, for example the events up
to a time `t`. On a space of paths, a statement about the past is a statement about the path stopped
at `t`. Without paths, the stopped path is replaced by the *atom* of `ω`: the points that belong to
the same events of `m`. The regular conditional law given `m` is carried by the atom. Conversely,
if each `κ ω` is carried by the atom of `ω`, then the mixture `P.bind κ` agrees with `P` on `m` and
has the conditional law `κ`. So conditioning and pasting of laws need no concatenation of paths.

## Main results

* `eq_of_mem_measurableAtom`: an `m`-measurable map is constant on atoms.
* `measurableSet_setOf_mem_measurableAtom`: the relation "same atom" is measurable.
* `ae_condExpKernel_mem_measurableAtom`: the regular conditional law given `m` is carried by the
  atom.
* `isMeasurableAnalytic_setOf_forall_apply_eq_one`: the pairs `(ω, Q)` for which `Q` is carried by
  the atom of `ω` form an analytic set.
* `isMeasurableAnalytic_of_saturated`: an analytic set that is a union of atoms is analytic for `m`.
* `exists_measurable_selection`: an `m`-measurable selection from such a set.
* `bind_apply_of_measurableSet`, `condExp_bind`: the mixture `P.bind κ` of laws `κ ω` that are
  carried by the atom of `ω` agrees with `P` on `m`, and `κ` is its conditional law given `m`.
* `setIntegral_eq_of_forall_measurableSet`: two laws that agree on `m` give the same integral to a
  function that is known to `m`.

## References

* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time
  Case*][BertsekasShreve1978], Chapter 7

## Tags

regular conditional probability, atom, analytic set, measurable selection, mixture of laws,
MSC 28A50, MSC 28B20, MSC 60A10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace MathFinLib

/-! ### A law and a smaller σ-algebra -/

section Trim

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω}

/-- A set that is measurable for the universal completion of a smaller σ-algebra `m` is, up to a
null set of any given probability measure, an event of `m`. -/
theorem exists_measurableSet_ae_eq_of_universalCompletion (hm : m ≤ mΩ) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet[@universalCompletion Ω m] A) :
    ∃ B, MeasurableSet[m] B ∧ A =ᵐ[P] B := by
  have := isProbabilityMeasure_trim hm P
  obtain ⟨B, hB, hAB⟩ := @nullMeasurableSet_of_universalCompletion Ω m (P.trim hm) _ A hA
  exact ⟨B, hB, ae_of_ae_trim hm hAB⟩

/-- A larger σ-algebra has more universally measurable sets. -/
theorem universalCompletion_mono (hm : m ≤ mΩ) :
    @universalCompletion Ω m ≤ @universalCompletion Ω mΩ :=
  @measurable_universalCompletion Ω Ω mΩ m id (measurable_id'' hm)

end Trim

/-! ### Two laws that agree on a smaller σ-algebra -/

section Agree

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {P P' : Measure Ω}
  (h : ∀ A, MeasurableSet[m] A → P' A = P A)

include h

theorem trim_eq_of_forall_measurableSet : P'.trim hm = P.trim hm := by
  refine @Measure.ext _ m _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, h A hA]

include hm

/-- Two laws that agree on `m` give the same integral to a function that is known to `m`. -/
theorem setIntegral_eq_of_forall_measurableSet {g : Ω → ℝ} (hg : StronglyMeasurable[m] g)
    {E : Set Ω} (hE : MeasurableSet[m] E) : ∫ ω in E, g ω ∂P' = ∫ ω in E, g ω ∂P := by
  rw [← integral_indicator (hm _ hE), ← integral_indicator (hm _ hE)]
  exact integral_eq_of_agree hm h (hg.indicator hE).measurable

theorem integrable_of_forall_measurableSet {g : Ω → ℝ} (hg : StronglyMeasurable[m] g)
    (hi : Integrable g P') : Integrable g P := by
  refine integrable_of_integrable_trim hm ?_
  rw [← trim_eq_of_forall_measurableSet hm h]
  exact hi.trim hm hg

omit hm in
theorem ae_of_forall_measurableSet {A : Set Ω} (hA : MeasurableSet[m] A) (hi : ∀ᵐ ω ∂P', ω ∈ A) :
    ∀ᵐ ω ∂P, ω ∈ A := by
  rw [ae_iff] at hi ⊢
  exact (h _ hA.compl).symm.trans hi

end Agree

section AgreeOn

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {P P' : Measure Ω} {B : Set Ω}
  (hB : MeasurableSet[m] B) (h : ∀ A, MeasurableSet[m] A → A ⊆ B → P' A = P A)

include hm hB h

/-- If two laws agree on the events of `m` inside `B`, they give the same integral over `B` to a
nonnegative function that is known to `m`. -/
theorem setLIntegral_eq_of_forall_subset {g : Ω → ℝ≥0∞} (hg : Measurable[m] g) :
    ∫⁻ ω in B, g ω ∂P' = ∫⁻ ω in B, g ω ∂P := by
  have htrim : (P'.restrict B).trim hm = (P.restrict B).trim hm := by
    refine @Measure.ext _ m _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, Measure.restrict_apply (hm _ hA),
      Measure.restrict_apply (hm _ hA), h _ (hA.inter hB) inter_subset_right]
  rw [← lintegral_trim hm hg, htrim, lintegral_trim hm hg]

/-- If two laws agree on the events of `m` inside `B`, a property that holds almost surely under the
one holds almost surely on `B` under the other. The property has to be known to the universal
completion of `m`. -/
theorem ae_imp_of_universalCompletion [IsProbabilityMeasure P] {S : Set Ω}
    (hS : MeasurableSet[@universalCompletion Ω m] S) (hi : ∀ᵐ ω ∂P', ω ∈ S) :
    ∀ᵐ ω ∂P, ω ∈ B → ω ∈ S := by
  have := isProbabilityMeasure_trim hm P
  obtain ⟨D, hDS, hD, hDe⟩ := @NullMeasurableSet.exists_measurable_subset_ae_eq Ω m (P.trim hm) Sᶜ
    (@nullMeasurableSet_of_universalCompletion Ω m (P.trim hm) _ S hS).compl
  have h1 : P' D = 0 := measure_mono_null hDS (ae_iff.1 hi)
  have h2 : P (D ∩ B) = 0 := by
    rw [← h _ (hD.inter hB) inter_subset_right]
    exact measure_mono_null inter_subset_left h1
  filter_upwards [ae_of_ae_trim hm hDe.mem_iff, measure_eq_zero_iff_ae_notMem.1 h2] with ω h3 h4 hω
  by_contra hS
  exact h4 ⟨h3.2 hS, hω⟩

end AgreeOn

/-! ### Atoms -/

section Atom

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A map into a space whose σ-algebra separates points is constant on atoms. -/
theorem eq_of_mem_measurableAtom {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.SeparatesPoints E] {f : Ω → E} (hf : Measurable f) {ω ω' : Ω}
    (h : ω' ∈ measurableAtom ω) : f ω = f ω' :=
  MeasurableSpace.separatesPoints_def fun _ hs hω ↦ mem_of_mem_measurableAtom h (hf hs) hω

/-- The points of an atom belong to the same events. -/
theorem mem_iff_of_mem_measurableAtom {ω ω' : Ω} (h : ω' ∈ measurableAtom ω) {A : Set Ω}
    (hA : MeasurableSet A) : ω ∈ A ↔ ω' ∈ A :=
  ⟨mem_of_mem_measurableAtom h hA,
    fun h' ↦ by_contra fun hω ↦ mem_of_mem_measurableAtom h hA.compl hω h'⟩

/-- If two points belong to the same generators, they are in the same atom. -/
theorem mem_measurableAtom_of_generateFrom {b : Set (Set Ω)}
    (hb : m = MeasurableSpace.generateFrom b) {ω ω' : Ω} (h : ∀ B ∈ b, ω ∈ B ↔ ω' ∈ B) :
    ω' ∈ measurableAtom ω := by
  subst hb
  have key {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.generateFrom b] A) :
      ω ∈ A ↔ ω' ∈ A := by
    induction A, hA using MeasurableSpace.generateFrom_induction with
    | hC t ht _ => exact h t ht
    | empty => simp
    | compl t _ ih => simp [ih]
    | iUnion s _ ih => simp [ih]
  exact mem_iInter₂.2 fun A hω ↦ mem_iInter.2 fun hA ↦ (key hA).1 hω

/-- For a countably generated σ-algebra `m`, the relation "same atom" is a measurable set of
pairs. -/
theorem measurableSet_setOf_mem_measurableAtom (hgen : @MeasurableSpace.CountablyGenerated Ω m) :
    MeasurableSet[m.prod m] {p : Ω × Ω | p.2 ∈ measurableAtom p.1} := by
  obtain ⟨b, hb, hbm⟩ := hgen.isCountablyGenerated
  have hbm' {B : Set Ω} (hB : B ∈ b) : MeasurableSet[m] B :=
    hbm ▸ MeasurableSpace.measurableSet_generateFrom hB
  have : {p : Ω × Ω | p.2 ∈ measurableAtom p.1} = ⋂ B ∈ b, (B ×ˢ B ∪ Bᶜ ×ˢ Bᶜ) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_prod, mem_compl_iff,
      ← iff_iff_and_or_not_and_not]
    exact ⟨fun h B hB ↦ mem_iff_of_mem_measurableAtom h (hbm' hB),
      mem_measurableAtom_of_generateFrom hbm⟩
  rw [this]
  exact @MeasurableSet.biInter _ _ (_) _ _ hb fun B hB ↦ @MeasurableSet.union _ (_) _ _
    (@MeasurableSet.prod _ _ m m _ _ (hbm' hB) (hbm' hB))
    (@MeasurableSet.prod _ _ m m _ _ (hbm' hB).compl (hbm' hB).compl)

end Atom

section Relation

variable {X Ω Z : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Z]

/-- The image of an analytic set under a measurable relation is analytic. -/
theorem isMeasurableAnalytic_setOf_exists_mem [StandardBorelSpace Ω] {R : Set (X × Ω)}
    (hR : MeasurableSet R) {A : Set (Ω × Z)} (hA : IsMeasurableAnalytic A) :
    IsMeasurableAnalytic {p : X × Z | ∃ ω, (p.1, ω) ∈ R ∧ (ω, p.2) ∈ A} := by
  have h1 : IsMeasurableAnalytic {q : (X × Z) × Ω | (q.1.1, q.2) ∈ R} :=
    (hR.preimage (by fun_prop : Measurable fun q : (X × Z) × Ω ↦ (q.1.1, q.2))).isMeasurableAnalytic
  have h2 : IsMeasurableAnalytic {q : (X × Z) × Ω | (q.2, q.1.2) ∈ A} :=
    hA.preimage (by fun_prop : Measurable fun q : (X × Z) × Ω ↦ (q.2, q.1.2))
  exact (h1.inter h2).setOf_exists

/-- A set of pairs `(x, Q)`, where `Q` is a probability measure, is analytic if it is analytic as a
set of pairs with `Q` in the space `ProbabilityMeasure Ω`, which is standard Borel. -/
theorem isMeasurableAnalytic_of_probabilityMeasure {A : Set (X × Measure Ω)}
    (hA : ∀ p ∈ A, IsProbabilityMeasure p.2)
    (h : IsMeasurableAnalytic {p : X × ProbabilityMeasure Ω | (p.1, (p.2 : Measure Ω)) ∈ A}) :
    IsMeasurableAnalytic A := by
  obtain ⟨B, hB, hAB⟩ := h.exists_measurableSet
  let F : (X × ProbabilityMeasure Ω) × ℝ → (X × Measure Ω) × ℝ :=
    Prod.map (Prod.map id Subtype.val) id
  have hF : MeasurableEmbedding F :=
    (MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe
      ProbabilityMeasure.measurableSet_isProbabilityMeasure)).prodMap .id
  have hB' (x : X) (Q : ProbabilityMeasure Ω) : (x, (Q : Measure Ω)) ∈ A ↔ ∃ u, ((x, Q), u) ∈ B :=
    Set.ext_iff.1 hAB (x, Q)
  have : A = {p | ∃ u, (p, u) ∈ F '' B} := by
    ext ⟨x, Q⟩
    constructor
    · intro hQ
      obtain ⟨u, hu⟩ := (hB' x ⟨Q, hA _ hQ⟩).1 hQ
      exact ⟨u, _, hu, rfl⟩
    · rintro ⟨u, ⟨⟨x', Q'⟩, u'⟩, hu, h'⟩
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x' = x ∧ (Q' : Measure Ω) = Q) ∧ u' = u :=
        ⟨Prod.ext_iff.1 (Prod.ext_iff.1 h').1, (Prod.ext_iff.1 h').2⟩
      exact (hB' x' Q').2 ⟨u', hu⟩
  rw [this]
  exact .of_exists (hF.measurableSet_image.2 hB)

end Relation

section Past

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- **The regular conditional law given a countably generated σ-algebra is carried by the atom.** -/
theorem ae_condExpKernel_mem_measurableAtom [StandardBorelSpace Ω] (hm : m ≤ mΩ)
    (hgen : @MeasurableSpace.CountablyGenerated Ω m) (P : Measure Ω) [IsFiniteMeasure P] :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂condExpKernel P m ω, ω' ∈ @measurableAtom Ω m ω := by
  obtain ⟨b, hb, hbm⟩ := hgen.isCountablyGenerated
  have key : ∀ᵐ ω ∂P, ∀ B ∈ b, ∀ᵐ ω' ∂condExpKernel P m ω, ω ∈ B ↔ ω' ∈ B := by
    refine (ae_ball_iff hb).2 fun B hB ↦ ?_
    have hBm : MeasurableSet[m] B := hbm ▸ MeasurableSpace.measurableSet_generateFrom hB
    have h1 := condExpKernel_ae_eq_condExp hm (μ := P) (hm _ hBm)
    have h2 := condExpKernel_ae_eq_condExp hm (μ := P) (hm _ hBm.compl)
    rw [condExp_of_stronglyMeasurable hm
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hBm)
      ((integrable_const _).indicator (hm _ hBm))] at h1
    rw [condExp_of_stronglyMeasurable hm
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hBm.compl)
      ((integrable_const _).indicator (hm _ hBm.compl))] at h2
    filter_upwards [h1, h2] with ω h1 h2
    by_cases hω : ω ∈ B
    · rw [indicator_of_notMem (by simpa using hω), measureReal_eq_zero_iff] at h2
      exact (measure_eq_zero_iff_ae_notMem.1 h2).mono fun ω' h' ↦ by simpa [hω] using h'
    · rw [indicator_of_notMem hω, measureReal_eq_zero_iff] at h1
      exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun ω' h' ↦ by simpa [hω] using h'
  filter_upwards [key] with ω hω
  filter_upwards [(ae_ball_iff hb).2 hω] with ω' h
  exact mem_measurableAtom_of_generateFrom hbm h

/-- A probability measure gives mass one to each event of `m` that contains `ω` if and only if it is
carried by the atom of `ω`. -/
theorem forall_apply_eq_one_iff (hm : m ≤ mΩ) (hgen : @MeasurableSpace.CountablyGenerated Ω m)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {ω : Ω} :
    (∀ A, MeasurableSet[m] A → ω ∈ A → Q A = 1) ↔
      ∀ᵐ ω' ∂Q, ω' ∈ @measurableAtom Ω m ω := by
  constructor
  · intro h
    obtain ⟨b, hb, hbm⟩ := hgen.isCountablyGenerated
    have hbm' {B : Set Ω} (hB : B ∈ b) : MeasurableSet[m] B :=
      hbm ▸ MeasurableSpace.measurableSet_generateFrom hB
    have key {B : Set Ω} (hB : MeasurableSet[m] B) (hω : ω ∈ B) : ∀ᵐ ω' ∂Q, ω' ∈ B :=
      (prob_compl_eq_zero_iff (hm _ hB)).2 (h B hB hω)
    have h1 : ∀ᵐ ω' ∂Q, ∀ B ∈ b, (ω ∈ B ↔ ω' ∈ B) := by
      refine (ae_ball_iff hb).2 fun B hB ↦ ?_
      by_cases hω : ω ∈ B
      · exact (key (hbm' hB) hω).mono fun ω' h' ↦ iff_of_true hω h'
      · exact (key (hbm' hB).compl hω).mono fun ω' h' ↦ iff_of_false hω h'
    exact h1.mono fun ω' h' ↦ mem_measurableAtom_of_generateFrom hbm h'
  · intro h A hA hω
    rw [← prob_compl_eq_zero_iff (hm _ hA)]
    exact h.mono fun ω' h' ↦ (mem_iff_of_mem_measurableAtom (m := m) h' hA).1 hω

/-- The pairs `(ω, Q)` for which the law `Q` is carried by the atom of `ω` form an analytic set. -/
theorem isMeasurableAnalytic_setOf_forall_apply_eq_one (hm : m ≤ mΩ)
    (hgen : @MeasurableSpace.CountablyGenerated Ω m) :
    IsMeasurableAnalytic
      {p : Ω × Measure Ω | ∀ A, MeasurableSet[m] A → p.1 ∈ A → p.2 A = 1} := by
  refine isMeasurableAnalytic_of_probabilityMeasure (fun p hp ↦ ⟨hp univ .univ (mem_univ _)⟩) ?_
  convert ((MeasurableSpace.prod_mono hm hm) _
    (measurableSet_setOf_mem_measurableAtom hgen)).setOf_ae_mem.isMeasurableAnalytic using 1
  ext p
  exact forall_apply_eq_one_iff hm hgen

/-- An analytic subset of `Ω × Z` that is saturated for the atoms of `m` is analytic for the product
of `m` with the σ-algebra of `Z`. On a path space this is the statement that the set depends on the
path only through the path stopped at `t`. -/
theorem isMeasurableAnalytic_of_saturated [StandardBorelSpace Ω] {Z : Type*} [MeasurableSpace Z]
    (hm : m ≤ mΩ) (hgen : @MeasurableSpace.CountablyGenerated Ω m) {A : Set (Ω × Z)}
    (hA : @IsMeasurableAnalytic (Ω × Z) (mΩ.prod inferInstance) A)
    (hsat : ∀ ω ω' z, ω' ∈ @measurableAtom Ω m ω → (ω, z) ∈ A → (ω', z) ∈ A) :
    @IsMeasurableAnalytic (Ω × Z) (m.prod inferInstance) A := by
  have hR := MeasurableSpace.prod_mono (le_refl m) hm _
    (measurableSet_setOf_mem_measurableAtom hgen)
  have h := @isMeasurableAnalytic_setOf_exists_mem Ω Ω Z m mΩ _ _ _ hR _ hA
  convert h using 1
  ext p
  have hself : p.1 ∈ @measurableAtom Ω m p.1 := @mem_measurableAtom_self Ω m p.1
  exact ⟨fun hp ↦ ⟨p.1, hself, hp⟩, fun ⟨ω, hω, hp⟩ ↦
    hsat ω p.1 p.2 (@measurableAtom_eq_of_mem Ω m _ _ hω ▸ hself) hp⟩

/-- A selection from an analytic set that is saturated for the atoms of `m`. It is measurable for
`m`, not only for the universal completion, because it need only be right almost surely. -/
theorem exists_measurable_selection [StandardBorelSpace Ω] {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] (hm : m ≤ mΩ)
    (hgen : @MeasurableSpace.CountablyGenerated Ω m) {A : Set (Ω × Z)}
    (hA : @IsMeasurableAnalytic (Ω × Z) (mΩ.prod inferInstance) A)
    (hsat : ∀ ω ω' z, ω' ∈ @measurableAtom Ω m ω → (ω, z) ∈ A → (ω', z) ∈ A)
    (P : Measure Ω) [IsProbabilityMeasure P] (h : ∀ᵐ ω ∂P, ∃ z, (ω, z) ∈ A) :
    ∃ φ : Ω → Z, Measurable[m] φ ∧ ∀ᵐ ω ∂P, (ω, φ ω) ∈ A := by
  have hA' := isMeasurableAnalytic_of_saturated hm hgen hA hsat
  obtain ⟨φ, S, hφ, -, hS, h'⟩ :=
    @IsMeasurableAnalytic.exists_measurable_section_right Ω m Z _ _ _ A hA' (P.trim hm)
      inferInstance
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h, ae_of_ae_trim hm h'.mem_iff] with ω ⟨z, hz⟩ hω
  exact hS ω (hω.2 ⟨(ω, z), hz, rfl⟩)

/-! ### Mixtures of laws carried by atoms -/

variable (hm : m ≤ mΩ) {P : Measure Ω} {κ : Ω → Measure Ω} (hκ : Measurable[m] κ)
  (hκ1 : ∀ᵐ ω ∂P, ∀ A, MeasurableSet[m] A → ω ∈ A → κ ω A = 1)

include hm hκ hκ1

/-- The mixture agrees with `P` on `m`. -/
theorem bind_apply_of_measurableSet {A : Set Ω} (hA : MeasurableSet[m] A) : P.bind κ A = P A := by
  rw [Measure.bind_apply (hm _ hA) (hκ.mono hm le_rfl).aemeasurable,
    ← lintegral_indicator_one (hm _ hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ1] with ω hω
  by_cases h : ω ∈ A
  · simp [h, hω A hA h]
  · have h1 : IsProbabilityMeasure (κ ω) := ⟨hω univ MeasurableSet.univ (mem_univ ω)⟩
    rw [indicator_of_notMem h, ← prob_compl_eq_one_iff (hm _ hA)]
    exact hω Aᶜ hA.compl h

/-- **The kernel is the conditional law of the mixture.** -/
theorem condExp_bind [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f (P.bind κ)) :
    (P.bind κ)[f | m] =ᵐ[P.bind κ] fun ω ↦ ∫ ω', f ω' ∂κ ω := by
  have hκ' : AEMeasurable κ P := (hκ.mono hm le_rfl).aemeasurable
  have hbind {A : Set Ω} (hA : MeasurableSet[m] A) : P.bind κ A = P A :=
    bind_apply_of_measurableSet hm hκ hκ1 hA
  have hν : IsProbabilityMeasure (P.bind κ) := ⟨by rw [hbind .univ, measure_univ]⟩
  have htrim : (P.bind κ).trim hm = P.trim hm := by
    refine @Measure.ext _ m _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, hbind hA]
  have hae {A : Set Ω} (hA : MeasurableSet[m] A) (h : ∀ᵐ ω ∂P, ω ∈ A) :
    ∀ᵐ ω ∂P.bind κ, ω ∈ A := by
    rw [ae_iff] at h ⊢
    exact (hbind hA.compl).trans h
  -- replace `κ` by a Markov kernel
  classical
  let S : Set Ω := {ω | κ ω univ = 1}
  have hS : MeasurableSet[m] S :=
    ((Measure.measurable_coe .univ).comp hκ) (measurableSet_singleton 1)
  have hSP : ∀ᵐ ω ∂P, ω ∈ S := hκ1.mono fun ω h ↦ h univ .univ (mem_univ ω)
  let η : Ω → Measure Ω := S.piecewise κ fun _ ↦ P
  have hη : Measurable[m] η :=
    @Measurable.piecewise _ _ _ _ _ m _ _ hS hκ (@measurable_const _ _ _ m _)
  have hηκ {ω : Ω} (hω : ω ∈ S) : η ω = κ ω := piecewise_eq_of_mem _ _ _ hω
  have hη1 (ω : Ω) : IsProbabilityMeasure (η ω) := by
    by_cases h : ω ∈ S
    · exact ⟨by rw [hηκ h]; exact h⟩
    · rw [show η ω = P from piecewise_eq_of_notMem _ _ _ h]
      infer_instance
  let K : Kernel Ω Ω := ⟨η, hη.mono hm le_rfl⟩
  have hK : IsMarkovKernel K := ⟨hη1⟩
  let Km : @Kernel Ω Ω m mΩ := @Kernel.mk Ω Ω m mΩ η hη
  have hbK : P.bind κ = K ∘ₘ P := Measure.bind_congr_right (hSP.mono fun ω h ↦ (hηκ h).symm)
  -- a strongly measurable version of `f`
  obtain ⟨f₀, hf₀m, hf₀⟩ := hf.1
  have hf₀i : Integrable f₀ (P.bind κ) := hf.congr hf₀
  have hg : StronglyMeasurable[m] fun ω ↦ ∫ y, f₀ y ∂η ω :=
    @StronglyMeasurable.integral_kernel Ω Ω m mΩ Km ℝ _ _ f₀ hf₀m
  have hcong : (fun ω ↦ ∫ y, f₀ y ∂η ω) =ᵐ[P.bind κ] fun ω ↦ ∫ y, f y ∂κ ω := by
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hf₀)
    have h1 : ∀ᵐ ω ∂P, ω ∈ {ω | κ ω N = 0} := by
      rw [Measure.bind_apply hNm hκ'] at hN0
      exact (lintegral_eq_zero_iff' ((Measure.measurable_coe hNm).comp_aemeasurable hκ')).1 hN0
    have h2 := hae (((Measure.measurable_coe hNm).comp hκ) (measurableSet_singleton 0)) h1
    filter_upwards [h2, hae hS hSP] with ω h2 hω
    rw [hηκ hω]
    refine integral_congr_ae ?_
    have h3 : κ ω N = 0 := h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with y hy
    by_contra h
    exact hy (hN fun h' ↦ h h'.symm)
  have hbK' : P.bind κ = (K ∘ₖ Kernel.const Unit P) () := by
    rw [hbK, Measure.comp_eq_comp_const_apply]
  have hint : Integrable (fun ω ↦ ∫ y, f₀ y ∂η ω) P := by
    simpa using (hbK' ▸ hf₀i).integral_comp
  have hcomp {h : Ω → ℝ} (hh : Integrable h (P.bind κ)) :
      ∫ ω, h ω ∂P.bind κ = ∫ ω, ∫ y, h y ∂η ω ∂P := by
    rw [hbK', Kernel.integral_comp (by rwa [← hbK'])]
    simp [K]
  have hset {A : Set Ω} (hA : MeasurableSet[m] A) {h : Ω → ℝ} (hh : StronglyMeasurable[m] h) :
      ∫ ω in A, h ω ∂P.bind κ = ∫ ω in A, h ω ∂P := by
    rw [← integral_indicator (hm _ hA), ← integral_indicator (hm _ hA),
      integral_trim hm (hh.indicator hA), htrim, ← integral_trim hm (hh.indicator hA)]
  refine (condExp_congr_ae hf₀).trans (.trans ?_ hcong)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf₀i (fun A hA _ ↦ ?_) (fun A hA _ ↦ ?_)
    hg.aestronglyMeasurable).symm
  · refine Integrable.integrableOn ?_
    refine integrable_of_integrable_trim hm ?_
    rw [htrim]
    exact hint.trim hm hg
  · rw [hset hA hg, ← integral_indicator (hm _ hA), ← integral_indicator (hm _ hA),
      hcomp (hf₀i.indicator (hm _ hA))]
    refine integral_congr_ae ?_
    filter_upwards [hκ1, hSP] with ω h1 hω
    have h1' := hη1 ω
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h, hηκ hω]
      rw [hηκ hω] at h1'
      refine integral_congr_ae ?_
      filter_upwards [(prob_compl_eq_zero_iff (hm _ hA)).2 (h1 A hA h)
        |> measure_eq_zero_iff_ae_notMem.1] with y hy
      rw [indicator_of_mem (by simpa using hy)]
    · rw [indicator_of_notMem h, hηκ hω]
      rw [hηκ hω] at h1'
      refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards [(prob_compl_eq_zero_iff (hm _ hA.compl)).2 (h1 Aᶜ hA.compl h)
        |> measure_eq_zero_iff_ae_notMem.1] with y hy
      simp [indicator_of_notMem (by simpa using hy)]

/-- An event of `m` that is almost sure under `P` is almost sure under the mixture. -/
theorem ae_bind_mem_of_ae_mem {A : Set Ω} (hA : MeasurableSet[m] A) (h : ∀ᵐ ω ∂P, ω ∈ A) :
    ∀ᵐ ω ∂P.bind κ, ω ∈ A := by
  rw [ae_iff] at h ⊢
  exact (bind_apply_of_measurableSet hm hκ hκ1 hA.compl).trans h

/-- Under the mixture too, almost every `κ ω` is carried by the atom of `ω`. -/
theorem ae_bind_mem_measurableAtom (hgen : @MeasurableSpace.CountablyGenerated Ω m) :
    ∀ᵐ ω ∂P.bind κ, ∀ᵐ ω' ∂κ ω, ω' ∈ @measurableAtom Ω m ω := by
  obtain ⟨b, hb, hbm⟩ := hgen.isCountablyGenerated
  have hbm' {B : Set Ω} (hB : B ∈ b) : MeasurableSet[m] B :=
    hbm ▸ MeasurableSpace.measurableSet_generateFrom hB
  have key {B : Set Ω} (hB : MeasurableSet[m] B) :
      ∀ᵐ ω ∂P.bind κ, ω ∈ B → ∀ᵐ ω' ∂κ ω, ω' ∈ B := by
    have hS : MeasurableSet[m] (Bᶜ ∪ {ω | κ ω Bᶜ = 0}) :=
      hB.compl.union (((Measure.measurable_coe (hm _ hB.compl)).comp hκ)
        (measurableSet_singleton 0))
    have := ae_bind_mem_of_ae_mem hm hκ hκ1 hS <| hκ1.mono fun ω h ↦ by
      by_cases hω : ω ∈ B
      · have h1 : IsProbabilityMeasure (κ ω) := ⟨h univ .univ (mem_univ ω)⟩
        exact Or.inr ((prob_compl_eq_zero_iff (hm _ hB)).2 (h B hB hω))
      · exact Or.inl hω
    exact this.mono fun ω h hω ↦ h.resolve_left fun h' ↦ h' hω
  have h1 : ∀ᵐ ω ∂P.bind κ, ∀ B ∈ b, (ω ∈ B → ∀ᵐ ω' ∂κ ω, ω' ∈ B) ∧
      (ω ∈ Bᶜ → ∀ᵐ ω' ∂κ ω, ω' ∈ Bᶜ) :=
    (ae_ball_iff hb).2 fun B hB ↦ (key (hbm' hB)).and (key (hbm' hB).compl)
  filter_upwards [h1] with ω hω
  have h2 : ∀ᵐ ω' ∂κ ω, ∀ B ∈ b, (ω ∈ B ↔ ω' ∈ B) := by
    refine (ae_ball_iff hb).2 fun B hB ↦ ?_
    by_cases h : ω ∈ B
    · exact ((hω B hB).1 h).mono fun ω' h' ↦ iff_of_true h h'
    · exact ((hω B hB).2 h).mono fun ω' h' ↦ iff_of_false h h'
  exact h2.mono fun ω' h' ↦ mem_measurableAtom_of_generateFrom hbm h'

end Past

/-! ### The regular conditional law on events -/

/-- The defining property of the regular conditional law, for sets. -/
theorem setLIntegral_condExpKernel {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm : m ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet[m] E) :
    ∫⁻ ω in E, condExpKernel P m ω A ∂P = P (E ∩ A) := by
  have hd : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    @Measurable.prodMk Ω mΩ Ω Ω m mΩ id id (measurable_id'' hm) measurable_id
  have h1 := congrArg (fun μ : @Measure (Ω × Ω) (m.prod mΩ) ↦ μ (E ×ˢ A))
    (compProd_trim_condExpKernel (μ := P) hm)
  rw [@Measure.compProd_apply_prod Ω Ω m mΩ (P.trim hm) (condExpKernel P m) _ _ E A hE hA,
    @Measure.map_apply Ω (Ω × Ω) mΩ (m.prod mΩ) P _ hd _
      (@MeasurableSet.prod Ω Ω m mΩ E A hE hA)] at h1
  rw [restrict_trim hm P hE, lintegral_trim hm (measurable_condExpKernel hA)] at h1
  exact h1

end MathFinLib
