/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.UniversalCompletion
public import BrownianMotion.Choquet.AnalyticSet
import MathFinLib.Probability.Analysis.UniversallyMeasurable
import BrownianMotion.Choquet.AnalyticSetPolish
import BrownianMotion.Choquet.Capacity

/-!
# Analytic sets and the Jankov–von Neumann selection theorem

A subset of a measurable space `X` is *measurably analytic* if it is the projection of a measurable
subset of `X × ℝ` (`MeasureTheory.IsMeasurableAnalytic`, from the BrownianMotion package). The
definition needs no topology. In a Polish space it gives the analytic sets of Mathlib, the
continuous images of `ℕ → ℕ`, and any standard Borel space can take the place of `ℝ`.

This file collects the operations that preserve analytic sets and proves the selection theorem: an
analytic subset `A` of `X × Y` contains the graph of a universally measurable map over its
projection to `X`. Only `Y` has to be a standard Borel space. In applications `X` often carries a
σ-algebra of a filtration, which need not separate points.

The section theorem of the BrownianMotion package
(`IsMeasurableAnalytic.exists_measurable_section_right`) gives, for each law on `X`, a measurable
selection outside a null set. Here one map serves all laws at once. The proof reduces the theorem to
`exists_universallyMeasurable_section`, the case of a measurable map between standard Borel spaces.

* A measurable subset of `X × K` is the preimage of a measurable subset of `ℝ × K` under
  `(x, k) ↦ (h x, k)` for one measurable `h : X → ℝ`. So `X` can be replaced by `ℝ`.
* The set `A` is the projection of a measurable `C ⊆ ℝ × (Y × ℝ)`. The first coordinate, as a map
  from `C` to `ℝ`, has a universally measurable right inverse on its range. The `Y`-coordinate of
  this right inverse is the selection.

## Main results

* `IsMeasurableAnalytic.exists_selection`: the Jankov–von Neumann selection theorem. The version
  for the analytic sets of Mathlib is `AnalyticSet.exists_selection`.
* `IsMeasurableAnalytic.iUnion`, `iInter`, `preimage`, `setOf_exists`, `image`: closure properties.
* `isMeasurableAnalytic_iff_analyticSet`: agreement with the analytic sets of Mathlib.
* `MeasurableSet.exists_eq_preimage_prodMap`: the reduction to a real parameter.
* `measurable_universalCompletion_iff`, `measurable_universalCompletion_of_measurable`: universally
  measurable maps are the maps that are almost everywhere measurable for every law, and they can be
  composed.

## References

* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time
  Case*][BertsekasShreve1978], Proposition 7.49
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995], Theorem 18.1

## Tags

analytic set, universally measurable set, measurable selection, Jankov–von Neumann theorem,
MSC 28B20, MSC 49L20
-/

@[expose] public section

open Set MathFinLib

namespace MeasureTheory

variable {X X' Y K : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  [MeasurableSpace K]

/-! ### Operations on analytic sets -/

namespace IsMeasurableAnalytic

variable {s t : Set X}

/-- A set that is a projection along some standard Borel space is analytic. -/
theorem of_exists [StandardBorelSpace K] {B : Set (X × K)} (hB : MeasurableSet B) :
    IsMeasurableAnalytic {x | ∃ k, (x, k) ∈ B} :=
  IsMeasurableAnalyticFor.isMeasurableAnalytic (𝓚 := K) ⟨B, hB, by ext; simp⟩

theorem exists_measurableSet (hs : IsMeasurableAnalytic s) :
    ∃ B : Set (X × ℝ), MeasurableSet B ∧ s = {x | ∃ k, (x, k) ∈ B} := by
  obtain ⟨B, hB, rfl⟩ := hs
  exact ⟨B, hB, by ext; simp⟩

/-- A countable union of analytic sets is analytic. -/
theorem iUnion {ι : Sort*} [Countable ι] {s : ι → Set X} (hs : ∀ i, IsMeasurableAnalytic (s i)) :
    IsMeasurableAnalytic (⋃ i, s i) := by
  choose B hB h using fun i ↦ (hs i).exists_measurableSet
  convert of_exists (MeasurableSet.iUnion hB) using 1
  ext x
  simp only [h, mem_iUnion, mem_ofPred_eq]
  exact exists_comm

/-- A countable intersection of analytic sets is analytic. -/
theorem iInter {ι : Sort*} [Countable ι] {s : ι → Set X} (hs : ∀ i, IsMeasurableAnalytic (s i)) :
    IsMeasurableAnalytic (⋂ i, s i) := by
  rw [← iInter_plift_down]
  choose B hB h using fun i : PLift ι ↦ (hs i.down).exists_measurableSet
  have hB' : MeasurableSet {p : X × (PLift ι → ℝ) | ∀ i, (p.1, p.2 i) ∈ B i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ hB i |>.preimage (by fun_prop)
  convert of_exists hB' using 1
  ext x
  simp only [h, mem_iInter, mem_ofPred_eq]
  exact Classical.skolem

theorem union (hs : IsMeasurableAnalytic s) (ht : IsMeasurableAnalytic t) :
    IsMeasurableAnalytic (s ∪ t) := by
  rw [union_eq_iUnion]
  exact iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

theorem inter (hs : IsMeasurableAnalytic s) (ht : IsMeasurableAnalytic t) :
    IsMeasurableAnalytic (s ∩ t) := by
  rw [inter_eq_iInter]
  exact iInter (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- The preimage of an analytic set under a measurable map is analytic. -/
theorem preimage (hs : IsMeasurableAnalytic s) {f : X' → X} (hf : Measurable f) :
    IsMeasurableAnalytic (f ⁻¹' s) := by
  obtain ⟨B, hB, rfl⟩ := hs.exists_measurableSet
  exact of_exists (B := Prod.map f id ⁻¹' B) (hB.preimage (by fun_prop))

/-- The projection of an analytic set along a standard Borel space is analytic. -/
theorem setOf_exists [StandardBorelSpace Y] {A : Set (X × Y)} (hA : IsMeasurableAnalytic A) :
    IsMeasurableAnalytic {x | ∃ y, (x, y) ∈ A} := by
  obtain ⟨B, hB, rfl⟩ := hA.exists_measurableSet
  convert of_exists (B := {p : X × (Y × ℝ) | ((p.1, p.2.1), p.2.2) ∈ B})
    (hB.preimage (by fun_prop)) using 1
  ext x
  simp

/-- A measurable image of an analytic set in a standard Borel space is analytic. -/
theorem image [StandardBorelSpace X] [MeasurableEq Y] (hs : IsMeasurableAnalytic s) {f : X → Y}
    (hf : Measurable f) : IsMeasurableAnalytic (f '' s) := by
  have h1 : MeasurableSet {p : Y × X | f p.2 = p.1} :=
    measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
  convert (h1.isMeasurableAnalytic.inter (hs.preimage measurable_snd)).setOf_exists using 1
  ext y
  simp [and_comm]

/-- An analytic set is universally measurable. -/
theorem measurableSet_universalCompletion (hs : IsMeasurableAnalytic s) :
    MeasurableSet[universalCompletion X] s :=
  measurableSet_familyCompletion.2 fun P (_ : IsProbabilityMeasure P) ↦ hs.nullMeasurableSet P

end IsMeasurableAnalytic

/-- In a Polish space the measurably analytic sets are the analytic sets of Mathlib. -/
theorem isMeasurableAnalytic_iff_analyticSet [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    {s : Set X} : IsMeasurableAnalytic s ↔ AnalyticSet s := by
  refine ⟨?_, fun hs ↦ ?_⟩
  · rintro ⟨B, hB, rfl⟩
    exact hB.analyticSet_image measurable_fst
  · rcases analyticSet_iff.1 hs with rfl | ⟨f, hf, rfl⟩
    · exact MeasurableSet.empty.isMeasurableAnalytic
    · exact IsMeasurableAnalytic.of_exists (B := {p : X × (ℕ → ℕ) | f p.2 = p.1})
        (measurableSet_eq_fun (hf.measurable.comp measurable_snd) measurable_fst)

/-! ### Reduction to a real parameter -/

/-- A measurable set of a product `X × K` depends on the first coordinate only through one
measurable real function. So a statement about `X × K` for an arbitrary measurable space `X`
follows from the statement for `ℝ × K`. -/
theorem _root_.MeasurableSet.exists_eq_preimage_prodMap {B : Set (X × K)} (hB : MeasurableSet B) :
    ∃ (h : X → ℝ) (C : Set (ℝ × K)), Measurable h ∧ MeasurableSet C ∧
      B = Prod.map h id ⁻¹' C := by
  classical
  rw [← generateFrom_prod] at hB
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC B hB =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hB
    refine ⟨s.indicator 1, {1} ×ˢ t, measurable_one.indicator hs,
      (measurableSet_singleton 1).prod ht, ?_⟩
    ext ⟨x, k⟩
    by_cases hx : x ∈ s <;> simp [hx]
  | empty => exact ⟨0, ∅, measurable_zero, .empty, by simp⟩
  | compl B _ ih =>
    obtain ⟨h, C, hh, hC, rfl⟩ := ih
    exact ⟨h, Cᶜ, hh, hC.compl, rfl⟩
  | iUnion B _ ih =>
    choose h C hh hC hB using ih
    let e := embeddingReal (ℕ → ℝ)
    have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal _
    refine ⟨fun x ↦ e fun n ↦ h n x,
      Prod.map e id '' ⋃ n, (fun p : (ℕ → ℝ) × K ↦ (p.1 n, p.2)) ⁻¹' C n,
      he.measurable.comp (Measurable.of_eval hh), ?_, ?_⟩
    · exact (he.prodMap .id).measurableSet_image.2
        (MeasurableSet.iUnion fun n ↦ (hC n).preimage (by fun_prop))
    · have hinj : Function.Injective (Prod.map e (id : K → K)) :=
        he.injective.prodMap Function.injective_id
      have h1 : Prod.map (fun x ↦ e fun n ↦ h n x) (id : K → K) =
          Prod.map e id ∘ Prod.map (fun x n ↦ h n x) id := rfl
      rw [h1, preimage_comp, hinj.preimage_image, preimage_iUnion]
      exact iUnion_congr hB

/-! ### Universally measurable maps -/

/-- A map into a countably generated space is universally measurable exactly when it is almost
everywhere equal to a measurable map, for every law. -/
theorem measurable_universalCompletion_iff [MeasurableSpace.CountablyGenerated Y] {f : X → Y} :
    Measurable[universalCompletion X] f ↔
      ∀ P : Measure X, IsProbabilityMeasure P → AEMeasurable f P :=
  ⟨fun hf P hP ↦ aemeasurable_of_nullMeasurableSet (m' := universalCompletion X)
    (fun _ h ↦ measurableSet_familyCompletion.1 h P hP) hf,
    fun hf _ hs ↦ measurableSet_familyCompletion.2 fun P hP ↦ (hf P hP).nullMeasurable hs⟩

/-- A map that is almost everywhere equal to a measurable map, for every law, is measurable between
the universal completions. -/
theorem measurable_universalCompletion_of_aemeasurable {f : X → Y}
    (hf : ∀ P : Measure X, IsProbabilityMeasure P → AEMeasurable f P) :
    Measurable[universalCompletion X, universalCompletion Y] f := fun s hs ↦ by
  refine measurableSet_familyCompletion.2 fun P (hP : IsProbabilityMeasure P) ↦ ?_
  have h1 : NullMeasurableSet ((hf P hP).mk f ⁻¹' s) P :=
    nullMeasurableSet_of_universalCompletion
      (measurable_universalCompletion (hf P hP).measurable_mk hs)
  refine h1.congr ?_
  filter_upwards [(hf P hP).ae_eq_mk] with x hx
  exact iff_of_eq (congrArg (· ∈ s) hx.symm)

/-- A universally measurable map is measurable between the universal completions. So universally
measurable maps can be composed. -/
theorem measurable_universalCompletion_of_measurable [MeasurableSpace.CountablyGenerated Y]
    {f : X → Y} (hf : Measurable[universalCompletion X] f) :
    Measurable[universalCompletion X, universalCompletion Y] f :=
  measurable_universalCompletion_of_aemeasurable (measurable_universalCompletion_iff.1 hf)

/-! ### Selection -/

/-- **Jankov–von Neumann selection.** An analytic subset `A` of `X × Y`, for a standard Borel
space `Y` and any measurable space `X`, contains the graph of a universally measurable map over
its projection to `X`. -/
theorem IsMeasurableAnalytic.exists_selection [StandardBorelSpace Y] [Nonempty Y] {A : Set (X × Y)}
    (hA : IsMeasurableAnalytic A) :
    ∃ g : X → Y, Measurable[universalCompletion X] g ∧ ∀ x ∈ Prod.fst '' A, (x, g x) ∈ A := by
  obtain ⟨B, hB, rfl⟩ := hA.exists_measurableSet
  have hB' : MeasurableSet {p : X × (Y × ℝ) | ((p.1, p.2.1), p.2.2) ∈ B} :=
    hB.preimage (by fun_prop)
  obtain ⟨h, C, hh, hC, hBC⟩ := hB'.exists_eq_preimage_prodMap
  have hmem : ∀ x y k, ((x, y), k) ∈ B ↔ (h x, y, k) ∈ C := fun x y k ↦
    Set.ext_iff.1 hBC (x, y, k)
  rcases C.eq_empty_or_nonempty with rfl | hne
  · inhabit Y
    exact ⟨fun _ ↦ default, measurable_const, by simp [hmem]⟩
  have := hC.standardBorel
  have := hne.to_subtype
  obtain ⟨g, hg, hgC⟩ := exists_universallyMeasurable_section
    (Y := fun c : C ↦ c.1.1) (measurable_fst.comp measurable_subtype_coe)
  have hφ : Measurable fun c : C ↦ c.1.2.1 := by fun_prop
  refine ⟨fun x ↦ (g (h x)).1.2.1,
    hφ.comp (hg.comp (measurable_universalCompletion hh)), ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨k, hk⟩, rfl⟩
  have h1 : (g (h x)).1.1 = h x := hgC _ ⟨⟨_, (hmem x y k).1 hk⟩, rfl⟩
  refine ⟨(g (h x)).1.2.2, (hmem _ _ _).2 ?_⟩
  convert (g (h x)).2
  exact h1.symm

/-- **Jankov–von Neumann selection**, for the analytic sets of Mathlib in Polish spaces. -/
theorem AnalyticSet.exists_selection [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y] {A : Set (X × Y)}
    (hA : AnalyticSet A) :
    ∃ g : X → Y, Measurable[universalCompletion X] g ∧ ∀ x ∈ Prod.fst '' A, (x, g x) ∈ A :=
  (isMeasurableAnalytic_iff_analyticSet.2 hA).exists_selection

end MeasureTheory
