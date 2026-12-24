/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.StochasticIntegral.PredictableTime
public import MathFinLib.Probability.Martingales.OptionalSection

/-!
# The predictable section theorem

A predictable set can be exhausted, up to a small probability, by the graph of a predictable time
which runs inside the set. So a predictable set whose graph is missed by every predictable time is
evanescent, and two predictable processes which agree at every predictable time agree at all times.

The proof goes through the predictable sets with right-closed sections: the first entrance into such
a set is a predictable time and lies in the set, and every predictable set is approximated from
inside by such sets, for any finite measure on `[0, ∞) × Ω`.

The section theorem and the results on processes ask for a finite measure and a complete,
right-continuous filtration.

A predictable time is BrownianMotion's `IsPredictableTime`: `[τ, ∞)` is a predictable set. Under the
usual conditions this is the notion with announcing sequences; that equivalence is not stated here.

## Main results

* `measurableSet_predictable_prod_univ`: a measurable set of times is predictable.
* `isPredictableTime_iff_measurableSet_graph`: a stopping time is predictable if and only if its
  graph is a predictable set.
* `isPredictableTime_debut`: the first entrance into a predictable set with right-closed sections is
  predictable, and its graph lies in the set.
* `exists_isPredictableTime_section`: the predictable section theorem.
* `measure_snd_image_eq_zero_iff`: a predictable set is evanescent if and only if every predictable
  time misses it almost surely.
* `ae_forall_le_of_predictableTimes`, `ae_forall_eq_of_predictableTimes`: comparison and uniqueness
  of predictable processes through their values at predictable times.
* `exists_predictable_of_measurableSet_left`, `measurableSet_left_of_predictable`: the events of the
  strict past `𝓕_{τ-}` are the traces of the predictable sets on the graph of `τ`.
* `leftMeasurableSpace_zero`, `leftMeasurableSpace_const_le`: `𝓕_{0-} = 𝓕_0` and `𝓕_{t-} ≤ 𝓕_t`.
* `measurableSet_left_le_coe`, `measurableSet_left_ne_top`: `{τ ≤ t}` and `{τ < ∞}` belong to the
  strict past.
* `MeasureTheory.IsPredictableTime.piecewise_top`: a predictable time restricted to an event of its
  strict past is predictable.

## References

* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*][DellacherieMeyer1978], Chapter IV
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  Chapter I

## Tags

predictable time, section theorem, strict past, evanescent set, indistinguishable, MSC 60G07,
MSC 60G40
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {τ σ : Ω → WithTop ℝ≥0} {E : Set (ℝ≥0 × Ω)} {G : Set Ω}

/-! ### Predictable sets and predictable times -/

/-- Deterministic measurable sets of times are predictable. -/
theorem measurableSet_predictable_prod_univ {C : Set ℝ≥0} (hC : MeasurableSet C) :
    MeasurableSet[𝓕.predictable] (C ×ˢ (univ : Set Ω)) := by
  have h : IsStronglyPredictable 𝓕 fun (t : ℝ≥0) (_ : Ω) ↦ t :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ continuousWithinAt_id
  rw [prod_univ]
  exact h.measurable hC

/-- The set of times after a stopping time is predictable. -/
theorem measurableSet_predictable_lt (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {z : ℝ≥0 × Ω | τ z.2 < z.1} := by
  have e : {z : ℝ≥0 × Ω | τ z.2 < z.1}
      = ⋃ n, Ioi (TopologicalSpace.denseSeq ℝ≥0 n)
        ×ˢ {ω | τ ω ≤ TopologicalSpace.denseSeq ℝ≥0 n} := by
    ext ⟨t, ω⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi]
    refine ⟨fun h ↦ ?_, fun ⟨n, h1, h2⟩ ↦ h2.trans_lt (WithTop.coe_lt_coe.2 h1)⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (h.trans (WithTop.coe_lt_top t)).ne
    rw [← ha] at h ⊢
    obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (WithTop.coe_lt_coe.1 h)
    exact ⟨n, h2, WithTop.coe_le_coe.2 h1.le⟩
  rw [e]
  exact .iUnion fun n ↦ measurableSet_predictable_Ioi_prod (hτ.measurableSet_le _)

/-- **A stopping time with a predictable graph is a predictable time**, and conversely. -/
theorem isPredictableTime_iff_measurableSet_graph (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ ↔
      MeasurableSet[𝓕.predictable] {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = τ z.2} := by
  have h1 := measurableSet_predictable_lt hτ
  constructor
  · intro h
    convert h.diff h1 using 1
    ext z
    simp only [mem_ofPred_eq, stochIco, Set.mem_sdiff, WithTop.coe_lt_top, and_true, not_lt]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ h.2.antisymm h.1⟩
  · intro h
    rw [IsPredictableTime]
    convert h.union h1 using 1
    ext z
    simp only [mem_ofPred_eq, stochIco, mem_union, WithTop.coe_lt_top, and_true]
    exact ⟨fun h ↦ h.eq_or_lt.imp_left Eq.symm, fun h ↦ h.elim Eq.ge le_of_lt⟩

/-- A predictable set is progressively measurable. -/
theorem progMeasurableSet_of_predictable (hE : MeasurableSet[𝓕.predictable] E) :
    ProgMeasurableSet E 𝓕 :=
  IsStronglyPredictable.isStronglyProgressive
    (show StronglyMeasurable[𝓕.predictable] _ from stronglyMeasurable_const.indicator hE)

/-- **The first entry into a predictable set is a predictable time** if the set contains its first
points, as it does if its sections are closed from the right. The filtration is complete and
right-continuous. -/
theorem isPredictableTime_debut [𝓕.IsRightContinuous] [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hE : MeasurableSet[𝓕.predictable] E) (hr : ∀ ω, IsRightClosed {t | (t, ω) ∈ E}) :
    IsPredictableTime 𝓕 (debut E 0) ∧ ∀ ω (t : ℝ≥0), debut E 0 ω = t → (t, ω) ∈ E := by
  have hτ := isStoppingTime_debut P (progMeasurableSet_of_predictable hE) 0
  refine ⟨?_, fun ω t ↦ mem_of_debut_eq hr⟩
  rw [IsPredictableTime]
  convert hE.union (measurableSet_predictable_lt hτ) using 1
  ext ⟨t, ω⟩
  simp only [mem_stochIco, mem_ofPred_eq, mem_union, WithTop.coe_lt_top, and_true]
  refine ⟨fun h ↦ h.eq_or_lt.imp_left (mem_of_debut_eq hr), fun h ↦ h.elim (fun h ↦ ?_) le_of_lt⟩
  exact debut_le_of_mem zero_le h

private theorem isRightClosed_empty : IsRightClosed ∅ := fun _ h ↦ by simp at h

/-- A set `(s, ∞) × A` with `A` known at the time `s` can be approximated from inside by predictable
sets whose sections are closed from the right. -/
private theorem exists_subset_Ioi_prod {ν : Measure (ℝ≥0 × Ω)} [IsFiniteMeasure ν] {s : ℝ≥0}
    (hG : MeasurableSet[𝓕 s] G) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ Ioi s ×ˢ G, (MeasurableSet[𝓕.predictable] K ∧ ∀ ω, IsRightClosed {t | (t, ω) ∈ K}) ∧
      ν ((Ioi s ×ˢ G) \ K) ≤ ε := by
  have hK (n : ℕ) : MeasurableSet[𝓕.predictable] (Ici (s + 1 / (n + 1)) ×ˢ G) := by
    convert (IsPredictableTime.const 𝓕 ((s + 1 / (n + 1) : ℝ≥0) : WithTop ℝ≥0)).inter
      (measurableSet_predictable_Ioi_prod hG) using 1
    ext ⟨t, ω⟩
    simp only [mem_prod, mem_Ici, mem_inter_iff, mem_stochIco, WithTop.coe_le_coe,
      WithTop.coe_lt_top, and_true, mem_Ioi]
    exact ⟨fun h ↦ ⟨h.1, lt_of_lt_of_le (lt_add_of_pos_right s (by positivity)) h.1, h.2⟩,
      fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hKr (n : ℕ) (ω : Ω) : IsRightClosed {t | (t, ω) ∈ Ici (s + 1 / ((n : ℝ≥0) + 1)) ×ˢ G} := by
    by_cases hω : ω ∈ G
    · simpa only [mem_prod, hω, and_true, mem_Ici, WithTop.coe_le_coe] using
        isRightClosed_setOf_le ((s + 1 / (n + 1) : ℝ≥0) : WithTop ℝ≥0)
    · simpa [hω] using isRightClosed_empty
  have e : Ioi s ×ˢ G = ⋃ n : ℕ, Ici (s + 1 / ((n : ℝ≥0) + 1)) ×ˢ G := by
    ext ⟨t, ω⟩
    simp only [mem_prod, mem_Ioi, mem_iUnion, mem_Ici]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨n, h1, h2⟩ ↦
      ⟨lt_of_lt_of_le (lt_add_of_pos_right s (by positivity)) h1, h2⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt h1)
    exact ⟨n, (add_le_add_right hn.le s).trans_eq (add_tsub_cancel_of_le h1.le), h2⟩
  rw [e]
  exact exists_subset_measure_sdiff_le_iUnion
    (C := fun K ↦ MeasurableSet[𝓕.predictable] K ∧ ∀ ω, IsRightClosed {t | (t, ω) ∈ K})
    (fun K hK ↦ 𝓕.predictable_le_prod K hK.1)
    (fun K L hK hL ↦ ⟨hK.1.union hL.1, fun ω ↦ (hK.2 ω).union (hL.2 ω)⟩)
    (fun n ↦ 𝓕.predictable_le_prod _ (hK n))
    (fun n ε _ ↦ ⟨_, Subset.rfl, ⟨hK n, hKr n⟩, by simp⟩) hε

/-- A predictable set can be approximated from inside, up to a small mass for a finite measure `ν`
on the pairs, by a predictable set whose sections are closed from the right. -/
theorem exists_isRightClosed_subset_of_predictable (ν : Measure (ℝ≥0 × Ω)) [IsFiniteMeasure ν]
    (hE : MeasurableSet[𝓕.predictable] E) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ E, (MeasurableSet[𝓕.predictable] K ∧ ∀ ω, IsRightClosed {t | (t, ω) ∈ K}) ∧
      ν (E \ K) ≤ ε := by
  let C (K : Set (ℝ≥0 × Ω)) : Prop :=
    MeasurableSet[𝓕.predictable] K ∧ ∀ ω, IsRightClosed {t | (t, ω) ∈ K}
  have hCu (K L : Set (ℝ≥0 × Ω)) (hK : C K) (hL : C L) : C (K ∪ L) :=
    ⟨hK.1.union hL.1, fun ω ↦ (hK.2 ω).union (hL.2 ω)⟩
  -- a set of the class together with a set `(s, ∞) × A`
  have hadd {F B : Set (ℝ≥0 × Ω)} (hB : C B) {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 s] A)
      (hF : F = B ∪ Ioi s ×ˢ A) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ K ⊆ F, C K ∧ ν (F \ K) ≤ ε := by
    obtain ⟨K, hK, hKC, hKν⟩ := exists_subset_Ioi_prod (ν := ν) hA hε
    refine ⟨B ∪ K, hF ▸ union_subset_union_right B hK, hCu _ _ hB hKC,
      (measure_mono fun z hz ↦ ?_).trans hKν⟩
    rw [hF] at hz
    exact ⟨hz.1.resolve_left fun h ↦ hz.2 (.inl h), fun h ↦ hz.2 (.inr h)⟩
  have hbot {A : Set Ω} (hA : MeasurableSet[𝓕 ⊥] A) : C ({⊥} ×ˢ A) := by
    refine ⟨measurableSet_predictable_singleton_bot_prod hA, fun ω a h ↦ ?_⟩
    obtain ⟨r, hr, har⟩ := (h.and_eventually self_mem_nhdsWithin).exists
    exact absurd (har.trans_eq hr.1) not_lt_bot
  refine exists_subset_measure_sdiff_le_of_generateFrom (C := C) 𝓕.predictable_le_prod
    (fun K hK ↦ 𝓕.predictable_le_prod K hK.1)
    ⟨@MeasurableSet.empty _ (_), fun _ ↦ isRightClosed_empty⟩
    ⟨@MeasurableSet.univ _ (_), fun _ _ _ ↦ trivial⟩ hCu
    (fun K hK ↦ ⟨@MeasurableSet.iInter _ _ (_) _ _ fun n ↦ (hK n).1, fun ω ↦ ?_⟩) ?_ hE hε
  · simpa only [mem_iInter, ofPred_forall] using IsRightClosed.iInter fun n ↦ (hK n).2 ω
  rintro _ (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩) ε hε
  · refine ⟨⟨_, Subset.rfl, hbot hA, by simp⟩, hadd (s := ⊥) (hbot hA.compl) .univ ?_ hε⟩
    ext ⟨t, ω⟩
    rcases eq_or_ne t ⊥ with h | h
    · simp [h]
    · simp [show t ≠ 0 from h, pos_iff_ne_zero.2 h]
  · refine ⟨exists_subset_Ioi_prod hA hε, hadd (B := Iic s ×ˢ univ)
      ⟨measurableSet_predictable_Iic_prod .univ, fun ω a h ↦ ?_⟩ hA.compl ?_ hε⟩
    · obtain ⟨r, hr, har⟩ := (h.and_eventually self_mem_nhdsWithin).exists
      exact ⟨(le_of_lt har).trans hr.1, trivial⟩
    · ext ⟨t, ω⟩
      rcases le_or_gt t s with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_ge]

/-- **The predictable section theorem**, under the usual conditions. A predictable set `E` contains
the graph of a predictable time which is finite on the projection of `E` to `Ω`, up to an event of
probability at most `δ`. -/
theorem exists_isPredictableTime_section [𝓕.IsRightContinuous] [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hE : MeasurableSet[𝓕.predictable] E) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ ∧ (∀ ω (t : ℝ≥0), τ ω = t → (t, ω) ∈ E) ∧
      P (Prod.snd '' E) ≤ P {ω | τ ω ≠ ⊤} + δ := by
  have hEm : MeasurableSet E := 𝓕.predictable_le_prod E hE
  obtain ⟨ν, _, hν⟩ := exists_measure_snd_image_le_debut_add P hEm
  obtain ⟨K, hKE, ⟨hK, hKr⟩, hKν⟩ := exists_isRightClosed_subset_of_predictable ν hE hδ
  obtain ⟨h1, h2⟩ := isPredictableTime_debut (P := P) hK hKr
  exact ⟨debut K 0, h1, fun ω t ht ↦ hKE (h2 ω t ht),
    (hν K (𝓕.predictable_le_prod K hK)).trans (by gcongr)⟩

/-! ### The strict past -/

/-- The strict past before a stopping time consists of events. -/
theorem leftMeasurableSpace_le (hτ : IsStoppingTime 𝓕 τ) : leftMeasurableSpace 𝓕 τ ≤ mΩ := by
  refine sup_le (𝓕.le _) (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨A, t, hA, rfl⟩
  exact (𝓕.le t _ hA).inter (𝓕.le t _ (hτ.measurableSet_gt t))

/-- The strict past before a constant time `t` lies in `𝓕_t`. -/
theorem leftMeasurableSpace_const_le (𝓕 : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    leftMeasurableSpace 𝓕 (fun _ ↦ (t : WithTop ℝ≥0)) ≤ 𝓕 t := by
  refine sup_le (𝓕.mono bot_le) (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨A, s, hA, rfl⟩
  by_cases h : s < t
  · rw [inter_eq_left.2 fun ω _ ↦ WithTop.coe_lt_coe.2 h]
    exact 𝓕.mono h.le _ hA
  · rw [(disjoint_right.2 fun ω h2 _ ↦ h (WithTop.coe_lt_coe.1 h2)).inter_eq]
    exact @MeasurableSet.empty _ (_)

/-- The strict past before the time `0` is `𝓕_0`. -/
theorem leftMeasurableSpace_zero (𝓕 : Filtration ℝ≥0 mΩ) :
    leftMeasurableSpace 𝓕 (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) = 𝓕 0 :=
  (leftMeasurableSpace_const_le 𝓕 0).antisymm ((𝓕.mono (by simp)).trans le_sup_left)

/-- An event of the strict past is known at `τ` through a predictable set. -/
theorem exists_predictable_of_measurableSet_left (hG : MeasurableSet[leftMeasurableSpace 𝓕 τ] G) :
    ∃ E, MeasurableSet[𝓕.predictable] E ∧ ∀ ω (t : ℝ≥0), τ ω = t → ((t, ω) ∈ E ↔ ω ∈ G) := by
  let m : MeasurableSpace Ω :=
    { MeasurableSet' G := ∃ E, MeasurableSet[𝓕.predictable] E ∧
        ∀ ω (t : ℝ≥0), τ ω = t → ((t, ω) ∈ E ↔ ω ∈ G)
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ (_), fun _ _ _ ↦ Iff.rfl⟩
      measurableSet_compl := fun G ⟨E, hE, h⟩ ↦
        ⟨Eᶜ, @MeasurableSet.compl _ _ (_) hE, fun ω t ht ↦ not_congr (h ω t ht)⟩
      measurableSet_iUnion := fun G hG ↦ by
        choose E hE h using hG
        exact ⟨⋃ n, E n, @MeasurableSet.iUnion _ _ (_) _ _ hE, fun ω t ht ↦ by
          simp only [mem_iUnion, h _ ω t ht]⟩ }
  have h1 : 𝓕 ⊥ ≤ m := by
    intro A hA
    exact ⟨univ ×ˢ A, measurableSet_predictable_univ_prod hA, fun ω t _ ↦ by simp⟩
  have h2 (B : Set Ω) (hB : ∃ A t, MeasurableSet[𝓕 t] A ∧ B = A ∩ {ω | (t : WithTop ℝ≥0) < τ ω}) :
      MeasurableSet[m] B := by
    obtain ⟨A, s, hA, rfl⟩ := hB
    refine ⟨Ioi s ×ˢ A, measurableSet_predictable_Ioi_prod hA, fun ω t ht ↦ ?_⟩
    simp only [mem_prod, mem_Ioi, mem_inter_iff, mem_ofPred_eq, ht, WithTop.coe_lt_coe, and_comm]
  exact sup_le h1 (MeasurableSpace.generateFrom_le h2) G hG

/-- `{τ ≤ t}` belongs to the strict past before `τ`. -/
theorem measurableSet_left_le_coe (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    MeasurableSet[leftMeasurableSpace 𝓕 τ] {ω | τ ω ≤ t} := by
  have h : MeasurableSet[leftMeasurableSpace 𝓕 τ] {ω | (t : WithTop ℝ≥0) < τ ω} :=
    le_sup_right (a := 𝓕 ⊥) _ (MeasurableSpace.measurableSet_generateFrom
      ⟨univ, t, .univ, (univ_inter _).symm⟩)
  convert h.compl using 1
  ext ω
  exact (not_lt (a := (t : WithTop ℝ≥0))).symm

/-- `{τ < ∞}` belongs to the strict past before `τ`. -/
theorem measurableSet_left_ne_top (τ : Ω → WithTop ℝ≥0) :
    MeasurableSet[leftMeasurableSpace 𝓕 τ] {ω | τ ω ≠ ⊤} := by
  have e : {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ (n : ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ (hn.trans_lt (WithTop.coe_lt_top _)).ne⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact ⟨n, ha ▸ WithTop.coe_le_coe.2 hn⟩
  exact e ▸ @MeasurableSet.iUnion _ _ (_) _ _ fun n : ℕ ↦ measurableSet_left_le_coe τ n

/-- What a predictable set shows at the time `τ` belongs to the strict past before `τ`. -/
theorem measurableSet_left_of_predictable (τ : Ω → WithTop ℝ≥0)
    (hE : MeasurableSet[𝓕.predictable] E) :
    MeasurableSet[leftMeasurableSpace 𝓕 τ] {ω | τ ω ≠ ⊤ ∧ ((τ ω).untopA, ω) ∈ E} := by
  have hlt (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
      MeasurableSet[leftMeasurableSpace 𝓕 τ] (A ∩ {ω | (t : WithTop ℝ≥0) < τ ω}) :=
    le_sup_right (a := 𝓕 ⊥) _ (MeasurableSpace.measurableSet_generateFrom ⟨A, t, hA, rfl⟩)
  have htop := measurableSet_left_ne_top (𝓕 := 𝓕) τ
  refine MeasurableSpace.generateFrom_induction (p := fun E _ ↦
    MeasurableSet[leftMeasurableSpace 𝓕 τ] {ω | τ ω ≠ ⊤ ∧ ((τ ω).untopA, ω) ∈ E}) _ ?_ ?_ ?_ ?_ E hE
  · rintro _ (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩) -
    · convert (hlt ⊥ .univ).compl.inter (le_sup_left (b := MeasurableSpace.generateFrom
        {s | ∃ A t, MeasurableSet[𝓕 t] A ∧ s = A ∩ {ω | t < τ ω}}) A hA) using 1
      ext ω
      rcases eq_or_ne (τ ω) ⊤ with h | h
      · simp [h]
      · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h
        simp only [mem_ofPred_eq, ← ha, ne_eq, WithTop.coe_ne_top, not_false_eq_true,
          WithTop.untopD_coe, mem_prod, mem_singleton_iff, true_and, univ_inter, mem_inter_iff,
          mem_compl_iff, WithTop.coe_lt_coe, not_bot_lt_iff]
    · convert htop.inter (hlt s hA) using 1
      ext ω
      rcases eq_or_ne (τ ω) ⊤ with h | h
      · simp [h]
      · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h
        simp only [mem_ofPred_eq, ← ha, ne_eq, WithTop.coe_ne_top, not_false_eq_true,
          WithTop.untopD_coe, mem_prod, mem_Ioi, true_and, mem_inter_iff, WithTop.coe_lt_coe,
          and_comm]
  · simp
  · intro E _ h
    convert htop.diff h using 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_sdiff, not_and]
    exact ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1, h.2 h.1⟩⟩
  · intro E _ h
    convert @MeasurableSet.iUnion _ _ (_) _ _ h using 1
    ext ω
    simp

/-- **A predictable time restricted to an event of its strict past is a predictable time.** -/
theorem _root_.MeasureTheory.IsPredictableTime.piecewise_top [DecidablePred (· ∈ G)]
    (hτ : IsPredictableTime 𝓕 τ) (hG : MeasurableSet[leftMeasurableSpace 𝓕 τ] G) :
    IsPredictableTime 𝓕 (G.piecewise τ fun _ ↦ ⊤) := by
  obtain ⟨E, hE, h⟩ := exists_predictable_of_measurableSet_left hG
  -- the indicator of `E` stopped at `τ`
  have h1 : IsStronglyPredictable 𝓕 (stoppedProcess (fun t ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) (t, ω))
      τ) := IsStronglyPredictable.stoppedProcess
    (show StronglyMeasurable[𝓕.predictable] _ from stronglyMeasurable_const.indicator hE)
    hτ.isStoppingTime
  rw [IsPredictableTime]
  convert hτ.inter (h1.measurable (measurableSet_singleton 1)) using 1
  ext ⟨t, ω⟩
  simp only [mem_stochIco, WithTop.coe_lt_top, and_true, mem_inter_iff, mem_preimage,
    mem_singleton_iff, uncurry_apply_pair]
  by_cases ht : τ ω ≤ t
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ht.trans_lt (WithTop.coe_lt_top t)).ne
    have h2 := h ω a ha.symm
    by_cases hω : ω ∈ G
    · have h3 : min (t : WithTop ℝ≥0) (τ ω) = a := (min_eq_right ht).trans ha.symm
      simp only [stoppedProcess, h3, WithTop.untopD_coe]
      simp [hω, h2]
    · have h3 : min (t : WithTop ℝ≥0) (τ ω) = a := (min_eq_right ht).trans ha.symm
      simp only [stoppedProcess, h3, WithTop.untopD_coe]
      simpa [hω, h2] using (WithTop.coe_lt_top t).not_ge
  · refine iff_of_false (fun h3 ↦ ?_) fun h3 ↦ ht h3.1
    by_cases hω : ω ∈ G
    · exact ht (by simpa [hω] using h3)
    · exact (WithTop.coe_lt_top t).not_ge (by simpa [hω] using h3)

/-! ### Predictable processes are determined at the predictable times -/

section Usual

variable [𝓕.IsRightContinuous] [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **A predictable set is evanescent iff no predictable time meets it**: the projection of `E` has
probability `0` iff `(τ ω, ω) ∉ E` for almost every `ω` with `τ ω < ∞`, for every predictable
time `τ`. -/
theorem measure_snd_image_eq_zero_iff (hE : MeasurableSet[𝓕.predictable] E) :
    P (Prod.snd '' E) = 0 ↔ ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → (t, ω) ∉ E := by
  refine ⟨fun h τ _ ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω t _ ht
    exact hω ⟨(t, ω), ht, rfl⟩
  · have hle (δ : ℝ≥0∞) (hδ : δ ≠ 0) : P (Prod.snd '' E) ≤ δ := by
      obtain ⟨τ, hτ, hτE, hle⟩ := exists_isPredictableTime_section (P := P) hE hδ
      have h0 : P {ω | τ ω ≠ ⊤} = 0 := by
        refine ae_iff.1 ?_
        filter_upwards [h τ hτ] with ω hω
        by_contra hne
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
        exact hω t ht.symm (hτE ω t ht.symm)
      rwa [h0, zero_add] at hle
    by_contra hne
    exact (hle _ (ENNReal.half_pos hne).ne').not_gt (ENNReal.half_lt_self hne (measure_ne_top _ _))

variable {β : Type*} [TopologicalSpace β] [LinearOrder β] [OrderClosedTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] {X Y : ℝ≥0 → Ω → β}

/-- **Predictable processes are compared at the predictable times**: if `X_τ ≤ Y_τ` almost surely on
`{τ < ∞}` for every predictable time `τ`, then almost surely `X t ≤ Y t` for all `t`. -/
theorem ae_forall_le_of_predictableTimes (hX : Measurable[𝓕.predictable] (uncurry X))
    (hY : Measurable[𝓕.predictable] (uncurry Y)) (h : ∀ τ : Ω → WithTop ℝ≥0,
      IsPredictableTime 𝓕 τ → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → X t ω ≤ Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ≤ Y t ω := by
  have h1 := (measure_snd_image_eq_zero_iff (P := P) (measurableSet_lt hY hX)).2 fun τ hτ ↦ by
    filter_upwards [h τ hτ] with ω hω t ht using not_lt.2 (hω t ht)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω t
  exact not_lt.1 fun h2 ↦ hω ⟨(t, ω), h2, rfl⟩

/-- **Predictable processes which agree at the predictable times are indistinguishable.** -/
theorem ae_forall_eq_of_predictableTimes (hX : Measurable[𝓕.predictable] (uncurry X))
    (hY : Measurable[𝓕.predictable] (uncurry Y)) (h : ∀ τ : Ω → WithTop ℝ≥0,
      IsPredictableTime 𝓕 τ → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → X t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [ae_forall_le_of_predictableTimes hX hY fun τ hτ ↦
      (h τ hτ).mono fun ω hω t ht ↦ (hω t ht).le,
    ae_forall_le_of_predictableTimes hY hX fun τ hτ ↦
      (h τ hτ).mono fun ω hω t ht ↦ (hω t ht).ge] with ω h1 h2 t
  exact (h1 t).antisymm (h2 t)

end Usual

end MathFinLib
