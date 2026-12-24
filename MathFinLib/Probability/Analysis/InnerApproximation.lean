/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Approximation of measurable sets from inside

Let `ν` be a finite measure and `C` a class of measurable sets, for example the closed sets. A set
can be approximated from inside by `C` if it contains sets of `C` which miss an arbitrarily small
part of its mass. If this holds for every generator of a σ-algebra and for its complement, and `C`
is closed under finite unions and countable intersections, then it holds for every set of the
σ-algebra. No topology is involved; the section theorems use the class of the sets whose sections
are closed from the right.

## Main results

* `exists_subset_measure_sdiff_le_iUnion`, `exists_subset_measure_sdiff_le_iInter`: countable unions
  and countable intersections of sets which can be approximated.
* `exists_subset_measure_sdiff_le_of_generateFrom`: every set of the generated σ-algebra.

## Tags

inner regularity, monotone class, generated σ-algebra, MSC 28A12
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace MathFinLib

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α} [IsFiniteMeasure ν]
  {C : Set α → Prop}

/-- A countable union of sets which can be approximated from inside by sets of a class `C` closed
under unions can be approximated from inside. -/
theorem exists_subset_measure_sdiff_le_iUnion (hCm : ∀ K, C K → MeasurableSet K)
    (hCu : ∀ K L, C K → C L → C (K ∪ L)) {E : ℕ → Set α} (hEm : ∀ n, MeasurableSet (E n))
    (hE : ∀ n, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K ⊆ E n, C K ∧ ν (E n \ K) ≤ ε) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ ⋃ n, E n, C K ∧ ν ((⋃ n, E n) \ K) ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose K hKE hK hKδ using fun n ↦ hE n (δ n) (hδ n).ne'
  have hacc (N : ℕ) : C (accumulate K N) := by
    induction N with
    | zero => rw [accumulate_zero_nat]; exact hK 0
    | succ N ihN => rw [accumulate_succ]; exact hCu _ _ ihN (hK _)
  have hlim : Tendsto (fun N ↦ ν ((⋃ n, E n) \ accumulate K N)) atTop
      (𝓝 (ν (⋂ N, (⋃ n, E n) \ accumulate K N))) :=
    tendsto_measure_iInter_atTop
      (fun N ↦ ((MeasurableSet.iUnion hEm).diff (hCm _ (hacc N))).nullMeasurableSet)
      (fun N N' h ↦ sdiff_subset_sdiff_right (monotone_accumulate h)) ⟨0, measure_ne_top _ _⟩
  have hlt : ν (⋂ N, (⋃ n, E n) \ accumulate K N) < ε := by
    refine lt_of_le_of_lt ?_ hδε
    rw [← sdiff_iUnion, iUnion_accumulate]
    refine (measure_mono (t := ⋃ n, E n \ K n) ?_).trans
      ((measure_iUnion_le _).trans (tsum_le_tsum hKδ))
    rintro p ⟨hp, hpK⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨n, hn, fun h ↦ hpK (mem_iUnion.2 ⟨n, h⟩)⟩
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const hlt).exists
  exact ⟨accumulate K N, (accumulate_subset_iUnion N).trans (iUnion_mono hKE), hacc N, hN.le⟩

omit [IsFiniteMeasure ν] in
/-- A countable intersection of sets which can be approximated from inside by sets of a class `C`
closed under countable intersections can be approximated from inside. -/
theorem exists_subset_measure_sdiff_le_iInter
    (hCi : ∀ K : ℕ → Set α, (∀ n, C (K n)) → C (⋂ n, K n)) {E : ℕ → Set α}
    (hE : ∀ n, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K ⊆ E n, C K ∧ ν (E n \ K) ≤ ε) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ ⋂ n, E n, C K ∧ ν ((⋂ n, E n) \ K) ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose K hKE hK hKδ using fun n ↦ hE n (δ n) (hδ n).ne'
  refine ⟨⋂ n, K n, iInter_mono hKE, hCi K hK, (measure_mono (t := ⋃ n, E n \ K n) ?_).trans
    (((measure_iUnion_le _).trans (tsum_le_tsum hKδ)).trans hδε.le)⟩
  rintro p ⟨hp, hpK⟩
  obtain ⟨n, hn⟩ := not_forall.1 (mt mem_iInter.2 hpK)
  exact mem_iUnion.2 ⟨n, mem_iInter.1 hp n, hn⟩

/-- **Approximation from inside on a generated σ-algebra**: let `C` be a class of measurable sets
closed under unions and countable intersections. If every generator and its complement can be
approximated from inside by sets of `C`, up to a small mass for the finite measure `ν`, then every
set of the generated σ-algebra can. -/
theorem exists_subset_measure_sdiff_le_of_generateFrom {𝓢 : Set (Set α)}
    (h𝓢 : MeasurableSpace.generateFrom 𝓢 ≤ m) (hCm : ∀ K, C K → MeasurableSet K) (hC0 : C ∅)
    (hC1 : C univ) (hCu : ∀ K L, C K → C L → C (K ∪ L))
    (hCi : ∀ K : ℕ → Set α, (∀ n, C (K n)) → C (⋂ n, K n))
    (h : ∀ E ∈ 𝓢, ∀ ε : ℝ≥0∞, ε ≠ 0 →
      (∃ K ⊆ E, C K ∧ ν (E \ K) ≤ ε) ∧ ∃ K ⊆ Eᶜ, C K ∧ ν (Eᶜ \ K) ≤ ε) {E : Set α}
    (hE : MeasurableSet[MeasurableSpace.generateFrom 𝓢] E) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ E, C K ∧ ν (E \ K) ≤ ε := by
  suffices H : (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K ⊆ E, C K ∧ ν (E \ K) ≤ ε) ∧
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K ⊆ Eᶜ, C K ∧ ν (Eᶜ \ K) ≤ ε from H.1 ε hε
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE' ht => exact ⟨fun ε hε ↦ (h E hE' ε hε).1, fun ε hε ↦ (h E hE' ε hε).2⟩
  | empty => exact ⟨fun ε _ ↦ ⟨∅, Subset.rfl, hC0, by simp⟩,
      fun ε _ ↦ ⟨univ, by simp, hC1, by simp⟩⟩
  | compl E hE' ih => exact ⟨ih.2, (compl_compl E).symm ▸ ih.1⟩
  | iUnion E hE' ih =>
    refine ⟨fun ε hε ↦ exists_subset_measure_sdiff_le_iUnion hCm hCu (fun n ↦ h𝓢 _ (hE' n))
      (fun n ↦ (ih n).1) hε, fun ε hε ↦ ?_⟩
    rw [compl_iUnion]
    exact exists_subset_measure_sdiff_le_iInter hCi (fun n ↦ (ih n).2) hε

end MathFinLib
