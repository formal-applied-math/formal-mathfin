/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Finite spanning and the support of observable laws

A family spanning all event indicators modulo null sets must have at least as many
members as there are disjoint observable events of positive probability. In particular
it bounds the support of the law of any observable in a Hausdorff space. The family
may be redundant and the underlying set of outcomes can be infinite.

## Main results

* `card_le_of_indicator_mem_span_ae` bounds the size of a disjoint family by the number
  of spanning functions.
* `encard_support_map_le_of_indicator_mem_span_ae` applies this to disjoint neighbourhoods of
  support points. The codomain need not be second countable.

## Tags

measure support, finite spanning, linear independence, MSC 60G42
-/

@[expose] public section

namespace MeasureTheory

variable {Ω ι : Type*} {I m₀ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]

/-- The evaluations of a spanning family on disjoint positive-measure events give
a right inverse for the matrix of indicator coefficients. -/
theorem card_le_of_indicator_mem_span_ae {J : Type*} [Fintype J]
    (g : ι → Ω → ℝ) (A : J → Set Ω) (hp : ∀ i, 0 < P (A i))
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hs : ∀ j, ∃ a : ι → ℝ,
      (A j).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω) :
    Fintype.card J ≤ Fintype.card ι := by
  classical
  choose a ha using hs
  have hm : ∀ᵐ ω ∂P, ∀ j, (A j).indicator (fun _ ↦ (1 : ℝ)) ω = ∑ k, a j k * g k ω :=
    ae_all_iff.mpr ha
  have hlin : LinearIndependent ℝ a := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
    obtain ⟨ω, hω, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hp j).ne'
      (ae_restrict_of_ae hm)
    have hz : ∑ k, (∑ i, c i * a i k) * g k ω = 0 := by
      have hv (k) : ∑ i, c i * a i k = 0 := by
        simpa [Finset.sum_apply] using congrFun hc k
      simp [hv]
    simp_rw [Finset.sum_mul, mul_assoc] at hz
    rw [Finset.sum_comm] at hz
    simp_rw [← Finset.mul_sum, ← he] at hz
    rw [Finset.sum_eq_single j] at hz
    · simpa [hω] using hz
    · intro i _ hij
      have hnot : ω ∉ A i := fun hi ↦ Set.disjoint_left.mp (hd hij) hi hω
      simp [hnot]
    · simp
  simpa using hlin.fintype_card_le_finrank

/-- If every `I`-event indicator has a representation using a fixed finite family, the law
of every `I`-measurable observation has at most that many support points. -/
theorem encard_support_map_le_of_indicator_mem_span_ae
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (hI : I ≤ m₀) (g : ι → Ω → ℝ) (hs : ∀ A : Set Ω, MeasurableSet[I] A → ∃ a : ι → ℝ,
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω)
    {Y : Ω → E} (hY : Measurable[I] Y) :
    (P.map Y).support.encard ≤ Fintype.card ι := by
  classical
  by_contra! h
  have hlarge : (↑(Fintype.card ι + 1) : ℕ∞) ≤ (P.map Y).support.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt h
  obtain ⟨x, hx, hinj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hlarge
  obtain ⟨U, hU, hd⟩ := (Set.finite_range x).t2_separation
  let A (i) := Y ⁻¹' U (x i)
  have hm (i) := (hU (x i)).2.measurableSet
  have hp (i) : 0 < P (A i) := by
    unfold A
    rw [← Measure.map_apply (hY.mono hI le_rfl) (hm i)]
    exact (Measure.mem_support_iff_forall _).mp (hx i) _
      ((hU _).2.mem_nhds (hU _).1)
  have hdis : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    exact (hd (Set.mem_range_self i) (Set.mem_range_self j) (hinj.ne hij)).preimage Y
  have hc := card_le_of_indicator_mem_span_ae g A hp hdis (fun i ↦ hs _ (hY (hm i)))
  simp at hc

end MeasureTheory
