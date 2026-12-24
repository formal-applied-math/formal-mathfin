/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Topology.Order.IsLUB

/-!
# The exhaustion argument

A family of measurable sets of a finite measure space which is closed under countable unions has a
largest element, up to null sets. Take sets whose measures tend to the supremum over the family.
Their union has the largest measure, so no set of the family adds more than a null set to it.

## Main results

* `MeasureTheory.exists_mem_forall_ae_le`: the largest element of such a family.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  appendix on the essential supremum

## Tags

exhaustion, essential supremum, measurable sets, MSC 28A20
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **Exhaustion.** On a finite measure space, a nonempty family of measurable sets which contains
the unions of its sequences has a largest element up to null sets. -/
theorem exists_mem_forall_ae_le [IsFiniteMeasure μ] {𝒮 : Set (Set α)} (hne : 𝒮.Nonempty)
    (hm : ∀ B ∈ 𝒮, MeasurableSet B)
    (hU : ∀ B : ℕ → Set α, (∀ n, B n ∈ 𝒮) → ⋃ n, B n ∈ 𝒮) : ∃ B ∈ 𝒮, ∀ A ∈ 𝒮, A ≤ᵐ[μ] B := by
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup (hne.image μ) (OrderTop.bddAbove _)
  choose B hB hBu using huS
  refine ⟨⋃ n, B n, hU B hB, fun A hA ↦ ?_⟩
  have hle : sSup (μ '' 𝒮) ≤ μ (⋃ n, B n) := le_of_tendsto' hu fun n ↦
    (hBu n).symm.trans_le (measure_mono (subset_iUnion B n))
  have hAB : A ∪ ⋃ n, B n ∈ 𝒮 := by
    have h := hU (fun n ↦ n.casesOn A B) fun n ↦ by cases n; exacts [hA, hB _]
    rwa [← union_iUnion_nat_succ] at h
  filter_upwards [ae_eq_of_ae_subset_of_measure_ge (ae_of_all μ fun _ h ↦ Or.inr h)
    ((le_sSup (mem_image_of_mem μ hAB)).trans hle) (hm _ (hU B hB)).nullMeasurableSet
    (measure_ne_top _ _)] with x h hx using h.mpr (.inl hx)

end MeasureTheory
