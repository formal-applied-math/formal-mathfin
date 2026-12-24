/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Process.Stopping

/-!
# Measurability of a process stopped on countably many dates

An adapted process evaluated at a finite stopping time that takes countably many values is
measurable for the σ-algebra of that stopping time. No regularity of the paths is needed, in
contrast with `MeasureTheory.measurable_stoppedValue`, which assumes progressive measurability.

## Main results

* `measurable_stoppedValue_of_countable_range`: `stoppedValue u τ` is
  `hτ.measurableSpace`-measurable when `u` is adapted and `τ` is finite with countable range.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

stopping time, stopped value, adapted process, countable range, MSC 60G40
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

variable {Ω ι β : Type*} {m : MeasurableSpace Ω} [PartialOrder ι] [Nonempty ι]
  [MeasurableSpace β] {ℱ : Filtration ι m} {u : ι → Ω → β} {τ : Ω → WithTop ι}

/-- An adapted process stopped at a finite stopping time with countable range is measurable for
the σ-algebra of the stopping time. -/
theorem measurable_stoppedValue_of_countable_range (hu : Adapted ℱ u) (hτ : IsStoppingTime ℱ τ)
    (hτ_countable : (Set.range τ).Countable) (hτ_top : ∀ ω, τ ω ≠ ⊤) :
    Measurable[hτ.measurableSpace] (stoppedValue u τ) := by
  intro A hA
  let s : Set ι := WithTop.some ⁻¹' Set.range τ
  have hpre : stoppedValue u τ ⁻¹' A = ⋃ i ∈ s, u i ⁻¹' A ∩ {ω | τ ω = i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop, stoppedValue]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (hτ_top ω)
      rw [← hi, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at h
      exact ⟨i, ⟨ω, hi.symm⟩, h, hi.symm⟩
    · rintro ⟨i, -, hi, hω⟩
      simpa only [hω, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hi
  rw [hpre]
  exact MeasurableSet.biUnion (hτ_countable.preimage WithTop.coe_injective) fun i _ ↦
    (hτ.measurableSet_inter_eq_iff (u i ⁻¹' A) i).2
      ((hu i hA).inter (hτ.measurableSet_eq_of_countable_range hτ_countable i))

end MathFinLib
