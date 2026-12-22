/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Process.Stopping

/-!
# Measurability of a process stopped on a finite set of dates

An adapted process evaluated at a stopping time that takes finitely many values is measurable
for the σ-algebra of that stopping time. No regularity of the paths is needed, in contrast with
`MeasureTheory.measurable_stoppedValue`, which assumes progressive measurability.

## Main results

* `measurable_stoppedValue_on_grid`: `stoppedValue u τ` is `hτ.measurableSpace`-measurable when
  `u` is adapted and `τ` takes its values in a finite set of dates.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

stopping time, stopped value, adapted process, discrete grid, MSC 60G40
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

variable {Ω ι β : Type*} {m : MeasurableSpace Ω} [PartialOrder ι] [Nonempty ι]
  [MeasurableSpace β] {ℱ : Filtration ι m} {u : ι → Ω → β} {τ : Ω → WithTop ι}

/-- An adapted process stopped at a stopping time with values in a finite set of dates is
measurable for the σ-algebra of the stopping time. -/
theorem measurable_stoppedValue_on_grid (hu : Adapted ℱ u) (hτ : IsStoppingTime ℱ τ)
    {s : Finset ι} (hs : ∀ ω, τ ω ∈ WithTop.some '' (s : Set ι)) :
    Measurable[hτ.measurableSpace] (stoppedValue u τ) := by
  intro A hA
  have hpre : stoppedValue u τ ⁻¹' A = ⋃ i ∈ s, u i ⁻¹' A ∩ {ω | τ ω = i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop, stoppedValue]
    constructor
    · intro h
      obtain ⟨i, hi, hω⟩ := hs ω
      have hcoe : τ ω = (i : WithTop ι) := hω.symm
      rw [hcoe, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at h
      exact ⟨i, hi, h, hcoe⟩
    · rintro ⟨i, -, hi, hω⟩
      simpa only [hω, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hi
  have hτ_countable : (Set.range τ).Countable :=
    (s.finite_toSet.countable.image WithTop.some).mono (Set.range_subset_iff.mpr hs)
  rw [hpre]
  exact s.measurableSet_biUnion fun i _ ↦
    (hτ.measurableSet_inter_eq_iff (u i ⁻¹' A) i).2
      ((hu i hA).inter (hτ.measurableSet_eq_of_countable_range hτ_countable i))

end MathFinLib
