/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shrinking events on an atomless probability space

Suppose every event of positive measure splits into two events of positive measure. Then there
is a decreasing sequence of events of positive measure whose intersection is null. Mathlib's
`NoAtoms` asks only that points be null, which is a weaker condition on a general space.

## Main results

* `exists_antitone_events_of_atomless`

## References

* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Chapter 2.

## Tags

atomless measure, decreasing events, null intersection, MSC 28A12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- An atomless probability space, in the sense that every event of positive probability splits
into two of positive probability, has events of positive probability shrinking to a null set. -/
theorem exists_antitone_events_of_atomless
    (h : ∀ B : Set Ω, MeasurableSet B → P B ≠ 0 →
      ∃ C ⊆ B, MeasurableSet C ∧ P C ≠ 0 ∧ P (B \ C) ≠ 0) :
    ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧ Antitone A ∧ (∀ n, P (A n) ≠ 0) ∧
      P (⋂ n, A n) = 0 := by
  -- every event of positive probability has a part of positive, at most half, probability
  have half (B : {B : Set Ω // MeasurableSet B ∧ P B ≠ 0}) :
      ∃ C : {B : Set Ω // MeasurableSet B ∧ P B ≠ 0}, C.1 ⊆ B.1 ∧ 2 * P C.1 ≤ P B.1 := by
    obtain ⟨C, hCB, hC, h₁, h₂⟩ := h B.1 B.2.1 B.2.2
    have hsum : P C + P (B.1 \ C) = P B.1 := by
      rw [← measure_inter_add_sdiff B.1 hC, inter_eq_right.mpr hCB]
    rcases le_total (P C) (P (B.1 \ C)) with hle | hle
    · exact ⟨⟨C, hC, h₁⟩, hCB, by rw [two_mul]; exact (add_le_add le_rfl hle).trans_eq hsum⟩
    · exact ⟨⟨B.1 \ C, B.2.1.diff hC, h₂⟩, sdiff_subset,
        by rw [two_mul]; exact (add_le_add hle le_rfl).trans_eq hsum⟩
  choose f hsub hhalf using half
  let A (n : ℕ) := f^[n] ⟨univ, MeasurableSet.univ, by simp⟩
  have hA (n : ℕ) : A (n + 1) = f (A n) := Function.iterate_succ_apply' f n _
  have hmass (n : ℕ) : P (A n).1 ≤ 2⁻¹ ^ n := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [hA, pow_succ']
      refine le_trans ?_ (mul_le_mul_right ih 2⁻¹)
      rw [mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
      exact hhalf _
  refine ⟨fun n ↦ (A n).1, fun n ↦ (A n).2.1,
    antitone_nat_of_succ_le fun n ↦ by rw [hA]; exact hsub _, fun n ↦ (A n).2.2, ?_⟩
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)) fun n ↦ ?_) bot_le
  exact (measure_mono (iInter_subset _ n)).trans (hmass n)

end MathFinLib
