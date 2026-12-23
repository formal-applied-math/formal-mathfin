/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.SubFinite

/-!
# Densities with values in `[0, 1]`

A measure below a finite measure `μ` has a density with respect to `μ` that is at most `1` at every
point, not only almost everywhere. So the two parts of a finite measure `μ₁ + μ₂` have the densities
`f` and `1 - f`, which are weights of a mixture at each point.

## Main results

* `exists_withDensity_eq_of_le`: a measure below `μ` is `μ.withDensity f` with `f ≤ 1`.
* `exists_withDensity_eq_of_eq_add`: the two parts of a finite measure have densities `f` and
  `1 - f`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §32

## Tags

Radon–Nikodym density, domination, mixture, MSC 28A50, MSC 60A10
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- A measure below a finite measure has a density with values in `[0, 1]`. -/
theorem exists_withDensity_eq_of_le [IsFiniteMeasure μ] (h : ν ≤ μ) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∀ ω, f ω ≤ 1) ∧ μ.withDensity f = ν := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ h
  refine ⟨fun ω ↦ min (ν.rnDeriv μ ω) 1, (Measure.measurable_rnDeriv _ _).min measurable_const,
    fun ω ↦ min_le_right _ _, (withDensity_congr_ae ?_).trans
      (Measure.withDensity_rnDeriv_eq ν μ h.absolutelyContinuous)⟩
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with ω hω
  exact min_eq_left hω

/-- The two parts of a finite measure `μ = μ₁ + μ₂` have densities `f` and `1 - f`. -/
theorem exists_withDensity_eq_of_eq_add {μ₁ μ₂ : Measure Ω} [IsFiniteMeasure μ]
    (h : μ = μ₁ + μ₂) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∀ ω, f ω ≤ 1) ∧ μ.withDensity f = μ₁ ∧
      μ.withDensity (fun ω ↦ 1 - f ω) = μ₂ := by
  have hle : μ₁ ≤ μ := h ▸ Measure.le_add_right le_rfl
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hle
  obtain ⟨f, hf, hf1, hμ⟩ := exists_withDensity_eq_of_le hle
  have : IsFiniteMeasure (μ.withDensity f) := by rwa [hμ]
  refine ⟨f, hf, hf1, hμ, ?_⟩
  have := Measure.withDensity_sub_of_le (μ := μ) (f := 1) hf (ae_of_all _ hf1)
  rw [withDensity_one, hμ] at this
  exact this.trans (by rw [h, add_comm, Measure.add_sub_cancel])

end MathFinLib
