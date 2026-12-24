/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.SubFinite

/-!
# Bounded densities

A measure below a finite measure `μ` has a density with respect to `μ` that is at most `1` at every
point, not only almost everywhere. So the two parts of a finite measure `μ₁ + μ₂` have the densities
`f` and `1 - f`, which are weights of a mixture at each point. Conversely, a change of measure with
a bounded density keeps every integrable function integrable.

## Main results

* `exists_withDensity_eq_of_le`: a measure below `μ` is `μ.withDensity f` with `f ≤ 1`.
* `exists_withDensity_eq_of_eq_add`: the two parts of a finite measure have densities `f` and
  `1 - f`.
* `integrable_and_integral_withDensity_of_le`: a function integrable under `μ` is integrable under
  a measure with a bounded real density, and its integral is that of its product with the density.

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

/-- A bounded nonnegative density keeps integrable functions integrable and multiplies them. -/
theorem integrable_and_integral_withDensity_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Ω → ℝ} {K : ℝ} (hWm : Measurable W) (hW0 : 0 ≤ᵐ[μ] W)
    (hWK : ∀ᵐ ω ∂μ, W ω ≤ K) {f : Ω → E} (hf : Integrable f μ) :
    Integrable f (μ.withDensity fun ω ↦ ENNReal.ofReal (W ω)) ∧
      ∫ ω, f ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (W ω)) = ∫ ω, W ω • f ω ∂μ := by
  have htop : ∀ᵐ ω ∂μ, ENNReal.ofReal (W ω) < ∞ := ae_of_all _ fun ω ↦ ENNReal.ofReal_lt_top
  have h : (fun ω ↦ (ENNReal.ofReal (W ω)).toReal • f ω) =ᵐ[μ] fun ω ↦ W ω • f ω :=
    hW0.mono fun ω hω ↦ congrArg (· • f ω) (ENNReal.toReal_ofReal hω)
  rw [integrable_withDensity_iff_integrable_smul' hWm.ennreal_ofReal htop,
    integral_withDensity_eq_integral_toReal_smul hWm.ennreal_ofReal htop, integral_congr_ae h,
    integrable_congr h]
  refine ⟨hf.bdd_smul K hWm.aestronglyMeasurable ?_, rfl⟩
  filter_upwards [hW0, hWK] with ω h₀ h₁
  exact (Real.norm_of_nonneg h₀).trans_le h₁

end MathFinLib
