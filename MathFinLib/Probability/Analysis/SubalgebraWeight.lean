/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weights which are measurable for a smaller σ-algebra

An inequality between the integrals of two functions over all events of a σ-algebra `m'` passes to
the integrals with a weight which is measurable for `m'`. The functions themselves need only be
measurable for a larger σ-algebra. In a filtration `m'` is what is known at a date, and the weight
is a density or a number of units held from that date on.

## Main results

* `MeasureTheory.lintegral_mul_le_of_forall_setLIntegral_le`: the inequality with a weight.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §34

## Tags

conditional expectation, sub-σ-algebra, trimmed measure, density, MSC 28A25, MSC 60A10
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal

/-- If the integrals of `f` over all events of a σ-algebra `m'` are at most those of `h`, then the
same holds for the integrals with a nonnegative weight which is measurable for `m'`. -/
theorem lintegral_mul_le_of_forall_setLIntegral_le {Ω : Type*} {m' m : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m' ≤ m) {f h g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hh : AEMeasurable h μ) (hg : Measurable[m'] g)
    (hle : ∀ A, MeasurableSet[m'] A → ∫⁻ ω in A, f ω ∂μ ≤ ∫⁻ ω in A, h ω ∂μ) :
    ∫⁻ ω, g ω * f ω ∂μ ≤ ∫⁻ ω, g ω * h ω ∂μ := by
  have h1 {u : Ω → ℝ≥0∞} (hu : AEMeasurable u μ) :
      ∫⁻ ω, g ω * u ω ∂μ = ∫⁻ ω, g ω ∂(μ.withDensity u).trim hm := by
    rw [lintegral_trim hm hg,
      lintegral_withDensity_eq_lintegral_mul₀ hu (hg.mono hm le_rfl).aemeasurable]
    exact lintegral_congr fun ω ↦ mul_comm _ _
  rw [h1 hf, h1 hh]
  refine lintegral_mono' (Measure.le_iff.2 fun A hA ↦ ?_) le_rfl
  rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm A hA),
    withDensity_apply _ (hm A hA)]
  exact hle A hA

end MeasureTheory
