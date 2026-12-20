/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.IntegralBase

/-!
# Interval integrals on the nonnegative time axis

## Main results

* `MathFinLib.ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral`: change variables
  along the embedding `ℝ≥0 → ℝ` to read a time-measure integral as a real interval integral.
* `MathFinLib.ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval`: the zero-anchored version
  for a function on `ℝ≥0`.

## Tags

Lebesgue time measure, change of variables, interval integral, MSC 28A25
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MathFinLib
namespace ItoIntegralL2

/-- Change variables along the coercion from `ℝ≥0` to `ℝ` on the time interval `(a, b]`. -/
theorem setIntegral_timeMeasure_Ioc_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ u in Ioc a b, g (u : ℝ) ∂timeMeasure = ∫ x in (a : ℝ)..(b : ℝ), g x := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hab)]
  have he := measurableEmbedding_nnrealCoe
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext s; simp
  rw [← hpre, ← he.setIntegral_map, timeMeasure, he.map_comap,
    Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := by
    rintro x ⟨hx, -⟩
    exact ⟨⟨x, (a.coe_nonneg.trans hx.le)⟩, rfl⟩
  rw [inter_eq_left.mpr hsub]

end ItoIntegralL2

namespace ItoIntegralProcessGeneral

open ItoIntegralL2

/-- A `timeMeasure` integral on `(0, T]` is the real interval integral of the integrand
extended to `ℝ` by `Real.toNNReal`. -/
theorem timeMeasure_Ioc_eq_interval {g : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, g s ∂timeMeasure = ∫ x in (0 : ℝ)..(T : ℝ), g (Real.toNNReal x) := by
  simpa only [NNReal.coe_zero, Real.toNNReal_coe] using
    setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := 0) (b := T) zero_le (fun x ↦ g x.toNNReal)

end ItoIntegralProcessGeneral
end MathFinLib
