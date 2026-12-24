/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The mean square increment of a nonnegative submartingale step

If `0 ≤ X ≤ E[Y | m]` with `X` known at `m` and both square-integrable, then
`E[(Y − X)²] ≤ E[Y²] − E[X²]`: the mean square increment is at most the increase of the second
moment. For a martingale step, `X = E[Y | m]`, this is an equality.

## Main results

* `integral_sq_sub_le_of_le_condExp`: the inequality above.

## References

* [D. Williams, *Probability with Martingales*][Williams1991], §12.1

## Tags

submartingale, conditional expectation, second moment, orthogonal increments, MSC 60G42, MSC 60G48
-/

@[expose] public section

open MeasureTheory

namespace MathFinLib

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}

/-- **The mean square increment of a nonnegative submartingale step is at most the increase of its
second moment.** -/
theorem integral_sq_sub_le_of_le_condExp (hm : m ≤ m₀) (hXm : StronglyMeasurable[m] X)
    (h0 : 0 ≤ᵐ[μ] X) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hle : X ≤ᵐ[μ] μ[Y | m]) :
    ∫ ω, (Y ω - X ω) ^ 2 ∂μ ≤ (∫ ω, Y ω ^ 2 ∂μ) - ∫ ω, X ω ^ 2 ∂μ := by
  have hXY : Integrable (X * Y) μ := hX.integrable_mul hY
  have hcross : ∫ ω, X ω ^ 2 ∂μ ≤ ∫ ω, (X * Y) ω ∂μ := by
    rw [← integral_condExp hm (f := X * Y), integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left hXm hXY (hY.integrable one_le_two))]
    refine integral_mono_ae hX.integrable_sq (hX.integrable_mul (hY.condExp one_le_two)) ?_
    filter_upwards [h0, hle] with ω h hω
    change X ω ^ 2 ≤ X ω * μ[Y | m] ω
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hω h
  have hrew (ω : Ω) : (Y ω - X ω) ^ 2 = Y ω ^ 2 - 2 * (X * Y) ω + X ω ^ 2 := by
    rw [Pi.mul_apply]; ring
  have h2 : Integrable (fun ω ↦ 2 * (X * Y) ω) μ := hXY.const_mul 2
  have hsub : Integrable (fun ω ↦ Y ω ^ 2 - 2 * (X * Y) ω) μ := hY.integrable_sq.sub h2
  simp_rw [hrew]
  rw [integral_add hsub hX.integrable_sq, integral_sub hY.integrable_sq h2, integral_const_mul]
  linarith only [hcross]

end MathFinLib
