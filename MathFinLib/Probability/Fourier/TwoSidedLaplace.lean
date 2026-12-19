/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The two-sided Laplace transform

The transform integrates over the whole real line with kernel `exp (-z * t)`.

## Main definitions

* `exponentialTilt`: multiply a density by the real-parameter Laplace kernel.
* `twoSidedLaplace`: the full-line transform of a complex-valued function.

## Tags

Laplace transform, complex analysis, MSC 44A10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

/-- Multiply a density by `x ↦ exp (-t * x)`. -/
noncomputable def exponentialTilt (t : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * x) * f x

/-- The two-sided Laplace transform with kernel `exp (-z * t)`. -/
noncomputable def twoSidedLaplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-z * t) * f t

end MathFinLib
