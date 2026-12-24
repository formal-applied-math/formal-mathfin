/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Weights and the complex heat kernel on the open half-plane

Radial weight functions used to bound the wall integral equation, and the one-sided heat kernel
`d / (2 √π u^{3/2}) exp (-d² / (4u))` at complex `d` and `u`, with the principal square root
of `u`.

## Main definitions

* `amp r`: the power `r^{3/2}`, written `r * √r`.
* `shape r`: the decay weight `(1 + r)^{-3/2}`.
* `fringe r`: the weight `min r 1 / r^{3/2}`.
* `small r`: the weight `√(min r 1)`.
* `kernel d u`: the complex one-sided heat kernel in displacement `d` and time `u`.

## Main results

* `shape_pos`, `shape_anti`, `shape_le`: on `[0, ∞)`, `shape` is positive, antitone and at most
  `1`.
* `amp_pos`, `amp_mono`, `fringe_pos`, `small_pos`: positivity and monotonicity of the weights.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat kernel, complex heat kernel, weights, half-plane, MSC 35K10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- The power `r^{3/2}`, written as `r * √r`. -/
def amp (r : ℝ) : ℝ := r * Real.sqrt r
/-- The decay weight `(1 + r)^{-3/2}`. -/
def shape (r : ℝ) : ℝ := (amp (1+r))⁻¹
/-- The weight `min r 1 / r^{3/2}`. -/
def fringe (r : ℝ) : ℝ := min r 1 / amp r
/-- The weight `√(min r 1)`. -/
def small (r : ℝ) : ℝ := Real.sqrt (min r 1)

/-- The one-sided heat kernel `d / (2 √π u^{3/2}) exp (-d² / (4u))` at complex displacement `d`
and complex time `u`, with `u^{1/2}` the principal complex power. -/
def kernel (d u : ℂ) : ℂ :=
  d / (2 * (Real.sqrt Real.pi : ℂ) * (u * u ^ (1/2:ℂ))) * Complex.exp (-(d^2) / (4*u))

theorem amp_pos {r : ℝ} (hr : 0 < r) : 0 < amp r := by unfold amp; positivity

theorem amp_mono {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) : amp r ≤ amp s :=
  mul_le_mul hs (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (hr.trans hs)

theorem shape_pos {r : ℝ} (hr : 0 ≤ r) : 0 < shape r := by
  exact inv_pos.mpr (amp_pos (by linarith : 0 < 1+r))

theorem shape_anti {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) : shape s ≤ shape r :=
  inv_anti₀ (amp_pos (by linarith : 0 < 1+r))
    (amp_mono (by linarith) (by linarith))

theorem shape_le {r : ℝ} (hr : 0 ≤ r) : shape r ≤ 1 := by
  simpa [shape,amp] using shape_anti le_rfl hr

theorem fringe_pos {r : ℝ} (hr : 0 < r) : 0 < fringe r :=
  div_pos (lt_min hr one_pos) (amp_pos hr)

theorem small_pos {r : ℝ} (hr : 0 < r) : 0 < small r := Real.sqrt_pos.2 (lt_min hr one_pos)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
