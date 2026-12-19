/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.PickContinuation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakCarry


/-! # The real log gap of the stopping boundary

In the canonical normalization with rate `k > 0` and dividend yield `h ≥ 0`, `realLogGap` is
the gap between the log exercise boundary and the log of its perpetual level, as a real
function of time.

## Main definitions

* `realLogGap`: the log exercise boundary minus the log of its perpetual level.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, complete monotonicity, Pick function, Laplace transform,
MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Stopping Filter
open scoped Topology ContDiff
noncomputable section

variable {k h T : ℝ}

/-- The log exercise boundary minus the log of its perpetual level `floorBoundary k h`, in
normalized maturity. -/
def realLogGap (k h t : ℝ) := canonicalLogBoundary k h t - Real.log (floorBoundary k h)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
