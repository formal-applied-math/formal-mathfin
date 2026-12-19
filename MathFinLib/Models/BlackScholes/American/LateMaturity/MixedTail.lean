/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Put
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.StrictFloor
public import Mathlib.Analysis.Calculus.LHopital


/-! # The tail weight of the exercise-boundary gap

This module defines the weight `t √t e^{ρ t}` that normalizes the large-time tail of the gap
between the canonical log exercise boundary and the perpetual level.

## Main definitions

* `tailWeight`: the weight `t √t e^{ρ t}`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

finite differences, exercise boundary, asymptotics, positivity, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
open Filter MeasureTheory Hyper Stopping
open scoped Topology
noncomputable section

/-- The weight `t √t e^{ρ t}`. -/
def tailWeight (ρ t : ℝ) := t * Real.sqrt t * Real.exp (ρ*t)

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
