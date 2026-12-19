/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailStrict
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.Identity
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailPhysical


/-!
# The exercise boundary in market units

For strike `K > 0`, rate `r > 0`, dividend yield `q ≥ 0` and volatility `σ > 0`, `physicalLog`
and `physicalStock` are the exercise boundary of the Brownian stopping problem as a function
of time to expiry, in log units relative to the strike and in stock units.

## Main definitions

* `physicalLog`: `τ ↦ log (B τ / K)`.
* `physicalStock`: `τ ↦ B τ`.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, strict convexity, certificate, physical units, MSC 35R35,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

variable {K r q σ u v D : ℝ}

/-- The physical exercise boundary at time to expiry `τ`, in log units relative to the
strike: `log (brownianUsualExerciseBoundary K r q σ τ.toNNReal / K)`. -/
def physicalLog (K r q σ τ : ℝ) : ℝ :=
  Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal/K)

/-- The physical exercise boundary at time to expiry `τ`:
`brownianUsualExerciseBoundary K r q σ τ.toNNReal`. -/
def physicalStock (K r q σ τ : ℝ) : ℝ :=
  brownianUsualExerciseBoundary K r q σ τ.toNNReal

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
