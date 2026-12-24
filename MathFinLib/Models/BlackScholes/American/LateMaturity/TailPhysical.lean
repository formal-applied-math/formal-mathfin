/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.BoundaryPhysicalUnits
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailRecovery

/-!
# Physical maturities for all nonnegative yields

For strike `K > 0`, rate `r > 0`, dividend yield `q ≥ 0` and volatility `σ > 0`, the exercise
boundary `brownianUsualExerciseBoundary K r q σ` of the Brownian stopping problem at time to
expiry `τ > 0` equals `K` times the canonical boundary with normalized rates `2 r / σ ^ 2`,
`2 q / σ ^ 2` at time `σ ^ 2 τ / 2`. Statements about the canonical boundary therefore
transfer to physical time.

## Main results

* `physical_normalization`: the boundary is `K * exp` of the canonical log boundary. For the stock
  boundary and the log boundary see `brownianUsualExerciseBoundary_eq_scaled_canonical` and
  `brownianUsualLogBoundary_normalization`, which put no sign on the yield.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, convexity, physical units, time to expiry, dividend yield,
MSC 35R35, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem physical_normalization {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal =
      K*Real.exp
        (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ)) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  rw [brownianUsualExerciseBoundary_eq_scaled_canonical hK hr.le hσ hτ,
    Hyper.weak_exp_boundary hk hh (by positivity)]

variable {K r q σ L : ℝ}

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
