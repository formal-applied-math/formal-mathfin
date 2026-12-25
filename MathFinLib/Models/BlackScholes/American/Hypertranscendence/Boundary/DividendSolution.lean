/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Boundary.Brownian
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ContinuousContract

/-!
# The canonical dividend put as a classical solution

Positive-time analyticity supplies the boundary smoothness of the existing classical contract.
Continuity at expiry is inherited from the continuous contract in the regime `0 ≤ h ≤ k`.

## Main results

* `canonicalPrice_dividendPutSolution`: the canonical price and boundary satisfy the classical
  contract.
* `normalizedExistence`: the zero-dividend case supplies a canonical witness.
* `deriv_deriv_brownianUsualExerciseBoundary_pos`: the second derivative of the exercise boundary in
  the time to expiry is positive.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
  supplies the boundary analyticity used here.
* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]

## Tags

American put, free boundary, classical solution, MSC 35R35
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Boundary
open scoped ContDiff

/-- The canonical stopping price is a classical dividend put solution when `0 ≤ h ≤ k`. -/
theorem canonicalPrice_dividendPutSolution {k h : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    DividendPutSolution k h (fun x t => canonicalPrice k h x t.toNNReal)
      (canonicalLogBoundary k h) := by
  refine ⟨canonicalPrice_continuousBoundaryPutSolution hk hh hhk, ?_⟩
  intro t ht
  have hanalytic := (Complex.reCLM.analyticAt _).comp ((Hyper.maturityBoundaries_analyticOnNhd hk
    hh).1 t ht)
  exact hanalytic.contDiffAt.contDiffWithinAt

/-- The canonical zero-dividend value and boundary witness the normalized existence claim. -/
theorem normalizedExistence : NormalizedExistenceClaim :=
  fun k hk ↦ ⟨(fun x t => canonicalPrice k 0 x t.toNNReal), canonicalLogBoundary k 0,
    canonicalPrice_dividendPutSolution hk le_rfl hk.le⟩

/-- For `0 < r`, `0 ≤ q ≤ r`, `0 < K` and `0 < σ` the exercise boundary of the American put has a
positive second derivative in the time to expiry, at each positive time. -/
theorem deriv_deriv_brownianUsualExerciseBoundary_pos {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) :
    0 < deriv (deriv fun s : ℝ ↦ brownianUsualExerciseBoundary K r q σ s.toNNReal) τ :=
  have ⟨hk, hh, hhk⟩ := normalized_dividend_regime hr hq hqr hσ
  (brownianUsual_boundary_conclusions (canonicalPrice_dividendPutSolution hk hh hhk)
    hK hr.le hσ hτ).2

end MathFinLib.BlackScholes.AmericanPut.Stopping
