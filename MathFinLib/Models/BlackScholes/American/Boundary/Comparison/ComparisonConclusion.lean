/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Boundary.Comparison.ComparisonAssembly
public import MathFinLib.Models.BlackScholes.American.Boundary.Comparison.ComparisonUnimodality

/-!
# Weak logarithmic boundary curvature for the classical pricing contract

The comparison interval invariant is now supplied by the direct three-point
maximum principle. This proves the normalized classical-solution claim, with
no extra expiry, speed, interval, zero-count, or derivative-trace premise.

Identification of this classical contract with the canonical continuous-time
American value is separate. Strict logarithmic curvature is not asserted.
The modular stock-curvature consequence below takes strict speed as an argument;
`StrictBoundarySpeed` proves it and `StockConclusion` supplies the final result.

## Main results

* `dividend_log_curvature`: for every `DividendPutSolution`, the exercise boundary satisfies
  `0 ≤ b''(t)` for all `t > 0` (weak, not strict, logarithmic curvature).
* `dividend_curvature_claim`: the same weak curvature claim as the closed statement
  `DividendCurvatureClaim`.

## Tags

log curvature, exercise boundary convexity, maximum principle, classical solution, Liu range,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Boundary.Comparison

open Set
open scoped Topology

theorem dividend_log_curvature {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution k h p b) : ∀ t, 0 < t → 0 ≤ deriv (deriv b) t :=
  dividend_curvature_of_comparison_inputs hp
    (fun _ _ hc hd _ ht => straightDifference_positive_interval hp hc hd.le ht)

theorem dividend_curvature_claim : DividendCurvatureClaim := by
  intro k h p b hp
  exact dividend_log_curvature hp

theorem stock_curvature_of_strict_speed {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution k h p b) (hspeed : ∀ t, 0 < t → deriv b t < 0)
    {E σ expiry T : ℝ} (hE : 0 < E) (hσ : 0 < σ) (hT : T < expiry) :
    0 < deriv (deriv (stockBoundary E σ expiry b)) T :=
  stock_curvature_of_comparison_inputs hp hspeed
    (fun _ _ hc hd _ ht => straightDifference_positive_interval hp hc hd.le ht) hE hσ hT

end MathFinLib.BlackScholes.AmericanPut.Boundary.Comparison
