/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.LateMaturity.TailContract
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.StrictFloor
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Put
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.StockConvexity

/-!
# Monotonicity of the canonical log exercise boundary

For the canonical American put with `0 < k` and `0 ≤ h`, the log exercise boundary is
antitone in time to expiry.

## Main results

* `canonical_antitone`: the canonical log-boundary is antitone on `(0, ∞)`.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, convexity, recovery time, dividend yield, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open Hyper
variable {k h c d T : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem canonical_antitone (hk : 0 < k) (hh : 0 ≤ h) :
    AntitoneOn (canonicalLogBoundary k h) (Ioi 0) := by
  intro s hs t ht hst
  exact Real.log_le_log ((floor_pos hk h).trans_le (stock_floor hk hh ht))
    (canonicalStockBoundary_antitone hk.le hst)

end
end MathFin.BlackScholes.AmericanPut.Geometry
