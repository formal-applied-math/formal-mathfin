/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ComparisonIntervals
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ContinuousContract
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ExpiryWindow
public import MathFinLib.Models.BlackScholes.American.Boundary.Obstacle.NearExpiry
public import MathFinLib.Probability.Analysis.Parabolic.LineIntervalConvexity

/-! # Convexity of the canonical logarithmic exercise boundary

This is a convex-function statement for the constructed usual-filtration
stopping value, without a boundary-smoothness or classical-solution premise.
It does not assert existence of classical boundary second derivatives or
strict logarithmic curvature.

## Main results

* `canonicalLogBoundary_convexOn`: for `0 < k` and `0 ≤ h ≤ k`, the canonical log boundary is
  convex on `(0, ∞)`.

## Tags

log boundary convexity, exercise boundary, convex boundary, American put, stopping value, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology

theorem canonicalLogBoundary_convexOn {k h : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) : ConvexOn ℝ (Ioi 0) (canonicalLogBoundary k h) := by
  apply convexOn_of_negative_line_intervals
    (fun _ ht => canonicalLogBoundary_neg hk hh hhk ht)
    ((canonicalLogBoundary_antitoneOn hk hh hhk).mono (Ioi_subset_Ici_self))
  · intro c T _ hT
    have hnear := boundary_below_linear_eventually_of_sqrt_bound
      ((canonicalPrice_continuousBoundaryPutSolution hk hh hhk).exists_boundary_sqrt_bound_of_window
        (canonicalPrice_exists_expiryBarrier_window hk hh hhk)) c
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hless : ∀ᶠ t : ℝ in 𝓝[>] 0, t < T := nhdsWithin_le_nhds (Iio_mem_nhds hT)
    exact (hpos.and (hless.and hnear)).exists
  · intro c d hc hd
    exact canonicalLogBoundary_below_line_time_interval hk hh hhk hc hd

end MathFinLib.BlackScholes.AmericanPut.Stopping
