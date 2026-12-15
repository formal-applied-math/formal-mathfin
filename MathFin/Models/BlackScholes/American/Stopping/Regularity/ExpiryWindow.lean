/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Regularity.ConvexLowerComparison
public import MathFin.Models.BlackScholes.American.Boundary.Obstacle.ExpiryBarrier

/-! # The expiry barrier lies below the canonical price near expiry

The shrinking square-root barrier is compared directly with the stopping
price using its positive spatial curvature. No classical boundary regularity,
European asymptotic, or boundary convexity is assumed. This module proves only the comparison of
the barrier with `canonicalPrice`; the consequences for the exercise boundary
(`exists_boundary_sqrt_bound_of_window` and its corollaries) are in `Boundary/Obstacle/NearExpiry`.

## Main results

* `expiryBarrier_le_canonicalPrice`: for `0 < k`, `0 ≤ h ≤ k`, `T ≤ 1` and
  `(|k - h - 1| + k) √T ≤ 1/4`, the expiry barrier lies below the canonical price on the strip
  `-√t ≤ x ≤ √t`, `t ≤ T`.
* `canonicalPrice_exists_expiryBarrier_window`: for `0 < k` and `0 ≤ h ≤ k` there is some
  `T > 0` for which that comparison holds.

## Tags

near expiry, expiry barrier below the price, square-root barrier, American put,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology

theorem expiryBarrier_le_canonicalPrice {k h T : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (hT1 : T ≤ 1)
    (hsmall : (|k - h - 1| + k) * Real.sqrt T ≤ 1 / 4) :
    ∀ z ∈ twoSidedStrip (fun t => -Real.sqrt t) Real.sqrt T,
      expiryBarrier z.1 z.2 ≤ canonicalPrice k h z.1 z.2.toNNReal := by
  have hL : Continuous (fun t : ℝ => -Real.sqrt t) := Real.continuous_sqrt.neg
  have hR : Continuous Real.sqrt := Real.continuous_sqrt
  apply convex_subsolution_le_canonicalPrice_on_strip hk hh hhk hL hR
    (twoSidedStrip_isCompact hL hR (fun t _ => by linarith [Real.sqrt_nonneg t]))
    (expiryBarrier_continuousOn T) (fun _ _ ht _ _ _ => expiryBarrier_contDiffAt ht)
  · intro x t ht _ _ _
    rw [expiryBarrier_deriv2_x x ht]
    positivity
  · intro x t ht htT hl hr
    have he := expiryBarrier_subsolution hk.le ht (htT.trans hT1)
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htT)
        (add_nonneg (abs_nonneg _) hk.le)).trans hsmall) hl.le hr.le
    unfold pricingOperator dividendSpatialOperator at *
    dsimp only
    linarith
  · intro x _ _
    simpa only [expiryBarrier_zero] using
      (putPayoff_nonneg x).trans (canonicalPrice_bounds (h := h) hk.le x (Real.toNNReal 0)).1
  · intro t ht htT
    exact (expiryBarrier_left_le_payoff ht (htT.trans hT1)).trans
        (canonicalPrice_bounds hk.le _ t.toNNReal).1
  · intro t ht _
    simpa using (putPayoff_nonneg (Real.sqrt t)).trans
      (canonicalPrice_bounds (h := h) hk.le (Real.sqrt t) t.toNNReal).1

theorem canonicalPrice_exists_expiryBarrier_window {k h : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) :
    ∃ T : ℝ, 0 < T ∧ ∀ z ∈ twoSidedStrip (fun t => -Real.sqrt t) Real.sqrt T,
      expiryBarrier z.1 z.2 ≤ canonicalPrice k h z.1 z.2.toNNReal :=
  exists_expiryBarrier_window_of_le
    (p := fun x t => canonicalPrice k h x t.toNNReal) fun _ hT1 hsmall =>
    expiryBarrier_le_canonicalPrice hk hh hhk hT1 hsmall

end MathFin.BlackScholes.AmericanPut.Stopping
