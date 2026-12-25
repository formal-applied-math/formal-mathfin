/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.GradientTrace
public import MathFinLib.Models.BlackScholes.American.Boundary.Problem.ContinuousBoundaryProblem

/-! # The canonical price satisfies the continuous-boundary pricing contract

Every field is proved for the usual-filtration stopping value. Unlike the
classical assembly, this theorem has no remaining boundary-smoothness premise.

## Main results

* `canonicalPrice_continuousBoundaryPutSolution`: for `0 < k` and `0 ≤ h ≤ k`, the canonical price
  `canonicalPrice k h`, read at `t.toNNReal`, with the canonical log boundary
  `canonicalLogBoundary k h` is a `ContinuousBoundaryPutSolution`.

## Tags

continuous boundary, pricing contract, classical solution, stopping value, American put, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

theorem canonicalPrice_continuousBoundaryPutSolution {k h : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    ContinuousBoundaryPutSolution k h (canonicalSurface k h)
      (canonicalLogBoundary k h) := by
  have hregion : canonicalContinuationRegion k h = continuationRegion (canonicalLogBoundary k h) :=
    canonicalContinuationRegion_eq_logBoundary hk hh hhk
  refine {
    rate_pos := hk
    dividend_nonneg := hh
    dividend_le_rate := hhk
    boundary_initial := canonicalLogBoundary_initial hk
    boundary_continuous := canonicalLogBoundary_continuousOn hk hh hhk
    toPutEnvelope := canonicalPrice_putEnvelope hk.le
    price_smooth := ?_
    exercise := ?_
    continuation := ?_
    equation := ?_
    smooth_fit := fun _ ht => canonicalPrice_smooth_fit hk hh hhk ht
    gradient_trace := fun _ ht => canonicalPrice_gradient_trace hk hh hhk ht
    decay := fun t _ => canonicalPrice_decay hk.le t.toNNReal }
  · rw [← hregion]
    exact canonicalPrice_contDiffOn hk.le
  · intro x t ht hx
    change canonicalPrice k h x t.toNNReal = _
    rw [(canonicalPrice_contact_iff_logBoundary hk hh hhk ht).mpr hx]
    exact putPayoff_of_nonpos (hx.trans (canonicalLogBoundary_neg hk hh hhk ht).le)
  · intro x t ht hx
    have hz : (x,t) ∈ canonicalContinuationRegion k h := by
      rw [hregion]
      exact ⟨ht,hx⟩
    exact hz.2
  · intro x t ht hx
    have hz : (x,t) ∈ canonicalContinuationRegion k h := by
      rw [hregion]
      exact ⟨ht,hx⟩
    exact canonicalPrice_continuation_pde hk.le hz

end MathFinLib.BlackScholes.AmericanPut.Stopping
