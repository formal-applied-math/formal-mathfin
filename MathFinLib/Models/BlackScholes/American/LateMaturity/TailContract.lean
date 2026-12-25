/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailContinuity

/-! # The canonical price as a tail solution

For `0 < k < h`, the canonical price together with the right boundary (the canonical log
boundary for `t > 0`, extended by the expiry wall at `t = 0`) satisfies every field of
`TailSolution`.

## Main results

* `canonicalPrice_tailSolution`: the canonical price, read at `t.toNNReal`, and `rightBoundary k h`
  form a `TailSolution k h`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, free boundary problem, dividend yield, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Filter Stopping Boundary Hyper
open scoped Topology ContDiff

/-- The stopping solution with its positive-time boundary extended to the
right expiry limit, in the regime where the dividend exceeds the rate. -/
theorem canonicalPrice_tailSolution {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    TailSolution k h (canonicalSurface k h) (rightBoundary k h) := by
  have hh := (hk.trans hkh).le
  have hcontinue (x t : ℝ) (ht : 0 < t) (hx : rightBoundary k h t < x) :
      putPayoff x < canonicalPrice k h x t.toNNReal := by
    rw [rightBoundary_eq ht] at hx
    exact lt_of_le_of_ne (canonicalPrice_bounds hk.le x t.toNNReal).1
      (fun he => hx.not_ge ((weak_contact hk hh ht).mp he.symm))
  refine {
    rate_pos := hk
    dividend_nonneg := hh
    dividend_gt_rate := hkh
    boundary_initial := by simp [rightBoundary]
    wall_bound := rightBoundary_le_wall hk hkh
    boundary_continuous := rightBoundary_continuousOn hk hkh
    price_continuous := (canonicalPrice_clamped_continuous hk.le).continuousOn
    price_smooth := (canonicalPrice_contDiffOn hk.le).mono
      (fun z hz => ⟨hz.1, hcontinue z.1 z.2 hz.1 hz.2⟩)
    initial := fun x => by
      change canonicalPrice k h x (0 : ℝ).toNNReal = putPayoff x
      simpa only [Real.toNNReal_zero] using canonicalPrice_initial hk.le x
    dominates := fun x t _ => (canonicalPrice_bounds hk.le x t.toNNReal).1
    bounded := fun x t _ => (canonicalPrice_bounds hk.le x t.toNNReal).2
    exercise := ?_
    continuation := hcontinue
    equation := fun x t ht hx => canonicalPrice_continuation_pde hk.le
      ⟨ht, hcontinue x t ht hx⟩
    smooth_fit := ?_
    gradient_trace := ?_
    decay := fun t _ => canonicalPrice_decay hk.le t.toNNReal }
  · intro x t ht hx
    rw [rightBoundary_eq ht] at hx
    exact weak_exercise_value hk hh ht hx
  · intro t ht
    rw [rightBoundary_eq ht]
    exact (weak_smooth_fit hk hh ht).hasDerivWithinAt
  · intro t ht
    rw [rightBoundary_eq ht]
    have hd : Continuous (deriv (fun y => canonicalPrice k h y t.toNNReal)) := by
      have he : deriv (fun y => canonicalPrice k h y t.toNNReal) =
          (deriv (fun y => canonicalIntrinsicPremium k h y t) - Real.exp) := by
        funext x
        rw [Pi.sub_apply, weak_premium_deriv hk hh ht, add_sub_cancel_right]
      rw [he]
      exact (weak_gradient_cont hk hh ht).sub Real.continuous_exp
    have hl := hd.tendsto (canonicalLogBoundary k h t)
    rw [(weak_smooth_fit hk hh ht).deriv] at hl
    exact hl.mono_left nhdsWithin_le_nhds

end MathFinLib.BlackScholes.AmericanPut.Geometry
