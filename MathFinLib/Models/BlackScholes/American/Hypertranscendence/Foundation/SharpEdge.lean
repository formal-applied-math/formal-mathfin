/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.SharpLower
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.PositiveSheet
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Put
public import Mathlib.Analysis.Calculus.LHopital

/-! # A sharp lower bound for the weighted gap of the actual exercise boundary

The canonical log gap satisfies the lower bound
`c ≤ t √t exp (speed k h ^ 2 t) (logBoundary t - log floor)` for `t ≥ 1`. The statement uses
only the actual exercise boundary and no continuation hypothesis.

## Main results

* `exists_pos_le_weighted_logGap`: for `k > 0`, `h ≥ 0`, some `c > 0` bounds the weighted log gap
  from below for `t ≥ 1`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, Laplace transform, branch point, singularity,
MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Geometry Stopping Filter
open scoped Topology
noncomputable section

variable {k h : ℝ}

theorem exists_pos_le_weighted_logGap (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → 0 < t →
      c ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
        (canonicalLogBoundary k h t - Real.log (floorBoundary k h)) := by
  let v := speed k h
  let C := lowerCoeff v (perpetualExponent k h) (Real.log (floorBoundary k h))
  have hc : 0 < C := lowerCoeff_pos ((perpetualExponent_pos (h := h) hk)) (floor_log_neg hk h)
  refine ⟨C/4,by positivity,?_⟩
  intro t ht hp
  have he : Real.exp (3/2*Real.log (1+t)) = (1+t)*Real.sqrt (1+t) := by
    rw [show 3/2*Real.log (1+t) = Real.log (1+t) + Real.log (1+t)*(1/2) by ring,
      Real.exp_add, Real.exp_log (by positivity), Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity)]
  have hr : Real.sqrt (1+t) ≤ 2*Real.sqrt t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt hp.le]⟩
  have hlim : Real.exp (3/2*Real.log (1+t)) ≤ 4*(t*Real.sqrt t) := by
    rw [he]
    nlinarith only [mul_le_mul (show 1+t ≤ 2*t by linarith) hr
      (Real.sqrt_nonneg _) (by positivity)]
  have heq : tailScale v t * (Real.exp (v^2*t) * Real.exp (3/2*Real.log (1+t))) = 1 := by
    unfold tailScale
    rw [← Real.exp_add, ← Real.exp_add, show -(v^2)*t - 3/2*Real.log (1+t) +
      (v^2*t + 3/2*Real.log (1+t)) = 0 by ring, Real.exp_zero]
  have hsc : 0 < tailScale v t := Real.exp_pos _
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlim (Real.exp_pos (v^2*t)).le) hsc.le
  rw [heq] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (lowerCoeff_tailScale_le_canonicalLogBoundary_gap hk hh hp)
    (by positivity : 0 ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t)))
  change C/4 ≤ t * Real.sqrt t * Real.exp (v^2*t) * (C * tailScale v t)
  linarith only [mul_le_mul_of_nonneg_left hm hc.le]

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
