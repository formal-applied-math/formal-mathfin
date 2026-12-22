/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.CanonicalMaster
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Analyticity of the first sheet in the frequency variable

Let `v = speed k h` and `pickRate k h w = v ^ 2 - w ^ 2`. The first sheet
`firstSheet k h (balanceEntire k h)` is analytic at every `w` where the rate is nonzero and has
real part below `2 v ^ 2`.

## Main definitions

* `pickRate`: the rate `speed k h ^ 2 - w ^ 2`.

## Main results

* `pickRate_analyticAt`: the rate is analytic in the frequency variable.
* `pick_sheet_analytic`: the first sheet is analytic where the rate is nonzero and has real part
  below `2 v ^ 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

analytic continuation, rate transform, Pick function, exercise boundary, MSC 44A10, MSC 35R35
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Set Filter MeasureTheory Stopping
open scoped Topology
noncomputable section

variable {k h p : ℝ}

/-- The rate `speed k h ^ 2 - w ^ 2` attached to the frequency variable `w`. -/
def pickRate (k h : ℝ) (w : ℂ) : ℂ := (speed k h : ℂ)^2 - w^2

theorem pickRate_analyticAt (k h : ℝ) (w : ℂ) : AnalyticAt ℂ (pickRate k h) w :=
  analyticAt_const.sub (analyticAt_id.pow 2)

theorem pick_sheet_analytic (hk : 0 < k) (hh : 0 ≤ h)
    {w : ℂ} (hne : pickRate k h w ≠ 0) (hw : (pickRate k h w).re < 2*speed k h ^ 2) :
    AnalyticAt ℂ (firstSheet k h (balanceEntire k h)) w := by
  have hr : AnalyticAt ℂ (fun u => u - (speed k h:ℂ)) w :=
    analyticAt_id.sub analyticAt_const
  have hn : AnalyticAt ℂ (fun u : ℂ => balanceEntire k h (u - speed k h)) w :=
    (balanceEntire_analytic k h _ (mem_univ _)).comp hr
  refine (hn.div (pickRate_analyticAt k h w) hne).sub
    (logGapRemainder_analyticOnNhd hk hh (negativeRootMagnitude k h) 1 (pickRate_analyticAt k h w)
      hr ?_)
  norm_num
  exact hw

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
