/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.TimeIncrement
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ContinuousContract
public import MathFinLib.Models.BlackScholes.American.Boundary.Speed.TimeIncrement
public import MathFinLib.Probability.Analysis.Parabolic.StrongPositivity

/-!
# Normalized actual-price time increments

For the normalized American put with `0 < k`, divide the time increment
`price(x, t + δ) - price(x, t)` by the positive stationary profile `profile (k - h - 1) k x`.
The quotient `canonicalIncrementGauge` is jointly continuous, and it is nonnegative for
`δ ≥ 0` by time monotonicity of the price.

## Main definitions

* `canonicalIncrementGauge k h δ x t`: the time increment over `δ` divided by
  `profile (k - h - 1) k x`.

## Main results

* `canonicalIncrementGauge_continuous`: the gauge is jointly continuous.
* `canonicalIncrementGauge_nonneg`: the gauge is nonnegative for `δ ≥ 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, time increment, strong maximum principle, positivity,
MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary Boundary.Comparison
open scoped Topology ContDiff

/-- The time increment `price(x, t + δ) - price(x, t)` divided by the positive stationary
profile `profile (k - h - 1) k x`. -/
noncomputable def canonicalIncrementGauge (k h δ x t : ℝ) : ℝ :=
  canonicalTimeIncrement k h δ x t / profile (k-h-1) k x

theorem canonicalIncrementGauge_continuous {k h : ℝ} (hk : 0 < k) (δ : ℝ) :
    Continuous (fun z : ℝ × ℝ => canonicalIncrementGauge k h δ z.1 z.2) := by
  have hf := profile_data (β := k-h-1) hk.le
  exact (canonicalTimeIncrement_continuous hk.le δ).div
    (hf.smooth.continuous.comp continuous_fst) (fun z => (hf.pos z.1).ne')

theorem canonicalIncrementGauge_nonneg {k h δ : ℝ} (hk : 0 < k)
    (hδ : 0 ≤ δ) (x t : ℝ) : 0 ≤ canonicalIncrementGauge k h δ x t :=
  div_nonneg (sub_nonneg.mpr (canonicalPrice_clamped_monotone_time hk.le x (by linarith)))
    ((profile_data hk.le).pos x).le

end MathFinLib.BlackScholes.AmericanPut.Stopping
