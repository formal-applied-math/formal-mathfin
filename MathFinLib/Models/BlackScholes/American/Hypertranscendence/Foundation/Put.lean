/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Rate

/-! # The exercise boundary of the canonical Brownian stopping problem

In the normalization with strike `1` and volatility `√2`, with rate `k > 0` and dividend yield
`h ≥ 0`, the log exercise boundary converges as maturity grows to the perpetual level
`log (floorBoundary k h)`.

## Main results

* `logGap_tendsto_zero`: the long-maturity limit.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, perpetual limit, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter Stopping
open scoped Topology

variable {k h : ℝ}

/-- For `k > 0` and `h ≥ 0`, the log exercise boundary tends to `log (floorBoundary k h)` as the
maturity tends to infinity. -/
theorem logGap_tendsto_zero (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (canonicalLogBoundary k h) atTop (𝓝 (Real.log (floorBoundary k h))) := by
  have ht : Tendsto (logGap k h) atTop (𝓝 0) :=
    (log_gap_decay hk hh).trans_tendsto (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (pow_pos (speed_pos hk h) 2))))
  have hr := (Complex.continuous_re.tendsto _).comp ht
  simpa [Function.comp_def, logGap, maturityLogBoundary] using
    hr.add_const (Real.log (floorBoundary k h))

end MathFinLib.BlackScholes.AmericanPut.Hyper
