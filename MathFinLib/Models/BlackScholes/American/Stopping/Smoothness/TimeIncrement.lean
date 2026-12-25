/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.SpatialRegularity

/-!
# Actual-price time increments

For the normalized American put with `0 ≤ k`, the time increment
`canonicalTimeIncrement k h δ x t = price(x, t + δ) - price(x, t)` is jointly continuous.

## Main definitions

* `canonicalTimeIncrement k h δ x t`: `price(x, t + δ) - price(x, t)`.

## Main results

* `canonicalTimeIncrement_continuous`: joint continuity of the increment.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, time increment, maximum principle, continuation region, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

/-- The time increment `price(x, t + δ) - price(x, t)` of the normalized American put. -/
noncomputable def canonicalTimeIncrement (k h δ x t : ℝ) : ℝ :=
  canonicalPrice k h x (t+δ).toNNReal-canonicalPrice k h x t.toNNReal

theorem canonicalTimeIncrement_continuous {k h : ℝ} (hk : 0 ≤ k) (δ : ℝ) :
    Continuous (fun z : ℝ × ℝ => canonicalTimeIncrement k h δ z.1 z.2) :=
  ((canonicalPrice_clamped_continuous hk).comp (show Continuous (fun z : ℝ × ℝ => (z.1,z.2+δ))
    by fun_prop)).sub (canonicalPrice_clamped_continuous hk)

end MathFinLib.BlackScholes.AmericanPut.Stopping
