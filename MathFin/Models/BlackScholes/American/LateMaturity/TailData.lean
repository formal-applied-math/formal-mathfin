/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Regularity.ComparisonIntervals
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakCarry
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakContact
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Barrier

/-! # Data for exercise with dividends above the interest rate

When the dividend yield exceeds the rate, `0 < k < h`, the exercise boundary at expiry tends to
the expiry wall `log (k / h) < 0` rather than to zero. This module defines the wall, the right
boundary that extends the canonical log boundary to `t = 0` by the wall, and `TailSolution`,
the list of properties of a price and boundary pair used by the comparison arguments.

## Main definitions

* `expiryWall`: `log (k / h)`.
* `rightBoundary`: the canonical log boundary for `t ≠ 0`, and `expiryWall k h` at `t = 0`.
* `TailSolution`: continuity, smoothness, the pricing equation, smooth fit, the gradient trace,
  decay and the exercise and continuation conditions for `p` and `b`.

## Main results

* `rightBoundary_eq`: for `t > 0` the right boundary is the canonical log boundary.
* `wall_exp`, `wall_neg`: `exp (expiryWall k h) = k / h` and `expiryWall k h < 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, dividend yield, free boundary problem, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

/-- The expiry wall `log (k / h)`. -/
def expiryWall (k h : ℝ) : ℝ := Real.log (k/h)

/-- Replace only the value at zero by the right limit. -/
def rightBoundary (k h t : ℝ) : ℝ :=
  if t = 0 then expiryWall k h else canonicalLogBoundary k h t

theorem rightBoundary_eq {k h t : ℝ} (ht : 0 < t) :
    rightBoundary k h t = canonicalLogBoundary k h t := ite_eq_right ht.ne'

theorem wall_exp {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    Real.exp (expiryWall k h) = k/h := Real.exp_log (div_pos hk (hk.trans hkh))

theorem wall_neg {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    expiryWall k h < 0 :=
  Real.log_neg (div_pos hk (hk.trans hkh)) ((div_lt_one (hk.trans hkh)).mpr hkh)

/-- A price `p` and log boundary `b` for `0 < k < h`, with `b 0` at the expiry wall: the
boundary is continuous and below the wall, the price is continuous, smooth in continuation,
bounded by one, equal to the payoff at time zero and on exercise, above the payoff, solves the
pricing equation in continuation, has smooth fit and the gradient trace at the boundary, and
decays at infinity. -/
structure TailSolution (k h : ℝ) (p : ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop where
  rate_pos : 0 < k
  dividend_nonneg : 0 ≤ h
  dividend_gt_rate : k < h
  boundary_initial : b 0 = expiryWall k h
  wall_bound : ∀ t, 0 ≤ t → b t ≤ expiryWall k h
  boundary_continuous : ContinuousOn b (Ici 0)
  price_continuous : ContinuousOn (fun z : ℝ × ℝ => p z.1 z.2) {z | 0 ≤ z.2}
  price_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => p z.1 z.2) (continuationRegion b)
  initial : ∀ x, p x 0 = putPayoff x
  dominates : ∀ x t, 0 ≤ t → putPayoff x ≤ p x t
  bounded : ∀ x t, 0 ≤ t → p x t ≤ 1
  exercise : ∀ x t, 0 < t → x ≤ b t → p x t = 1-Real.exp x
  continuation : ∀ x t, 0 < t → b t < x → putPayoff x < p x t
  equation : ∀ x t, 0 < t → b t < x →
    deriv (p x) t = dividendSpatialOperator k h (fun y => p y t) x
  smooth_fit : ∀ t, 0 < t → HasDerivWithinAt (fun x => p x t)
    (-Real.exp (b t)) (Ici (b t)) (b t)
  gradient_trace : ∀ t, 0 < t → Tendsto (fun x => deriv (fun y => p y t) x)
    (𝓝[>] (b t)) (𝓝 (-Real.exp (b t)))
  decay : ∀ t, 0 ≤ t → Tendsto (fun x => p x t) atTop (𝓝 0)

end
end MathFin.BlackScholes.AmericanPut.Geometry
