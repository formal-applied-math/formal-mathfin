/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.ComparisonIntervals
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakCarry
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakContact
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Barrier

/-! # Data for exercise with dividends above the interest rate

When the dividend yield exceeds the rate, `0 < k < h`, the exercise boundary at expiry tends to
the expiry wall `log (k / h) < 0` rather than to zero. This module defines the wall, the right
boundary that extends the canonical log boundary to `t = 0` by the wall, and `TailSolution`,
the list of properties of a price and boundary pair used by the comparison arguments.

## Main definitions

* `expiryWall`: `log (k / h)`.
* `chordCap`: the intercept cap for the late-maturity comparison lines.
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

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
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

/-- An upper bound for the intercept of comparison lines used in late convexity. -/
def chordCap (k h : ℝ) : ℝ :=
  min (expiryWall k h) (Real.log (Hyper.floorBoundary k h +
    Real.exp (Hyper.negativeRootMagnitude k h * Real.log (Hyper.floorBoundary k h)) /
      (1 + perpetualExponent k h)))

theorem cap_le_wall (k h : ℝ) : chordCap k h ≤ expiryWall k h := min_le_left _ _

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

namespace TailSolution

variable {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem boundary_nonpos (hp : TailSolution k h p b) {t : ℝ} (ht : 0 < t) : b t ≤ 0 :=
  (hp.wall_bound t ht.le).trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le

theorem price_contDiffAt (hp : TailSolution k h p b) {x t : ℝ} (ht : 0 < t) (hx : b t < x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ p z.1 z.2) (x, t) := by
  have hb : ContinuousAt b t := hp.boundary_continuous.continuousAt (Ici_mem_nhds ht)
  have hbt : ContinuousAt (fun z : ℝ × ℝ ↦ b z.2) (x, t) := hb.comp continuousAt_snd
  have ht' : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, t), 0 < z.2 :=
    continuousAt_const.eventually_lt continuousAt_snd ht
  have hx' : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, t), b z.2 < z.1 :=
    hbt.eventually_lt continuousAt_fst hx
  exact hp.price_smooth.contDiffAt (ht'.and hx')

end TailSolution

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
