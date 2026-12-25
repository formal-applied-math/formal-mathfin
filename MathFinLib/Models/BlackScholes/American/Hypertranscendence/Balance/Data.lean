/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Maturity
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.StockConvexity
public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.TemporalLipschitz

/-!
# Testing the actual premium against an exponential weight

The objects of the spatial balance for the canonical American put. The exponent `l` acts on
log price and `balanceRate k h l` is the time discount. Integrating the pricing equation once
in space over a finite strip leaves two traces. None of the definitions involve a derivative
of the exercise boundary.

## Main definitions

* `balanceRate`: `l ^ 2 + (k - h - 1) l - k`.
* `balanceSource`: `k / l e^(-l x) - h / (l - 1) e^(-(l - 1) x)`.
* `balanceMass`: the weighted premium `∫ x in d..L, e^(-l x) (price - (1 - e^x))`.
* `balanceFlux`: the spatial flux of the weighted premium plus the source.
* `balanceDensity`: the weighted time derivative of the price.
* `SpatialBalance`: the transform identity
  `∫ t > 0, e^(-balanceRate k h l t) balanceSource k h l (b t) = 1 / (l (l - 1))` for all
  `l > 1` with positive rate, where `b` is the log exercise boundary.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, Laplace transform, weighted premium, MSC 35R35, MSC 44A10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Stopping MeasureTheory Set
noncomputable section

/-- The time discount `l ^ 2 + (k - h - 1) l - k` paired with the spatial weight `e^(-l x)`. -/
def balanceRate (k h l : ℝ) : ℝ := l^2 + (k-h-1)*l - k

/-- The source `k / l e^(-l x) - h / (l - 1) e^(-(l - 1) x)` produced by the payoff in the
weighted balance. -/
def balanceSource (k h l x : ℝ) : ℝ :=
  k/l * Real.exp (-l*x) - h/(l-1) * Real.exp (-(l-1)*x)

/-- The weighted premium `∫ x in d..L, e^(-l x) canonicalIntrinsicPremium k h x t`. -/
def balanceMass (k h l d L t : ℝ) : ℝ :=
  ∫ x in d..L, Real.exp (-l*x) * canonicalIntrinsicPremium k h x t

/-- The weighted spatial flux of the premium at `x`, plus the source. -/
def balanceFlux (k h l x t : ℝ) : ℝ :=
  Real.exp (-l*x) * (deriv (fun y => canonicalIntrinsicPremium k h y t) x +
    (l+k-h-1)*canonicalIntrinsicPremium k h x t) + balanceSource k h l x

/-- The weighted time derivative `e^(-l x) ∂ₜ canonicalPrice k h x t.toNNReal`. -/
def balanceDensity (k h l x t : ℝ) : ℝ :=
  Real.exp (-l*x) * deriv (fun t : ℝ => canonicalPrice k h x t.toNNReal) t

/-- For every `l > 1` with `balanceRate k h l > 0`, the discounted source along the log
exercise boundary integrates over `(0, ∞)` to `1 / (l (l - 1))`. -/
def SpatialBalance (k h : ℝ) : Prop :=
  ∀ l : ℝ, 1 < l → 0 < balanceRate k h l →
    (∫ t in Ioi (0:ℝ), Real.exp (-balanceRate k h l * t) *
      balanceSource k h l (canonicalLogBoundary k h t)) = 1 / (l*(l-1))

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
