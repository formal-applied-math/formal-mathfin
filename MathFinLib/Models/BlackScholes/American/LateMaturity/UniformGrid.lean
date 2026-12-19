/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.SharpUpper
public import MathFinLib.Models.BlackScholes.American.LateMaturity.MixedTail

/-!
# A two-sided bound on the gap to the perpetual level

For the canonical American put with `0 < k` and `0 ≤ h`, the gap between the log exercise
boundary and the perpetual level is bounded above and below by constant multiples of one
tail profile, at every maturity.

## Main definitions

* `gapLowerConst`, `gapUpperConst`: the constants of the two-sided gap bound.

## Main results

* `gapUpperConst_pos`: the upper constant is positive.
* `canonicalLogBoundary_gap_bounds`: the two-sided bound on the gap at every `t > 0`.

## Implementation notes

The statements concern the canonical exercise boundary itself. They take no smooth-fit or
boundary-regularity hypothesis.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, perpetual boundary, midpoint convexity, finite differences,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
open Stopping Hyper Set
noncomputable section

/-- The constant in the lower bound of the gap between the log-boundary and the perpetual
log level by a multiple of `tailScale (speed k h)`. -/
def gapLowerConst (k h : ℝ) :=
  lowerCoeff (speed k h) (perpetualExponent k h) (Real.log (floorBoundary k h))
/-- The constant in the upper bound of the gap between the log-boundary and the perpetual
log level by a multiple of `tailScale (speed k h)`. -/
def gapUpperConst (k h : ℝ) :=
  upperCoeff (speed k h) ((k-h-1)/2) (perpetualExponent k h) (Real.log (floorBoundary k h))

variable {k h t δ : ℝ}

theorem gapUpperConst_pos (k h : ℝ) : 0 < gapUpperConst k h := by
  unfold gapUpperConst upperCoeff envelopeCoeff
  positivity

theorem canonicalLogBoundary_gap_bounds (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    let g := canonicalLogBoundary k h t - Real.log (floorBoundary k h)
    gapLowerConst k h * tailScale (speed k h) t ≤ g ∧
    g ≤ gapUpperConst k h * tailScale (speed k h) t :=
  ⟨lowerCoeff_tailScale_le_canonicalLogBoundary_gap hk hh ht,
    canonicalLogBoundary_gap_le_upperCoeff_tailScale hk hh ht⟩

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
