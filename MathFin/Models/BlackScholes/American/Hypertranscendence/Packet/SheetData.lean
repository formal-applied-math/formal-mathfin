/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import MathFin.Probability.Fourier.CauchyWindow.Angular

/-!
# Compact and Cauchy parts of a continued transform

The continued transform `sheetM f w D` of `f` is the integral of `exp (z t) f t` over `(0, D]`
plus a Cauchy integral of the exponentialTilt density `w`.

## Main definitions

* `partialM f D z`: `∫ t in (0, D], exp (z t) f t`.
* `sheetM f w D z`: `partialM f D z + exp (D z) ∫ x, exponentialTilt D w x / (x - z)`.

## Main results

* `sheetM_cauchy`: `sheetM` at `x - e i` in terms of the `cauchy` term.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, Cauchy integral, analytic continuation,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet

open Set MeasureTheory CauchyWindow
noncomputable section

/-- The compact part `∫ t in (0, D], exp (z t) * f t` of a rate transform. -/
def partialM (f : ℝ → ℂ) (D : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioc (0:ℝ) D, Complex.exp (z*t) * f t

/-- The continued transform: `partialM f D z` plus `exp (D z)` times the Cauchy integral of the
exponentialTilt density `exponentialTilt D w`. -/
def sheetM (f w : ℝ → ℂ) (D : ℝ) (z : ℂ) : ℂ :=
  partialM f D z + Complex.exp ((D:ℂ)*z) *
    ∫ x : ℝ, exponentialTilt D w x / ((x:ℂ)-z)

theorem sheetM_cauchy (f w : ℝ → ℂ) (D x e : ℝ) :
    sheetM f w D ((x:ℂ)-e*Complex.I) =
      partialM f D ((x:ℂ)-e*Complex.I) + cauchy volume D w x e := by
  unfold sheetM cauchy
  simp only [sub_sub_eq_add_sub, denom, exponentialTilt, exponentialTilt]
  congr 2
  apply integral_congr_ae
  filter_upwards with a
  congr 1
  ring

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
