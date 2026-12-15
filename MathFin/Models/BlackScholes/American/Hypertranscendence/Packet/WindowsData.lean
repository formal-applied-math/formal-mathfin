/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data

/-! # Laplace representations with prescribed Fourier modes at every positive center

The relation `Represents T ρ A f a` holds when `f = 1` and `a = 1`, or when `f` has a Laplace
representation `Rep T ρ f w` on a tail, `coeff 0 a = 0`, and the density `w` has the Fourier
asymptotics `Modes ρ A w a N` at every order `N`.

## Main definitions

* `Represents`: the relation between a function and its power series of Fourier modes.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace representation, Fourier mode, power series, MSC 44A10
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

variable {T ρ : ℝ} {A : ℂ}

/-- `f = 1` with `a = 1`, or `f` is represented on a tail by a density `w` with `coeff 0 a = 0`
and Fourier asymptotics `Modes ρ A w a N` for every `N`. -/
def Represents (T ρ : ℝ) (A : ℂ) (f : ℝ → ℂ) (a : PowerSeries ℂ) : Prop :=
  (f = 1 ∧ a = 1) ∨
    ∃ w, Rep T ρ f w ∧ coeff 0 a = 0 ∧ ∀ N, Modes ρ A w a N

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
