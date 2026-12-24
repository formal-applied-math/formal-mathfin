/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Weights

/-! # Radial profiles and their integral in maturity

Vocabulary for complex functions on subsets of the right half-plane that are closed under radial
contraction toward the origin: weighted bounds, complex differentiability, the weighted radial
integral `travel`, and the radial increment `hover`.

## Main definitions

* `zone ρ T δ`: the points `w` with `0 < re w` and `exp (-ρ T) * small ‖w‖ < δ`.
* `Radial E`: every point of `E` has positive real part, and `E` contains `s * w` for `w ∈ E`
  and `s ∈ (0, 1]`.
* `Bounded E M V`: `‖V w‖ ≤ M * shape ‖w‖` on `E`.
* `Smooth E V`: `V` is complex differentiable at every point of `E`.
* `travel ρ T V w`: `w * ∫ s in (0, 1), exp (-ρ (T + s w)) * V (s w)`.
* `hover V w s`: the increment `V w - V (s w)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

radial domain, holomorphic function, weighted bound, radial integral, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- The points `w` of the open right half-plane with `exp (-ρ T) * small ‖w‖ < δ`. -/
def zone (ρ T δ : ℝ) := {w : ℂ | 0 < w.re ∧ Real.exp (-ρ*T) * small ‖w‖ < δ}

/-- A set of complex numbers with positive real part that contains `s * w` whenever it contains
`w` and `s ∈ (0, 1]`. -/
structure Radial (E : Set ℂ) : Prop where
  pos : ∀ {w : ℂ}, w ∈ E → 0 < w.re
  seg : ∀ {w : ℂ}, w ∈ E → ∀ s ∈ Ioc (0:ℝ) 1, (s:ℂ) * w ∈ E

/-- The weighted bound `‖V w‖ ≤ M * shape ‖w‖` for every `w ∈ E`. -/
def Bounded (E : Set ℂ) (M : ℝ) (V : ℂ → ℂ) :=
  ∀ ⦃w : ℂ⦄, w ∈ E → ‖V w‖ ≤ M * shape ‖w‖

/-- `V` is complex differentiable at every point of `E`. -/
def Smooth (E : Set ℂ) (V : ℂ → ℂ) :=
  ∀ ⦃w : ℂ⦄, w ∈ E → DifferentiableAt ℂ V w

/-- The radial integral `w * ∫ s in (0, 1), exp (-ρ (T + s w)) * V (s w)`. -/
def travel (ρ T : ℝ) (V : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * ∫ s in Ioo (0:ℝ) 1, Complex.exp (-(ρ:ℂ) * ((T:ℂ) + (s:ℂ) * w)) * V ((s:ℂ) * w)

/-- The radial increment `V w - V (s w)`. -/
def hover (V : ℂ → ℂ) (w : ℂ) (s : ℝ) : ℂ := V w - V ((s:ℂ)*w)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
