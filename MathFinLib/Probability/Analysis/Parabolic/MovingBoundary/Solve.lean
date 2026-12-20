/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Path

/-! # The integral equation for normalized velocity

The objects of the integral equation whose fixed point continues the normalized wall velocity to
complex time offsets. The normalized velocity is `V t = J t / q (F t)`. The operator `phi`
combines the old history term `old`, the recent history integral `recent` along the radial
integral `travel`, and the continued cost `Q`. This module only makes definitions.

## Main definitions

* `Chart Q p b B`: on the closed disk of radius `b` about `p`, `Q` is complex differentiable and
  nonzero, and `Q` and `Q⁻¹` are bounded by `B` and `B`-Lipschitz.
* `recent X U w`: the recent history integral.
* `Data.Model D Q`: `D.Exterior`, `D.Lip`, and `Q` entire with `Q y = q y` for real `y`.
* `Data.V`, `Data.actual`: the normalized velocity, and its value at time `T + re w`.
* `Data.old`: the old history term.
* `Data.costAt`, `Data.phi`: the continued cost at the displaced wall, and the fixed-point
  operator.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

integral equation, free boundary, wall velocity, heat kernel, MSC 35R35, MSC 35K10, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- Bounds on an analytic continuation of the carrying cost and its reciprocal. -/
structure Chart (Q : ℂ → ℂ) (p b B : ℝ) : Prop where
  regular : ∀ {z : ℂ}, ‖z-p‖ ≤ b → DifferentiableAt ℂ Q z
  nz : ∀ {z : ℂ}, ‖z-p‖ ≤ b → Q z ≠ 0
  size : ∀ {z : ℂ}, ‖z-p‖ ≤ b → ‖Q z‖ ≤ B
  inv : ∀ {z : ℂ}, ‖z-p‖ ≤ b → ‖(Q z)⁻¹‖ ≤ B
  lip : ∀ {z u : ℂ}, ‖z-p‖ ≤ b → ‖u-p‖ ≤ b → ‖Q z - Q u‖ ≤ B * ‖z-u‖
  ilip : ∀ {z u : ℂ}, ‖z-p‖ ≤ b → ‖u-p‖ ≤ b →
    ‖(Q z)⁻¹ - (Q u)⁻¹‖ ≤ B * ‖z-u‖

/-- The recent history integral
`w * ∫ s in (0, 1), kernel (X w - X (s w)) ((1 - s) w) * U (s w)`. -/
def recent (X U : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * ∫ s in Ioo (0:ℝ) 1, kernel (hover X w s) (((1-s:ℝ):ℂ) * w) * U ((s:ℂ)*w)

namespace Data

/-- The hypotheses of the wall argument: `D` satisfies the exterior heat identity and the local
Lipschitz modulus, and `Q` is an entire function that agrees with the cost `q` on the reals. -/
structure Model (D : Data) (Q : ℂ → ℂ) : Prop where
  exterior : D.Exterior
  lip : D.Lip
  extends_q : ∀ y : ℝ, Q y = (D.q y : ℂ)
  entire : Differentiable ℂ Q

/-- The normalized wall velocity `J t / q (F t)`. -/
def V (D : Data) (t : ℝ) : ℝ := D.J t / D.q (D.F t)

/-- The normalized wall velocity at time `T + re w`, as a complex number. -/
def actual (D : Data) (T : ℝ) (w : ℂ) : ℂ := D.V (T+w.re)

/-- The old history term at maturity `T`, complex time offset `w` and complex displacement `d`:
the source term `M kernel (L - F T + d) (T + w)` minus the integral over the layers in
`(F T, L)` of `kernel (y - F T + d) (T - τ y + w) * mass y`. -/
def old (D : Data) (T : ℝ) (w d : ℂ) : ℂ :=
  (D.M:ℂ) * kernel (((D.L - D.F T:ℝ):ℂ)+d) ((T:ℂ)+w) -
    ∫ y in Ioo (D.F T) D.L,
      kernel (((y - D.F T:ℝ):ℂ) + d) (((T-D.τ y:ℝ):ℂ)+w) * (D.mass y:ℂ)

/-- The continued cost `Q` at the displaced wall position `F T - travel ρ T U w`. -/
def costAt (D : Data) (Q : ℂ → ℂ) (T : ℝ) (U : ℂ → ℂ) (w : ℂ) : ℂ :=
  Q ((D.F T : ℂ) - travel D.ρ T U w)

/-- The fixed-point operator of the integral equation for the normalized velocity: the old
history term minus the recent history term, divided by the continued cost. -/
def phi (D : Data) (Q : ℂ → ℂ) (T : ℝ) (U : ℂ → ℂ) (w : ℂ) : ℂ :=
  (D.old T w (travel D.ρ T U w) - recent (travel D.ρ T U) (D.costAt Q T U * U) w)
    * (D.costAt Q T U w)⁻¹

end Data

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
