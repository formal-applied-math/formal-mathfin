/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Solve

/-! # Uniform estimates separating old and new history

The statements of the two estimates used to contract the wall integral equation. The recent
history integral `recent` is bounded, and is Lipschitz in its inputs, with constants that depend
only on a bound `A` for the motion constant. The old history term `Data.old` is bounded, and is
Lipschitz in the displacement, uniformly in maturities `T ≥ a`. This module only states the
estimates; they are proved in `WallNew` and `WallOld`.

## Main definitions

* `Motion E c X`: `‖X w - X (s w)‖ ≤ c * min ((1 - s) ‖w‖) 1` for `w ∈ E` and
  `s ∈ (0, 1)`.
* `NewBound A C`: size and difference bounds for `recent` with constant `C`, for motion
  constants at most `A`.
* `Data.OldBound D a C`: size and difference bounds for `D.old T` with constant `C`, for all
  `T ≥ a`.
* `Data.oldMajor R u`: the majorant `(min u 1 + small R) / (R + u)^{3/2}`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

integral equation, history integral, contraction estimate, heat kernel, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- The radial increments of `X` on `E` satisfy
`‖X w - X (s w)‖ ≤ c * min ((1 - s) ‖w‖) 1` for `s ∈ (0, 1)`. -/
def Motion (E : Set ℂ) (c : ℝ) (X : ℂ → ℂ) : Prop :=
  ∀ ⦃w : ℂ⦄, w ∈ E → ∀ s ∈ Ioo (0:ℝ) 1,
    ‖hover X w s‖ ≤ c * min ((1-s)*‖w‖) 1

/-- Bounds for the recent history integral with constant `C`. On a radial set `E`, for continuous
inputs, a motion constant `c ≤ A` and a weighted bound `M`: `‖recent X U w‖` is at most
`C c M small ‖w‖ shape ‖w‖`. If in addition the differences have motion constant `e` and
weighted bound `N`, then
`‖recent X U w - recent Y V w‖ ≤ C (c N + e M) small ‖w‖ shape ‖w‖`. -/
structure NewBound (A C : ℝ) : Prop where
  size : ∀ {E : Set ℂ} {M c : ℝ} {X U : ℂ → ℂ}, Radial E → 0 ≤ M → 0 ≤ c →
    c ≤ A → ContinuousOn X E → ContinuousOn U E → Motion E c X → Bounded E M U →
    ∀ {w}, w ∈ E → ‖recent X U w‖ ≤ C * c * M * small ‖w‖ * shape ‖w‖
  diff : ∀ {E : Set ℂ} {M c N e : ℝ} {X Y U V : ℂ → ℂ},
    Radial E → 0 ≤ M → 0 ≤ c → c ≤ A → 0 ≤ N → 0 ≤ e →
    ContinuousOn X E → ContinuousOn Y E → ContinuousOn U E → ContinuousOn V E →
    Motion E c X → Motion E c Y → Bounded E M U → Bounded E M V →
    Motion E e (X-Y) → Bounded E N (U-V) →
    ∀ {w}, w ∈ E →
      ‖recent X U w - recent Y V w‖ ≤ C * (c*N+e*M) * small ‖w‖ * shape ‖w‖

namespace Data

/-- Bounds for the old history term with constant `C`, for every maturity `T ≥ a`: for
`re w > 0` and `‖d‖ ≤ small ‖w‖`, `‖D.old T w d‖ ≤ C shape ‖w‖`; and if also
`‖e‖ ≤ small ‖w‖` and `‖d - e‖ ≤ r small ‖w‖` with `r ≥ 0`, then
`‖D.old T w d - D.old T w e‖ ≤ C r shape ‖w‖`. -/
structure OldBound (D : Data) (a C : ℝ) : Prop where
  size : ∀ {T}, a ≤ T → ∀ {w d : ℂ}, 0 < w.re → ‖d‖ ≤ small ‖w‖ →
    ‖D.old T w d‖ ≤ C * shape ‖w‖
  diff : ∀ {T}, a ≤ T → ∀ {w d e : ℂ}, 0 < w.re → ‖d‖ ≤ small ‖w‖ →
    ‖e‖ ≤ small ‖w‖ → ∀ {r : ℝ}, 0 ≤ r → ‖d-e‖ ≤ r * small ‖w‖ →
      ‖D.old T w d - D.old T w e‖ ≤ C * r * shape ‖w‖

/-- The majorant `(min u 1 + small R) / (R + u)^{3/2}` for the old history kernel at radius `R`
and time lag `u`. -/
def oldMajor (R u : ℝ) := (min u 1 + small R) / amp (R+u)

end Data

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
