/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Zone

/-! # Uniform control of the nonlinear coefficients

A `Regime` collects constants `a, b, B, C, H, M, δ` for the wall data `D` and continued cost
`Q`: uniform charts of `Q` at `F T` for `T ≥ a`, bounds on the old and new history terms, the
weighted bound `|V (T + t)| ≤ M shape t` on the actual velocity, and smallness conditions on
`δ` that make the fixed-point operator a contraction. Given a regime and a candidate `U` on a
radial subset `E` of a zone, the displaced wall position stays within the chart radius `b`,
the flux `costAt Q T U * U` is bounded by `B M`, and the differences of positions and fluxes
for two candidates are bounded by multiples of the distance between them.

## Main definitions

* `Wall.Data.Regime D Q a b B C H M δ`: the constants and inequalities of the contraction
  argument.

## Main results

* `Wall.Data.Regime.move`, `Wall.Data.Regime.near`: the radial travel is at most `small ‖w‖`,
  so the displaced position lies in the chart disk.
* `Wall.Data.Regime.control`: `Bounded E (B M) (costAt Q T U * U)`.
* `Wall.Data.Regime.control_shift`, `Wall.Data.Regime.control_diff`: Lipschitz bounds `2 δ r` and
  `2 B r` for the displaced positions and the fluxes of two candidates at distance `r`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, free boundary, integral equation, contraction, a priori bound,
MSC 35R35, MSC 35K10, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

namespace Data

/-- The constants of the contraction argument: positive `a, C, H, M, δ` and `B ≥ 1`, charts of
radius `b` and bound `B` for `Q` at `F T` for every `T ≥ a`, the old-history bound `C`, the
new-history bound `H` at level `2 M`, the bound `|V (T + t)| ≤ M shape t` for `T ≥ a` and
`t ≥ 0`, and the smallness inequalities on `δ` listed in the fields. -/
structure Regime (D : Data) (Q : ℂ → ℂ) (a b B C H M δ : ℝ) : Prop where
  lower : 0 < a
  cost : 1 ≤ B
  past : 0 < C
  future : 0 < H
  ball : 0 < M
  width : 0 < δ
  chart : ∀ T, a ≤ T → Chart Q (D.F T) b B
  old : D.OldBound a C
  new : NewBound (2*M) H
  keep : 2*δ*M ≤ 1
  fit : 2*δ*M ≤ b
  radius : (C+1)*B ≤ M
  recent : 2*H*B*M^2*δ ≤ 1
  half : ((2*C + 6*H*B*M)*B + (C+1)*2*B)*δ ≤ 1/2
  data : ∀ T, a ≤ T → ∀ t : ℝ, 0 ≤ t → |D.V (T+t)| ≤ M * shape t

end Data

namespace Data.Regime
variable {D : Data} {Q U W : ℂ → ℂ} {E : Set ℂ} {a b B C H M δ T r : ℝ}
    (R : Regime D Q a b B C H M δ)

include R

theorem pos : 0 < B := zero_lt_one.trans_le R.cost

theorem range (ht : a ≤ T) : 0 < T := R.lower.trans_le ht

theorem speed (ht : a ≤ T) : 2 * Real.exp (-D.ρ*T) * M ≤ 2*M := by
  have hp := R.range ht
  have hb := R.ball
  have hr := D.ρpos
  have he := Real.exp_le_one_iff.mpr
    (show -D.ρ*T ≤ 0 by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  nlinarith

theorem move (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) {w : ℂ} (hw : w ∈ E) :
    ‖travel D.ρ T U w‖ ≤ small ‖w‖ := by
  apply (travel_small D.ρpos R.ball.le he hz hu.cont hu.bound hw).trans
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) R.keep

theorem near (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) {w : ℂ} (hw : w ∈ E) :
    ‖((D.F T:ℂ) - travel D.ρ T U w) - D.F T‖ ≤ b := by
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  apply (travel_small D.ρpos R.ball.le he hz hu.cont hu.bound hw).trans
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) R.width.le)
    R.ball.le) (small_le _)).trans R.fit

theorem control (ht : a ≤ T) (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) : Bounded E (B*M) (D.costAt Q T U * U) := by
  intro w hw
  rw [Pi.mul_apply,norm_mul,mul_assoc]
  exact mul_le_mul ((R.chart _ ht).size (R.near he hz hu hw)) (hu.bound hw)
    (norm_nonneg _) R.pos.le

omit R in
theorem norm_product {x y s t : ℂ} {X Y P Q : ℝ} (hx : ‖x‖ ≤ X) (ht : ‖t‖ ≤ Y)
    (hp : ‖x-y‖ ≤ P) (hq : ‖s-t‖ ≤ Q) : ‖x*s-y*t‖ ≤ X*Q + P*Y := by
  rw [show x*s-y*t = x*(s-t)+(x-y)*t by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hx hq (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hp ht (norm_nonneg _) ((norm_nonneg _).trans hp))

theorem control_shift (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) (hv : Candidate E D.ρ T M W)
    (hr : 0 ≤ r) (hd : Bounded E r (U-W)) {w : ℂ} (hw : w ∈ E) :
    ‖((D.F T:ℂ) - travel D.ρ T U w) - (D.F T - travel D.ρ T W w)‖ ≤ 2*δ*r := by
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  apply (hu.sub_small hv D.ρpos he hz hr hd hw).trans
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) R.width.le) hr) (small_le _)

theorem control_diff (ht : a ≤ T) (he : Radial E) (hz : E ⊆ zone D.ρ T δ)
    (hu : Candidate E D.ρ T M U) (hv : Candidate E D.ρ T M W)
    (hr : 0 ≤ r) (hd : Bounded E r (U-W)) :
    Bounded E (2*B*r) (D.costAt Q T U * U - D.costAt Q T W * W) := by
  intro w hw
  have hq := R.chart _ ht
  have hx := R.near he hz hu hw
  have hv' := R.near he hz hv hw
  have hcost := (hq.lip hx hv').trans (mul_le_mul_of_nonneg_left
    (R.control_shift he hz hu hv hr hd hw) R.pos.le)
  apply (norm_product (s:=U w) (t:=W w) (hq.size hx) (hv.bound hw) hcost (hd hw)).trans
  have hle := mul_le_mul_of_nonneg_left R.keep
    (mul_nonneg (mul_nonneg R.pos.le hr) (shape_pos (norm_nonneg w)).le)
  linarith

end Data.Regime
end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
