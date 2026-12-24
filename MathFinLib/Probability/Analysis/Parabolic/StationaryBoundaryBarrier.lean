/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.Maximum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stationary exponential barriers

The exponential profile vanishes at a fixed spatial reference point. To its right
the profile is a supersolution when its exponential rate dominates the drift.

## Main definitions

* `stationaryBoundaryBarrier`: the profile `x ↦ 1 - exp (-ρ (x - β))`.

## Main results

* `stationaryBoundaryBarrier_operator_nonpos`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups],
  `Boundary/StationaryBarrier.lean` at `5dabcb0`.

## Tags

American put, optimal stopping, free boundary, parabolic regularity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib

/-- The stationary exponential profile with rate `ρ` that vanishes at `β`. -/
noncomputable def stationaryBoundaryBarrier (ρ β x : ℝ) : ℝ :=
  1-Real.exp (-ρ*(x-β))

theorem stationaryBoundaryBarrier_contDiff (ρ β : ℝ) :
    ContDiff ℝ 2 (stationaryBoundaryBarrier ρ β) := by
  unfold stationaryBoundaryBarrier
  fun_prop

theorem stationaryBoundaryBarrier_hasDerivAt (ρ β x : ℝ) :
    HasDerivAt (stationaryBoundaryBarrier ρ β) (ρ*Real.exp (-ρ*(x-β))) x := by
  convert! ((((hasDerivAt_id x).sub_const β).const_mul (-ρ)).exp.const_sub 1) using 1
  simp
  ring

theorem stationaryBoundaryBarrier_deriv2 (ρ β x : ℝ) :
    deriv (deriv (stationaryBoundaryBarrier ρ β)) x = -ρ^2*Real.exp (-ρ*(x-β)) := by
  have he : deriv (stationaryBoundaryBarrier ρ β) = fun y ↦ ρ*Real.exp (-ρ*(y-β)) :=
    funext (fun y ↦ (stationaryBoundaryBarrier_hasDerivAt ρ β y).deriv)
  rw [he]
  convert! (((((hasDerivAt_id x).sub_const β).const_mul (-ρ)).exp).const_mul ρ).deriv using 1
  simp
  ring

theorem stationaryBoundaryBarrier_nonneg {ρ β x : ℝ} (hρ : 0 ≤ ρ) (hx : β ≤ x) :
    0 ≤ stationaryBoundaryBarrier ρ β x := by
  unfold stationaryBoundaryBarrier
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))

theorem stationaryBoundaryBarrier_pos {ρ β x : ℝ} (hρ : 0 < ρ) (hx : β < x) :
    0 < stationaryBoundaryBarrier ρ β x := by
  unfold stationaryBoundaryBarrier
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

theorem stationaryBoundaryBarrier_mono_distance {ρ β x γ y : ℝ} (hρ : 0 ≤ ρ)
    (hxy : x - β ≤ y - γ) : stationaryBoundaryBarrier ρ β x ≤ stationaryBoundaryBarrier ρ γ y := by
  unfold stationaryBoundaryBarrier
  have he : -ρ*(y-γ) ≤ -ρ*(x-β) := by nlinarith
  linarith [Real.exp_le_exp.mpr he]

theorem stationaryBoundaryBarrier_le_linear (ρ β x : ℝ) :
    stationaryBoundaryBarrier ρ β x ≤ ρ*(x-β) := by
  unfold stationaryBoundaryBarrier
  linarith [Real.add_one_le_exp (-ρ*(x-β))]

theorem stationaryBoundaryBarrier_operator_nonpos {ρ β x α k : ℝ}
    (hρ : 0 ≤ ρ) (hαρ : α ≤ ρ) (hk : 0 ≤ k) (hx : β ≤ x) :
    deriv (deriv (stationaryBoundaryBarrier ρ β)) x +
      α*deriv (stationaryBoundaryBarrier ρ β) x-k*stationaryBoundaryBarrier ρ β x ≤ 0 := by
  rw [stationaryBoundaryBarrier_deriv2,(stationaryBoundaryBarrier_hasDerivAt ρ β x).deriv]
  have hd : 0 ≤ ρ*(ρ-α)*Real.exp (-ρ*(x-β)) := by positivity
  have hv := mul_nonneg hk (stationaryBoundaryBarrier_nonneg hρ hx)
  nlinarith

theorem stationaryBoundaryBarrier_affine_operator_nonpos {ρ β x α k E N : ℝ}
    (hρ : 0 ≤ ρ) (hαρ : α ≤ ρ) (hk : 0 ≤ k) (hx : β ≤ x)
    (hE : 0 ≤ E) (hN : 0 ≤ N) :
    deriv (deriv (fun y ↦ E+N*stationaryBoundaryBarrier ρ β y)) x +
      α*deriv (fun y ↦ E+N*stationaryBoundaryBarrier ρ β y) x -
        k*(E+N*stationaryBoundaryBarrier ρ β x) ≤ 0 := by
  simp only [deriv_const_add',deriv_const_mul_field']
  have hop := mul_le_mul_of_nonneg_left
    (stationaryBoundaryBarrier_operator_nonpos hρ hαρ hk hx) hN
  have hkill := mul_nonneg hk hE
  nlinarith

end MathFinLib
