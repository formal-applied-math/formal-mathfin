/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailPrimitive

/-!
# The initial excess under the chord cap

A factored ordinary differential inequality controls the comparison excess at expiry.

## Main results

* `cap_excess_nonneg`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailExcess.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Boundary Boundary.Comparison
open scoped ContDiff
noncomputable section

private theorem cap_root_bound {k h c : ℝ} (hkh : k < h) (hc : 0 ≤ c) :
    Hyper.negativeRootMagnitude k h ≤ positiveRoot (k-h-1-c) k := by
  have hs : Real.sqrt ((k-h-1)^2 + 4*k) ≤ Real.sqrt ((k-h-1-c)^2 + 4*k) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hc (show 0 ≤ h+1-k by linarith)])
  rw [Hyper.negativeRootMagnitude_eq_speed_sub, Hyper.speed_eq_sqrt]
  unfold positiveRoot
  linarith

/-- Subtract the stationary primitive from the first factor of the excess ODE.
The two remaining sources have signs fixed by the profile and the root bound. -/
theorem cap_excess_nonneg {k h c d z : ℝ} {f g : ℝ → ℝ}
    (hk : 0 < k) (hkh : k < h) (hc : 0 ≤ c) (hd : d ≤ chordCap k h)
    (hf : ProfileData (k - h - 1 - c) k f) (hg : ProfileData (k - h - 1 + 2 - c) h g)
    (hz : 0 ≤ z) (hx : d + z ≤ 0) : 0 ≤ excess f g d z := by
  -- The integrating factor gives nonnegativity for each first-order inequality below.
  have nonneg_of_first_order {F D : ℝ → ℝ} {z : ℝ} (a : ℝ)
      (hF : ∀ y, HasDerivAt F (D y) y) (h0 : F 0 = 0)
      (hD : ∀ y ∈ Icc (0 : ℝ) z, 0 ≤ D y - a * F y) :
      ∀ y ∈ Icc (0 : ℝ) z, 0 ≤ F y := by
    let W := fun y ↦ Real.exp (-a * y) * F y
    have hd (y : ℝ) : HasDerivAt W (Real.exp (-a * y) * (D y - a * F y)) y := by
      convert! (((hasDerivAt_id' y).const_mul (-a)).exp.mul (hF y)) using 1
      ring
    have hc : Continuous W := (show Differentiable ℝ W from
      fun y ↦ (hd y).differentiableAt).continuous
    have hm : MonotoneOn W (Icc 0 z) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) hc.continuousOn
        (fun y _ ↦ (hd y).hasDerivWithinAt)
        (fun y hy ↦ mul_nonneg (Real.exp_pos _).le (hD y (interior_subset hy)))
    intro y hy
    apply (mul_nonneg_iff_of_pos_left (Real.exp_pos (-a*y))).mp
    have hzero : W 0 = 0 := by simp [W, h0]
    exact hzero.ge.trans (hm ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1)
  let u := positiveRoot (k-h-1-c) k
  let v := negativeRoot (k-h-1-c) k
  let H := excess f g d
  let γ := Hyper.negativeRootMagnitude k h
  let A := fun y ↦ Real.exp (γ*y) * capPrimitive k h d y
  have ha (y : ℝ) : HasDerivAt A (γ * A y + (k - h * Real.exp (d+y))) y := by
    convert! (((hasDerivAt_id' y).const_mul γ).exp.mul (capPrimitive_deriv hk h d y)) using 1
    change γ * A y + _ = _ + Real.exp (γ*y) * (Real.exp (-γ*y) * _)
    rw [← mul_assoc (Real.exp (γ*y)) (Real.exp (-γ*y)), ← Real.exp_add,
      show γ*y + -γ*y = 0 by ring, Real.exp_zero]
    unfold A
    ring
  have hap (y : ℝ) (hy : y ∈ Icc (0 : ℝ) z) : 0 ≤ A y :=
    mul_nonneg (Real.exp_pos _).le (capPrimitive_nonneg hk hkh hd hy.1
      ((add_le_add_right hy.2 d).trans hx))
  have hfs := hf.smooth
  have hgs := hg.smooth
  have hH : ContDiff ℝ ∞ H := by unfold H excess; fun_prop
  have hH' := (contDiff_infty_iff_deriv.mp hH).2
  have hD (y : ℝ) : HasDerivAt H (deriv H y) y :=
    (hH.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdd (y : ℝ) : HasDerivAt (deriv H) (deriv (deriv H) y) y :=
    (hH'.differentiable (by simp)).differentiableAt.hasDerivAt
  obtain ⟨hzero, hslope⟩ := excess_initial hf hg d
  have hW (y : ℝ) : HasDerivAt (fun t ↦ deriv H t - v * H t - A t)
      (deriv (deriv H) y - v * deriv H y - (γ * A y + (k - h * Real.exp (d+y)))) y :=
    ((hdd y).sub ((hD y).const_mul v)).sub (ha y)
  have hWpos : ∀ y ∈ Icc (0 : ℝ) z, 0 ≤ deriv H y - v * H y - A y := by
    apply nonneg_of_first_order u hW (by simp [H, hzero, hslope, A, capPrimitive_zero])
    intro y hy
    have hsum : u + v = -(k-h-1-c) := (roots_sum_product hk.le).1
    have hprod : u * v = -k := (roots_sum_product hk.le).2
    have hode : deriv (deriv H) y + (k-h-1-c) * deriv H y - k * H y =
        k - h * Real.exp (d+y) + c * Real.exp (d+y) * (g y - 1) :=
      excess_equation rfl hf hg d y
    have hγ : γ ≤ u := cap_root_bound hkh hc
    have hp := add_nonneg (mul_nonneg (mul_nonneg hc (Real.exp_pos (d+y)).le)
      (sub_nonneg.mpr (hg.ge_one y))) (mul_nonneg (sub_nonneg.mpr hγ) (hap y hy))
    linear_combination hp - hode + (deriv H y) * hsum - (H y) * hprod
  apply nonneg_of_first_order v hD hzero _ z ⟨hz, le_rfl⟩
  intro y hy
  exact (hap y hy).trans (sub_nonneg.mp (hWpos y hy))

end

end MathFinLib.BlackScholes.AmericanPut.Geometry
