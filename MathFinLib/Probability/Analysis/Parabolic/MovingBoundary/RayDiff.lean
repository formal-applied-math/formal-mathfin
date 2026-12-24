/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Ring

/-! # Spatial estimates for the one-sided heat kernel

Bounds on the real kernel `ray d u` and its increments in `d` at a fixed time `u > 0`, and joint
continuity of `ray` at points with positive time.

## Main results

* `ray_diff`: for `u > 0`, `|ray (d + e) u - ray e u| ≤ 10 |d| / u^{3/2}`.
* `ray_abs`: for `u > 0`, `|ray d u| ≤ 10 |d| / u^{3/2}`.
* `ray_cont_pos`: `(d, u) ↦ ray d u` is continuous at every point with `u > 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat kernel, kernel estimate, mean value bound, MSC 35K10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Set Filter

private theorem ray_deriv {u : ℝ} (hu : 0 < u) (d : ℝ) :
    HasDerivAt (fun x => ray x u)
      ((1 - 2 * (d ^ 2 / (4 * u))) * Real.exp (-(d ^ 2) / (4 * u)) /
        (2 * Real.sqrt Real.pi * (u * Real.sqrt u))) d := by
  simp_rw [ray_eq hu]
  have hd : HasDerivAt (fun x : ℝ => x) 1 d := hasDerivAt_id' d
  convert (hd.div_const (2 * Real.sqrt Real.pi * (u * Real.sqrt u))).mul
    (((hd.fun_pow 2).neg.div_const (4 * u)).exp) using 1 <;> try rfl
  simp only [Pi.neg_apply]
  ring

private theorem ray_deriv_bound {u : ℝ} (hu : 0 < u) (x : ℝ) :
    ‖deriv (fun d => ray d u) x‖ ≤ 10 / (u * Real.sqrt u) := by
  have gaussian_factor {x : ℝ} (hx : 0 ≤ x) :
      |(1 - 2*x) * Real.exp (-x)| ≤ 3 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), abs_le]
    constructor <;> linarith [Real.add_one_le_exp x]
  have hs : 1 ≤ Real.sqrt Real.pi :=
    Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
  rw [(ray_deriv hu x).deriv, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < 2 * Real.sqrt Real.pi * (u * Real.sqrt u)),
    neg_div, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt Real.pi)]
  exact (gaussian_factor (show 0 ≤ x ^ 2 / (4 * u) by positivity)).trans (by linarith)

theorem ray_diff {u : ℝ} (hu : 0 < u) (d e : ℝ) :
    |ray (d+e) u - ray e u| ≤ 10 * |d| / (u * Real.sqrt u) := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (ray_deriv hu x).differentiableAt)
    (fun x _ => ray_deriv_bound hu x) (mem_univ e) (mem_univ (d+e))
  simpa only [Real.norm_eq_abs, add_sub_cancel_right, div_mul_eq_mul_div] using h

theorem ray_abs {u : ℝ} (hu : 0 < u) (d : ℝ) :
    |ray d u| ≤ 10 * |d| / (u * Real.sqrt u) := by
  simpa only [add_zero, ray_eq hu 0, zero_div, zero_mul, sub_zero] using ray_diff hu d 0

theorem ray_cont_pos {d u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ => ray p.1 p.2) (d,u) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ =>
      p.1 / (2 * Real.sqrt Real.pi * (p.2 * Real.sqrt p.2)) *
        Real.exp (-(p.1 ^ 2) / (4 * p.2))) (d,u) := by
    fun_prop (disch := simp only; positivity)
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hu)] with p hp
  exact ray_eq hp p.1

end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
