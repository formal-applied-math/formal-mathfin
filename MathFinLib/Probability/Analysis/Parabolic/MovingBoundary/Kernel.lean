/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Weights
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Heat kernel on the right half-plane

Properties of the complex one-sided heat kernel `kernel d u` for `re u > 0`: it agrees with the
real kernel `ray` at real arguments, it is complex differentiable along differentiable
substitutions, and it obeys size and Lipschitz bounds in `d` on parabolic regions
`‖d‖ ≤ B √‖u‖`.

## Main results

* `kernel_real`: for real `d` and `u > 0`, `kernel d u = ray d u`.
* `kernel_diff`: if `d` and `u` are complex differentiable at `z` and `re (u z) > 0`, then
  `w ↦ kernel (d w) (u w)` is complex differentiable at `z`.
* `kernel_bounds`: for `B > 0` there is `C > 0` such that, when `re u > 0` and
  `‖d‖, ‖e‖ ≤ B √‖u‖`, `‖kernel d u‖ ≤ C ‖d‖ / ‖u‖^{3/2}` and
  `‖kernel d u - kernel e u‖ ≤ C ‖d - e‖ / ‖u‖^{3/2}`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat kernel, complex heat kernel, half-plane, kernel estimate, MSC 35K10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Set
noncomputable section

theorem kernel_real (d : ℝ) {u : ℝ} (hu : 0 < u) : kernel d u = (ray d u : ℂ) := by
  have hs : ((Real.sqrt u : ℝ) : ℂ) = (u:ℂ) ^ (1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hu.le]
    push_cast
    rfl
  rw [kernel, ray_eq hu]
  push_cast
  rw [hs]

private theorem norm_denom (u : ℂ) :
    ‖2 * (Real.sqrt Real.pi : ℂ) * (u * u ^ (1/2:ℂ))‖ =
      2 * Real.sqrt Real.pi * amp ‖u‖ := by
  have hs : ‖u ^ (1/2:ℂ)‖ = Real.sqrt ‖u‖ := by
    rw [Real.sqrt_eq_rpow, ← Complex.norm_cpow_real]
    push_cast
    rfl
  rw [norm_mul, norm_mul, norm_mul, hs, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), amp]

theorem kernel_diff {d u : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℂ d z)
    (hu : DifferentiableAt ℂ u z) (hr : 0 < (u z).re) :
    DifferentiableAt ℂ (fun w => kernel (d w) (u w)) z := by
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl hr)
  have hp := hr.trans_le (Complex.re_le_norm (u z))
  have hne : 2 * (Real.sqrt Real.pi : ℂ) * (u z * u z ^ (1/2:ℂ)) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_denom]
    exact mul_pos (by positivity) (amp_pos hp)
  have hden : DifferentiableAt ℂ (fun w => 2 * (Real.sqrt Real.pi : ℂ) *
      (u w * u w ^ (1/2:ℂ))) z := (hu.mul (hu.cpow_const hs)).const_mul _
  have harg : DifferentiableAt ℂ (fun w => -(d w ^ 2) / (4*u w)) z :=
    (hd.pow 2).neg.div (hu.const_mul 4) (mul_ne_zero (by norm_num) (norm_pos_iff.mp hp))
  exact (hd.div hden hne).mul harg.cexp

private theorem spatial_deriv (u x : ℂ) :
    HasDerivAt (fun d => kernel d u)
      ((1 - 2 * (x^2/(4*u))) * Complex.exp (-(x^2)/(4*u)) /
        (2 * (Real.sqrt Real.pi : ℂ) * (u * u ^ (1/2:ℂ)))) x := by
  have hd := hasDerivAt_id' x
  unfold kernel
  convert! (hd.div_const (2 * (Real.sqrt Real.pi : ℂ) * (u * u ^ (1/2:ℂ)))).mul
    (((hd.fun_pow 2).neg.div_const (4*u)).cexp) using 1
  simp only [Pi.neg_apply]
  ring

private def scaleBound (B : ℝ) : ℝ :=
  (1 + 2 * (B^2/4)) * Real.exp (B^2/4) / (2 * Real.sqrt Real.pi)

private theorem spatial_bound {B : ℝ} {u x : ℂ} (hu : 0 < ‖u‖)
    (hx : ‖x‖ ≤ B * Real.sqrt ‖u‖) :
    ‖deriv (fun d => kernel d u) x‖ ≤ scaleBound B / amp ‖u‖ := by
  have hq : ‖x^2/(4*u)‖ ≤ B^2/4 := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_ofNat,
      div_le_iff₀ (show 0 < 4 * ‖u‖ by positivity)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hu.le]
    ring
  have hlin : ‖1 - 2 * (x^2/(4*u))‖ ≤ 1 + 2 * (B^2/4) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hq (by norm_num)) _
  have hex : ‖Complex.exp (-(x^2)/(4*u))‖ ≤ Real.exp (B^2/4) := by
    rw [Complex.norm_exp, neg_div]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rw [norm_neg]; exact hq))
  rw [(spatial_deriv u x).deriv, norm_div, norm_denom, norm_mul, scaleBound, div_div]
  exact div_le_div_of_nonneg_right (mul_le_mul hlin hex (norm_nonneg _) (by positivity))
    (mul_nonneg (by positivity) (amp_pos hu).le)

/-- On a parabolic disk the spatial derivative is uniformly controlled after
scaling by the three-halves power of the time modulus. -/
theorem kernel_bounds {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d e u : ℂ}, 0 < u.re →
      ‖d‖ ≤ B * Real.sqrt ‖u‖ → ‖e‖ ≤ B * Real.sqrt ‖u‖ →
      ‖kernel d u‖ ≤ C * ‖d‖ / amp ‖u‖ ∧
      ‖kernel d u - kernel e u‖ ≤ C * ‖d-e‖ / amp ‖u‖ := by
  refine ⟨scaleBound B, by unfold scaleBound; positivity, ?_⟩
  intro d e u hu hd he
  have hp := hu.trans_le (Complex.re_le_norm u)
  have hdiff (w : ℂ) (hw : ‖w‖ ≤ B * Real.sqrt ‖u‖) :
      ‖kernel d u - kernel w u‖ ≤ scaleBound B * ‖d-w‖ / amp ‖u‖ := by
    rw [← div_mul_eq_mul_div]
    apply (convex_closedBall (0:ℂ) (B * Real.sqrt ‖u‖)).norm_image_sub_le_of_norm_deriv_le
      (f := fun x => kernel x u) (fun x _ => (spatial_deriv u x).differentiableAt)
    · intro x hx
      exact spatial_bound hp (by simpa [Metric.mem_closedBall] using hx)
    · simpa [Metric.mem_closedBall] using hw
    · simpa [Metric.mem_closedBall] using hd
  refine ⟨?_, hdiff e he⟩
  simpa [kernel] using hdiff 0 (by rw [norm_zero]; positivity)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
