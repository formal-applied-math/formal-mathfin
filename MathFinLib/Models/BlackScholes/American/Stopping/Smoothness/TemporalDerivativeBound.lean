/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.DilationComparison

/-!
# An explicit time-derivative bound and the dilation derivative at scale one

For the normalized American put, `actualTemporalDerivativeBound k h x a T` is an explicit
candidate bound on the time derivative of the price for times in `[a, T]`, `a > 0`, built from
the dilation error coefficient and `dilationWeight x`. This module records the derivative at
scale `ρ = 1` of a parabolic dilation and the nonnegativity of the bound.

## Main definitions

* `actualTemporalDerivativeBound k h x a T`: the explicit bound
  `((2 * |k - h - 1| + 4 * h + 1) * Real.exp ((10 + 3 * |k - h - 1|) * T) * dilationWeight x +
  |x| * Real.exp x) / (2 * a)`.

## Main results

* `parabolicDilation_hasDeriv_scale_one`: the derivative at `ρ = 1` of
  `ρ ↦ u (ρ * x) (ρ ^ 2 * t) - u x t` for `u` jointly differentiable at `(x, t)`.
* `actualTemporalDerivativeBound_nonneg`: the bound is nonnegative.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, time derivative, parabolic dilation, a priori estimate, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

theorem parabolicDilation_hasDeriv_scale_one {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun z : ℝ × ℝ => u z.1 z.2) (x,t)) :
    HasDerivAt (fun ρ : ℝ => u (ρ*x) (ρ^2*t)-u x t)
      (x*deriv (fun y => u y t) x+2*t*deriv (u x) t) 1 := by
  let A := fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) (x,t)
  have hA : HasFDerivAt (fun z : ℝ × ℝ => u z.1 z.2) A (x,t) := hu.hasFDerivAt
  have hx : HasDerivAt (fun y => u y t) (A (1,0)) x := by
    simpa only [Function.comp_def,id_eq] using
      hA.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have ht : HasDerivAt (u x) (A (0,1)) t := by
    simpa only [Function.comp_def,id_eq] using
      hA.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hpath : HasDerivAt (fun ρ : ℝ => (ρ*x,ρ^2*t)) (x,2*t) 1 := by
    convert! ((hasDerivAt_id (1 : ℝ)).mul_const x).prodMk
      (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const t) using 1
    simp
  have hAc : HasFDerivAt (fun z : ℝ × ℝ => u z.1 z.2) A ((1 : ℝ)*x,1^2*t) := by
    simpa only [one_mul,one_pow] using hA
  have hc := (hAc.comp_hasDerivAt 1 hpath).sub_const (u x t)
  rw [hx.deriv,ht.deriv]
  convert! hc using 1
  rw [show ((x,2*t) : ℝ × ℝ) = x • (1,0)+(2*t) • (0,1) by ext <;> simp]
  simp only [map_add,map_smul,smul_eq_mul]

/-- The explicit upper bound on the time derivative of the price for times in `[a, T]`, from the
dilation inequality at scale one. -/
noncomputable def actualTemporalDerivativeBound (k h x a T : ℝ) : ℝ :=
  ((2*|k-h-1|+4*h+1)*Real.exp ((10+3*|k-h-1|)*T)*dilationWeight x+
    |x| * Real.exp x)/(2*a)

theorem actualTemporalDerivativeBound_nonneg {k h x a T : ℝ} (hh : 0 ≤ h) (ha : 0 < a) :
    0 ≤ actualTemporalDerivativeBound k h x a T := by
  unfold actualTemporalDerivativeBound
  exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (dilationWeight_pos x).le) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) (by positivity)

end MathFinLib.BlackScholes.AmericanPut.Stopping
