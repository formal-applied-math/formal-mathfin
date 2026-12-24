/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.OUSpectral
public import MathFinLib.Probability.Gaussian.PolynomialStein

/-!
# Hermite polynomials under a Gaussian transition

The OU generator calculation of Yang Ye gives the derivative of each Hermite
polynomial from the preceding one. Gaussian integration by parts then transports
the Hermite recurrence through the transition with mean `a x` and variance `1 − a²`.

## Main results

* `derivative_hermiteReal_succ` lowers the polynomial degree.
* `integral_hermiteReal_affine` gives the transition eigenvalue `aⁿ` for every degree.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], ch. 4

## Tags

Ornstein–Uhlenbeck transition, Hermite polynomials, Stein identity, MSC 60J60
-/

@[expose] public section

namespace MathFinLib.OUSpectral

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal

/-- The derivative of the next Hermite polynomial follows from the generator identity. -/
theorem derivative_hermiteReal_succ (n : ℕ) :
    (hermiteReal (n + 1)).derivative = (n + 1 : ℝ) • hermiteReal n := by
  have h := ouGen_hermite n
  rw [ouGen, Real.sq_sqrt (by norm_num), div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, one_smul, neg_mul, neg_smul] at h
  rw [hermiteReal_succ, map_sub, derivative_mul, derivative_X, one_mul, add_smul, one_smul]
  linear_combination (norm := abel) -h

/-- The Hermite recurrence averaged against an affine Gaussian. -/
theorem integral_hermiteReal_succ (a b : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ y, (hermiteReal (n + 1)).eval (a + b * y) ∂gaussianReal 0 v =
      a * (∫ y, (hermiteReal n).eval (a + b * y) ∂gaussianReal 0 v) +
      ((v : ℝ) * b ^ 2 - 1) *
        ∫ y, (hermiteReal n).derivative.eval (a + b * y) ∂gaussianReal 0 v := by
  have hi (p : Polynomial ℝ) :
      Integrable (fun y ↦ p.eval (a + b * y)) (gaussianReal 0 v) := by
    refine (integrable_eval_gaussianReal (p.comp (C a + C b * X)) 0 v).congr
      (.of_forall fun x ↦ ?_)
    simp
  have hm : Integrable (fun y ↦ y * (hermiteReal n).eval (a + b * y)) (gaussianReal 0 v) := by
    refine (integrable_eval_gaussianReal (X * (hermiteReal n).comp (C a + C b * X)) 0 v).congr
      (.of_forall fun x ↦ ?_)
    simp
  simp only [hermiteReal_succ, eval_sub, eval_mul, eval_X, add_mul, mul_assoc]
  have hadd : Integrable (fun y ↦ a * (hermiteReal n).eval (a + b * y) +
      b * (y * (hermiteReal n).eval (a + b * y))) (gaussianReal 0 v) :=
    ((hi _).const_mul a).add (hm.const_mul b)
  rw [integral_sub hadd (hi _),
    integral_add ((hi _).const_mul _) (hm.const_mul _), integral_const_mul,
    integral_const_mul, integral_mul_eval_affine_gaussianReal]
  ring

/-- The normalized OU transition multiplies the mode of order `n` by `aⁿ`.
The noise can be degenerate, including the initial time. -/
theorem integral_hermiteReal_affine (x a b : ℝ) (v : ℝ≥0)
    (hv : (v : ℝ) * b ^ 2 = 1 - a ^ 2) (n : ℕ) :
    ∫ y, (hermiteReal n).eval (a * x + b * y) ∂gaussianReal 0 v =
      a ^ n * (hermiteReal n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermiteReal_zero]
  | one =>
    rw [integral_hermiteReal_succ]
    simp [hermiteReal_succ, hermiteReal_zero]
  | more n ih ih' =>
    rw [integral_hermiteReal_succ, ih', hv, derivative_hermiteReal_succ]
    simp only [eval_smul, smul_eq_mul, integral_const_mul]
    rw [ih, hermiteReal_succ (n+1), eval_sub, eval_mul, eval_X,
      derivative_hermiteReal_succ, eval_smul, smul_eq_mul, pow_succ, pow_succ]
    ring

end MathFinLib.OUSpectral
