/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Gaussian.GaussianMoments
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Gaussian integration by parts for polynomials

For a centred Gaussian of variance `v`, the moment recursion on monomials gives
`E[X p(X)] = v E[p'(X)]` by linearity. The identity includes the point mass at zero.
Its affine form supplies the Hermite recurrence under a Gaussian transition law.

## Main results

* `integrable_eval_gaussianReal` supplies integrability for every polynomial.
* `integral_mul_eval_gaussianReal` is Stein's identity for polynomials.
* `integral_mul_eval_affine_gaussianReal` transports it through an affine change of variable.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], ch. 4

## Tags

Gaussian measure, polynomial, Stein identity, integration by parts, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal

/-- Every polynomial has a finite first absolute moment under a Gaussian law. -/
theorem integrable_eval_gaussianReal (p : Polynomial ℝ) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ p.eval x) (gaussianReal m v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using! hp.add hq
  | monomial n a =>
    by_cases hn : n = 0
    · simp [hn]
    have h := (memLp_id_gaussianReal (μ := m) (v := v) n).integrable_norm_pow
      (p := n) (by simp [hn])
    have hi : Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal m v) := by
      refine h.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      simp [norm_pow]
    simpa only [eval_monomial] using hi.const_mul a

/-- `𝔼[(c + Y)/s] = c/s` for `Y ~ N(0, v)`. -/
theorem integral_add_div_gaussianReal (c s : ℝ) (v : ℝ≥0) :
    ∫ x, (c + x) / s ∂(gaussianReal 0 v) = c / s := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  rw [integral_div, integral_add (integrable_const c) h1, integral_id_gaussianReal]
  simp

/-- `𝔼[(c + Y)²] = c² + v` for `Y ~ N(0, v)`. -/
theorem integral_add_sq_gaussianReal (c : ℝ) (v : ℝ≥0) :
    ∫ x, (c + x) ^ 2 ∂(gaussianReal 0 v) = c ^ 2 + v := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hlin : Integrable (fun x : ℝ ↦ c ^ 2 + 2 * c * x) (gaussianReal 0 v) :=
    (integrable_const _).add (h1.const_mul _)
  rw [show (fun x : ℝ ↦ (c + x) ^ 2) = fun x ↦ c ^ 2 + 2 * c * x + x ^ 2 from
      funext fun x ↦ by ring,
    integral_add hlin h2, integral_add (integrable_const _) (h1.const_mul _), integral_const_mul,
    integral_id_gaussianReal, integral_sq_gaussianReal]
  simp

/-- `(c + Y)²` is integrable for `Y ~ N(0, v)`. -/
theorem integrable_add_sq_gaussianReal (c : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (c + x) ^ 2) (gaussianReal 0 v) := by
  convert integrable_eval_gaussianReal ((C c + X) ^ 2) 0 v using 1
  funext x
  simp

/-- The two-step moment recursion, including the odd moments. -/
lemma integral_pow_succ_gaussianReal (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (n + 1) ∂gaussianReal 0 v =
      (v : ℝ) * n * ∫ x, x ^ (n - 1) ∂gaussianReal 0 v := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [integral_pow_two_mul_add_one_gaussianReal]
    cases k with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, integral_pow_two_mul_add_one_gaussianReal]
      simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.add_sub_cancel,
      integral_pow_two_mul_gaussianReal, integral_pow_two_mul_gaussianReal,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one, pow_succ,
      Nat.cast_mul]
    ring

/-- Stein's identity under a centred Gaussian law, with no smoothness or tail
assumptions beyond polynomiality. -/
theorem integral_mul_eval_gaussianReal (p : Polynomial ℝ) (v : ℝ≥0) :
    ∫ x, x * p.eval x ∂gaussianReal 0 v =
      (v : ℝ) * ∫ x, p.derivative.eval x ∂gaussianReal 0 v := by
  have hi (q : Polynomial ℝ) : Integrable (fun x ↦ x * q.eval x) (gaussianReal 0 v) := by
    have he : (fun x ↦ x * q.eval x) = (fun x ↦ (X * q).eval x) := by
      funext x
      rw [eval_mul, eval_X]
    rw [he]
    exact integrable_eval_gaussianReal _ _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, mul_add, map_add]
    rw [integral_add (hi p) (hi q), integral_add (integrable_eval_gaussianReal _ _ _)
      (integrable_eval_gaussianReal _ _ _), hp, hq, mul_add]
  | monomial n a =>
    simp only [derivative_monomial, eval_monomial]
    simp_rw [show ∀ x : ℝ, x * (a * x ^ n) = a * x ^ (n + 1) from
      fun x ↦ by rw [pow_succ]; ring]
    rw [integral_const_mul, integral_const_mul, integral_pow_succ_gaussianReal]
    ring

/-- Integration by parts at an affine argument. -/
theorem integral_mul_eval_affine_gaussianReal (p : Polynomial ℝ) (a b : ℝ) (v : ℝ≥0) :
    ∫ x, x * p.eval (a + b * x) ∂gaussianReal 0 v =
      (v : ℝ) * (b * ∫ x, p.derivative.eval (a + b * x) ∂gaussianReal 0 v) := by
  have h := integral_mul_eval_gaussianReal (p.comp (C a + C b * X)) v
  simpa [derivative_comp, eval_comp, integral_const_mul] using h

end MathFinLib
