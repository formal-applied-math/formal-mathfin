/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Gaussian.GaussianMoments
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian integration by parts

For a normal variable `X` with mean `m` and variance `v`, `E[(X - m) f(X)] = v E[f'(X)]` for every
differentiable `f` for which the three variables are integrable: the density `g` satisfies
`(x - m) g(x) = -v g'(x)`, and the boundary terms vanish. The identity includes the point mass
`v = 0`. For polynomials integrability is automatic. The affine form of the polynomial case supplies
the Hermite recurrence under a Gaussian transition law.

## Main results

* `integrable_eval_gaussianReal` supplies integrability for every polynomial.
* `integral_sub_mul_gaussianReal` is Stein's identity for a differentiable function.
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

/-- **Gaussian integration by parts**, one variable: `E[(X - m) f(X)] = v E[f'(X)]` for `X` normal
with mean `m` and variance `v`, if `f` is differentiable and `f(X)`, `f'(X)` and `(X - m) f(X)` are
integrable. The variance may be zero. -/
theorem integral_sub_mul_gaussianReal {f f' : ℝ → ℝ} {m : ℝ} {v : ℝ≥0}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hi : Integrable f (gaussianReal m v))
    (hi' : Integrable f' (gaussianReal m v))
    (hx : Integrable (fun x ↦ (x - m) * f x) (gaussianReal m v)) :
    ∫ x, (x - m) * f x ∂gaussianReal m v = v * ∫ x, f' x ∂gaussianReal m v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvol {g : ℝ → ℝ} (hg : Integrable g (gaussianReal m v)) :
      Integrable (fun x ↦ gaussianPDFReal m v x * g x) := by
    rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF m v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hg
  have hpdf (x : ℝ) : HasDerivAt (gaussianPDFReal m v)
      (-((x - m) / v) * gaussianPDFReal m v x) x := by
    have h : HasDerivAt (fun y ↦ -(y - m) ^ 2 / (2 * v)) (-(2 * (x - m)) / (2 * v)) x := by
      simpa using ((((hasDerivAt_id x).sub_const m).pow 2).neg).div_const (2 * (v : ℝ))
    refine (h.exp.const_mul (√(2 * Real.pi * v))⁻¹).congr_deriv ?_
    rw [gaussianPDFReal]
    have : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    field_simp
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := gaussianPDFReal m v) (v' := fun x ↦ -((x - m) / v) * gaussianPDFReal m v x)
    (fun x _ ↦ hf x) (fun x _ ↦ hpdf x)
    (((hvol hx).const_mul (-(v : ℝ)⁻¹)).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.mul_apply]; ring))
    ((hvol hi').congr (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring))
    ((hvol hi).congr (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring))
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  have e1 : ∫ x, f x * (-((x - m) / v) * gaussianPDFReal m v x)
      = -(v : ℝ)⁻¹ * ∫ x, gaussianPDFReal m v x • ((x - m) * f x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul]
    ring
  have e2 : ∫ x, f' x * gaussianPDFReal m v x = ∫ x, gaussianPDFReal m v x • f' x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
  rw [e1, e2] at key
  field_simp at key
  linarith

/-- **Stein's identity for polynomials**: `E[X p(X)] = v E[p'(X)]` for `X` normal with mean `0` and
variance `v`. -/
theorem integral_mul_eval_gaussianReal (p : Polynomial ℝ) (v : ℝ≥0) :
    ∫ x, x * p.eval x ∂gaussianReal 0 v =
      (v : ℝ) * ∫ x, p.derivative.eval x ∂gaussianReal 0 v := by
  simpa using integral_sub_mul_gaussianReal (m := 0) (v := v) (Polynomial.hasDerivAt p)
    (integrable_eval_gaussianReal p 0 v) (integrable_eval_gaussianReal (derivative p) 0 v)
    ((integrable_eval_gaussianReal (X * p) 0 v).congr (ae_of_all _ fun x ↦ by simp))

/-- The two-step moment recursion, including the odd moments. -/
lemma integral_pow_succ_gaussianReal (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (n + 1) ∂gaussianReal 0 v =
      (v : ℝ) * n * ∫ x, x ^ (n - 1) ∂gaussianReal 0 v := by
  simpa [pow_succ', derivative_X_pow, integral_const_mul, mul_assoc]
    using integral_mul_eval_gaussianReal (X ^ n) v

/-- Integration by parts at an affine argument. -/
theorem integral_mul_eval_affine_gaussianReal (p : Polynomial ℝ) (a b : ℝ) (v : ℝ≥0) :
    ∫ x, x * p.eval (a + b * x) ∂gaussianReal 0 v =
      (v : ℝ) * (b * ∫ x, p.derivative.eval (a + b * x) ∂gaussianReal 0 v) := by
  have h := integral_mul_eval_gaussianReal (p.comp (C a + C b * X)) v
  simpa [derivative_comp, eval_comp, integral_const_mul] using h

end MathFinLib
