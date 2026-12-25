/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Integrals of `√((b − x)(x − a))` between its two roots

The function `√((b − x)(x − a))` on `[a, b]` is a half ellipse (a half disc up to scaling). Its
integral is the area of a half disc of radius `(b − a)/2`. Its integral against `dx/x`, for
`0 ≤ a`, is `π(√b − √a)²/2`; the case `a = 0` is allowed, where the integrand is unbounded at `0`.
These are the two integrals behind the mass and the mean of the Marchenko-Pastur law
(`Choice/Performance/MarchenkoPasturEdge.lean`).

## Main results

* `integral_sqrt_sub_mul_sub`: `∫ₐᵇ √((b − x)(x − a)) dx = π(b − a)²/8` for `a ≤ b`.
* `integral_sqrt_sub_mul_sub_div`: `∫ₐᵇ √((b − x)(x − a))/x dx = π(√b − √a)²/2` for `0 ≤ a ≤ b`.
* `intervalIntegrable_sqrt_sub_mul_sub_div`: the second integrand is integrable.

## References

* [Bai and Silverstein, *Spectral Analysis of Large Dimensional Random
Matrices*][BaiSilverstein2010], ch. 3

## Tags

semicircle integral, arcsine, definite integral, Marchenko-Pastur, MSC 60B20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set Real

/-- The half-disc area between the two roots: `∫ₐᵇ √((b − x)(x − a)) dx = π(b − a)²/8`. -/
theorem integral_sqrt_sub_mul_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, √((b - x) * (x - a)) = π / 8 * (b - a) ^ 2 := by
  set r := (b - a) / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have h := intervalIntegral.smul_integral_comp_mul_add
    (fun x ↦ √((b - x) * (x - a))) (a := -1) (b := 1) r ((a + b) / 2)
  rw [show r * -1 + (a + b) / 2 = a by rw [hr]; ring,
    show r * 1 + (a + b) / 2 = b by rw [hr]; ring] at h
  have hf : ∀ t : ℝ, √((b - (r * t + (a + b) / 2)) * (r * t + (a + b) / 2 - a))
      = r * √(1 - t ^ 2) := fun t ↦ by
    rw [show (b - (r * t + (a + b) / 2)) * (r * t + (a + b) / 2 - a) = r ^ 2 * (1 - t ^ 2) by
      rw [hr]; ring, sqrt_mul (sq_nonneg r), sqrt_sq hr0]
  simp_rw [hf] at h
  rw [← h, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul, hr]
  ring

/-- An antiderivative of `√((b − x)(x − a))/x` on `(a, b)`, continuous on `[a, b]`. -/
private noncomputable def sqrtDivPrimitive (a b x : ℝ) : ℝ :=
  √((b - x) * (x - a)) + (a + b) / 2 * arcsin ((x - (a + b) / 2) / ((b - a) / 2))
    - √(a * b) * arcsin (((a + b) / 2 * x - a * b) / ((b - a) / 2 * x))

private theorem continuousOn_sqrtDivPrimitive {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ContinuousOn (sqrtDivPrimitive a b) (Icc a b) := by
  refine ContinuousOn.sub (Continuous.continuousOn (by fun_prop)) ?_
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using continuousOn_const
  · refine continuousOn_const.mul (continuous_arcsin.comp_continuousOn ?_)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    exact mul_ne_zero (by linarith) (ha'.trans_le hx.1).ne'

private theorem hasDerivAt_sqrtDivPrimitive {a b x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Ioo a b) :
    HasDerivAt (sqrtDivPrimitive a b) (√((b - x) * (x - a)) / x) x := by
  obtain ⟨hax, hxb⟩ := hx
  have hx0 : 0 < x := ha.trans_lt hax
  set m := (a + b) / 2 with hm
  set r := (b - a) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hP : 0 < (b - x) * (x - a) := mul_pos (by linarith) (by linarith)
  set R := √((b - x) * (x - a)) with hR
  have hR0 : 0 < R := sqrt_pos.2 hP
  have hR2 : R ^ 2 = (b - x) * (x - a) := sq_sqrt hP.le
  have h1 : HasDerivAt (fun y ↦ √((b - y) * (y - a))) ((m - x) / R) x := by
    have h : HasDerivAt (fun y ↦ (b - y) * (y - a)) (-1 * (x - a) + (b - x) * 1) x :=
      ((hasDerivAt_id x).const_sub b).mul ((hasDerivAt_id x).sub_const a)
    refine (HasDerivAt.sqrt h hP.ne').congr_deriv ?_
    rw [← hR]
    rw [hm]
    field_simp
    ring
  have h2 : HasDerivAt (fun y ↦ arcsin ((y - m) / r)) (1 / R) x := by
    set u := (x - m) / r with hu
    have hu2 : 1 - u ^ 2 = (R / r) ^ 2 := by
      rw [hu, div_pow, div_pow R, hR2, hm]
      field_simp
      rw [hr]
      ring
    have hpos : 0 < 1 - u ^ 2 := by rw [hu2]; positivity
    have h := (hasDerivAt_arcsin (x := u) (fun h ↦ by rw [h] at hpos; norm_num at hpos)
      (fun h ↦ by rw [h] at hpos; norm_num at hpos)).comp x
      (((hasDerivAt_id x).sub_const m).div_const r)
    refine h.congr_deriv ?_
    rw [hu2, sqrt_sq (by positivity)]
    field_simp
  have h3 : HasDerivAt (fun y ↦ √(a * b) * arcsin ((m * y - a * b) / (r * y)))
      (a * b / (x * R)) x := by
    rcases ha.eq_or_lt with h0 | ha'
    · simpa [← h0] using hasDerivAt_const x (0 : ℝ)
    have hab : 0 < a * b := mul_pos ha' (by linarith)
    have hs : 0 < √(a * b) := sqrt_pos.2 hab
    have hs2 : √(a * b) ^ 2 = a * b := sq_sqrt hab.le
    set u := (m * x - a * b) / (r * x) with hu
    have hu2 : 1 - u ^ 2 = (√(a * b) * R / (r * x)) ^ 2 := by
      rw [hu, div_pow, div_pow (√(a * b) * R), mul_pow (√(a * b)), hs2, hR2]
      field_simp
      rw [hr, hm]
      ring
    have hpos : 0 < 1 - u ^ 2 := by rw [hu2]; positivity
    have h := ((hasDerivAt_arcsin (x := u) (fun h ↦ by rw [h] at hpos; norm_num at hpos)
      (fun h ↦ by rw [h] at hpos; norm_num at hpos)).comp x
      ((((hasDerivAt_id x).const_mul m).sub_const (a * b)).div
        ((hasDerivAt_id x).const_mul r) (mul_pos hr0 hx0).ne')).const_mul √(a * b)
    refine h.congr_deriv ?_
    rw [hu2, sqrt_sq (by positivity)]
    simp only [id_eq]
    field_simp
    ring
  refine ((h1.add (h2.const_mul m)).sub h3).congr_deriv ?_
  field_simp
  rw [hR2, hm]
  ring

/-- `√((b − x)(x − a))/x` is integrable between the two roots, also when `a = 0`. -/
theorem intervalIntegrable_sqrt_sub_mul_sub_div {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x ↦ √((b - x) * (x - a)) / x) volume a b := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_sqrtDivPrimitive ha hab')
    (fun x hx ↦ hasDerivAt_sqrtDivPrimitive ha hx)
    fun x hx ↦ div_nonneg (sqrt_nonneg _) (ha.trans_lt hx.1).le

/-- **The integral of `√((b − x)(x − a))/x` between the two roots**, for `0 ≤ a ≤ b`. -/
theorem integral_sqrt_sub_mul_sub_div {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, √((b - x) * (x - a)) / x = π / 2 * (√b - √a) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_sqrtDivPrimitive ha hab')
    (fun x hx ↦ hasDerivAt_sqrtDivPrimitive ha hx)
    (intervalIntegrable_sqrt_sub_mul_sub_div ha hab)]
  have hr : (b - a) / 2 ≠ 0 := by linarith
  have hb : b ≠ 0 := by linarith
  have h1 : (b - (a + b) / 2) / ((b - a) / 2) = 1 := by field_simp; ring
  have h2 : (a - (a + b) / 2) / ((b - a) / 2) = -1 := by
    rw [div_eq_iff hr]; ring
  have h3 : ((a + b) / 2 * b - a * b) / ((b - a) / 2 * b) = 1 := by
    rw [div_eq_one_iff_eq (mul_ne_zero hr hb)]; ring
  have h4 : √(a * b) * arcsin (((a + b) / 2 * a - a * b) / ((b - a) / 2 * a))
      = √(a * b) * -(π / 2) := by
    rcases ha.eq_or_lt with h0 | ha'
    · simp [← h0]
    have : ((a + b) / 2 * a - a * b) / ((b - a) / 2 * a) = -1 := by
      rw [div_eq_iff (mul_ne_zero hr ha'.ne')]; ring
    rw [this, arcsin_neg_one]
  have hsq : (√b - √a) ^ 2 = a + b - 2 * √(a * b) := by
    rw [sqrt_mul ha, sub_sq, sq_sqrt ha, sq_sqrt (ha.trans hab)]; ring
  simp only [sqrtDivPrimitive, h1, h2, h3, h4, sub_self, zero_mul, mul_zero, sqrt_zero,
    arcsin_one, arcsin_neg_one, hsq]
  ring

end MathFinLib
