/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Convolution powers of a measure on the line

`convPow ν n` is the `n`-fold additive convolution of `ν` with itself: for a probability law it is
the law of a sum of `n` independent variables of law `ν`.

## Main definitions

* `MathFinLib.convPow ν n`: the `n`-fold convolution power, with `convPow ν 0 = δ₀`.

## Main results

* `MathFinLib.charFun_convPow`: the characteristic function is the `n`-th power.
* `MathFinLib.convPow_smul`: `(a • ν)^{*n} = aⁿ • ν^{*n}`.
* `MathFinLib.convPow_Iio_zero`: powers of a measure on `[0, ∞)` stay on `[0, ∞)`.
* `MathFinLib.lintegral_exp_neg_convPow`: the Laplace transform is the `n`-th power.

## Tags

convolution power, sum of independent variables, Laplace transform, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set
open scoped ENNReal

/-- `n`-fold additive convolution of `ν` with itself: `convPow ν 0 = δ₀`,
`convPow ν (n+1) = convPow ν n ∗ ν`. For a probability law `ν` this is the law of `∑_{k < n} Xₖ`
for independent `Xₖ ∼ ν`. -/
noncomputable def convPow (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => convPow ν n ∗ ν

/-- A convolution power of a probability measure is a probability measure. -/
instance convPow_isProbabilityMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (convPow ν n) := by
  induction n with
  | zero => unfold convPow; infer_instance
  | succ n ih => unfold convPow; infer_instance

/-- A convolution power of a finite measure is finite. -/
instance convPow_isFiniteMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (convPow ν n) := by
  induction n with
  | zero => unfold convPow; infer_instance
  | succ n ih => unfold convPow; infer_instance

/-- **The characteristic function of an `n`-fold convolution is the `n`-th power**
of the characteristic function — the measure-level statement that the charFun of a
sum of `n` i.i.d. variables is `(charFun)ⁿ`. -/
lemma charFun_convPow (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (t : ℝ) :
    charFun (convPow ν n) t = (charFun ν t) ^ n := by
  induction n with
  | zero => simp [convPow, charFun_dirac]
  | succ k ih => rw [convPow, charFun_conv, ih, pow_succ]

/-- Scaling the measure by `a` scales the `n`-th convolution power by `aⁿ`. -/
lemma convPow_smul (a : ℝ≥0∞) (ha : a ≠ ∞) (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    convPow (a • ν) n = a ^ n • convPow ν n := by
  have := Measure.smul_finite ν ha
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    rw [convPow, ih, Measure.conv_smul_left, convPow, pow_succ, mul_smul]
    congr 1
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [Measure.lintegral_conv hf, lintegral_smul_measure, Measure.lintegral_conv hf]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    exact lintegral_const_mul' _ _ ha

/-- The Laplace transform of the `n`-th convolution power is the `n`-th power of the transform. -/
lemma lintegral_exp_neg_convPow (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : ℝ) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂(convPow ν n)
      = (∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂ν) ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-s * y)) := by fun_prop
    rw [convPow, Measure.lintegral_conv hm, pow_succ, ← ih, ← lintegral_mul_const _ hm]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

/-- A convolution power of a measure on `[0, ∞)` is on `[0, ∞)`. -/
lemma convPow_Iio_zero {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0) (n : ℕ) :
    convPow ν n (Iio 0) = 0 := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    have h0 : ∀ᵐ x ∂(convPow ν n), 0 ≤ x := by
      rw [ae_iff]; simpa only [not_le, Iio_def] using ih
    have h1 : ∀ᵐ x ∂ν, 0 ≤ x := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
    rw [convPow, ← lintegral_indicator_one measurableSet_Iio,
      Measure.lintegral_conv (measurable_one.indicator measurableSet_Iio)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h0] with x hx
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h1] with y hy
    simp [not_lt.2 (add_nonneg hx hy)]

end MathFinLib
