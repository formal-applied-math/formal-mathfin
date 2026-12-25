/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Fourier.SignedStepTaylor
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Convolution powers of a measure on the line

`convPow ν n` is the `n`-fold additive convolution of `ν` with itself: for a probability law it is
the law of a sum of `n` independent variables of law `ν`.

The powers `ν n ^{∗ j n}` of laws which depend on `n` are the laws of a random walk after `j n`
steps, each of which lasts the time `h n`. If `(φ_{ν n}(ξ) - 1) / h n → ψ ξ` for the characteristic
functions, `h n → 0` and `j n * h n → t`, then they converge weakly to the law with characteristic
function `exp (t ψ ξ)`, whatever the numbers `j n`.

## Main definitions

* `MathFinLib.convPow ν n`: the `n`-fold convolution power, with `convPow ν 0 = δ₀`.

## Main results

* `MathFinLib.charFun_convPow`: the characteristic function is the `n`-th power.
* `MathFinLib.convPow_smul`: `(a • ν)^{*n} = aⁿ • ν^{*n}`.
* `MathFinLib.convPow_Iio_zero`: powers of a measure on `[0, ∞)` stay on `[0, ∞)`.
* `MathFinLib.lintegral_exp_neg_convPow`: the Laplace transform is the `n`-th power.
* `MathFinLib.integral_convPow_succ`: the integral of a bounded function against the power `n + 1`,
  one increment at a time.
* `MathFinLib.tendsto_convPow_of_tendsto_charFun`: the weak limit of powers of laws which depend on
  `n`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §26, for characteristic functions
* [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*][Sato1999], Ch. 1, for the limit
  laws

## Tags

convolution power, sum of independent variables, Laplace transform, triangular array, weak
convergence, characteristic function, MSC 60E05, MSC 60E10, MSC 60F05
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

section Step

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ}

/-- A step of the walk: the integral against `ν^{∗(j+1)}` is the integral over the first increment
of the integral against `ν^{∗j}`. -/
lemma integral_convPow_succ {f : ℝ → ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (j : ℕ)
    (x : ℝ) : ∫ y, f (x + y) ∂convPow ν (j + 1) = ∫ y, ∫ z, f (x + y + z) ∂convPow ν j ∂ν := by
  have h1 : Integrable (fun y ↦ f (x + y)) (ν ∗ convPow ν j) :=
    .of_bound (hf.comp (measurable_const_add x)).aestronglyMeasurable C (ae_of_all _ fun y ↦ hC _)
  rw [convPow, Measure.conv_comm, integral_conv h1]
  simp only [add_assoc]

/-- The inner integral of `integral_convPow_succ` is integrable. -/
lemma integrable_integral_convPow {f : ℝ → ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C)
    (j : ℕ) (x : ℝ) : Integrable (fun y ↦ ∫ z, f (x + y + z) ∂convPow ν j) ν := by
  refine .of_bound (C := C) ?_ (ae_of_all _ fun y ↦ ?_)
  · exact (((hf.comp measurable_add).stronglyMeasurable.integral_prod_right'
      (ν := convPow ν j)).measurable.comp (measurable_const_add x)).aestronglyMeasurable
  · simpa using norm_integral_le_of_norm_le_const (μ := convPow ν j) (f := fun z ↦ f (x + y + z))
      (C := C) (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hC _))

end Step

section Limit

open ProbabilityTheory Filter
open scoped NNReal Topology

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
  {μ : ℝ≥0 → Measure ℝ} [∀ t, IsProbabilityMeasure (μ t)] {ψ : ℝ → ℂ} {h : ι → ℝ≥0}

/-- **Convolution powers of laws which depend on `n`.** Let `h n > 0` in the end, `h n → 0`, and
let `(φ_{ν n}(ξ) - 1) / h n → ψ ξ` for every `ξ`, where `φ` is the characteristic function. Let
`μ t` be a probability measure with characteristic function `exp (t ψ ξ)`. If `j n * h n → t`, then
the convolution powers `ν n ^{∗ j n}` converge weakly to `μ t`. So a random walk with steps of the
law `ν n`, each lasting the time `h n`, has at the time `t` in the limit the law `μ t`. -/
theorem tendsto_convPow_of_tendsto_charFun [l.IsCountablyGenerated]
    (hμ : ∀ t ξ, charFun (μ t) ξ = Complex.exp (t * ψ ξ)) (hpos : ∀ᶠ n in l, 0 < h n)
    (h0 : Tendsto h l (𝓝 0))
    (hν : ∀ ξ, Tendsto (fun n ↦ (charFun (ν n) ξ - 1) / (h n : ℂ)) l (𝓝 (ψ ξ)))
    {j : ι → ℕ} {t : ℝ≥0} (hj : Tendsto (fun n ↦ (j n : ℝ≥0) * h n) l (𝓝 t)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ ⟨convPow (ν n) (j n), inferInstance⟩) l
      (𝓝 ⟨μ t, inferInstance⟩) := by
  have hj' : Tendsto (fun n ↦ (j n : ℝ) * h n) l (𝓝 (t : ℝ)) := by
    simpa using (NNReal.tendsto_coe.2 hj)
  have hh' : Tendsto (fun n ↦ (h n : ℝ)) l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (NNReal.tendsto_coe.2 h0),
      hpos.mono fun n hn ↦ by simpa using hn.ne'⟩
  have hchar (ξ : ℝ) : Tendsto (fun n ↦ charFun (convPow (ν n) (j n)) ξ) l
      (𝓝 (charFun (μ t) ξ)) := by
    have hexp : Tendsto (fun n ↦ charFun (μ (h n)) ξ ^ j n) l (𝓝 (charFun (μ t) ξ)) := by
      simp only [hμ, ← Complex.exp_nat_mul]
      refine (Complex.continuous_exp.tendsto _).comp ?_
      have := ((Complex.continuous_ofReal.tendsto _).comp hj').mul_const (ψ ξ)
      refine this.congr fun n ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    have hderiv : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * ψ ξ)) (ψ ξ) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (ψ ξ)).cexp
      simpa using this
    have hslope : Tendsto (fun n ↦ (charFun (μ (h n)) ξ - 1) / (h n : ℂ)) l (𝓝 (ψ ξ)) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.1 hderiv).comp hh').congr fun n ↦ ?_
      simp only [Function.comp_apply, hμ, zero_add, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, Complex.real_smul, Complex.ofReal_inv]
      rw [div_eq_inv_mul]
    have hdiff : Tendsto (fun n ↦ charFun (convPow (ν n) (j n)) ξ - charFun (μ (h n)) ξ ^ j n) l
        (𝓝 0) := by
      have hb : Tendsto (fun n ↦ ((j n : ℝ) * h n) * ‖(charFun (ν n) ξ - 1) / (h n : ℂ) -
          (charFun (μ (h n)) ξ - 1) / (h n : ℂ)‖) l (𝓝 0) := by
        simpa using hj'.mul ((hν ξ).sub hslope).norm
      refine squeeze_zero_norm' (hpos.mono fun n hn ↦ ?_) hb
      have hn' : (h n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have h1 := Complex.norm_pow_sub_pow_le_of_norm_le (j n) (a := 1)
        (norm_charFun_le_one (μ := ν n) ξ) (norm_charFun_le_one (μ := μ (h n)) ξ)
      rw [charFun_convPow]
      refine h1.trans_eq ?_
      rw [← sub_div, norm_div, sub_sub_sub_cancel_right]
      have : ‖(h n : ℂ)‖ = h n := by simp
      rw [this]
      have : (h n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      rw [one_pow, mul_one]
    simpa using hdiff.add hexp
  exact tendsto_of_seq_tendsto fun u hu ↦
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ (hchar ξ).comp hu

end Limit

end MathFinLib
