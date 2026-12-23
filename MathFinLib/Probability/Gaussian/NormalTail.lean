/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Pavel Gusev
-/
module

public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import MathFinLib.Probability.Gaussian.GaussianPartialMoments
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The left tail of the standard normal

Facts about `Φ` and the standard normal density `φ` used to bound option prices far from the
money: `Φ(x) → 0` as `x → −∞`, the Mills bound `−x·Φ(x) ≤ φ(x)`, the exponential bound
`Φ(−x) ≤ exp(−x²/2)` for `x ≥ 0`, `φ ≤ 1` with the Lipschitz bound on `Φ` that follows, and the
monotonicity of `φ` in `|x|`.

## Main results

* `tendsto_Phi_atBot`, `tendsto_Phi_atTop`: `Φ(x) → 0` as `x → −∞` and `Φ(x) → 1` as `x → +∞`.
* `neg_mul_Phi_le_gaussianPDFReal`: `−x·Φ(x) ≤ φ(x)` for all `x`.
* `Phi_neg_le_exp`: `Φ(−x) ≤ exp(−x²/2)` for `x ≥ 0`, the Chernoff bound for a standard normal.
* `gaussianPDFReal_zero_one_le_inv_sqrt`, `gaussianPDFReal_zero_one_le_one`: the standard normal
  density is at most `1/√(2π)`, hence at most `1`.
* `tendsto_gaussianPDFReal_zero_one_atTop`, `tendsto_gaussianPDFReal_zero_one_atBot`: the density
  tends to zero at both ends.
* `gaussianPDFReal_zero_one_le_of_abs_le`: `φ(y) ≤ φ(x)` when `|x| ≤ |y|`.
* `Phi_sub_le`: `Φ` is 1-Lipschitz, `Φ(y) − Φ(x) ≤ y − x` for `x ≤ y`.

## Tags

Mills ratio, normal tail bound, Gaussian tail, Chernoff bound, deep out-of-the-money option,
standard normal density, MSC 60E15, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open Filter Topology ProbabilityTheory MeasureTheory

/-- `Φ` tends to `0` at `−∞`. -/
theorem tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) :=
  cdf_gaussianReal_zero_one ▸ tendsto_cdf_atBot (gaussianReal 0 1)

/-- `Φ` tends to `1` at `+∞`. -/
theorem tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) :=
  cdf_gaussianReal_zero_one ▸ tendsto_cdf_atTop (gaussianReal 0 1)

/-- **The Mills bound**, in the form `−x·Φ(x) ≤ φ(x)`: the stop-loss value
`𝔼[(Z + x)⁺] = φ(x) + x·Φ(x)` of a standard normal `Z` is nonnegative. -/
theorem neg_mul_Phi_le_gaussianPDFReal (x : ℝ) : -x * Phi x ≤ gaussianPDFReal 0 1 x := by
  have h0 : 0 ≤ ∫ y, max (y - -x) 0 * gaussianPDFReal 0 1 y :=
    integral_nonneg fun y ↦ mul_nonneg (le_max_right _ _) (gaussianPDFReal_nonneg _ _ _)
  rw [integral_max_sub_mul_gaussianPDFReal, gaussianPDFReal_zero_one_neg, Phi_neg] at h0
  linarith

/-- The standard normal density is at most `1/√(2π)`, its value at zero. -/
theorem gaussianPDFReal_zero_one_le_inv_sqrt (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) zero_le_two))

/-- The standard normal density is at most `1`. -/
theorem gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 :=
  (gaussianPDFReal_zero_one_le_inv_sqrt x).trans
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [Real.pi_gt_three])))

/-- The standard normal density tends to zero at `+∞`. -/
theorem tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) atTop atBot := by
    have : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    simpa [neg_div] using (tendsto_neg_atTop_atBot.comp this).atBot_div_const two_pos
  have := (Real.tendsto_exp_atBot.comp h).const_mul (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  rw [mul_zero] at this
  exact this

/-- The standard normal density tends to zero at `−∞`. -/
theorem tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have := tendsto_gaussianPDFReal_zero_one_atTop.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, gaussianPDFReal_zero_one_neg] using this

/-- The standard normal density decreases in `|x|`: `φ(y) ≤ φ(x)` when `|x| ≤ |y|`. -/
theorem gaussianPDFReal_zero_one_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith [sq_le_sq.2 h])) (by positivity)

/-- **The Chernoff bound for a standard normal**, `Φ(−x) ≤ exp(−x²/2)` for `x ≥ 0`: Markov's
inequality for `exp(xZ)`, whose mean is `exp(x²/2)`. -/
theorem Phi_neg_le_exp {x : ℝ} (hx : 0 ≤ x) : Phi (-x) ≤ Real.exp (-x ^ 2 / 2) :=
  calc Phi (-x) = (gaussianReal 0 1).real (Set.Ioi x) := (gaussianReal_Ioi_toReal x).symm
    _ ≤ (gaussianReal 0 1).real {ω | x ≤ id ω} :=
        measureReal_mono fun ω (hω : x < ω) ↦ show x ≤ id ω from hω.le
    _ ≤ Real.exp (-x * x) * mgf id (gaussianReal 0 1) x :=
        measure_ge_le_exp_mul_mgf x hx (integrable_exp_mul_gaussianReal x)
    _ = Real.exp (-x ^ 2 / 2) := by
        rw [mgf_id_gaussianReal]
        simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
        rw [← Real.exp_add]
        ring_nf

/-- The standard normal CDF is 1-Lipschitz: `Φ(y) − Φ(x) ≤ y − x` for `x ≤ y` (its density is at
most `1`). -/
theorem Phi_sub_le {x y : ℝ} (hxy : x ≤ y) : Phi y - Phi x ≤ y - x := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Phi) (C := 1) (s := Set.univ)
    (fun z _ ↦ (hasDerivAt_Phi z).differentiableAt)
    (fun z _ ↦ by
      rw [(hasDerivAt_Phi z).deriv, Real.norm_eq_abs,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
      exact gaussianPDFReal_zero_one_le_one z)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at h
  exact (le_abs_self _).trans (by simpa using h)

end MathFinLib
