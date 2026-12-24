/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A volatility estimated from one week of returns

The question: a log price follows `σ B_t` with annual volatility `σ = 20%`. One week gives five
daily closes and so four returns. What does the volatility estimated from them report on average,
how is it corrected, and how large is its error?

The estimator is the square root of the mean of the four squared annualized returns. Its mean is
`σ · 3√(2π)/8`, between 18.7% and 18.9% (`mean_estimator`, `mean_estimator_mem`), because the square
root is concave. Multiplying it by `8/(3√(2π))` gives mean exactly 20% (`mean_corrected`). The
correction uses only the number of returns, not `σ`. The error is far larger than the bias: the
root mean square error of the uncorrected estimator is just below 7 volatility points
(`mean_sq_error_mem`).

This contrasts with the drift, whose estimate over a fixed horizon does not improve with the number
of observations (`Applications.DriftSampleSize`).

## Scope

The volatility is illustrative. The log price is a Brownian motion with constant volatility and no
drift, observed without noise on 252 equal trading days a year.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 21, eq. (21.3)

## Tags

realised volatility, estimator bias, small sample, chi-squared, MSC 62F10, MSC 62P05, JEL C58
-/

@[expose] public section

namespace MathFinLib.Examples.VolatilitySampleBias

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The annualized return of day `i`: `√252 · 0.2 · (B_{(i+1)/252} − B_{i/252})`. -/
noncomputable def dailyReturn (i : Fin 4) (ω : ℝ≥0 → ℝ) : ℝ :=
  √252 * (1 / 5) * (brownian ((i + 1 : ℕ) / 252) ω - brownian ((i : ℕ) / 252) ω)

/-- The volatility estimated from the four returns. -/
noncomputable def estimator (ω : ℝ≥0 → ℝ) : ℝ := √((∑ i, dailyReturn i ω ^ 2) / 4)

/-- Each annualized return is `N(0, 0.2²)`. -/
theorem hasLaw_dailyReturn (i : Fin 4) :
    HasLaw (dailyReturn i) (gaussianReal 0 (1 / 25)) gaussianLimit := by
  have hdist : nndist (((i + 1 : ℕ) / 252 : ℝ≥0) : ℝ) (((i : ℕ) / 252 : ℝ≥0) : ℝ) = 1 / 252 := by
    ext
    rw [coe_nndist, dist_eq]
    push_cast
    rw [← sub_div, add_sub_cancel_left, abs_of_pos (by norm_num)]
  have hincr : HasLaw (brownian ((i + 1 : ℕ) / 252) - brownian ((i : ℕ) / 252))
      (gaussianReal 0 (1 / 252)) gaussianLimit :=
    hdist ▸ isBrownianReal_brownian.toIsPreBrownianReal.hasLaw_sub _ _
  convert gaussianReal_const_mul hincr (√252 * (1 / 5)) using 2
  · rfl
  · rw [mul_zero]
  · ext
    push_cast
    rw [mul_pow, sq_sqrt (by norm_num)]
    norm_num

/-- The four returns are independent. -/
theorem iIndepFun_dailyReturn : iIndepFun dailyReturn gaussianLimit := by
  have hmono : Monotone fun k : ℕ ↦ (k : ℝ≥0) / 252 := fun a b h ↦
    div_le_div_of_nonneg_right (Nat.cast_le.2 h) zero_le
  exact ((hasIndepIncrements_brownian.nat hmono).precomp Fin.val_injective).comp
    (fun _ x ↦ √252 * (1 / 5) * x) fun _ ↦ by fun_prop

private lemma factor_four :
    √(2 / (4 : ℝ)) * (Gamma ((4 + 1) / 2) / Gamma (4 / 2)) = 3 * √(2 * π) / 8 := by
  have hG : Gamma ((4 + 1) / 2) = 3 * √π / 4 := by
    have h := Gamma_nat_add_half 2
    norm_num [Nat.doubleFactorial] at h ⊢
    exact h
  have hG' : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial, Nat.factorial_one,
      Nat.cast_one]
  rw [hG, show (4 : ℝ) / 2 = 2 by norm_num, hG', div_one, sqrt_mul zero_le_two,
    show (2 : ℝ) / 4 = 2 / 2 ^ 2 by norm_num, sqrt_div zero_le_two, sqrt_sq zero_le_two]
  ring

private lemma sqrt_variance : √((1 / 25 : ℝ≥0) : ℝ) = 1 / 5 := by
  rw [show ((1 / 25 : ℝ≥0) : ℝ) = (1 / 5) ^ 2 by push_cast; norm_num, sqrt_sq (by norm_num)]

/-- The estimated volatility has mean `0.2 · 3√(2π)/8`. -/
theorem mean_estimator :
    ∫ ω, estimator ω ∂gaussianLimit = 1 / 5 * (3 * √(2 * π) / 8) := by
  have h := integral_sqrt_mean_sq_gaussianReal hasLaw_dailyReturn iIndepFun_dailyReturn
  rw [Fintype.card_fin, sqrt_variance] at h
  exact h.trans (congrArg _ factor_four)

private lemma sqrt_two_pi_mem : √(2 * π) ∈ Set.Ioo 2.506 2.507 :=
  ⟨lt_sqrt_of_sq_lt (by linarith [pi_gt_d4]),
    (sqrt_lt' (by norm_num)).2 (by linarith [pi_lt_d4])⟩

/-- **A 20% volatility is reported as 18.8% on average**, from four daily returns. -/
theorem mean_estimator_mem :
    ∫ ω, estimator ω ∂gaussianLimit ∈ Set.Ioo 0.187 0.189 := by
  rw [mean_estimator]
  constructor <;> linarith [sqrt_two_pi_mem.1, sqrt_two_pi_mem.2]

/-- **The correction**: multiplied by `8/(3√(2π))`, the estimator has mean exactly 20%. -/
theorem mean_corrected :
    ∫ ω, 8 / (3 * √(2 * π)) * estimator ω ∂gaussianLimit = 1 / 5 := by
  rw [integral_const_mul, mean_estimator]
  field_simp

/-- **The error is much larger than the bias**: the mean squared error is at most `0.07²`, and at
least `0.069²`. -/
theorem mean_sq_error_mem :
    ∫ ω, (estimator ω - 1 / 5) ^ 2 ∂gaussianLimit ∈ Set.Icc (0.069 ^ 2) (0.07 ^ 2) := by
  have h := integral_sqrt_mean_sq_sub_sq_gaussianReal hasLaw_dailyReturn iIndepFun_dailyReturn
  rw [Fintype.card_fin, sqrt_variance] at h
  have h' : ∫ ω, (estimator ω - 1 / 5) ^ 2 ∂gaussianLimit
      = 2 * (1 / 25) * (1 - 3 * √(2 * π) / 8) := by
    rw [← factor_four]
    simpa [estimator] using h
  rw [h']
  constructor <;> linarith [sqrt_two_pi_mem.1, sqrt_two_pi_mem.2]

end MathFinLib.Examples.VolatilitySampleBias
