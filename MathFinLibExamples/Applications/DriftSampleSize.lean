/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How many years of data pin down a drift

The question: a log price is `μt + σ B_t` with volatility `σ = 0.2`. How long must it be observed
so that the estimate of `μ` is within 0.02 of the truth with probability at least 95%, and does
sampling more often help?

The estimator adds the `n` first differences of the price sampled at mesh `T / n` and divides by
`T`. The library's `hasLaw_fracDiff_one_driftEstimator` gives its exact law, `N(μ, σ² / T)`,
which does not involve `n`: for this
estimator daily data give the same law as the two end observations.
A Chernoff bound for that Gaussian law gives failure probability at most `2 exp (-T / 200)`, so
`T = 800` years suffice, for every `μ` and every `n`.

The volatility and tolerance are illustrative. The price is a Brownian motion with constant drift
and known volatility, observed without noise. The horizon of 800 years is sufficient; the example
does not claim that it is the shortest one.

## References

* [R. C. Merton, *On Estimating the Expected Return on the Market: An Exploratory
  Investigation*][Merton1980]

## Tags

drift estimation, sample size, sampling frequency, standard error, JEL C13, JEL G11
-/

@[expose] public section

namespace MathFinLib.Examples.DriftSampleSize

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The sum of the `n` sampled increments of `μt + 0.2 B_t` over `[0, T]`, divided by `T`. -/
noncomputable def estimator (μ : ℝ) (T : ℝ≥0) (n : ℕ) (ω : ℝ≥0 → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n,
    fracDiff 1 (fun k ↦ μ * (k * T / n : ℝ≥0) + 1 / 5 * brownian (k * T / n) ω) (i + 1)) / T

/-- The estimator has law `N(μ, 0.04 / T)` at every sampling frequency. -/
theorem hasLaw_estimator (μ : ℝ) {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    HasLaw (estimator μ T n) (gaussianReal μ ((1 / 5) ^ 2 / T : ℝ).toNNReal) gaussianLimit :=
  hasLaw_fracDiff_one_driftEstimator isBrownianReal_brownian.toIsPreBrownianReal μ (1 / 5) hT hn

/-- The probability of missing `μ` by at least 0.02 is at most `2 exp (-T / 200)`. -/
theorem error_le (μ : ℝ) {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    gaussianLimit.real {ω | 1 / 50 ≤ |estimator μ T n ω - μ|}
      ≤ 2 * Real.exp (-(T : ℝ) / 200) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hlaw := hasLaw_estimator μ hT hn
  have hmgf (s t : ℝ) :
      mgf (fun ω ↦ s * (estimator μ T n ω - μ)) gaussianLimit t
        = Real.exp ((s * t) ^ 2 / (50 * T)) := by
    have h := gaussianReal_const_mul (gaussianReal_sub_const hlaw μ) s
    rw [mgf_gaussianReal h]
    congr 1
    push_cast [Real.coe_toNNReal _ (show (0 : ℝ) ≤ (1 / 5) ^ 2 / T by positivity)]
    rw [sub_self, mul_zero, zero_mul, zero_add]
    field_simp
    ring
  have htail (s : ℝ) (hs : s ^ 2 = 1) :
      gaussianLimit.real {ω | 1 / 50 ≤ s * (estimator μ T n ω - μ)}
        ≤ Real.exp (-(T : ℝ) / 200) := by
    have hint : Integrable (fun ω ↦ Real.exp (T / 2 * (s * (estimator μ T n ω - μ))))
        gaussianLimit :=
      Integrable.of_integral_ne_zero <| by
        change mgf (fun ω ↦ s * (estimator μ T n ω - μ)) gaussianLimit (T / 2) ≠ 0
        rw [hmgf]
        exact (Real.exp_pos _).ne'
    refine (measure_ge_le_exp_mul_mgf (1 / 50) (by positivity) hint).trans_eq ?_
    rw [hmgf, ← Real.exp_add, mul_pow, hs]
    congr 1
    field_simp
    ring
  have hsub : {ω | 1 / 50 ≤ |estimator μ T n ω - μ|}
      ⊆ {ω | 1 / 50 ≤ 1 * (estimator μ T n ω - μ)}
        ∪ {ω | 1 / 50 ≤ -1 * (estimator μ T n ω - μ)} := fun ω (hω : _ ≤ _) ↦ by
    simpa only [Set.mem_union, Set.mem_ofPred_eq, one_mul, neg_one_mul] using le_abs.1 hω
  rw [two_mul]
  exact (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add (htail 1 (by norm_num)) (htail (-1) (by norm_num))

/-- **800 years of data suffice**, at any sampling frequency: the estimate is within 0.02 of the
drift with probability at least 95%. -/
theorem sample_size (μ : ℝ) {T : ℝ≥0} (hT : 800 ≤ T) {n : ℕ} (hn : 0 < n) :
    gaussianLimit.real {ω | 1 / 50 ≤ |estimator μ T n ω - μ|} ≤ 1 / 20 := by
  refine (error_le μ (lt_of_lt_of_le (by norm_num) hT) hn).trans ?_
  have h4 : (40 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (le_of_lt Real.exp_one_gt_d9) 4)
  have hT' : (800 : ℝ) ≤ T := by exact_mod_cast hT
  have h : Real.exp (-(T : ℝ) / 200) ≤ 1 / 40 :=
    calc Real.exp (-(T : ℝ) / 200) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 40 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h4
  linarith

end MathFinLib.Examples.DriftSampleSize
