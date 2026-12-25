/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Where a square-root short rate is at a later date

Take the sum of squares `V = X₁² + X₂²` of two Ornstein–Uhlenbeck fluctuations of speed `k/2` and
volatility `s`, driven by two Brownian motions. It has the mean of the Cox–Ingersoll–Ross process
`dV = k(θ − V) dt + 2s√V dW`, `θ = 2s²/k`, the Feller-borderline case. If the two fluctuations are
independent at time `t > 0` and `s ≠ 0`, the whole law of `V_t` follows: `V_t / c` is noncentral
chi-squared with two degrees of freedom and noncentrality `v₀ e^{−kt} / c`, where `c = s²(1 −
e^{−kt})/k` and `v₀ = x₁₀² + x₂₀²`. So `E[e^{−uV_t}]` is in closed form.

The law is that of `V_t` as built here. That `V` solves the square-root equation is not proved in
the library.

## Main results

* `hasLaw_cirVariance_div`: the law of `V_t / c`.
* `integral_exp_neg_mul_cirVariance`: `E[e^{−uV_t}]` for `u ≥ 0`.

## References

* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]

## Tags

square-root process, CIR, noncentral chi-squared, transition law, Laplace transform,
MSC 60J60, MSC 91G30
-/

@[expose] public section

namespace MathFinLib.Examples.SquareRootTransition

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.CIRSquaredOU
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- The variance of each fluctuation at time `t`, `c = s²(1 − e^{−kt})/k`. -/
noncomputable def scale (k s t : ℝ) : ℝ := vasicekSDEVariance s (k / 2) t

lemma scale_pos {k s t : ℝ} (hk : 0 < k) (hs : s ≠ 0) (ht : 0 < t) : 0 < scale k s t := by
  have h : Real.exp (-(2 * (k / 2) * t)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  exact div_pos (mul_pos (by positivity) (sub_pos.2 h)) (by positivity)

/-- **The law of the square-root variable**: `V_t / c` is noncentral chi-squared with `2` degrees of
freedom and noncentrality `v₀ e^{−kt} / c`. -/
theorem hasLaw_cirVariance_div (hB : ∀ i, IsPreBrownianReal (B i) μ) {k s : ℝ} (hk : 0 < k)
    (hs : s ≠ 0) (x : Fin 2 → ℝ) {t : ℝ≥0} (ht : t ≠ 0)
    (hind : iIndepFun (fun i ↦ ouProcess (hB i) k s (x i) hk t) μ) :
    HasLaw (fun ω ↦ cirVariance (hB 0) (hB 1) k s (x 0) (x 1) hk t ω / scale k s t)
      (noncentralChiSquaredMeasure 2
        ((x 0 ^ 2 + x 1 ^ 2) * Real.exp (-(k * t)) / scale k s t).toNNReal) μ := by
  have hc : 0 < scale k s t := scale_pos hk hs (by positivity)
  have hX (i : Fin 2) : HasLaw (fun ω ↦ ouProcess (hB i) k s (x i) hk t ω / √(scale k s t))
      (gaussianReal (x i * Real.exp (-(k / 2 * t)) / √(scale k s t)) 1) μ := by
    have h := gaussianReal_div_const
      (vasicekShortRate_hasLaw_gaussian (hB i) (x i) 0 s (half_pos hk).ne' t) √(scale k s t)
    convert! h using 2
    · simp [vasicekSDEMean]
    · ext
      simp [← scale.eq_1, Real.sq_sqrt hc.le, Real.coe_toNNReal _ hc.le, hc.ne']
  have h := hasLaw_sum_sq_noncentralChiSquaredMeasure hX
    (hind.comp (fun _ y ↦ y / √(scale k s t)) fun _ ↦ by fun_prop)
  have he : Real.exp (-(k / 2 * t)) ^ 2 = Real.exp (-(k * t)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, div_pow, mul_pow,
    Real.sq_sqrt hc.le, he, ← add_div, ← add_mul] at h
  exact h

/-- **The Laplace transform of the square-root variable**: for `u ≥ 0`,
`E[e^{−uV_t}] = exp(−u v₀ e^{−kt} / (1 + 2uc)) / (1 + 2uc)`. -/
theorem integral_exp_neg_mul_cirVariance (hB : ∀ i, IsPreBrownianReal (B i) μ) {k s : ℝ}
    (hk : 0 < k) (hs : s ≠ 0) (x : Fin 2 → ℝ) {t : ℝ≥0} (ht : t ≠ 0)
    (hind : iIndepFun (fun i ↦ ouProcess (hB i) k s (x i) hk t) μ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp (-(u * cirVariance (hB 0) (hB 1) k s (x 0) (x 1) hk t ω)) ∂μ
      = Real.exp (-(u * ((x 0 ^ 2 + x 1 ^ 2) * Real.exp (-(k * t))))
          / (1 + 2 * u * scale k s t)) / (1 + 2 * u * scale k s t) := by
  have hc : 0 < scale k s t := scale_pos hk hs (by positivity)
  have huc : 0 ≤ u * scale k s t := mul_nonneg hu hc.le
  have h := (hasLaw_cirVariance_div hB hk hs x ht hind).integral_comp
    (f := fun y ↦ Real.exp (-(u * scale k s t * y))) (by fun_prop)
  rw [integral_exp_neg_mul_noncentralChiSquaredMeasure two_pos _ (by linarith),
    Real.coe_toNNReal _ (by positivity), div_self two_ne_zero, Real.rpow_neg_one,
    inv_mul_eq_div] at h
  convert! h using 3 with ω
  · simp only [Function.comp_apply]
    field_simp
  all_goals field_simp

end MathFinLib.Examples.SquareRootTransition
