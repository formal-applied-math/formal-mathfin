/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A Gaussian law on `ℝⁿ` is determined by means and covariances of its coordinates

## Main results

* `ext_of_isGaussian_of_covariance_eval`: two Gaussian laws on `Fin n → ℝ` with the same
  coordinate means and the same coordinate covariances are equal.

## Tags

Gaussian measure, covariance, extensionality, multivariate normal, MSC 60G15, MSC 62H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {n : ℕ}

/-- **A Gaussian law on `ℝⁿ` is determined by its coordinate means and covariances.** Mathlib's
`IsGaussian.ext_covarianceBilinDual`, read on the coordinate functionals, which span the dual. -/
theorem ext_of_isGaussian_of_covariance_eval {μ ν : Measure (Fin n → ℝ)} [IsGaussian μ]
    [IsGaussian ν] (hmean : ∀ i, ∫ x, x i ∂μ = ∫ x, x i ∂ν)
    (hcov : ∀ i j, cov[fun x ↦ x i, fun x ↦ x j; μ] = cov[fun x ↦ x i, fun x ↦ x j; ν]) :
    μ = ν := by
  refine IsGaussian.ext_covarianceBilinDual ?_ ?_
  · ext i
    rw [eval_integral fun i ↦ (IsGaussian.integrable_id (μ := μ)).eval i,
      eval_integral fun i ↦ (IsGaussian.integrable_id (μ := ν)).eval i]
    exact hmean i
  · have hL (L : StrongDual ℝ (Fin n → ℝ)) :
        L = ∑ i, L (Pi.single i 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    ext L L'
    rw [hL L, hL L']
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    exact hcov _ _

end MathFinLib
