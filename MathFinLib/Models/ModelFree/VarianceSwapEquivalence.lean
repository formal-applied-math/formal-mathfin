/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionVarianceSwap
public import MathFinLib.Probability.Gaussian.GaussianMoments

/-!
# The variance swap in the Black–Scholes model

Let `B` be a pre-Brownian motion and `X_t = log S₀ + (r − σ²/2)t + σB_t` the Black–Scholes
log-price. The expected realized variance of `X` over `n + 1` equal steps of `[0, T]` is
`σ²T + (r − σ²/2)²T²/(n + 1)`, which tends to `σ²T`. It is the case without jumps of
`integral_sum_comp_increment_equipartition`, which asks only for the law of each increment.

The limit is compared with the log contract of Demeterfi, Derman, Kamal and Zou on the same price,
`(2/T)·E[log(F/S_T)] = σ²` with `F = S₀e^{rT}`. The two are different functionals of the same model,
and only their values are shown to agree.

## Main definitions

* `bsLogPrice`: the log-price `X_t = log S₀ + (r − σ²/2)t + σB_t`.

## Main results

* `expected_bsLogPrice_equipartition_sum`: the expected sum of squared increments of the log-price.
* `tendsto_expected_bsLogPrice_equipartition_sum`: it tends to `σ²T`.
* `varianceSwap_log_eq_QV_limit_value`: the log contract is `σ²`, and the expected realized
  variance tends to `σ²T`.

## References

* [Demeterfi et al., *More than you ever wanted to know about volatility
  swaps*][DemeterfiDermanKamalZou1999]

## Tags

variance swap, realized variance, quadratic variation, log contract, fair strike, MSC 91G20,
MSC 60J65, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The Black–Scholes log-price `X_t(ω) = log S₀ + (r − σ²/2)·t + σ·B_t(ω)`. -/
noncomputable def bsLogPrice (S₀ r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log S₀ + (r - σ ^ 2 / 2) * t + σ * B t ω

/-- **The expected realized variance of the Black–Scholes log-price** along the equipartition of
`[0, T]` into `n + 1` steps is `σ²T + (r − σ²/2)²T²/(n + 1)`. -/
theorem expected_bsLogPrice_equipartition_sum (hB : IsPreBrownianReal B P) (S₀ r σ : ℝ) (T : ℝ≥0)
    (n : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range (n + 1), (bsLogPrice S₀ r σ B ((k + 1) * T / (n + 1)) ω
        - bsLogPrice S₀ r σ B (k * T / (n + 1)) ω) ^ 2 ∂P
      = σ ^ 2 * T + (r - σ ^ 2 / 2) ^ 2 * T ^ 2 / (n + 1) := by
  have hX (s t : ℝ≥0) (hst : s ≤ t) :
      HasLaw (fun ω ↦ bsLogPrice S₀ r σ B t ω - bsLogPrice S₀ r σ B s ω)
        (jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 (gaussianReal 0 1) (t - s)) P := by
    have h := gaussianReal_const_add (gaussianReal_const_mul (hasLaw_increment hB hst) σ)
      ((r - σ ^ 2 / 2) * ((t : ℝ) - s))
    rw [mul_zero, zero_add] at h
    rw [jumpDiffusionIncrementLaw_zero, NNReal.coe_sub hst]
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [bsLogPrice]
    ring
  have hν : 0 ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  rw [integral_sum_comp_increment_equipartition hX (f := fun y ↦ y ^ 2)
    (fun τ ↦ integrable_pow_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 hν τ) 2)
    T n, integral_sq_jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 hν]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_zero,
    zero_mul, add_zero]
  field_simp

/-- **The expected realized variance of the Black–Scholes log-price tends to `σ²T`** as the
equipartition of `[0, T]` refines. -/
theorem tendsto_expected_bsLogPrice_equipartition_sum (hB : IsPreBrownianReal B P) (S₀ r σ : ℝ)
    (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (bsLogPrice S₀ r σ B ((k + 1) * T / (n + 1)) ω
          - bsLogPrice S₀ r σ B (k * T / (n + 1)) ω) ^ 2 ∂P)
      atTop (𝓝 (σ ^ 2 * T)) := by
  simp only [expected_bsLogPrice_equipartition_sum hB S₀ r σ T]
  have h0 : Tendsto (fun n : ℕ ↦ (r - σ ^ 2 / 2) ^ 2 * (T : ℝ) ^ 2 / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        ((r - σ ^ 2 / 2) ^ 2 * (T : ℝ) ^ 2)
  simpa only [add_zero] using h0.const_add (σ ^ 2 * (T : ℝ))

/-- **The log contract and the realized variance give the model variance.** With the forward
`F = S₀e^{rT}` and the price `S_T = e^{X_T}`, the log contract scaled as a variance rate is
`(2/T)·E[log(F/S_T)] = σ²`, and the expected realized variance of the log-price over `[0, T]` tends
to `σ²T` (`tendsto_expected_bsLogPrice_equipartition_sum`). -/
theorem varianceSwap_log_eq_QV_limit_value (hB : IsPreBrownianReal B P) {S₀ : ℝ} (hS : 0 < S₀)
    (r σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    2 / (T : ℝ) * ∫ ω, Real.log (S₀ * Real.exp (r * T) / Real.exp (bsLogPrice S₀ r σ B T ω)) ∂P
      = σ ^ 2 ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (bsLogPrice S₀ r σ B ((k + 1) * T / (n + 1)) ω
          - bsLogPrice S₀ r σ B (k * T / (n + 1)) ω) ^ 2 ∂P)
      atTop (𝓝 (σ ^ 2 * T)) := by
  refine ⟨?_, tendsto_expected_bsLogPrice_equipartition_sum hB S₀ r σ T⟩
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hlog (ω : Ω) : Real.log (S₀ * Real.exp (r * T) / Real.exp (bsLogPrice S₀ r σ B T ω))
      = σ ^ 2 / 2 * T - σ * B T ω := by
    rw [Real.log_div (mul_pos hS (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, bsLogPrice]
    ring
  simp only [hlog]
  rw [integral_sub (integrable_const _) ((hB.integrable_eval T).const_mul σ), integral_const,
    probReal_univ, one_smul, integral_const_mul, hB.integral_eval]
  field_simp
  ring

end MathFinLib
