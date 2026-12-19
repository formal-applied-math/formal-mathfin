/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Binomial.CRRConvergence
public import MathFinLib.Models.Binomial.DriftLimit
public import MathFinLib.Models.Binomial.CRRCharFun
public import MathFinLib.Probability.Analysis.ConvolutionMoments
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Mean and variance of the CRR log-return law, and their Black–Scholes limits

`Models/Binomial/CRRCharFun.lean` defines the law of one CRR risk-neutral log-return step,
`crrStepMeasure r σ T n` (mass `pₙ = crrProb r σ T n` at `+σ√(T/n)` and `1 − pₙ` at
`−σ√(T/n)`), takes the law of the `n`-step log-return to be its `n`-fold convolution
`convPow (crrStepMeasure r σ T n) n`, and proves that this law converges weakly to the
Black–Scholes normal `N((r − σ²/2)T, σ²T)` (`crr_tendsto_gaussian_inDistribution`). Weak
convergence does not by itself carry moments along. This file proves that the first two do
converge: the mean and the variance of the `n`-step law tend to `(r − σ²/2)T` and `σ²T`, the
mean and variance of the limit law (`crrRowLaw_moments_tendsto`).

The route is general first. For a probability law `ν` on `ℝ` with a second moment, the second
moment passes through convolution (`memLp_id_convPow`) and the `k`-fold convolution has mean
`k·E_ν[X]` and variance `k·Var_ν(X)` (`integral_id_convPow`, `variance_convPow`, from the
convolution moments `integral_id_conv` and `variance_id_conv`). For the CRR step these are
`(2pₙ − 1)σ√(T/n)` and `4pₙ(1 − pₙ)σ²T/n` (`integral_id_crrStepMeasure`,
`variance_id_crrStepMeasure`), so the `n`-step moments are `n(2pₙ − 1)σ√(T/n)` and
`4σ²T·pₙ(1 − pₙ)`, whose limits are `crr_drift_limit_n` and `crr_variance_limit`.

## Main results

* `memLp_id_convPow`: a second moment passes to convolution powers.
* `integral_id_convPow`, `variance_convPow`: mean and variance of a convolution power, for a law
  with a second moment (a boundedly supported law has one, `memLp_id_of_ae_abs_le`).
* `integral_id_crrStepMeasure`, `variance_id_crrStepMeasure`: mean and variance of the CRR step.
* `crrRowLaw_moments_tendsto`: mean and variance of the `n`-step CRR log-return law converge to
  those of `N((r − σ²/2)T, σ²T)`.

## References

* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]

## Tags

log-return moments, convolution power, mean and variance, Cox–Ross–Rubinstein, weak convergence,
moment convergence, MSC 91G20, MSC 60F05, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### Moments of convolution powers -/

section ConvolutionMoments

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- A law carried by a bounded interval has a second moment. -/
lemma memLp_id_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {c : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ c) : MemLp id 2 μ :=
  MemLp.of_bound aestronglyMeasurable_id c (hμ.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)

/-- A second moment passes to every convolution power. -/
lemma memLp_id_convPow (hν : MemLp id 2 ν) : ∀ k : ℕ, MemLp id 2 (convPow ν k)
  | 0 => by
    have := convPow_isProbabilityMeasure ν 0
    exact memLp_id_of_ae_abs_le (c := 0) (by simp [convPow, ae_dirac_eq])
  | k + 1 => by
    have := convPow_isProbabilityMeasure ν k
    rw [convPow]
    exact memLp_two_id_conv (memLp_id_convPow hν k) hν

/-- **Mean and variance of a convolution power**: for a probability law `ν` with a second moment,
`E[X] = k·E_ν[X]` and `Var[X] = k·Var_ν[X]` under `convPow ν k`. One convolution step adds the
means and the variances (`integral_id_conv`, `variance_id_conv`). -/
lemma convPow_moments (hν : MemLp id 2 ν) :
    ∀ k : ℕ, ∫ x, x ∂(convPow ν k) = k * ∫ y, y ∂ν ∧
      variance id (convPow ν k) = k * variance id ν
  | 0 => by simp [convPow]
  | k + 1 => by
    have := convPow_isProbabilityMeasure ν k
    obtain ⟨h1, h2⟩ := convPow_moments hν k
    rw [convPow, integral_id_conv ((memLp_id_convPow hν k).integrable one_le_two)
      (hν.integrable one_le_two), variance_id_conv (memLp_id_convPow hν k) hν, h1, h2]
    push_cast
    exact ⟨by ring, by ring⟩

/-- **The mean of a convolution power**: `E[X] = k·E_ν[X]` under `convPow ν k`, for a
probability law `ν` with a second moment. -/
lemma integral_id_convPow (hν : MemLp id 2 ν) (k : ℕ) :
    ∫ x, x ∂(convPow ν k) = k * ∫ y, y ∂ν :=
  (convPow_moments hν k).1

/-- The variance of a law carried by a bounded interval, in moment form. -/
lemma variance_id_eq_of_ae_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ c) :
    variance id μ = ∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2 := by
  rw [variance_eq_sub (memLp_id_of_ae_abs_le hμ)]
  rfl

/-- **The variance of a convolution power**: `Var(convPow ν k) = k·Var(ν)`, for a probability
law `ν` with a second moment. -/
lemma variance_convPow (hν : MemLp id 2 ν) (k : ℕ) :
    variance id (convPow ν k) = k * variance id ν :=
  (convPow_moments hν k).2

end ConvolutionMoments

/-! ### The CRR step law and its `n`-step convolution -/

/-- The CRR step law is carried by `[−|σ√(T/n)|, |σ√(T/n)|]`. -/
lemma crrStepMeasure_ae_abs_le (r σ T : ℝ) (n : ℕ) :
    ∀ᵐ x ∂(crrStepMeasure r σ T n), |x| ≤ |σ * Real.sqrt (T / n)| := by
  rw [crrStepMeasure, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
    Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩

/-- **The mean of one CRR log-return step**: `(2pₙ − 1)·σ√(T/n)`, for `0 ≤ pₙ ≤ 1`. -/
lemma integral_id_crrStepMeasure {r σ T : ℝ} {n : ℕ} (hp0 : 0 ≤ crrProb r σ T n)
    (hp1 : crrProb r σ T n ≤ 1) :
    ∫ x, x ∂(crrStepMeasure r σ T n) = (2 * crrProb r σ T n - 1) * (σ * Real.sqrt (T / n)) := by
  rw [integral_crrStepMeasure hp0 hp1 fun x ↦ x]
  ring

/-- **The variance of one CRR log-return step**: `4pₙ(1 − pₙ)·(σ√(T/n))²`, for `0 ≤ pₙ ≤ 1`. -/
lemma variance_id_crrStepMeasure {r σ T : ℝ} {n : ℕ} (hp0 : 0 ≤ crrProb r σ T n)
    (hp1 : crrProb r σ T n ≤ 1) :
    variance id (crrStepMeasure r σ T n)
      = 4 * crrProb r σ T n * (1 - crrProb r σ T n) * (σ * Real.sqrt (T / n)) ^ 2 := by
  have := isProbabilityMeasure_crrStepMeasure hp0 hp1
  rw [variance_id_eq_of_ae_abs_le (crrStepMeasure_ae_abs_le r σ T n),
    integral_crrStepMeasure hp0 hp1 fun x ↦ x ^ 2, integral_id_crrStepMeasure hp0 hp1]
  ring

/-- **Mean and variance of the `n`-step CRR log-return law converge to those of the
Black–Scholes limit.** For `σ, T > 0`, as `n → ∞` the mean and the variance of
`convPow (crrStepMeasure r σ T n) n` converge to the mean `(r − σ²/2)T` and the variance `σ²T`
of `N((r − σ²/2)T, σ²T)` (`bsLimitProbMeasure`), the weak limit of the same laws
(`crr_tendsto_gaussian_inDistribution`). No no-arbitrage hypothesis is needed: `pₙ → 1/2`
(`crrProb_tendsto_half`), so the step law is a probability measure for all large `n`. -/
theorem crrRowLaw_moments_tendsto {r σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ ∫ x, x ∂(convPow (crrStepMeasure r σ T n) n)) atTop
        (𝓝 (∫ x, x ∂(gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal))) ∧
      Tendsto (fun n : ℕ ↦ variance id (convPow (crrStepMeasure r σ T n) n)) atTop
        (𝓝 (variance id (gaussianReal ((r - σ ^ 2 / 2) * T) (σ ^ 2 * T).toNNReal))) := by
  rw [integral_id_gaussianReal, variance_id_gaussianReal,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hT.le)]
  have hp : ∀ᶠ n : ℕ in atTop, crrProb r σ T n ∈ Set.Ioo 0 1 :=
    (crrProb_tendsto_half (r := r) hσ hT).eventually_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
  constructor
  · refine (crr_drift_limit_n hσ hT).congr' ?_
    filter_upwards [hp] with n hn
    have := isProbabilityMeasure_crrStepMeasure hn.1.le hn.2.le
    rw [integral_id_convPow (memLp_id_of_ae_abs_le (crrStepMeasure_ae_abs_le r σ T n)) n,
      integral_id_crrStepMeasure hn.1.le hn.2.le]
    ring
  · refine (crr_variance_limit (r := r) hσ hT).congr' ?_
    filter_upwards [hp, eventually_gt_atTop 0] with n hn hn0
    have := isProbabilityMeasure_crrStepMeasure hn.1.le hn.2.le
    have hcancel : (n : ℝ) * (T / n) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn0.ne')
    rw [variance_convPow (memLp_id_of_ae_abs_le (crrStepMeasure_ae_abs_le r σ T n)) n,
      variance_id_crrStepMeasure hn.1.le hn.2.le, mul_pow,
      Real.sq_sqrt (div_nonneg hT.le n.cast_nonneg)]
    linear_combination (-(4 * σ ^ 2 * crrProb r σ T n * (1 - crrProb r σ T n))) * hcancel

end MathFinLib
