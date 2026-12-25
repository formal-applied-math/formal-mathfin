/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionVarianceSwap

/-!
# The variance swap on a driver in real time

For a process `B` on real time with Gaussian increments (`BrownianQuadraticVariation`) and the
Black–Scholes log-price `X_t = log S₀ + (r − σ²/2)t + σB_t`, the expected realized variance over
`n + 1` equal steps of `[0, T]` is `σ²T + (r − σ²/2)²T²/(n + 1)`, which tends to `σ²T`. The
increments need not be independent: it is the case without jumps of
`integral_sum_comp_increment_equipartition`, which asks only for the law of each increment.

The limit is compared with the log contract of Demeterfi, Derman, Kamal and Zou,
`(2/T)·E[log(F/S_T)] = σ²`. The two are different functionals of the same model, and only their
values are shown to agree.

## Main definitions

* `BrownianQuadraticVariation`: the hypotheses on a process `B` on real time: measurable sections
  and Gaussian increments `B t − B s ∼ N(0, t − s)`.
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ → Ω → ℝ}

/-- A process on real time with measurable sections and Gaussian increments
`B t − B s ∼ N(0, t − s)` for `0 ≤ s ≤ t`. Neither independence of the increments nor continuity of
the paths is asked. -/
structure BrownianQuadraticVariation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℝ → Ω → ℝ) : Prop where
  measurable : ∀ t : ℝ, Measurable (B t)
  gaussian_increments : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    ∃ v : NNReal, (v : ℝ) = t - s ∧
      Measure.map (fun ω ↦ B t ω - B s ω) μ = gaussianReal 0 v

/-- BS log-price process: `X_t(ω) = log S_0 + (r − σ²/2)·t + σ · B_t(ω)`. -/
noncomputable def bsLogPrice (S_0 r σ : ℝ) (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.log S_0 + (r - σ ^ 2 / 2) * t + σ * B t ω

/-- **The expected realized variance of the Black–Scholes log-price** along the equipartition of
`[0, T]` into `n + 1` steps is `σ²T + (r − σ²/2)²T²/(n + 1)`. -/
theorem expected_bsLogPrice_equipartition_sum
    (hB : BrownianQuadraticVariation μ B) (S_0 r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (bsLogPrice S_0 r σ B (((k : ℝ) + 1) * T / ((n : ℝ) + 1)) ω -
         bsLogPrice S_0 r σ B ((k : ℝ) * T / ((n : ℝ) + 1)) ω) ^ 2 ∂μ
      = σ ^ 2 * T + (r - σ ^ 2 / 2) ^ 2 * T ^ 2 / ((n : ℝ) + 1) := by
  have hX (s t : ℝ≥0) (hst : s ≤ t) :
      HasLaw (fun ω ↦ bsLogPrice S_0 r σ B t ω - bsLogPrice S_0 r σ B s ω)
        (jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 (gaussianReal 0 1) (t - s)) μ := by
    obtain ⟨v, hv, hmap⟩ := hB.gaussian_increments s.coe_nonneg (NNReal.coe_le_coe.2 hst)
    have hv' : v = t - s := NNReal.eq (by rw [hv, NNReal.coe_sub hst])
    have hinc : HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 v) μ :=
      ⟨((hB.measurable t).sub (hB.measurable s)).aemeasurable, hmap⟩
    have h := gaussianReal_const_add (gaussianReal_const_mul hinc σ)
      ((r - σ ^ 2 / 2) * ((t : ℝ) - s))
    rw [mul_zero, zero_add, hv'] at h
    rw [jumpDiffusionIncrementLaw_zero, NNReal.coe_sub hst]
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [bsLogPrice]
    ring
  have hν : 0 ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    exact Set.mem_univ 0
  have h := integral_sum_comp_increment_equipartition
    (X := fun t : ℝ≥0 ↦ bsLogPrice S_0 r σ B t)
    (μ := jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 (gaussianReal 0 1)) hX
    (f := fun y ↦ y ^ 2)
    (fun τ ↦ integrable_pow_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 hν τ) 2)
    T.toNNReal n
  rw [integral_sq_jumpDiffusionIncrementLaw (r - σ ^ 2 / 2) σ 0 hν] at h
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal T hT, NNReal.coe_zero, zero_mul, add_zero] at h
  rw [h]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- **The expected realized variance of the Black–Scholes log-price tends to `σ²T`** as the
equipartition of `[0, T]` refines. -/
theorem tendsto_expected_bsLogPrice_equipartition_sum
    (hB : BrownianQuadraticVariation μ B) (S_0 r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (bsLogPrice S_0 r σ B (((k : ℝ) + 1) * T / ((n : ℝ) + 1)) ω -
         bsLogPrice S_0 r σ B ((k : ℝ) * T / ((n : ℝ) + 1)) ω) ^ 2 ∂μ)
      atTop (𝓝 (σ ^ 2 * T)) := by
  simp only [expected_bsLogPrice_equipartition_sum hB S_0 r σ hT]
  have h0 : Tendsto (fun n : ℕ ↦ (r - σ ^ 2 / 2) ^ 2 * T ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((r - σ ^ 2 / 2) ^ 2 * T ^ 2)
  simpa only [add_zero] using h0.const_add (σ ^ 2 * T)

/-- **The log contract and the realized variance give the model variance.** The log contract,
scaled as a variance rate, is `(2/T)·E[log(F/S_T)] = σ²` (`varianceSwap_log_contribution`), and
the expected realized variance of the log-price over `[0, T]` tends to `σ²T`
(`tendsto_expected_bsLogPrice_equipartition_sum`). -/
theorem varianceSwap_log_eq_QV_limit_value
    (hB : BrownianQuadraticVariation μ B)
    {S_0 : ℝ} (hS : 0 < S_0) (r σ : ℝ) {T : ℝ} (hT : 0 < T) :
    (2 / T) * (∫ z, Real.log ((S_0 * Real.exp (r * T)) /
        (S_0 * Real.exp ((r - σ^2/2) * T + σ * Real.sqrt T * z))) ∂(gaussianReal 0 1))
      = σ ^ 2 ∧
    Tendsto
      (fun n : ℕ ↦ ∫ ω, ∑ k ∈ Finset.range (n + 1),
        (bsLogPrice S_0 r σ B (((k : ℝ) + 1) * T / ((n : ℝ) + 1)) ω -
         bsLogPrice S_0 r σ B ((k : ℝ) * T / ((n : ℝ) + 1)) ω) ^ 2 ∂μ)
      atTop (𝓝 (σ ^ 2 * T)) :=
  ⟨varianceSwap_log_contribution hS r σ T hT.ne',
    tendsto_expected_bsLogPrice_equipartition_sum hB S_0 r σ hT.le⟩

end MathFinLib
