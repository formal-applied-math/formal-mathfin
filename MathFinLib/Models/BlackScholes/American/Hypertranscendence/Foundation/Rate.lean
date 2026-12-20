/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.Barrier
public import MathFinLib.Models.BlackScholes.American.Stopping.Canonical.BoundarySemicontinuity
public import MathFinLib.Probability.Fourier.RateTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The rate transform in its initial half-plane

The rate transform `rateTransform T f z = ∫ t in (T, ∞), exp (z t) f t` is holomorphic on
the half-plane `re z < R` whenever `f` is measurable and `‖f t‖ ≤ B exp (-R t)` for
`t > T`. Applied to the `n`-th power of the canonical log gap `logGap k h` (the log
boundary minus the log of the perpetual floor), it is analytic on
`re z < n · speed k h ^ 2`. These statements use the actual stopping threshold and assume
no analytic continuation.

## Main definitions

* `rateKernel f z t`: the integrand `exp (z t) f t`.
* `rateTransform T f z`: the integral of `rateKernel f z` over `(T, ∞)`.

## Main results

* `rate_integrable`: the kernel is integrable on `(T, ∞)` when `re z < R`.
* `rate_deriv`: the complex derivative of `rateTransform T f` is the transform of `t f t`.
* `rate_analytic`: `rateTransform T f` is analytic on `{z | re z < R}`.
* `power_decay`: `‖logGap k h t ^ n‖ ≤ B exp (-n · speed k h ^ 2 · t)` for `t > 0`.
* `logGapPower_rateTransform_analyticOnNhd`: the transform of `logGap k h ^ n` from `0` is
  analytic on
  `re z < n · speed k h ^ 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, Laplace transform, holomorphy, exponential decay,
MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open MeasureTheory Set Filter Stopping
open scoped Topology
noncomputable section

variable {f : ℝ → ℂ} {T B R k h : ℝ} {z : ℂ}

theorem measurable_log_gap (hk : 0 < k) (h : ℝ) : Measurable (logGap k h) := by
  have hm : Measurable (canonicalStockBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable
  unfold logGap maturityLogBoundary canonicalLogBoundary
  fun_prop

theorem power_decay (hk : 0 < k) (hh : 0 ≤ h) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t > (0 : ℝ), ‖(logGap k h ^ n) t‖ ≤
      B * Real.exp (-((n : ℝ)*speed k h ^ 2)*t) := by
  let a := (k-h-1)/2
  let s := floorBoundary k h
  have hs : 0 < s := floor_pos hk h
  let M := 4 * (Real.exp |a| * Real.exp (|a| * (-Real.log s))) / s
  refine ⟨M^n, by unfold M; positivity, ?_⟩
  intro t ht
  rw [Pi.pow_apply,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (log_gap_bound hk hh ht) n).trans_eq
  rw [mul_pow,← Real.exp_nat_mul]
  unfold M a s
  ring_nf

theorem logGapPower_rateTransform_analyticOnNhd (hk : 0 < k) (hh : 0 ≤ h) (n : ℕ) :
    AnalyticOnNhd ℂ (rateTransform 0 (logGap k h ^ n))
      {z | z.re < (n : ℝ)*speed k h ^ 2} := by
  obtain ⟨B,hB,hb⟩ := power_decay hk hh n
  exact rate_analytic ((measurable_log_gap hk h).pow_const n) le_rfl hB hb

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
