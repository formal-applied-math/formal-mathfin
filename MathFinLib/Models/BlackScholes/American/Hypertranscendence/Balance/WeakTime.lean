/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.Data
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import MathFinLib.Probability.Analysis.WeightedIntervalIntegral

/-!
# Temporal integration of the actual premium

At fixed log-spot `x`, `t ↦ canonicalPrice k h x t.toNNReal` is continuous and monotone, and it is
differentiable wherever it exceeds its value at `t = 0`, which lies in the continuation region.
The set where the price equals its expiry value is therefore an initial interval of `[0, T]`.
Its last point splits the time integral into a constant part and a differentiable part. This
gives the fundamental theorem of calculus for the time derivative, with or without an
exponential weight, with no assumption about differentiability at the split point or about
smoothness of the boundary.

## Main results

* `weak_time`: for `k > 0`, `T > 0`, every `h` and all `x`, `s`, the integral over `[0, T]` of
  `Real.exp (-s * t) * (∂ₜ price - s * premium)` equals
  `Real.exp (-s * T) * premium(T) - premium(0)`, where the premium is
  `canonicalIntrinsicPremium k h x`.
* `weak_time_unweighted`: the integral over `[0, T]` of the time derivative of
  `t ↦ canonicalPrice k h x t.toNNReal` equals its increment.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, integration by parts, weak formulation, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Stopping MeasureTheory Set Filter
open scoped Topology

variable {k h T : ℝ}

/-- For `k > 0` and `T > 0`, the time derivative of
`t ↦ canonicalPrice k h x t.toNNReal` minus `s` times the intrinsic premium, integrated over
`[0, T]` against `Real.exp (-s * t)`, equals the weighted premium increment
`Real.exp (-s * T) * premium(T) - premium(0)`. -/
theorem weak_time (hk : 0 < k) (hT : 0 < T) (x s : ℝ) :
    (∫ t in (0:ℝ)..T, Real.exp (-s*t) *
      (deriv (fun t : ℝ => canonicalPrice k h x t.toNNReal) t -
        s * canonicalIntrinsicPremium k h x t)) =
    Real.exp (-s*T) * canonicalIntrinsicPremium k h x T - canonicalIntrinsicPremium k h x 0 := by
  have hc : Continuous (fun t : ℝ => canonicalPrice k h x t.toNNReal) :=
    (canonicalPrice_clamped_continuous hk.le).comp (continuous_const.prodMk continuous_id)
  refine integral_weighted_deriv_of_monotone hT hc
    (canonicalPrice_clamped_monotone_time hk.le x) ?_ s
    (1 - Real.exp x)
  intro t ht hpay
  rw [Real.toNNReal_zero, canonicalPrice_initial hk.le] at hpay
  have hreg : (x,t) ∈ canonicalContinuationRegion k h := ⟨ht,hpay⟩
  exact ((canonicalPrice_contDiffAt hk.le hreg).differentiableAt (by simp)).comp
    (f := fun u : ℝ => (x,u)) t (by fun_prop)

/-- For `k > 0` and `T > 0`, the integral over `[0, T]` of the time derivative of
`t ↦ canonicalPrice k h x t.toNNReal` equals
`canonicalPrice k h x T.toNNReal - canonicalPrice k h x 0`, including at log-spots that move
from exercise into continuation. -/
theorem weak_time_unweighted (hk : 0 < k) (hT : 0 < T) (x : ℝ) :
    (∫ t in (0:ℝ)..T, deriv (fun t : ℝ => canonicalPrice k h x t.toNNReal) t) =
      canonicalPrice k h x T.toNNReal - canonicalPrice k h x 0 := by
  simpa only [canonicalIntrinsicPremium, Real.toNNReal_zero, neg_zero, zero_mul, Real.exp_zero,
    one_mul, sub_zero, sub_sub_sub_cancel_right] using weak_time hk hT x 0

end MathFinLib.BlackScholes.AmericanPut.Hyper
