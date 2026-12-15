/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.Data
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Temporal integration of the actual premium

At fixed log-spot `x`, `t ↦ canonicalPrice k h x t` is continuous and monotone, and it is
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
  `canonicalPrice k h x` equals its increment.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, integration by parts, weak formulation, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Stopping MeasureTheory Set Filter
open scoped Topology

private theorem weighted_time_integral {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : Continuous f) (hm : Monotone f)
    (hd : ∀ t > 0, f 0 < f t → DifferentiableAt ℝ f t) (s d : ℝ) :
    (∫ t in (0:ℝ)..T, Real.exp (-s*t) * (deriv f t - s * (f t - d))) =
      Real.exp (-s*T) * (f T - d) - (f 0 - d) := by
  let S := Icc 0 T ∩ {t | f t = f 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨u, hu, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
  have hleft (t) (ht : t ∈ Ioo 0 u) : DifferentiableAt ℝ f t := by
    apply (hasDerivAt_const t (f 0)).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact le_antisymm ((hm hy.2.le).trans_eq hu.2) (hm hy.1.le)
  have hright (t) (ht : t ∈ Ioo u T) : DifferentiableAt ℝ f t := by
    have ht0 := hu.1.1.trans_lt ht.1
    apply hd t ht0
    exact lt_of_le_of_ne (hm ht0.le) fun he =>
      ht.1.not_ge (hmax (show t ∈ S from ⟨⟨ht0.le,ht.2.le⟩, he.symm⟩))
  let F := fun t => Real.exp (-s*t) * (f t - d)
  let D := fun t => Real.exp (-s*t) * (deriv f t - s * (f t - d))
  have he : Continuous (fun t : ℝ => Real.exp (-s*t)) := by fun_prop
  have hp : Continuous (fun t => f t - d) := hc.sub continuous_const
  have hF : Continuous F := he.mul hp
  have hD (a b : ℝ) : IntervalIntegrable D volume a b :=
    ((hm.monotoneOn _).intervalIntegrable_deriv.sub
      ((hp.intervalIntegrable a b).const_mul s)).continuousOn_mul he.continuousOn
  have hdiff (t) (ht : DifferentiableAt ℝ f t) : HasDerivAt F (D t) t := by
    unfold F D
    convert! ((hasDerivAt_id' t).const_mul (-s)).exp.fun_mul
      (ht.hasDerivAt.sub_const d) using 1
    ring
  have left := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.1
    hF.continuousOn (fun t ht => hdiff t (hleft t ht)) (hD 0 u)
  have right := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.2
    hF.continuousOn (fun t ht => hdiff t (hright t ht)) (hD u T)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hD 0 u) (hD u T), left, right]
  simp only [F, mul_zero, Real.exp_zero, one_mul]
  ring

variable {k h T : ℝ}

/-- For `k > 0` and `T > 0`, the time derivative of `canonicalPrice k h x` minus `s` times the
intrinsic premium, integrated over `[0, T]` against `Real.exp (-s * t)`, equals the weighted
premium increment `Real.exp (-s * T) * premium(T) - premium(0)`. -/
theorem weak_time (hk : 0 < k) (hT : 0 < T) (x s : ℝ) :
    (∫ t in (0:ℝ)..T, Real.exp (-s*t) *
      (deriv (canonicalPrice k h x) t - s * canonicalIntrinsicPremium k h x t)) =
    Real.exp (-s*T) * canonicalIntrinsicPremium k h x T - canonicalIntrinsicPremium k h x 0 := by
  have hc : Continuous (canonicalPrice k h x) :=
    (canonicalPrice_continuous hk.le).comp (continuous_const.prodMk continuous_id)
  refine weighted_time_integral hT hc (canonicalPrice_monotone_time hk.le x) ?_ s
    (1 - Real.exp x)
  intro t ht hpay
  rw [canonicalPrice_initial hk.le] at hpay
  have hreg : (x,t) ∈ canonicalContinuationRegion k h := ⟨ht,hpay⟩
  exact ((canonicalPrice_contDiffAt hk.le hreg).differentiableAt (by simp)).comp
    (f := fun u : ℝ => (x,u)) t (by fun_prop)

/-- For `k > 0` and `T > 0`, the integral over `[0, T]` of the time derivative of
`canonicalPrice k h x` equals `canonicalPrice k h x T - canonicalPrice k h x 0`, including at
log-spots that move from exercise into continuation. -/
theorem weak_time_unweighted (hk : 0 < k) (hT : 0 < T) (x : ℝ) :
    (∫ t in (0:ℝ)..T, deriv (canonicalPrice k h x) t) =
      canonicalPrice k h x T - canonicalPrice k h x 0 := by
  simpa only [canonicalIntrinsicPremium, neg_zero, zero_mul, Real.exp_zero, one_mul,
    sub_zero, sub_sub_sub_cancel_right] using weak_time hk hT x 0

end MathFin.BlackScholes.AmericanPut.Hyper
