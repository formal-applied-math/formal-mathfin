/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.TemporalModulus
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Parabolic dilation of the actual intrinsic premium

For the normalized American put with `0 ≤ k`, the intrinsic premium is at most `Real.exp x`,
and in the continuation region it is jointly `C²` and satisfies the pricing equation. The
dilation `canonicalPremiumDilation k h ρ x t` is the premium at `(ρ * x, ρ ^ 2 * t)` minus the
premium at `(x, t)`; it is continuous, and jointly `C²` where both points are in continuation.

## Main definitions

* `canonicalPremiumDilation k h ρ x t`: the premium at `(ρ * x, ρ ^ 2 * t)` minus the premium
  at `(x, t)`.

## Main results

* `canonicalIntrinsicPremium_le_exp`: the premium is at most `Real.exp x`.
* `canonicalIntrinsicPremium_joint_contDiffAt`, `canonicalIntrinsicPremium_equation`: in
  continuation the premium is jointly `C²` and satisfies the pricing equation with source
  `-k + h * Real.exp x`.
* `canonicalPremiumDilation_continuous`, `canonicalPremiumDilation_contDiffAt`: the dilation is
  continuous, and jointly `C²` where both evaluation points are in continuation.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, free boundary, parabolic dilation, intrinsic premium, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

theorem canonicalIntrinsicPremium_le_exp {k h : ℝ} (hk : 0 ≤ k) (x t : ℝ) :
    canonicalIntrinsicPremium k h x t ≤ Real.exp x := by
  have hp := (canonicalPrice_bounds (h := h) hk x t.toNNReal).2
  unfold canonicalIntrinsicPremium
  linarith

theorem canonicalIntrinsicPremium_joint_contDiffAt {k h x t : ℝ} (hk : 0 ≤ k)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => canonicalIntrinsicPremium k h z.1 z.2) (x,t) :=
  ((canonicalPrice_contDiffAt hk hz).of_le (WithTop.coe_le_coe.mpr le_top)).sub (by fun_prop)

theorem canonicalIntrinsicPremium_equation {k h x t : ℝ} (hk : 0 ≤ k)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    deriv (canonicalIntrinsicPremium k h x) t =
      deriv (deriv (fun y => canonicalIntrinsicPremium k h y t)) x +
        (k-h-1)*deriv (fun y => canonicalIntrinsicPremium k h y t) x -
        k*canonicalIntrinsicPremium k h x t - k + h*Real.exp x := by
  have hp : ContDiffAt ℝ 2 (fun y => canonicalPrice k h y t.toNNReal) x :=
    ((canonicalPrice_contDiffAt hk hz).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (f := fun y : ℝ => (y,t)) x (by fun_prop)
  have hg : ContDiffAt ℝ 2 (fun y : ℝ => 1-Real.exp y) x := by fun_prop
  have hsecond : deriv (deriv (fun y => canonicalIntrinsicPremium k h y t)) x =
      deriv (deriv (fun y => canonicalPrice k h y t.toNNReal)) x + Real.exp x := by
    simpa only [canonicalIntrinsicPremium,iteratedDeriv_succ,iteratedDeriv_zero,
      deriv_const_sub',Real.deriv_exp,deriv.fun_neg',sub_neg_eq_add] using
      iteratedDeriv_fun_sub (n := 2) hp hg
  have hfirst : deriv (fun y => canonicalIntrinsicPremium k h y t) x =
      deriv (fun y => canonicalPrice k h y t.toNNReal) x + Real.exp x := by
    unfold canonicalIntrinsicPremium
    rw [deriv_fun_sub (hp.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    simp only [deriv_const_sub',Real.deriv_exp,sub_neg_eq_add]
  rw [hsecond,hfirst]
  unfold canonicalIntrinsicPremium
  rw [deriv_sub_const,canonicalPrice_continuation_pde hk hz]
  ring

/-- The parabolic dilation of the premium: its value at `(ρ * x, ρ ^ 2 * t)` minus its value at
`(x, t)`. -/
noncomputable def canonicalPremiumDilation (k h ρ x t : ℝ) : ℝ :=
  canonicalIntrinsicPremium k h (ρ*x) (ρ^2*t)-canonicalIntrinsicPremium k h x t

theorem canonicalPremiumDilation_continuous {k h : ℝ} (hk : 0 ≤ k) (ρ : ℝ) :
    Continuous (fun z : ℝ × ℝ => canonicalPremiumDilation k h ρ z.1 z.2) :=
  ((canonicalIntrinsicPremium_continuous hk).comp
    (show Continuous (fun z : ℝ × ℝ => (ρ*z.1,ρ^2*z.2)) by fun_prop)).sub
      (canonicalIntrinsicPremium_continuous hk)

theorem canonicalPremiumDilation_contDiffAt {k h ρ x t : ℝ} (hk : 0 ≤ k)
    (hz : (x,t) ∈ canonicalContinuationRegion k h)
    (hzρ : (ρ*x,ρ^2*t) ∈ canonicalContinuationRegion k h) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => canonicalPremiumDilation k h ρ z.1 z.2) (x,t) :=
  ((canonicalIntrinsicPremium_joint_contDiffAt hk hzρ).comp
    (f := fun z : ℝ × ℝ => (ρ*z.1,ρ^2*z.2)) (x,t) (by fun_prop)).sub
      (canonicalIntrinsicPremium_joint_contDiffAt hk hz)

end MathFinLib.BlackScholes.AmericanPut.Stopping
