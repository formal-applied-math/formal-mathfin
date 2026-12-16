/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.CanonicalMaster
public import MathFin.Probability.Analysis.CompleteMonotonicity.Mixtures
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.PickContinuation

/-!
# Continuation of the put balance transform along a ray

Analytic continuation identifies the first sheet along a horizontal complex ray with
any candidate lower Pick extension, including analytic regular terms.

## Main results

* `pick_continue`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickContinuation.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open MathFin.CompleteMonotonicity
open Set Filter MeasureTheory Stopping
open scoped Topology
noncomputable section

variable {k h p : ℝ}

theorem pick_rate_parts (k h : ℝ) (w : ℂ) :
    (pickRate k h w).re = speed k h ^ 2 + w.im^2 - w.re^2 ∧
    (pickRate k h w).im = -2*w.re*w.im := by
  simp only [pickRate, sq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

theorem pick_rate_end (k h p : ℝ) :
    pickRate k h ((p : ℂ)*Complex.I) = ((speed k h ^ 2 + p^2 : ℝ) : ℂ) := by
  unfold pickRate
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

private theorem pick_rate_analytic (k h : ℝ) (w : ℂ) : AnalyticAt ℂ (pickRate k h) w :=
  analyticAt_const.sub (analyticAt_id.pow 2)

private theorem pick_rate_left (hk : 0 < k) (hh : 0 ≤ h)
    {w : ℂ} (hw : 0 < w.re) (hz : (pickRate k h w).re < 0) :
    rateTransform 0 (logGap k h) (pickRate k h w) = firstSheet k h (balanceEntire k h) w := by
  rw [master_firstSheet hk hh (balanceEntire_masterIdentity hk hh) hz]
  simp only [principalRate, pickRate, neg_add_cancel_comm, sub_sub_cancel,
    Complex.sqrt, Complex.sq_cpow_two_inv hw]

/-- A continuation of c times the log-gap transform plus a regular term must
agree on the whole ray, even when supplied from a different representation. -/
theorem pick_continue (hk : 0 < k) (hh : 0 ≤ h)
    (hp : 0 < p) (hv : p < speed k h) {P H : ℂ → ℂ} {c : ℝ}
    (hP : AnalyticOnNhd ℂ P lowerDomain)
    (hH : AnalyticOnNhd ℂ H {z | z.re < 2*speed k h ^ 2})
    (he : ∀ z ∈ lowerDomain, z.re < 0 →
      P z = c * rateTransform 0 (logGap k h) z + H z)
    {w : ℂ} (hu : 0 < w.re) (hi : w.im = p) :
    P (pickRate k h w) = c * firstSheet k h (balanceEntire k h) w + H (pickRate k h w) := by
  let U : Set ℂ := (fun u : ℝ ↦ (u:ℂ) + (p:ℂ)*Complex.I) '' Ioi (0:ℝ)
  have hU : IsPreconnected U := isPreconnected_Ioi.image _ (by fun_prop)
  have domain (z : ℂ) (hz : z ∈ U) : pickRate k h z ∈ lowerDomain ∧
      (pickRate k h z).re < 2*speed k h ^ 2 := by
    obtain ⟨u,hu,rfl⟩ := hz
    change 0 < u at hu
    rw [lowerDomain, mem_ofPred, (pick_rate_parts _ _ _).2, (pick_rate_parts _ _ _).1]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add, sub_zero]
    constructor
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hu) hp
    · nlinarith
  have left : AnalyticOnNhd ℂ (fun z ↦ P (pickRate k h z)) U :=
    fun z hz ↦ (hP _ (domain z hz).1).comp (pick_rate_analytic k h z)
  have right : AnalyticOnNhd ℂ (fun z ↦ (c:ℂ)*firstSheet k h (balanceEntire k h) z +
      H (pickRate k h z)) U := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := domain z hz
    have hn : pickRate k h z ≠ 0 := fun he ↦ by simp [lowerDomain,he] at h₁
    exact (analyticAt_const.mul (pick_sheet_analytic hk hh hn h₂)).add
      ((hH _ h₂).comp (pick_rate_analytic k h z))
  let a : ℂ := ((2*speed k h : ℝ):ℂ) + p*Complex.I
  have ha : a ∈ U := ⟨_,mul_pos (show (0:ℝ) < 2 by norm_num) (speed_pos hk h),rfl⟩
  have ha' : 0 < a.re := by simp [a,speed_pos hk h]
  have hz : (pickRate k h a).re < 0 := by
    rw [(pick_rate_parts _ _ _).1]
    simp [a]
    nlinarith
  have hw : w ∈ U := by
    refine ⟨w.re,hu,?_⟩
    rw [← hi]
    exact Complex.re_add_im w
  refine left.eqOn_of_preconnected_of_eventuallyEq right hU ha ?_ hw
  have hr := (pick_rate_analytic k h a).continuousAt
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ha'),
    (Complex.continuous_re.continuousAt.comp hr).eventually (gt_mem_nhds hz),
    (Complex.continuous_im.continuousAt.comp hr).eventually
      (gt_mem_nhds (show (pickRate k h a).im < 0 from (domain a ha).1))] with z h₁ h₂ h₃
  rw [he _ h₃ h₂, pick_rate_left hk hh h₁ h₂]

end

end MathFin.BlackScholes.AmericanPut.Hyper
