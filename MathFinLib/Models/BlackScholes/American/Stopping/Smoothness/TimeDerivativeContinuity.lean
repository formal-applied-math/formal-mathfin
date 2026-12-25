/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.TemporalTraceBound

/-!
# Continuity of the put time derivative at contact

The time derivative is zero on the exercise side. Its continuation-side bound
tends to zero as the state approaches contact.

## Main results

* `canonicalPrice_time_deriv_continuousAt_contact`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups],
  `Stopping/ActualTimeDerivativeContinuity.lean` at `5dabcb0`.

## Tags

American put, optimal stopping, free boundary, parabolic regularity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology

theorem canonicalPrice_time_deriv_exercise {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) (hx : x ≤ canonicalLogBoundary k h t) :
    deriv (fun t : ℝ => canonicalPrice k h x t.toNNReal) t = 0 := by
  rcases hx.eq_or_lt with hx | hx
  · rw [hx]
    exact canonicalPrice_time_deriv_contact hk hh hhk ht
  · have hb := canonicalLogBoundary_continuousAt hk hh hhk ht.le
    have hnear : ∀ᶠ s in 𝓝 t, x < canonicalLogBoundary k h s :=
      hb.eventually (Ioi_mem_nhds hx)
    have he : (fun t : ℝ => canonicalPrice k h x t.toNNReal) =ᶠ[𝓝 t] (fun _ ↦ 1-Real.exp x) := by
      filter_upwards [hnear,Ioi_mem_nhds ht] with s hs hs0
      exact canonicalPrice_exercise_value hk hh hhk hs0 hs.le
    simpa only [deriv_const] using he.deriv_eq

theorem canonicalPrice_time_deriv_continuousAt_contact {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ ↦ deriv (fun t : ℝ => canonicalPrice k h z.1 t.toNNReal) z.2)
      (canonicalLogBoundary k h t,t) := by
  obtain ⟨η,N,hη,hN,hbound⟩ := canonicalPrice_time_deriv_linear_near_boundary hk hh hhk ht
  have hb : ContinuousAt (fun z : ℝ × ℝ ↦ canonicalLogBoundary k h z.2)
      (canonicalLogBoundary k h t,t) := by
    have hb0 := canonicalLogBoundary_continuousAt hk hh hhk ht.le
    exact hb0.comp (x := (canonicalLogBoundary k h t,t))
      (f := fun z : ℝ × ℝ ↦ z.2) continuousAt_snd
  have hmajor : ContinuousAt (fun z : ℝ × ℝ ↦ N*max 0 (z.1-canonicalLogBoundary k h z.2))
      (canonicalLogBoundary k h t,t) :=
    continuousAt_const.mul (continuousAt_const.max (continuousAt_fst.sub hb))
  have hlim : Tendsto (fun z : ℝ × ℝ ↦ N*max 0 (z.1-canonicalLogBoundary k h z.2))
      (𝓝 (canonicalLogBoundary k h t,t)) (𝓝 0) := by
    simpa only [sub_self,max_self,mul_zero] using hmajor.tendsto
  have hupper : ∀ᶠ z : ℝ × ℝ in 𝓝 (canonicalLogBoundary k h t,t),
      deriv (fun t : ℝ => canonicalPrice k h z.1 t.toNNReal) z.2 ≤
        N*max 0 (z.1-canonicalLogBoundary k h z.2) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds t hη),
      continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds (canonicalLogBoundary_neg hk hh hhk ht))]
      with z hz hz0
    obtain ⟨hs0,hsbound⟩ := hbound z.2 hz
    rcases le_or_gt z.1 (canonicalLogBoundary k h z.2) with hx | hx
    · rw [canonicalPrice_time_deriv_exercise hk hh hhk hs0 hx]
      exact mul_nonneg hN.le (le_max_left _ _)
    · exact (hsbound z.1 ⟨hx.le,hz0.le⟩).2.trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hN.le)
  have hzero := squeeze_zero' (Filter.Eventually.of_forall
    (fun z : ℝ × ℝ ↦ canonicalPrice_time_deriv_nonneg hk.le z.1 z.2)) hupper hlim
  change Tendsto _ _ _
  simpa only [canonicalPrice_time_deriv_contact hk hh hhk ht] using hzero

end MathFinLib.BlackScholes.AmericanPut.Stopping
