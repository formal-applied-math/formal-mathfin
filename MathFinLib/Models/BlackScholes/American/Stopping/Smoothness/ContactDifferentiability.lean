/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.StockConvexity
public import MathFinLib.Models.BlackScholes.American.Stopping.Regularity.SpatialRegularity
public import MathFinLib.Probability.Analysis.Parabolic.LipschitzContactDifferentiability

/-!
# Differentiability at the canonical put boundary

The locally Lipschitz exercise boundary and spatial smooth fit give joint
differentiability at contact. In particular, the time derivative is zero there.

## Main results

* `canonicalPrice_joint_differentiableAt`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups],
  `Stopping/ActualContactDifferentiability.lean` at `5dabcb0`.

## Tags

American put, optimal stopping, free boundary, parabolic regularity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology

theorem canonicalIntrinsicPremium_spatial_deriv {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    deriv (fun y ↦ canonicalIntrinsicPremium k h y t) x =
      deriv (fun y ↦ canonicalPrice k h y t.toNNReal) x + Real.exp x := by
  unfold canonicalIntrinsicPremium
  rw [deriv_fun_sub
    (canonicalPrice_differentiableAt_spatial hk hh hhk (Real.toNNReal_pos.mpr ht) x)
    ((Real.hasDerivAt_exp x).const_sub 1).differentiableAt]
  simp only [deriv_const_sub',Real.deriv_exp,sub_neg_eq_add]

theorem canonicalIntrinsicPremium_gradient_continuousAt {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    ContinuousAt (fun z : ℝ × ℝ ↦ deriv (fun y ↦ canonicalIntrinsicPremium k h y z.2) z.1)
      (x,t) := by
  have he : ContinuousAt (fun z : ℝ × ℝ ↦ Real.exp z.1) (x,t) := by fun_prop
  apply ((canonicalPrice_gradient_continuousAt hk hh hhk ht).add he).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
  exact canonicalIntrinsicPremium_spatial_deriv hk hh hhk hz

theorem canonicalIntrinsicPremium_boundary_zero {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    canonicalIntrinsicPremium k h (canonicalLogBoundary k h t) t = 0 := by
  simp only [canonicalIntrinsicPremium,canonicalPrice_value_matching hk hh hhk ht,sub_self]

theorem canonicalIntrinsicPremium_boundary_deriv_zero {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    deriv (fun y ↦ canonicalIntrinsicPremium k h y t) (canonicalLogBoundary k h t) = 0 := by
  rw [canonicalIntrinsicPremium_spatial_deriv hk hh hhk ht,
    (canonicalPrice_hasDerivAt_boundary hk hh hhk ht).deriv,neg_add_cancel]

theorem canonicalLogBoundary_local_pointwise_lipschitz {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 t,
      ‖canonicalLogBoundary k h s-canonicalLogBoundary k h t‖ ≤ C*‖s-t‖ := by
  obtain ⟨C,S,hS,hLip⟩ := canonicalLogBoundary_locallyLipschitzOn hk hh hhk ht
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht)] at hS
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [hS] with s hs
  simpa only [dist_eq_norm] using hLip.dist_le_mul s hs t (mem_of_mem_nhds hS)

theorem canonicalIntrinsicPremium_hasFDerivAt_contact {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ canonicalIntrinsicPremium k h z.1 z.2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (canonicalLogBoundary k h t,t) := by
  obtain ⟨C,hC,hLip⟩ := canonicalLogBoundary_local_pointwise_lipschitz hk hh hhk ht
  apply hasFDerivAt_zero_of_flat_lipschitz_contact hC
    (canonicalLogBoundary_continuousAt hk hh hhk ht.le) hLip
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact canonicalIntrinsicPremium_boundary_zero hk hh hhk hs
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    intro x
    exact (canonicalPrice_differentiableAt_spatial hk hh hhk (Real.toNNReal_pos.mpr hs) x).sub
      ((Real.hasDerivAt_exp x).const_sub 1).differentiableAt
  · exact canonicalIntrinsicPremium_gradient_continuousAt hk hh hhk ht
  · exact canonicalIntrinsicPremium_boundary_deriv_zero hk hh hhk ht

theorem canonicalIntrinsicPremium_hasDerivAt_time_contact {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    HasDerivAt (canonicalIntrinsicPremium k h (canonicalLogBoundary k h t)) 0 t := by
  have hd := (canonicalIntrinsicPremium_hasFDerivAt_contact hk hh hhk ht).comp_hasDerivAt t
    ((hasDerivAt_const t (canonicalLogBoundary k h t)).prodMk (hasDerivAt_id t))
  simpa only [Function.comp_def,id_eq,zero_apply] using hd

theorem canonicalPrice_hasDerivAt_time_contact {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => canonicalPrice k h (canonicalLogBoundary k h t) s.toNNReal) 0 t := by
  have hd := (canonicalIntrinsicPremium_hasDerivAt_time_contact hk hh hhk ht).add_const
    (1-Real.exp (canonicalLogBoundary k h t))
  convert! hd using 1
  funext s
  dsimp [canonicalIntrinsicPremium]
  ring

theorem canonicalPrice_time_deriv_contact {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    deriv (fun s : ℝ => canonicalPrice k h (canonicalLogBoundary k h t) s.toNNReal) t = 0 :=
  (canonicalPrice_hasDerivAt_time_contact hk hh hhk ht).deriv

theorem canonicalPrice_hasFDerivAt_contact {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ canonicalPrice k h z.1 z.2.toNNReal)
      (-(Real.exp (canonicalLogBoundary k h t) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      (canonicalLogBoundary k h t,t) := by
  have hpay := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (canonicalLogBoundary k h t,t))).exp).const_sub 1
  have hd := (canonicalIntrinsicPremium_hasFDerivAt_contact hk hh hhk ht).add hpay
  have hfun : ((fun z : ℝ × ℝ ↦ canonicalIntrinsicPremium k h z.1 z.2) +
      (fun z : ℝ × ℝ ↦ 1-Real.exp z.1)) =
        (fun z : ℝ × ℝ ↦ canonicalPrice k h z.1 z.2.toNNReal) := by
    funext z
    dsimp only [Pi.add_apply]
    dsimp [canonicalIntrinsicPremium]
    ring
  rw [hfun,zero_add] at hd
  exact hd

theorem canonicalPrice_joint_differentiableAt {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ canonicalPrice k h z.1 z.2.toNNReal) (x,t) := by
  rcases lt_trichotomy x (canonicalLogBoundary k h t) with hx | hx | hx
  · have hb : ContinuousAt (fun z : ℝ × ℝ ↦ canonicalLogBoundary k h z.2) (x,t) := by
      have hb0 := canonicalLogBoundary_continuousAt hk hh hhk ht.le
      exact hb0.comp (x := (x,t)) (f := fun z : ℝ × ℝ ↦ z.2) continuousAt_snd
    have hi : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,t), z.1 < canonicalLogBoundary k h z.2 :=
      continuousAt_fst.eventually_lt hb hx
    have heq : (fun z : ℝ × ℝ ↦ canonicalPrice k h z.1 z.2.toNNReal) =ᶠ[𝓝 (x,t)]
        (fun z ↦ 1-Real.exp z.1) := by
      filter_upwards [hi,continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz hzt
      exact canonicalPrice_exercise_value hk hh hhk hzt hz.le
    have hpay := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, t))).exp.const_sub 1).differentiableAt
    exact hpay.congr_of_eventuallyEq heq
  · rw [hx]
    exact (canonicalPrice_hasFDerivAt_contact hk hh hhk ht).differentiableAt
  · have hz : (x,t) ∈ canonicalContinuationRegion k h := by
      rw [canonicalContinuationRegion_eq_logBoundary hk hh hhk]
      exact ⟨ht,hx⟩
    exact (canonicalPrice_contDiffAt hk.le hz).differentiableAt (by simp)

theorem canonicalPrice_differentiableAt_time {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    DifferentiableAt ℝ (fun t : ℝ => canonicalPrice k h x t.toNNReal) t :=
  (canonicalPrice_joint_differentiableAt hk hh hhk ht).comp t
    (show DifferentiableAt ℝ (fun s : ℝ ↦ (x,s)) t by fun_prop)

end MathFinLib.BlackScholes.AmericanPut.Stopping
