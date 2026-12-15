/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.LateMaturity.TailData

/-! # Continuity of the exercise boundary up to the high-yield expiry wall

For `0 < k < h`, the right boundary (the canonical log boundary for `t > 0`, set to the expiry
wall `log (k / h)` at `t = 0`) lies below the expiry wall, is antitone, and is continuous on
`[0, ∞)`. Below the wall, positive forcing rules out the sudden appearance of an open
continuation interval.

## Main results

* `rightBoundary_le_wall`: `rightBoundary k h t ≤ expiryWall k h` for `t ≥ 0`.
* `rightBoundary_antitoneOn`: the right boundary is antitone on `[0, ∞)`.
* `rightBoundary_continuousOn`: the right boundary is continuous on `[0, ∞)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, continuity, dividend yield, expiry, MSC 35R35, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Set Filter Stopping Boundary
open scoped Topology

theorem rightBoundary_le_wall {k h : ℝ} (hk : 0 < k) (hkh : k < h)
    (t : ℝ) (ht : 0 ≤ t) : rightBoundary k h t ≤ expiryWall k h := by
  rcases ht.eq_or_lt with ht | ht
  · simp [← ht, rightBoundary]
  have hh := hk.trans hkh
  rw [rightBoundary_eq ht, ← Real.exp_le_exp, Hyper.weak_exp_boundary hk hh.le ht,
    wall_exp hk hkh, le_div_iff₀ hh, mul_comm]
  exact Hyper.weak_carry hk hh.le ht

theorem rightBoundary_antitoneOn {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    AntitoneOn (rightBoundary k h) (Ici 0) := by
  intro s hs t ht hst
  rcases (show 0 ≤ s from hs).eq_or_lt with hs | hs
  · rw [← hs]
    simpa [rightBoundary] using rightBoundary_le_wall hk hkh t ht
  have hh := (hk.trans hkh).le
  have ht' := hs.trans_le hst
  rw [rightBoundary_eq hs, rightBoundary_eq ht', ← Real.exp_le_exp,
    Hyper.weak_exp_boundary hk hh hs, Hyper.weak_exp_boundary hk hh ht']
  exact canonicalStockBoundary_antitone hk.le hst

/-- Strictly below the expiry wall, positive forcing rules out the
instantaneous appearance of an open continuation interval. -/
private theorem no_instantaneous_below_wall {k h c ρ a : ℝ} (hk : 0 < k)
    (hkh : k < h) (hρ : 0 < ρ) (hR : c+ρ < expiryWall k h)
    (hinitL : canonicalPrice k h (c - ρ) a.toNNReal = 1 - Real.exp (c - ρ))
    (hinitR : canonicalPrice k h (c + ρ) a.toNNReal = 1 - Real.exp (c + ρ))
    (hcont : ∀ t : ℝ, a < t → ∀ x ∈ Ioo (c-ρ) (c+ρ),
      (x,t) ∈ canonicalContinuationRegion k h) : False := by
  have hh := (hk.trans hkh).le
  let δ := k-h*Real.exp (c+ρ)
  let D := 1+|k-h-1| * ρ
  let η := δ/(4*D)
  have hδ : 0 < δ := by
    have he := Real.exp_lt_exp.mpr hR
    rw [wall_exp hk hkh, lt_div_iff₀ (hk.trans hkh), mul_comm] at he
    exact sub_pos.mpr he
  have hD : 0 < D := by dsimp [D]; positivity
  have hη : 0 < η := div_pos hδ (by positivity)
  have hscale : 2*η*(1+|k-h-1| * ρ) < δ := by
    have he : η*(4*D) = δ := div_mul_cancel₀ δ (by positivity : 4*D ≠ 0)
    change 2*η*D < δ
    nlinarith
  have hbound : 0 < η*ρ^2 := mul_pos hη (sq_pos_of_pos hρ)
  have hpL : Continuous (fun t => canonicalIntrinsicPremium k h (c-ρ) t) :=
    (canonicalIntrinsicPremium_continuous hk.le).comp (continuous_const.prodMk continuous_id)
  have hpR : Continuous (fun t => canonicalIntrinsicPremium k h (c+ρ) t) :=
    (canonicalIntrinsicPremium_continuous hk.le).comp (continuous_const.prodMk continuous_id)
  have heL : canonicalIntrinsicPremium k h (c-ρ) a < η*ρ^2 := by
    simpa only [canonicalIntrinsicPremium,hinitL,sub_self] using hbound
  have heR : canonicalIntrinsicPremium k h (c+ρ) a < η*ρ^2 := by
    simpa only [canonicalIntrinsicPremium,hinitR,sub_self] using hbound
  have hsmall : ∀ᶠ t in 𝓝[>] a,
      canonicalIntrinsicPremium k h (c-ρ) t < η*ρ^2 ∧
      canonicalIntrinsicPremium k h (c+ρ) t < η*ρ^2 :=
    nhdsWithin_le_nhds (((hpL.tendsto a).eventually (Iio_mem_nhds heL)).and
      ((hpR.tendsto a).eventually (Iio_mem_nhds heR)))
  have hta : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hsmallL,hsmallR⟩ := (hta.and hsmall).exists
  apply no_small_forced_profile (f := fun x => canonicalIntrinsicPremium k h x t)
    hk.le hρ hη hscale
    (((canonicalIntrinsicPremium_continuous hk.le).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    (fun x hx => canonicalIntrinsicPremium_contDiffAt hk.le (hcont t ht x hx))
    (fun x _ => canonicalIntrinsicPremium_nonneg hk.le x t) _ hsmallL hsmallR
  intro x hx
  have hforce := canonicalIntrinsicPremium_forcing hk.le (hcont t ht x hx)
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2.le) hh
  dsimp [δ]
  linarith

private theorem rightBoundary_exists_later_gt {k h a u : ℝ} (hk : 0 < k) (hkh : k < h)
    (ha : 0 ≤ a) (hu : u < rightBoundary k h a) :
    ∃ t : ℝ, a < t ∧ u < rightBoundary k h t := by
  by_contra! hdown
  have hh := (hk.trans hkh).le
  let r := rightBoundary k h a
  let c := (u+r)/2
  let ρ := (r-u)/4
  have hur : u < r := hu
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hL : u < c-ρ := by dsimp [c,ρ]; linarith
  have hR : c+ρ < r := by dsimp [c,ρ]; linarith
  have hRw := hR.trans_le (rightBoundary_le_wall hk hkh a ha)
  have hinit (x : ℝ) (hx : x ≤ c+ρ) : canonicalPrice k h x a.toNNReal = 1-Real.exp x := by
    rcases ha.eq_or_lt with he | ht
    · rw [← he, Real.toNNReal_zero, canonicalPrice_initial hk.le]
      exact putPayoff_of_nonpos (hx.trans (hRw.trans (wall_neg hk hkh)).le)
    · apply Hyper.weak_exercise_value hk hh ht
      rw [← rightBoundary_eq ht]
      exact hx.trans hR.le
  apply no_instantaneous_below_wall hk hkh hρ hRw
    (hinit (c-ρ) (by linarith)) (hinit (c+ρ) le_rfl)
  intro t ht x hx
  have ht0 := ha.trans_lt ht
  have hiff := canonicalPrice_strict_continuation_iff (k := k) (h := h) hk.le x
    (T := t.toNNReal) (Real.toNNReal_pos.mpr ht0)
  rw [Real.coe_toNNReal t ht0.le] at hiff
  refine ⟨ht0,hiff.mpr ?_⟩
  rw [← Hyper.weak_exp_boundary hk hh ht0, ← rightBoundary_eq ht0, Real.exp_lt_exp]
  exact (hdown t ht).trans_lt (hL.trans hx.1)

/-- The positive-time log boundary is continuous up to its corrected value
at expiry, including when the dividend exceeds the interest rate. -/
theorem rightBoundary_continuousOn {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    ContinuousOn (rightBoundary k h) (Ici 0) := by
  intro a ha
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨t, ht, hut⟩ := rightBoundary_exists_later_gt hk hkh ha hu
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
      with s hs hst
    exact hut.trans_le (rightBoundary_antitoneOn hk hkh hs
      ((show 0 ≤ a from ha).trans ht.le) (le_of_lt hst))
  · intro u hu
    rcases (show 0 ≤ a from ha).eq_or_lt with he | ht
    · rw [← he, rightBoundary, ite_eq_left rfl] at hu
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (rightBoundary_le_wall hk hkh s hs).trans_lt hu
    have hh := (hk.trans hkh).le
    change rightBoundary k h a < u at hu
    rw [rightBoundary_eq ht, ← Real.exp_lt_exp, Hyper.weak_exp_boundary hk hh ht] at hu
    apply nhdsWithin_le_nhds
    filter_upwards [Ioi_mem_nhds ht, canonicalStockBoundary_upperSemicontinuous hk.le a _ hu]
      with s hs hsu
    rw [rightBoundary_eq hs, ← Real.exp_lt_exp, Hyper.weak_exp_boundary hk hh hs]
    exact hsu

end MathFin.BlackScholes.AmericanPut.Geometry
