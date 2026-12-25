/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailStrict
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.PickBoundary
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Wall.Temporal

/-!
# Local square-root modulus of the log exercise gap

For `k > 0` and `h ≥ 0`, the log exercise gap `realLogGap k h` has a square-root modulus of
continuity on each compact interval `[a, b] ⊂ (0, ∞)`: its squared increments are bounded by a
multiple of the time increment. The elliptic forcing at fixed maturity is uniformly positive
between any two exercise points in a compact maturity interval. Applying the quadratic comparison
on that entire interval of log prices gives uniform separation.

## Main results

* `gap_holder`: for `k > 0`, `h ≥ 0` and `0 < a < b` there is `C > 0` with
  `(realLogGap k h s - realLogGap k h t)² ≤ C (t - s)` for `a ≤ s ≤ t ≤ b`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, Hölder continuity, square-root modulus, American put, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall

open Set Stopping Geometry

variable {k h : ℝ}

private theorem wall_separation (hk : 0 < k) (hh : 0 ≤ h) {x t η : ℝ}
    (ht : 0 < t) (hx : canonicalLogBoundary k h t ≤ x) (hη : 0 < η)
    (hscale : 2*η*(1+|k-h-1| * ((x-canonicalLogBoundary k h t)/2)) < k-h*Real.exp x) :
    η * ((x-canonicalLogBoundary k h t)/2)^2 ≤ canonicalIntrinsicPremium k h x t := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [weak_premium_zero hk hh ht]
  let c := (x+canonicalLogBoundary k h t)/2
  let ρ := (x-canonicalLogBoundary k h t)/2
  have hρ : 0 < ρ := half_pos (sub_pos.mpr hlt)
  have hl : c-ρ = canonicalLogBoundary k h t := by unfold c ρ; ring
  have hr : c+ρ = x := by unfold c ρ; ring
  have hc (y : ℝ) (hy : y ∈ Ioo (c-ρ) (c+ρ)) :
      (y,t) ∈ canonicalContinuationRegion k h := by
    refine ⟨ht, lt_of_le_of_ne (canonicalPrice_bounds hk.le y t.toNNReal).1 (fun he => ?_)⟩
    exact hy.1.not_ge (hl.symm ▸ (weak_contact hk hh ht).mp he.symm)
  by_contra! hsmall
  refine no_small_forced_profile (c := c) (f := fun y => canonicalIntrinsicPremium k h y t)
    hk.le hρ hη hscale
    (((canonicalIntrinsicPremium_continuous hk.le).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    (fun y hy => canonicalIntrinsicPremium_contDiffAt hk.le (hc y hy))
    (fun y _ => canonicalIntrinsicPremium_nonneg hk.le y t) ?_ ?_ ?_
  · intro y hy
    have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hy.2.le.trans_eq hr)) hh
    exact (sub_le_sub_left he _).trans (canonicalIntrinsicPremium_forcing hk.le (hc y hy))
  · rw [hl, weak_premium_zero hk hh ht]
    exact mul_pos hη (sq_pos_of_pos hρ)
  · rw [hr]
    exact hsmall

theorem gap_holder (hk : 0 < k) (hh : 0 ≤ h) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      (realLogGap k h s - realLogGap k h t)^2 ≤ C * (t-s) := by
  let B := canonicalLogBoundary k h
  have hb := ha.trans hab
  have hmono := canonicalLogBoundary_antitoneOn_pos hk hh
  have hba : B b ≤ B a := hmono ha hb hab.le
  obtain ⟨M,hM,hprice⟩ := price_temporal (U := b) hk hh ha hba
  let δ := k - h * Real.exp (B a)
  let D := 1 + |k-h-1| * ((B a-B b)/2)
  let η := δ / (4*D)
  have hδ : 0 < δ := by
    unfold δ B
    rw [weak_exp_boundary hk hh ha]
    exact sub_pos.mpr (mul_canonicalStockBoundary_lt_rate hk hh ha)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (abs_nonneg _) (div_nonneg (sub_nonneg.mpr hba) (by norm_num)))
  have hη : 0 < η := div_pos hδ (by positivity)
  have hscale : 2*η*D < δ := by
    have he : η*(4*D) = δ := div_mul_cancel₀ δ (by positivity : 4*D ≠ 0)
    linarith only [he,hδ]
  refine ⟨4*M/η, by positivity, ?_⟩
  intro s hs t ht hst
  have hs0 := ha.trans_le hs.1
  have ht0 := ha.trans_le ht.1
  have hsa : B s ≤ B a := hmono ha hs0 hs.1
  have hbt : B b ≤ B t := hmono ht0 hb ht.2
  have hts : B t ≤ B s := hmono hs0 ht0 hst
  have hhspan : 1 + |k-h-1| * ((B s-B t)/2) ≤ D := by
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub hsa hbt) (by norm_num)) (abs_nonneg _)) _
  have hsδ : δ ≤ k - h * Real.exp (B s) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsa) hh) _
  have hlo := wall_separation hk hh ht0 hts hη
    (((mul_le_mul_of_nonneg_left hhspan (by positivity : 0 ≤ 2*η)).trans_lt
      hscale).trans_le hsδ)
  have hhi : canonicalIntrinsicPremium k h (B s) t ≤ M*(t-s) := by
    have htime := hprice (B s) ⟨hbt.trans hts,hsa⟩ s hs t ht
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at htime
    have he : canonicalPrice k h (B s) s.toNNReal = 1-Real.exp (B s) :=
      weak_exercise_value hk hh hs0 le_rfl
    rw [he] at htime
    exact (le_abs_self _).trans htime
  unfold realLogGap
  rw [sub_sub_sub_cancel_right, div_mul_eq_mul_div, le_div_iff₀ hη]
  change (B s-B t)^2 * η ≤ 4*M*(t-s)
  have he : η * ((B s-B t)/2)^2 ≤ M*(t-s) := hlo.trans hhi
  linarith only [he]

end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
