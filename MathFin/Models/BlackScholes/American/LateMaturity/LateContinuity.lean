/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Regularity.BoundaryContinuity
public import MathFin.Models.BlackScholes.American.Stopping.Bermudan.AmericanWaiting
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.StrictFloor
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.WeakCarry

/-! # Continuity of the canonical exercise boundary at positive maturities

The bound `h * B t ≤ k` on the exercise level (`weak_carry`) gives the strict forcing that rules
out a jump of the stock boundary at a positive maturity. The argument assumes only `k > 0` and
`h ≥ 0`, so it covers a dividend yield above the interest rate.

## Main results

* `canonical_stock_continuous_pos`, `canonical_log_continuous_pos`: the stock and log boundaries
  are continuous at every positive time.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, continuity, dividend yield, MSC 35R35, MSC 60G40, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Stopping Hyper Boundary Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ContDiff

variable {k h t : ℝ}

private theorem no_jump_forced {k h c ρ a : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hρ : 0 < ρ) (hR : h * Real.exp (c+ρ) < k)
    (hinitL : canonicalPrice k h (c - ρ) a.toNNReal = 1 - Real.exp (c - ρ))
    (hinitR : canonicalPrice k h (c + ρ) a.toNNReal = 1 - Real.exp (c + ρ))
    (hcont : ∀ t : ℝ, a < t → ∀ x ∈ Ioo (c-ρ) (c+ρ),
      (x,t) ∈ canonicalContinuationRegion k h) : False := by
  let δ := k-h*Real.exp (c+ρ)
  let D := 1+|k-h-1| * ρ
  let η := δ/(4*D)
  have hδ : 0 < δ := sub_pos.mpr hR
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

private theorem later_gt {k h a u : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ha : 0 < a)
    (hu : u < canonicalStockBoundary k h a) :
    ∃ t : ℝ, a < t ∧ u < canonicalStockBoundary k h t := by
  by_contra! hdown
  have hu0 : 0 < u :=
    ((floor_pos hk h).trans (stock_floor_strict hk hh (show 0 < a+1 by linarith))).trans_le
      (hdown (a+1) (by linarith))
  let l := Real.log u
  let r := canonicalLogBoundary k h a
  have hlr : l < r := Real.log_lt_log hu0 hu
  have hp := (floor_pos hk h).trans (stock_floor_strict hk hh ha)
  have hr0 : r ≤ 0 := by
    have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
      (Real.toNNReal_pos.mpr ha)
    rw [Real.coe_toNNReal a ha.le] at hlt
    exact Real.log_nonpos hp.le hlt.le
  have hex : Real.exp r = canonicalStockBoundary k h a := Real.exp_log hp
  let c := (l+r)/2
  let ρ := (r-l)/4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hL : l < c-ρ := by dsimp [c,ρ]; linarith
  have hR : c+ρ < r := by dsimp [c,ρ]; linarith
  have hR0 : c+ρ < 0 := hR.trans_le hr0
  have hforce : h * Real.exp (c+ρ) < k := by
    rcases hh.eq_or_lt with he | hh'
    · rw [← he,zero_mul]
      exact hk
    · have he := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hR) hh'
      rw [hex] at he
      exact he.trans_le (weak_carry hk hh ha)
  have hinit (x : ℝ) (hx : x ≤ c+ρ) : canonicalPrice k h x a.toNNReal = 1-Real.exp x := by
    have hx0 : x < 0 := hx.trans_lt hR0
    have hp : canonicalPrice k h x a.toNNReal = putPayoff x := by
      have hiff := canonicalPrice_contact_iff (k := k) (h := h) hk.le x
        (T := a.toNNReal) (Real.toNNReal_pos.mpr ha)
      rw [Real.coe_toNNReal a ha.le] at hiff
      exact hiff.mpr ((Real.exp_le_exp.mpr (hx.trans hR.le)).trans_eq hex)
    simpa only [putPayoff,max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx0.le))] using hp
  apply no_jump_forced hk hh hρ hforce
    (hinit (c-ρ) (by linarith)) (hinit (c+ρ) le_rfl)
  intro t ht x hx
  have ht0 : 0 < t := ha.trans ht
  have hux : u < Real.exp x := by
    calc
      u = Real.exp l := (Real.exp_log hu0).symm
      _ < Real.exp x := Real.exp_lt_exp.mpr (hL.trans hx.1)
  have hiff := canonicalPrice_strict_continuation_iff (k := k) (h := h) hk.le x
    (T := t.toNNReal) (Real.toNNReal_pos.mpr ht0)
  rw [Real.coe_toNNReal t ht0.le] at hiff
  exact ⟨ht0,hiff.mpr ((hdown t ht).trans_lt hux)⟩

theorem canonical_stock_continuous_pos {k h a : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (ha : 0 < a) :
    ContinuousAt (canonicalStockBoundary k h) a := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨t,ht,hut⟩ := later_gt hk hh ha hu
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact hut.trans_le (canonicalStockBoundary_antitone hk.le hs.le)
  · intro u hu
    exact canonicalStockBoundary_upperSemicontinuous hk.le a u hu

theorem canonical_log_continuous_pos (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    ContinuousAt (canonicalLogBoundary k h) t :=
  (canonical_stock_continuous_pos hk hh ht).log
    ((floor_pos hk h).trans (stock_floor_strict hk hh ht)).ne'

end MathFin.BlackScholes.AmericanPut.Geometry
