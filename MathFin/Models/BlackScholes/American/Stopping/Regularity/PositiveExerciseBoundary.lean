/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Regularity.StationaryPutCap
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.UpperSupportComparison

/-! # A strictly positive exercise threshold for the canonical stopping value

A constructed stationary supersolution bounds the canonical price. At low stock
prices it equals the payoff, forcing exercise and a positive threshold. No
smooth fit or free-boundary regularity is assumed.

## Main definitions

* `canonicalLogBoundary`: the logarithmic exercise boundary of the canonical price at rates `k`, `h`
  and remaining time `t`.

## Main results

* `canonicalPrice_le_stationaryPutCap`: for `0 < k`, `0 ≤ h` and parameters `m > 0`,
  `d < 0` with `exp d = m/(1+m)` and `0 ≤ k + (k-h-1) m - m²`, the canonical price is at most the
  stationary cap `stationaryPutCap m d` at every `x` and every `t ≥ 0`.
* `canonicalPrice_contact_below_stationary_join`: under the same hypotheses, for `x ≤ d` and
  `t ≥ 0` the canonical price equals the payoff.
* `canonicalStockBoundary_uniform_pos`: for `0 < k`, `0 ≤ h ≤ k`, there is `A > 0` with the stock
  boundary at least `A` for all `t ≥ 0`.
* `canonicalStockBoundary_pos`: the stock boundary is positive at each `t ≥ 0`.
* `exp_canonicalLogBoundary`, `canonicalLogBoundary_initial`, `canonicalLogBoundary_neg`: the
  exponential of the log-boundary is the stock boundary, the log-boundary is `0` at `t = 0` and is
  negative for `t > 0`.
* `canonicalPrice_contact_iff_logBoundary`: for `t > 0`, the canonical price equals the payoff
  exactly when `x ≤ canonicalLogBoundary k h t`.
* `canonicalPrice_value_matching`: at the log-boundary, the price equals the payoff `1 - exp`.
* `canonicalContinuationRegion_eq_logBoundary`: the continuation region is
  `{z | 0 < z.2 ∧ canonicalLogBoundary k h z.2 < z.1}`.

## Tags

positive exercise threshold, stationary supersolution, low stock prices, exercise boundary,
American put, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

theorem canonicalPrice_le_stationaryPutCap {k h m d : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hm : 0 < m) (hd0 : d < 0)
    (hd : Real.exp d = m / (1 + m)) (hmQ : 0 ≤ k + (k - h - 1) * m - m ^ 2)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    canonicalPrice k h x t.toNNReal ≤ stationaryPutCap m d x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp
    (canonicalPrice_decay_uniform (h := h) hk.le (⟨t, ht⟩ : NNReal) hε)
  let R := max x R₀
  let L := min x (min d (Real.log ε))
  have hLx : L ≤ x := min_le_left _ _
  have hLd : L ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hLε : Real.exp L ≤ ε := by
    calc
      Real.exp L ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr
        ((min_le_right _ _).trans (min_le_right _ _))
      _ = ε := Real.exp_log hε
  have hcap := stationaryPutCap_ge_payoff hm hd0 hd
  have hnonneg := stationaryPutCap_nonneg hm hd0 hd
  have hbound := canonicalPrice_le_of_upper_supports hk
    (U := fun z => stationaryPutCap m d z.1+ε) (L := L) (R := R) (T := t)
    (((stationaryPutCap_continuous m d).comp continuous_fst).add continuous_const).continuousOn
    (fun z _ => (hcap z.1).trans (le_add_of_nonneg_right hε.le))
    (fun z _ => stationaryPutCap_upper_support hk.le hh hm hd0 hd hmQ hε.le z)
    (fun y _ => by
      rw [canonicalPrice_initial hk.le]
      exact (hcap y).trans (le_add_of_nonneg_right hε.le))
    (fun s _ => by
      dsimp only
      rw [stationaryPutCap,ite_eq_left hLd]
      linarith [(canonicalPrice_bounds (h := h) hk.le L s.toNNReal).2])
    (fun s hs => by
      have hv := (hR₀ R (le_max_right _ _) (NNReal.mk s hs.1)
        (by exact_mod_cast hs.2)).2
      dsimp only
      rw [Real.toNNReal_of_nonneg hs.1]
      linarith [hnonneg R])
  exact hbound (x,t) ⟨⟨hLx,le_max_left _ _⟩,ht,le_rfl⟩

theorem canonicalPrice_contact_below_stationary_join {k h m d : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hm : 0 < m) (hd0 : d < 0)
    (hd : Real.exp d = m / (1 + m)) (hmQ : 0 ≤ k + (k - h - 1) * m - m ^ 2)
    {x t : ℝ} (hx : x ≤ d) (ht : 0 ≤ t) :
      canonicalPrice k h x t.toNNReal = putPayoff x := by
  apply le_antisymm _ (canonicalPrice_bounds hk.le x t.toNNReal).1
  have hu := canonicalPrice_le_stationaryPutCap hk hh hm hd0 hd hmQ x ht
  simpa only [stationaryPutCap,ite_eq_left hx,putPayoff,
    max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (hx.trans hd0.le)))] using hu

/-- The positive lower bound is uniform over all nonnegative maturities. -/
theorem canonicalStockBoundary_uniform_pos {k h : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 ≤ t → A ≤ canonicalStockBoundary k h t := by
  obtain ⟨m,d,hm,hd0,hd,hmQ⟩ := exists_stationaryPutCap_parameters (h := h) hk
  refine ⟨Real.exp d,Real.exp_pos d,?_⟩
  intro t ht
  rcases ht.eq_or_lt with he | ht
  · rw [← he,canonicalStockBoundary_initial (hh.trans hhk)]
    exact Real.exp_le_one_iff.mpr hd0.le
  · have hb := canonicalPrice_contact_below_stationary_join hk hh hm hd0 hd hmQ le_rfl ht.le
    rw [Real.toNNReal_of_nonneg ht.le] at hb
    exact (canonicalPrice_contact_iff (T := NNReal.mk t ht.le) hk.le d
      (by exact_mod_cast ht)).mp hb

theorem canonicalStockBoundary_pos {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 ≤ t) : 0 < canonicalStockBoundary k h t := by
  obtain ⟨A,hA,hbound⟩ := canonicalStockBoundary_uniform_pos hk hh hhk
  exact hA.trans_le (hbound t ht)

/-- The logarithmic boundary now has a proved positive argument. -/
noncomputable def canonicalLogBoundary (k h t : ℝ) : ℝ :=
  Real.log (canonicalStockBoundary k h t)

theorem exp_canonicalLogBoundary {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 ≤ t) :
    Real.exp (canonicalLogBoundary k h t) = canonicalStockBoundary k h t :=
  Real.exp_log (canonicalStockBoundary_pos hk hh hhk ht)

theorem canonicalLogBoundary_initial {k h : ℝ} (hk : 0 < k) :
    canonicalLogBoundary k h 0 = 0 := by
  simp only [canonicalLogBoundary,canonicalStockBoundary_initial hk.le,Real.log_one]

theorem canonicalLogBoundary_neg {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) : canonicalLogBoundary k h t < 0 := by
  have hpos := canonicalStockBoundary_pos hk hh hhk ht.le
  have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le (Real.toNNReal_pos.mpr ht)
  rw [Real.coe_toNNReal t ht.le] at hlt
  exact Real.log_neg hpos hlt

theorem canonicalPrice_contact_iff_logBoundary {k h x t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    canonicalPrice k h x t.toNNReal = putPayoff x ↔ x ≤ canonicalLogBoundary k h t := by
  rw [canonicalPrice_contact_iff hk.le x (Real.toNNReal_pos.mpr ht),
    Real.coe_toNNReal t ht.le, ← exp_canonicalLogBoundary hk hh hhk ht.le,
    Real.exp_le_exp]

theorem canonicalPrice_value_matching {k h t : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) (ht : 0 < t) :
    canonicalPrice k h (canonicalLogBoundary k h t) t.toNNReal =
      1-Real.exp (canonicalLogBoundary k h t) := by
  have he := (canonicalPrice_contact_iff_logBoundary hk hh hhk ht).mpr
    (le_rfl : canonicalLogBoundary k h t ≤ canonicalLogBoundary k h t)
  simpa only [putPayoff,max_eq_left (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (canonicalLogBoundary_neg hk hh hhk ht).le))] using he

theorem canonicalContinuationRegion_eq_logBoundary {k h : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : h ≤ k) :
    canonicalContinuationRegion k h = {z | 0 < z.2 ∧ canonicalLogBoundary k h z.2 < z.1} := by
  rw [canonicalContinuationRegion_eq hk.le]
  ext z
  apply and_congr_right
  intro ht
  rw [← exp_canonicalLogBoundary hk hh hhk ht.le,Real.exp_lt_exp]

end MathFin.BlackScholes.AmericanPut.Stopping
