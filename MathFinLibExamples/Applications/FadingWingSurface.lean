/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How large a fading wing premium does a surface admit?

A surface has flat variance rate `1/25` (20% volatility) plus a premium in the wings that fades
with maturity:

  `w(k, t) = t/25 + c · k²/(1 + k²) · 1/(1 + t)`,  `c ≥ 0`.

Which premiums `c` are free of calendar arbitrage? Exactly `c ≤ 1/25`: no larger than the variance
rate (`calendar_free_prices_iff`). Above that bound some strike has a longer-dated call cheaper
than a shorter-dated one, and no martingale reproduces the surface.

**Illustrative.** The variance rate, the shape `k²/(1 + k²)`, the decay `1/(1 + t)` and the spot
`100`.

**Assumed.** Calls are zero-rate Black–Scholes prices with the forward as spot, at the surface's
total variance. Only calendar arbitrage is examined: butterfly arbitrage within one maturity is a
separate question, and no model realising the surface is constructed.

## Main results

* `totalVariance_monotone_iff`: total variance grows with maturity at every log-moneyness exactly
  when `c ≤ 1/25`.
* `calendar_free_prices_iff`: the same range, for call prices at every strike.
* `exists_negative_calendar_spread`: above the bound a calendar spread has a negative price.
* `not_martingale_calls`: above the bound no martingale gives these call values.

The library supplies `calendar_free_iff` and `monotone_totalVariance_of_martingale`.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014]

## Tags

calendar spread arbitrage, total variance surface, implied volatility, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.FadingWingSurface

open MeasureTheory Set

/-- Total variance at log-moneyness `k` and maturity `t`, with wing premium `c`. -/
noncomputable def surface (c k t : ℝ) : ℝ := t / 25 + c * (k ^ 2 / (1 + k ^ 2)) / (1 + t)

/-- The call of strike `K` and maturity `t` at spot `100` on the surface. -/
noncomputable def callPrice (c K t : ℝ) : ℝ :=
  totalVarianceCall K 100 (surface c (Real.log (K / 100)) t)

theorem surface_pos {c : ℝ} (hc : 0 ≤ c) (k t : ℝ) (ht : 0 < t) : 0 < surface c k t := by
  unfold surface
  positivity

/-- **The calendar-free range of total variance.** -/
theorem totalVariance_monotone_iff {c : ℝ} (hc : 0 ≤ c) :
    (∀ k, MonotoneOn (surface c k) (Ioi 0)) ↔ c ≤ 1 / 25 := by
  have hdiff (k s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      surface c k t - surface c k s
        = (t - s) * (1 / 25 - c * (k ^ 2 / (1 + k ^ 2)) / ((1 + s) * (1 + t))) := by
    have h1 : (1 + s) ≠ 0 := by positivity
    have h2 : (1 + t) ≠ 0 := by positivity
    unfold surface
    field_simp
    ring
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    -- a log-moneyness whose share of the premium already exceeds the variance rate
    have hq : 0 < 25 * c - 1 := by linarith
    set k := Real.sqrt (25 * c / (25 * c - 1))
    set r := 25 * c * (k ^ 2 / (1 + k ^ 2)) with hr
    have hr1 : 1 < r := by
      have hk : k ^ 2 = 25 * c / (25 * c - 1) := Real.sq_sqrt (by positivity)
      have h25 : (25 * c - 1) ≠ 0 := hq.ne'
      have hsum : 1 + 25 * c / (25 * c - 1) = (50 * c - 1) / (25 * c - 1) := by
        rw [eq_div_iff h25, add_mul, div_mul_cancel₀ _ h25]
        ring
      rw [hr, hk, hsum, div_div_div_cancel_right₀ h25, ← mul_div_assoc,
        one_lt_div (by linarith)]
      nlinarith [pow_pos hq 2]
    -- two short maturities at which the premium decays faster than the variance accrues
    set e := min 1 ((r - 1) / 6) with he
    have he0 : 0 < e := lt_min one_pos (by linarith)
    have he1 : e ≤ 1 := min_le_left _ _
    have he2 : e ≤ (r - 1) / 6 := min_le_right _ _
    have hmono := h k (mem_Ioi.2 he0) (mem_Ioi.2 (by positivity : 0 < 2 * e))
      (by linarith : e ≤ 2 * e)
    have hprod : (1 + e) * (1 + 2 * e) < r := by nlinarith
    have hneg : 1 / 25 - c * (k ^ 2 / (1 + k ^ 2)) / ((1 + e) * (1 + 2 * e)) < 0 := by
      rw [sub_neg, lt_div_iff₀ (by positivity)]
      linarith
    have := hdiff k e (2 * e) he0 (by positivity)
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 2 * e - e by linarith) hneg]
  · intro h k s hs t ht hst
    have hshare : k ^ 2 / (1 + k ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hprem : c * (k ^ 2 / (1 + k ^ 2)) / ((1 + s) * (1 + t)) ≤ 1 / 25 := by
      refine (div_le_self (by positivity) ?_).trans
        ((mul_le_of_le_one_right hc hshare).trans h)
      nlinarith [mem_Ioi.1 hs, mem_Ioi.1 ht]
    have := hdiff k s t hs ht
    nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hprem)]

/-- **The calendar-free range in prices.** Every call gains value with maturity exactly when the
wing premium is at most the variance rate. -/
theorem calendar_free_prices_iff {c : ℝ} (hc : 0 ≤ c) :
    (∀ K, 0 < K → MonotoneOn (callPrice c K) (Ioi 0)) ↔ c ≤ 1 / 25 :=
  (calendar_free_iff (by norm_num : (0 : ℝ) < 100) (surface c)
    fun k t ht ↦ surface_pos hc k t ht).trans (totalVariance_monotone_iff hc)

/-- Above the bound some calendar spread, long the later call and short the earlier one at one
strike, has a negative price. -/
theorem exists_negative_calendar_spread {c : ℝ} (hc : 1 / 25 < c) :
    ∃ K s t : ℝ, 0 < K ∧ 0 < s ∧ s < t ∧ callPrice c K t - callPrice c K s < 0 := by
  by_contra hcon
  push Not at hcon
  refine hc.not_ge ((calendar_free_prices_iff (by linarith)).1 fun K hK s hs t _ hst ↦ ?_)
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact sub_nonneg.1 (hcon K s t hK hs hlt)

/-- Above the bound no martingale on a finite measure space has these call values at every strike
and maturity. -/
theorem not_martingale_calls {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℝ mΩ} {X : ℝ → Ω → ℝ} (hX : Martingale X ℱ μ)
    {c : ℝ} (hc : 1 / 25 < c) :
    ¬ ∀ K, 0 < K → ∀ t, 0 < t → ∫ ω, (X t ω - K)⁺ ∂μ = callPrice c K t := by
  intro hprice
  have hc0 : 0 ≤ c := by linarith
  exact hc.not_ge ((totalVariance_monotone_iff hc0).1
    (monotone_totalVariance_of_martingale hX (by norm_num : (0 : ℝ) < 100) (surface c)
      (fun k t ht ↦ surface_pos hc0 k t ht) hprice))

end MathFinLib.Examples.FadingWingSurface
