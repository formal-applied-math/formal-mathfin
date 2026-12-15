/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.Data

/-!
# Endpoints of the exponentially weighted premium

At expiry the premium over the unclipped payoff `1 - e^x` vanishes to the left of the strike,
and to its right the weighted premium is a difference of two decaying exponentials. At any
maturity the premium is bounded by `e^x`, which gives a bound on the weighted mass uniform in
the truncation and the maturity.

## Main results

* `balance_initial`: for `l > 1` and `d ≤ 0`, `balanceMass k h l d L 0 → 1 / (l (l - 1))` as
  `L → ∞`.
* `balance_bound`: for `l > 1`, `|balanceMass k h l d L t|` is bounded uniformly in `L ≥ d`
  and `t ≥ 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, weighted premium, Laplace transform, MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Filter MeasureTheory Set Stopping
open scoped Topology

variable {k h l d : ℝ}

private theorem weighted_premium_continuous (hk : 0 < k) (h l t : ℝ) :
    Continuous (fun x => Real.exp (-l*x) * canonicalIntrinsicPremium k h x t) := by
  have hp := (canonicalIntrinsicPremium_continuous (h := h) hk.le).comp
    (continuous_id.prodMk (continuous_const (y := t)))
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hp

private theorem weighted_exp_integral {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (∫ x in a..b, Real.exp (-c*x)) = (Real.exp (-c*a) - Real.exp (-c*b)) / c := by
  have hd (x : ℝ) : HasDerivAt (fun y => -Real.exp (-c*y) / c) (Real.exp (-c*x)) x := by
    convert! (((hasDerivAt_id' x).const_mul (-c)).exp.neg.div_const c) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => Real.exp (-c*x)) by fun_prop).intervalIntegrable _ _)]
  ring

private theorem balance_initial_finite (hk : 0 < k) (hl : 1 < l) (hd : d ≤ 0)
    {L : ℝ} (hL : 0 ≤ L) :
    balanceMass k h l d L 0 =
      (1 - Real.exp (-(l-1)*L)) / (l-1) - (1 - Real.exp (-l*L)) / l := by
  have he := weighted_premium_continuous hk h l 0
  have hleft : balanceMass k h l d 0 0 = 0 := by
    unfold balanceMass
    calc
      _ = ∫ _x in d..(0:ℝ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hd]
        intro x hx
        have hpos := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx.2)
        simp only [canonicalIntrinsicPremium, canonicalPrice_initial hk.le, Boundary.putPayoff,
          max_eq_left hpos, sub_self, mul_zero]
      _ = 0 := by simp
  have hright : balanceMass k h l 0 L 0 =
      ∫ x in (0:ℝ)..L, Real.exp (-(l-1)*x) - Real.exp (-l*x) := by
    unfold balanceMass
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL]
    intro x hx
    have hneg := sub_nonpos.mpr (Real.one_le_exp_iff.mpr hx.1)
    simp only [canonicalIntrinsicPremium, canonicalPrice_initial hk.le, Boundary.putPayoff,
      max_eq_right hneg, zero_sub, neg_sub, mul_sub, mul_one, ← Real.exp_add,
      show -l*x + x = -(l-1)*x by ring]
  have hsplit : balanceMass k h l d 0 0 + balanceMass k h l 0 L 0 = balanceMass k h l d L 0 :=
    intervalIntegral.integral_add_adjacent_intervals (he.intervalIntegrable _ _)
      (he.intervalIntegrable _ _)
  rw [← hsplit, hleft, zero_add, hright, intervalIntegral.integral_sub
    ((show Continuous (fun x => Real.exp (-(l-1)*x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => Real.exp (-l*x)) by fun_prop).intervalIntegrable _ _),
    weighted_exp_integral (sub_pos.mpr hl), weighted_exp_integral (zero_lt_one.trans hl)]
  simp only [mul_zero, Real.exp_zero]

/-- The weighted initial mass has an explicit limit independent of the
left endpoint as long as that endpoint is at or below the strike. -/
theorem balance_initial (hk : 0 < k) (hl : 1 < l) (hd : d ≤ 0) :
    Tendsto (fun L => balanceMass k h l d L 0) atTop (𝓝 (1/(l*(l-1)))) := by
  have ht {c : ℝ} (hc : 0 < c) :
      Tendsto (fun L => (1 - Real.exp (-c*L)) / c) atTop (𝓝 (1/c)) := by
    have he : Tendsto (fun L => Real.exp (-c*L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa only [sub_zero] using (he.const_sub 1).div_const c
  have hl' := zero_lt_one.trans hl
  have hsub := sub_pos.mpr hl
  rw [show 1/(l*(l-1)) = 1/(l-1) - 1/l by field_simp; ring]
  apply ((ht hsub).sub (ht hl')).congr'
  filter_upwards [eventually_ge_atTop 0] with L hL
  exact (balance_initial_finite hk hl hd hL).symm

/-- The same mass is bounded uniformly in the truncation and maturity. -/
theorem balance_bound (hk : 0 < k) (hl : 1 < l) (d : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, d ≤ L → ∀ t : ℝ, 0 ≤ t →
      |balanceMass k h l d L t| ≤ M := by
  have hc := sub_pos.mpr hl
  refine ⟨Real.exp (-(l-1)*d) / (l-1), div_pos (Real.exp_pos _) hc, ?_⟩
  intro L hL t _
  have hpos : 0 ≤ balanceMass k h l d L t :=
    intervalIntegral.integral_nonneg hL (fun x _ =>
      mul_nonneg (Real.exp_pos _).le (canonicalIntrinsicPremium_nonneg hk.le x t))
  rw [abs_of_nonneg hpos]
  calc
    _ ≤ ∫ x in d..L, Real.exp (-(l-1)*x) := by
      apply intervalIntegral.integral_mono_on hL
        ((weighted_premium_continuous hk h l t).intervalIntegrable _ _)
        ((show Continuous (fun x => Real.exp (-(l-1)*x)) by fun_prop).intervalIntegrable _ _)
      intro x _
      rw [show -(l-1)*x = -l*x + x by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (canonicalIntrinsicPremium_le_exp hk.le x t)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [weighted_exp_integral hc]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hc.le

end MathFin.BlackScholes.AmericanPut.Hyper
