/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Which strike does a dollar–yen quote mean?

Dollar–yen options pay their premium in dollars, and their volatilities are quoted against the
premium-included delta. On 28 November 2008 the spot was 95.47 yen, the one-year yen and dollar
rates were 1.74% and 3.74%, and the one-year at-the-money volatility was 14.85% (Bossens, Rayée,
Skantzos and Deelstra, Table 1).

* That volatility belongs to a strike between 92.5 and 92.6 yen (`atm_strike`). A reader who uses
  the Black–Scholes delta puts it between 94.6 and 94.7 yen, two yen higher
  (`atm_strike_blackScholes_delta`).
* One call struck below the at-the-money strike and one struck above it have premium-included delta
  1/4 (`quarter_delta_call_strikes`). So "25-delta call" names a strike only with a further
  convention: search to the right of the maximum of the delta (Reiswich and Wystup, §1.5).

The second result values both calls at the at-the-money volatility. On the quoted smile the wing has
its own volatility, and the strike of the quoted 25-delta call is a different one.

## Main results

* `atm_strike`, `atm_strike_blackScholes_delta`: the at-the-money strike in the two conventions.
* `quarter_delta_call_strikes`: two strikes of a call with premium-included delta 1/4, on the two
  sides of the at-the-money strike.

## References

* [F. Bossens, G. Rayée, N. S. Skantzos and G. Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010], §3.1–§3.3,
  Table 1
* [D. Reiswich and U. Wystup, *FX volatility smile construction*][ReiswichWystup2009], §1.5

## Tags

USDJPY, premium-included delta, at-the-money strike, delta convention, MSC 91G20, JEL F31, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.UsdJpyAtTheMoney

open Real Set

/-- The value in yen of the one-year straddle at strike `K` and the at-the-money volatility, as a
function of the spot. -/
noncomputable def straddle (K s : ℝ) : ℝ :=
  bsDivCallPrice K 0.0174 0.0374 0.1485 s 1 + bsDivPutPrice K 0.0174 0.0374 0.1485 s 1

private lemma exp_mem_Ioo {x a b : ℝ} (ha : a < x + 1) (hb0 : 0 < b) (hb : 1 < b * (1 - x)) :
    exp x ∈ Ioo a b := by
  refine ⟨ha.trans_le (add_one_le_exp x), ?_⟩
  have h : exp x * (1 - x) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  have h0 : 0 < 1 - x := pos_of_mul_pos_right (one_pos.trans hb) hb0.le
  exact lt_of_mul_lt_mul_right (h.trans_lt hb) h0.le

private lemma atm_mem : fxForward 95.47 0.0174 0.0374 1 * exp (-(0.1485 ^ 2 * 1 / 2))
    ∈ Ioo (92.5 : ℝ) 92.6 := by
  rw [fxForward, mul_assoc, ← Real.exp_add]
  obtain ⟨h1, h2⟩ := exp_mem_Ioo (x := (0.0174 - 0.0374) * 1 + -(0.1485 ^ 2 * 1 / 2))
    (a := 0.9689) (b := 0.9699097) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- The at-the-money strike of the quote: the straddle has premium-included delta zero only at a
strike between 92.5 and 92.6 yen. -/
theorem atm_strike {K : ℝ} (hK : 0 < K) (h : fxPremiumIncludedDelta (straddle K) 95.47 = 0) :
    K ∈ Ioo (92.5 : ℝ) 92.6 := by
  rw [(fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff (by norm_num) hK (by norm_num)
    one_pos).1 h]
  exact atm_mem

/-- With the Black–Scholes delta the same volatility would be read at a strike between 94.6 and
94.7 yen. -/
theorem atm_strike_blackScholes_delta {K : ℝ} (hK : 0 < K) (h : deriv (straddle K) 95.47 = 0) :
    K ∈ Ioo (94.6 : ℝ) 94.7 := by
  rw [(deriv_bsDivStraddle_eq_zero_iff (by norm_num) hK (by norm_num) one_pos).1 h, fxForward,
    mul_assoc, ← Real.exp_add]
  obtain ⟨h1, h2⟩ := exp_mem_Ioo (x := (0.0174 - 0.0374) * 1 + 0.1485 ^ 2 * 1 / 2)
    (a := 0.991) (b := 0.9912) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- At the at-the-money volatility a call struck below the at-the-money strike `F e^{−σ²τ/2}` and
another struck above it both have premium-included delta 1/4. -/
theorem quarter_delta_call_strikes :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ < fxForward 95.47 0.0174 0.0374 1 * exp (-(0.1485 ^ 2 * 1 / 2)) ∧
      fxForward 95.47 0.0174 0.0374 1 * exp (-(0.1485 ^ 2 * 1 / 2)) < K₂ ∧
      fxPremiumIncludedDelta (fun s ↦ bsDivCallPrice K₁ 0.0174 0.0374 0.1485 s 1) 95.47 = 1 / 4 ∧
      fxPremiumIncludedDelta (fun s ↦ bsDivCallPrice K₂ 0.0174 0.0374 0.1485 s 1) 95.47
        = 1 / 4 := by
  have hΔ : (1 / 4 : ℝ) < exp (-(0.0374 * 1)) * exp (-(0.1485 ^ 2 * 1 / 2)) / 2 := by
    rw [← Real.exp_add]
    linarith [(exp_mem_Ioo (x := -(0.0374 * 1) + -(0.1485 ^ 2 * 1 / 2)) (a := 0.95) (b := 1)
      (by norm_num) one_pos (by norm_num)).1]
  exact exists_two_strikes_fxPremiumIncludedDelta_call (by norm_num) (by norm_num) one_pos
    (by norm_num) hΔ

end MathFinLib.Examples.UsdJpyAtTheMoney
