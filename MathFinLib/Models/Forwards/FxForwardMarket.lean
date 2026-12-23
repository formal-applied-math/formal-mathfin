/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Forwards.FxForwardParity

/-!
# The drift of an exchange rate in a market

Let a market have the domestic money-market account at rate `r_d` as numéraire, and let `X` be the
price in domestic currency of one unit of foreign currency.  A foreign zero-coupon bond paying at
`t` delivers one unit of foreign currency, so in domestic currency it is the claim to `X_t`.
Suppose the market prices this claim at `X₀ e^{−r_f t}`, the foreign bond converted at spot, and
that `X_t` is lognormal with drift `μ` under the law `Q` used for pricing.  Then `μ = r_d − r_f`
(`market_fx_drift_eq_rate_differential`), and the expected spot is the forward rate
(`market_fx_expected_terminal_eq_fxForward`).  In `uncovered_interest_parity` this drift is a
hypothesis.

The lognormal law of `X_t` is assumed.  The drift is the parameter `μ` of that law, and no
stochastic differential equation is stated.  The forward rate at general bond prices is
`Market.price_forward_eq_zero_iff`.

## Main results

* `market_fx_drift_eq_rate_differential`
* `market_fx_expected_terminal_eq_fxForward`

## References

* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 17,
  Calculation 17.1, eqs. (17.1)–(17.3)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 5, eq. 5.9
* [Bossens, Rayée, Skantzos, Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010],
  §5.1, eqs. (35)–(36)

## Tags

FX forward, covered interest parity, interest rate differential, drift, Garman–Kohlhagen,
MSC 91G20, JEL F31, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {M : Market Unit Ω} {t : ℝ≥0} {X₀ r_d r_f μ σ : ℝ} {Z : Ω → ℝ}

/-- **The FX drift is the rate differential.** In a market with a domestic money-market numéraire
at rate `r_d`, let the spot at `t` be lognormal with drift `μ` under `Q`, and let the claim that
delivers it be priced at the foreign bond converted at spot, `X₀ e^{−r_f t}`. Then
`μ = r_d − r_f`. -/
theorem market_fx_drift_eq_rate_differential (hN : M.IsMoneyMarket r_d)
    (h : LognormalHyp Q X₀ μ σ t Z)
    (hX : ∀ᵐ ω ∂Q, M.asset () t ω = bsTerminal X₀ μ σ t (Z ω))
    (h_for : M.price Q (.pay t (.obs () t)) = X₀ * Real.exp (-(r_f * t))) :
    μ = r_d - r_f := by
  rw [Market.price_pay_obs_of_numeraire_exp hN, integral_congr_ae hX,
    expected_terminal_eq_forward h, mul_left_comm, ← Real.exp_add] at h_for
  have := Real.exp_injective (mul_left_cancel₀ h.S_0_pos.ne' h_for)
  exact mul_right_cancel₀ h.T_pos.ne' (by linarith)

/-- **The expected spot is the forward rate** under the hypotheses of
`market_fx_drift_eq_rate_differential`. -/
theorem market_fx_expected_terminal_eq_fxForward (hN : M.IsMoneyMarket r_d)
    (h : LognormalHyp Q X₀ μ σ t Z)
    (hX : ∀ᵐ ω ∂Q, M.asset () t ω = bsTerminal X₀ μ σ t (Z ω))
    (h_for : M.price Q (.pay t (.obs () t)) = X₀ * Real.exp (-(r_f * t))) :
    ∫ ω, M.asset () t ω ∂Q = fxForward X₀ r_d r_f t := by
  rw [integral_congr_ae hX, expected_terminal_eq_forward h,
    market_fx_drift_eq_rate_differential hN h hX h_for, fxForward]

end MathFinLib
