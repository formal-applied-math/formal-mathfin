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
Suppose the market prices this claim at `X₀ e^{−r_f t}`, the foreign bond converted at spot.
Then the expected spot under the law `Q` used for pricing is the forward rate
(`market_fx_expected_terminal_eq_fxForward`), whatever the law of `X_t`.  If moreover `X_t` is
lognormal with drift `μ` under `Q`, then `μ = r_d − r_f` (`market_fx_drift_eq_rate_differential`);
in `uncovered_interest_parity` this drift is a hypothesis.

The drift is the parameter `μ` of the lognormal law at one date, and no stochastic differential
equation is stated.  The forward rate at general bond prices is
`Market.price_forward_eq_zero_iff`.

## Main results

* `market_fx_expected_terminal_eq_fxForward`
* `market_fx_drift_eq_rate_differential`

## References

* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 17,
  Calculation 17.1, eqs. (17.1)–(17.3)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 5, eq. 5.9
* [Bossens, Rayée, Skantzos, Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010],
  §5.1, eq. (35)

## Tags

FX forward, covered interest parity, interest rate differential, drift, Garman–Kohlhagen,
MSC 91G20, JEL F31, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
  {M : Market Unit Ω} {t : ℝ≥0} {X₀ r_d r_f μ σ : ℝ} {Z : Ω → ℝ}

/-- **The expected spot is the forward rate.** In a market with a domestic money-market numéraire
at rate `r_d`, let the claim that delivers the spot at `t` be priced at the foreign bond converted
at spot, `X₀ e^{−r_f t}`. Then the expected spot under `Q` is the forward rate. No law of the spot
is assumed. -/
theorem market_fx_expected_terminal_eq_fxForward (hN : M.IsMoneyMarket r_d)
    (h_for : M.price Q (.pay t (.obs () t)) = X₀ * Real.exp (-(r_f * t))) :
    ∫ ω, M.asset () t ω ∂Q = fxForward X₀ r_d r_f t := by
  rw [Market.price_pay_obs_of_numeraire_exp hN] at h_for
  refine mul_left_cancel₀ (Real.exp_ne_zero (-r_d * t)) ?_
  rw [h_for, fxForward, mul_left_comm, ← Real.exp_add]
  ring_nf

/-- **The FX drift is the rate differential.** Under the hypotheses of
`market_fx_expected_terminal_eq_fxForward`, let moreover the spot at `t` be lognormal with drift
`μ` under `Q`. Then `μ = r_d − r_f`. -/
theorem market_fx_drift_eq_rate_differential [IsProbabilityMeasure Q]
    (hN : M.IsMoneyMarket r_d) (h : LognormalHyp Q X₀ μ σ t Z)
    (hX : ∀ᵐ ω ∂Q, M.asset () t ω = bsTerminal X₀ μ σ t (Z ω))
    (h_for : M.price Q (.pay t (.obs () t)) = X₀ * Real.exp (-(r_f * t))) :
    μ = r_d - r_f := by
  have h' := market_fx_expected_terminal_eq_fxForward hN h_for
  rw [integral_congr_ae hX, expected_terminal_eq_forward h, fxForward] at h'
  have := Real.exp_injective (mul_left_cancel₀ h.S_0_pos.ne' h')
  exact mul_right_cancel₀ h.T_pos.ne' this

end MathFinLib
