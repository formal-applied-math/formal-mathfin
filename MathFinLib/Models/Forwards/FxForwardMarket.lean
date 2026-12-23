/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Forwards.FxForwardParity
public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.NoArbitrageDerivations
public import MathFinLib.Models.BlackScholes.Forward

/-!
# The FX forward and the drift in a market

**Covered interest parity in a market, bond-ratio form.** In a finite-state market
`M` priced under a finite measure `Q`, suppose the claim paying `1` at `T` is worth
`P_d` (the domestic zero-coupon bond) and the claim paying the spot `X_T` is worth
`X₀ · P_f` (the foreign zero-coupon bond converted at spot, so `P_f` is its
foreign-currency price). The forward paying `X_T − F` at `T` is then worth zero if
and only if `F = X₀ · P_f / P_d`
(`market_covered_interest_parity_bond_ratio`). The bond prices are whatever the
market says, so the rates may be stochastic; instantiating them at `e^{−r_d T}` and
`e^{−r_f T}` recovers `market_covered_interest_parity`, whose ratio is `fxForward`.
This is Calculation 17.1's equation (17.3) of the notes: the forward is fixed by two
prices and holds whatever the rates do.

**The drift in a market.** If the market prices the spot-delivery claim at that same
`X₀ · e^{−r_f t}` (the domestic value of the foreign savings account) and the pricing
measure values the claim as the domestic discount factor times a lognormal model's
expected terminal spot — the risk-neutral pricing condition for the spot claim — then
the lognormal drift under that measure is forced to the rate differential
`r_d − r_f` (`market_fx_drift_eq_rate_differential`), and the expected terminal spot
is `fxForward` at the market's own rates
(`market_fx_expected_terminal_eq_fxForward`). The drift hypothesis of
`uncovered_interest_parity` is thus derived from two prices and a distributional
assumption, not assumed. What is not derived: lognormality and the pricing link are
hypotheses, and no stochastic differential equation is stated — the drift is the
parameter `μ` of the lognormal move, as in Bagaria's equations (17.1)–(17.2) reduced
to its conclusion. The domestic and foreign
risk-neutral spot SDEs are eqs. (35)–(36) of the vanna-volga paper, where they are an
input.

## Main results

* `market_covered_interest_parity_bond_ratio`: the zero-value forward in a market is
  exactly `F = X₀ · P_f / P_d` at general bond prices `P_d ≠ 0`, `P_f`;
  `market_covered_interest_parity` is the deterministic-rate instance.
* `market_fx_drift_eq_rate_differential`: a lognormal terminal spot under a measure
  that prices the spot-delivery claim both at the converted foreign bond and at the
  discounted model expectation has drift `r_d − r_f`.
* `market_fx_expected_terminal_eq_fxForward`: under the same hypotheses the expected
  terminal spot is `fxForward X₀ r_d r_f t`, so covered and uncovered parity agree
  with the drift derived rather than assumed.

## References

* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 17,
  Calculation 17.1, eqs. (17.1)–(17.3)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 5, eq. 5.9
* [Bossens, Rayée, Skantzos, Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010],
  §5.1, eqs. (35)–(36)

## Tags

FX forward, covered interest parity, interest rate differential, bond ratio, drift,
Garman–Kohlhagen, MSC 91G20, JEL F31, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped NNReal

/-- **Covered interest parity in a market, bond-ratio form.** In a finite-state market `M`
priced under a finite measure `Q` (`Market.price`), suppose the claim paying `1` at `T` is
worth `P_d` (the domestic zero-coupon bond; `P_d ≠ 0` keeps the ratio a price, since at
`P_d = 0` the zero-value condition no longer involves `F` and the equivalence fails) and
the claim paying the spot `X_T`
is worth `X₀ · P_f` (the foreign zero-coupon bond converted at spot, `P_f` its
foreign-currency price). Then the forward paying `X_T − F` at `T` is worth zero if and
only if `F = X₀ · P_f / P_d`. No determinism is assumed: the two prices may come from any
rate model. At the deterministic bond prices `P_d = e^{−r_d T}`, `P_f = e^{−r_f T}` this is
`market_covered_interest_parity`, and the ratio is `fxForward X₀ r_d r_f T`. The prices
are state-price sums (`Market.price_pay_eq_statePricePricing`), and
`forward_price_from_no_arbitrage` solves for `F`. The library's general bond-forward
statement `price_bondForward_eq_zero_iff` (`Models/Rates/BondForward.lean`) is the same
zero-value ratio for any delivered asset, with the two prices left as whatever the market
says; this theorem is that reading specialized to the spot delivered against the domestic
and converted-foreign bonds, as `market_covered_interest_parity` specializes the same
ratio at the deterministic prices. -/
theorem market_covered_interest_parity_bond_ratio
    {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (M : Market Unit Ω) (Q : Measure Ω) [IsFiniteMeasure Q]
    (T : ℝ≥0) {X₀ P_d P_f F : ℝ}
    (h_dom : M.price Q (Contracts.zeroCouponBond T) = P_d)
    (h_for : M.price Q (.pay T (.obs () T)) = X₀ * P_f)
    (hPd : P_d ≠ 0) :
    M.price Q (.pay T (.sub (.obs () T) (.const F))) = 0 ↔ F = X₀ * P_f / P_d := by
  rw [Market.price_pay_eq_statePricePricing] at h_dom h_for ⊢
  have key := forward_price_from_no_arbitrage Finset.univ (M.statePrice Q T)
    (fun ω ↦ M.asset () T ω) P_d (X₀ * P_f) F hPd
    (by simpa [statePricePricing, Contracts.Payoff.eval] using h_dom)
    (by simpa [statePricePricing, Contracts.Payoff.eval, Contracts.scenarioAt] using h_for)
  rw [← key]
  simp [statePricePricing, Contracts.Payoff.eval, Contracts.scenarioAt]

/-- **The FX drift in a market is the rate differential.** If the market prices the claim
delivering the spot at the foreign bond converted at spot, `X₀ · e^{−r_f t}` — the domestic
value of holding the foreign savings account — and the pricing measure values the same claim
as the domestic discount factor `e^{−r_d t}` times a lognormal model's expected terminal
spot (the risk-neutral pricing condition for the spot claim), then the lognormal drift `μ`
under that measure is the rate differential `r_d − r_f`. The market and the lognormal model
are separate hypotheses sharing the spot-claim price, as in
`covered_eq_uncovered_interest_parity`; a finite sample space cannot itself carry a
Gaussian law. With the derived drift, `uncovered_interest_parity`'s hypothesis holds, so
the expected terminal spot is the covered-parity forward
(`market_fx_expected_terminal_eq_fxForward`). What is not derived: lognormality and the
pricing link are hypotheses, and no stochastic differential equation is stated — the drift
is the parameter `μ` of the lognormal move. -/
theorem market_fx_drift_eq_rate_differential
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (M : Market Unit Ω)
    (t : ℝ≥0) {X₀ r_d r_f μ σ : ℝ} {Z : Ω → ℝ}
    (h_for : M.price Q (.pay t (.obs () t)) = X₀ * Real.exp (-(r_f * t)))
    (h_pricing : M.price Q (.pay t (.obs () t))
      = Real.exp (-(r_d * t)) * ∫ ω, bsTerminal X₀ μ σ (t : ℝ) (Z ω) ∂Q)
    (h : LognormalHyp Q X₀ μ σ (t : ℝ) Z) :
    μ = r_d - r_f := by
  have hX₀ne := h.S_0_pos.ne'
  have hT := h.T_pos
  rw [expected_terminal_eq_forward h] at h_pricing
  have key : X₀ * Real.exp (-(r_f * t))
      = Real.exp (-(r_d * t)) * (X₀ * Real.exp (μ * (t : ℝ))) := by
    rw [← h_for, h_pricing]
  have h3 : Real.exp (-(r_f * t)) * X₀
      = (Real.exp (-(r_d * t)) * Real.exp (μ * (t : ℝ))) * X₀ := by
    calc Real.exp (-(r_f * t)) * X₀ = X₀ * Real.exp (-(r_f * t)) := mul_comm _ _
      _ = Real.exp (-(r_d * t)) * (X₀ * Real.exp (μ * (t : ℝ))) := key
      _ = (Real.exp (-(r_d * t)) * Real.exp (μ * (t : ℝ))) * X₀ := by ring
  have h4 : Real.exp (-(r_f * t)) = Real.exp (-(r_d * t)) * Real.exp (μ * (t : ℝ)) :=
    mul_right_cancel₀ hX₀ne h3
  have h5 : Real.exp (-(r_f * t)) = Real.exp ((μ - r_d) * (t : ℝ)) := by
    rw [h4, ← Real.exp_add, sub_mul]
    congr 1
    ring
  have h6 : -(r_f * (t : ℝ)) = (μ - r_d) * (t : ℝ) := Real.exp_eq_exp.mp h5
  rw [sub_mul] at h6
  have h7 : μ * (t : ℝ) = (r_d - r_f) * (t : ℝ) := by
    linarith [h6, mul_sub r_d r_f (t : ℝ)]
  exact mul_right_cancel₀ hT.ne' h7

/-- **The market's expected terminal spot is the FX forward.** Under the hypotheses of
`market_fx_drift_eq_rate_differential`, the derived drift makes the lognormal model's
expected terminal spot agree with `fxForward` at the market's own rates: covered parity's
forward and uncovered parity's expectation are the same number, with the drift derived
from the two prices rather than assumed. -/
theorem market_fx_expected_terminal_eq_fxForward
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (M : Market Unit Ω)
    (t : ℝ≥0) {X₀ r_d r_f μ σ : ℝ} {Z : Ω → ℝ}
    (h_for : M.price Q (.pay t (.obs () t)) = X₀ * Real.exp (-(r_f * t)))
    (h_pricing : M.price Q (.pay t (.obs () t))
      = Real.exp (-(r_d * t)) * ∫ ω, bsTerminal X₀ μ σ (t : ℝ) (Z ω) ∂Q)
    (h : LognormalHyp Q X₀ μ σ (t : ℝ) Z) :
    ∫ ω, bsTerminal X₀ μ σ (t : ℝ) (Z ω) ∂Q = fxForward X₀ r_d r_f (t : ℝ) := by
  rw [expected_terminal_eq_forward h, market_fx_drift_eq_rate_differential M t h_for h_pricing h,
    fxForward]

end MathFinLib
