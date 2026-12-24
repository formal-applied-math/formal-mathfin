/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesStockDelta
public import MathFinLib.Contracts.StaticHedge

/-!
# Valuing the Black–Scholes call through settlement

The pre-expiry Black–Scholes formula marks the call on the open horizon. The
contractual positive part supplies the terminal mark on the closed horizon.

## Main definitions

* `settledCallValue` is the marked price before expiry and the value of exercise at expiry.
* `settledCallShares` and `settledCallBankUnits` implement liquidation into the bank account.

## Main results

* `portfolioValue_settledCall` identifies the mark of the trading portfolio at every date.
* `discounted_settledCallValue_eq` gives the closed-horizon integral identity, including expiry.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

European call, call payoff, delta hedging, replication, self-financing strategy,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathFinLib.ContinuousMarket MathFinLib.ItoIntegralCLM MathFinLib.ItoIntegralProcessGeneral
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {S₀ K r σ : ℝ} {t T : ℝ≥0}

/-- The value in currency units before exercise and the positive part at expiry. -/
noncomputable def settledCallValue (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < T then hedgeValue K r σ S₀ T B t ω else max (pathAssets S₀ r σ B () t ω - K) 0

/-- Shares held before expiry. At settlement the stock holding is liquidated. -/
noncomputable def settledCallShares (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < T then hedgeDelta K r σ S₀ T B t ω else 0

/-- Bank-account units of the marked portfolio. At expiry the account contains the payoff. -/
noncomputable def settledCallBankUnits (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (settledCallValue K r σ S₀ T B t ω -
    settledCallShares K r σ S₀ T B t ω * pathAssets S₀ r σ B () t ω) / Real.exp (r * t)

/-- The stock and bank holdings mark to the closed-horizon call value. -/
theorem portfolioValue_settledCall (hBm : ∀ u, Measurable (B u)) (K r σ S₀ : ℝ)
    (T t : ℝ≥0) (ω : Ω) :
    portfolioValue (market Q hBm S₀ r r σ) (settledCallShares K r σ S₀ T B)
      (settledCallBankUnits K r σ S₀ T B) t ω = settledCallValue K r σ S₀ T B t ω := by
  simp [portfolioValue, market, settledCallBankUnits, (Real.exp_pos (r * t)).ne']

omit mΩ in
/-- The value held at expiry equals the cashflow of the contract in time-zero bank units. -/
theorem discounted_settledCallValue_terminal (K r σ S₀ : ℝ) (T : ℝ≥0)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Real.exp (-r * T) * settledCallValue K r σ S₀ T B T ω =
      (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
        (scenarioAt (pathAssets S₀ r σ B) ω) := by
  rw [pathPV_europeanCall]
  simp [settledCallValue, scenarioAt]

variable [IsProbabilityMeasure Q]

/-- At every fixed date on the closed horizon, the discounted marked value equals the
initial contract premium plus the continuous delta integral to that date. -/
theorem discounted_settledCallValue_eq (hB : IsPreBrownianReal B Q)
    (hBm : ∀ u, Measurable (B u)) (hBc : ∀ ω, Continuous fun u ↦ B u ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (ht : t ≤ T) :
    (fun ω ↦ Real.exp (-r * t) * settledCallValue K r σ S₀ T B t ω) =ᵐ[Q]
      fun ω ↦ bsCallPrice K r σ S₀ T +
        itoProcessCLM hB T t hBm (deltaHedgeLp hB hBm hBc T K r σ S₀ T) ω := by
  rcases ht.lt_or_eq with ht | rfl
  · filter_upwards [europeanCall_deltaHedge_eq_itoProcessCLM (r := r) hB hBm hBc hT hS hK hσ ht]
      with ω hω
    have hspot : 0 < pathAssets S₀ r σ B () t ω := mul_pos hS (Real.exp_pos _)
    rw [settledCallValue, ite_eq_left ht, hedgeValue, ← bsCallPrice_eq_formula
      hspot hK hσ (sub_pos.2 (NNReal.coe_lt_coe.2 ht)), neg_mul]
    exact hω
  · filter_upwards [europeanCall_payoff_eq_value_add_itoIntegral hB hBm hBc hT hS hK hσ]
      with ω hω
    rw [discounted_settledCallValue_terminal, itoProcessCLM_terminal_eq]
    exact hω

end MathFinLib.Contracts.BlackScholes
