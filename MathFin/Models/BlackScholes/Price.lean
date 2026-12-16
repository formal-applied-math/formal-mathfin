/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.BlackScholes.BlackScholes
public import MathFin.Models.BlackScholes.PutGreeks

/-!
# Canonical Black–Scholes prices

The European call and put are valued by `Contract.value` on the standard normal
sample space with the lognormal terminal asset and deterministic discount. The
discounted payoffs are integrable for all real inputs. Maturity is represented by
`τ.toNNReal`. The zero-maturity and zero-volatility values are obtained directly
from the payoff.

## Main definitions

* `bsCallPrice` and `bsPutPrice`: the canonical values of the European call and put.

## Main results

* `bsCallPrice_eq_formula` and `bsPutPrice_eq_formula`: the closed forms for positive inputs.
* `bsCallPrice_zero_tau` and `bsPutPrice_zero_tau`: the immediate exercise payoffs.
* `bsCallPrice_zero_sigma` and `bsPutPrice_zero_sigma`: the discounted forward payoffs.
* `value_europeanCall_eq_bsCallPrice` and `value_europeanPut_eq_bsPutPrice`: law invariance.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.5.

## Tags

Black–Scholes price, canonical model, law invariance, European options, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Contracts Contracts.BlackScholes
open scoped NNReal

/-- The value of a European call in the canonical Black–Scholes model on `gaussianReal 0 1`.
The contract matures at `τ.toNNReal` and reads the lognormal terminal sample. -/
noncomputable def bsCallPrice (K r σ S τ : ℝ) : ℝ :=
  (europeanCall K τ.toNNReal).value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * τ.toNNReal))
    (assets S r σ τ.toNNReal id)

/-- The value of a European put in the same canonical model as `bsCallPrice`. -/
noncomputable def bsPutPrice (K r σ S τ : ℝ) : ℝ :=
  (europeanPut K τ.toNNReal).value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * τ.toNNReal))
    (assets S r σ τ.toNNReal id)

/-- The discounted cash flow used to define `bsCallPrice` is integrable. -/
theorem integrable_bsCallPrice_pathPV (K r σ S τ : ℝ) :
    Integrable (fun z ↦ (europeanCall K τ.toNNReal).pathPV
      (fun _ ↦ Real.exp (-r * τ.toNNReal)) (scenarioAt (assets S r σ τ.toNNReal id) z))
      (gaussianReal 0 1) := by
  simpa [Contract.pathPV, Contract.cashflows, europeanCall, europeanCallPayoff,
    Payoff.eval, scenarioAt, assets] using
      integrable_bsCall_payoff HasLaw.id S K r σ τ.toNNReal

/-- The discounted cash flow used to define `bsPutPrice` is integrable. -/
theorem integrable_bsPutPrice_pathPV (K r σ S τ : ℝ) :
    Integrable (fun z ↦ (europeanPut K τ.toNNReal).pathPV
      (fun _ ↦ Real.exp (-r * τ.toNNReal)) (scenarioAt (assets S r σ τ.toNNReal id) z))
      (gaussianReal 0 1) := by
  simpa [Contract.pathPV, Contract.cashflows, europeanPut, europeanPutPayoff,
    Payoff.eval, scenarioAt, assets] using
      integrable_bsPut_payoff HasLaw.id S K r σ τ.toNNReal

/-- For positive spot, strike, volatility and maturity, the call's value is the closed form. -/
theorem bsCallPrice_eq_formula {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : bsCallPrice K r σ S τ = bsV K r σ S τ := by
  have h : BSCallHyp (gaussianReal 0 1) S K r σ τ.toNNReal id :=
    ⟨⟨hS, hσ, by simpa using hτ, HasLaw.id⟩, hK⟩
  rw [bsCallPrice, value_europeanCall h]
  simp [bsV, hτ.le, neg_mul]

/-- For positive spot, strike, volatility and maturity, the put's value is the closed form. -/
theorem bsPutPrice_eq_formula {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) : bsPutPrice K r σ S τ = bsP K r σ S τ := by
  have h : BSCallHyp (gaussianReal 0 1) S K r σ τ.toNNReal id :=
    ⟨⟨hS, hσ, by simpa using hτ, HasLaw.id⟩, hK⟩
  rw [bsPutPrice, value_europeanPut h]
  simp [bsP, hτ.le, neg_mul]

/-- A call with zero time remaining is worth its payoff. -/
theorem bsCallPrice_zero_tau (K r σ S : ℝ) : bsCallPrice K r σ S 0 = max (S - K) 0 := by
  simp [bsCallPrice, europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal]

/-- A put with zero time remaining is worth its payoff. -/
theorem bsPutPrice_zero_tau (K r σ S : ℝ) : bsPutPrice K r σ S 0 = max (K - S) 0 := by
  simp [bsPutPrice, europeanPut, europeanPutPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal]

/-- Without volatility the call is worth the discounted payoff at the forward price. -/
theorem bsCallPrice_zero_sigma (K r S : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    bsCallPrice K r 0 S τ = Real.exp (-r * τ) * max (S * Real.exp (r * τ) - K) 0 := by
  simp [bsCallPrice, europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal, hτ]

/-- Without volatility the put is worth the discounted payoff at the forward price. -/
theorem bsPutPrice_zero_sigma (K r S : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    bsPutPrice K r 0 S τ = Real.exp (-r * τ) * max (K - S * Real.exp (r * τ)) 0 := by
  simp [bsPutPrice, europeanPut, europeanPutPayoff, Contract.value_pay, Payoff.eval, scenarioAt,
    assets, bsTerminal, hτ]

private theorem measurable_terminalAssets {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ}
    (hZ : Measurable Z) (r σ S : ℝ) (T : ℝ≥0) (i : Unit) (t : ℝ≥0) :
    Measurable (assets S r σ T Z i t) := by
  unfold assets bsTerminal
  fun_prop

private theorem value_assets_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ} (hZ : Measurable Z) (hQ : Q.map Z = gaussianReal 0 1)
    (c : Contract Unit) (hc : c.FixedDated) (r σ S : ℝ) (T : ℝ≥0) :
    c.value Q (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T Z)
      = c.value (gaussianReal 0 1) (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T id) := by
  refine c.value_eq_of_map_observation_eq hc (fun _ ↦ measurable_const)
    (measurable_terminalAssets hZ r σ S T) (fun _ ↦ measurable_const)
    (measurable_terminalAssets measurable_id r σ S T) ?_
  rw [← hQ, Measure.map_map (c.measurable_observation (fun _ ↦ measurable_const)
    (measurable_terminalAssets measurable_id r σ S T)) hZ]
  rfl

/-- Any measurable sample with the standard normal law gives the canonical call price. -/
theorem value_europeanCall_eq_bsCallPrice {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ} (hZ : Measurable Z) (hQ : Q.map Z = gaussianReal 0 1) (K r σ S : ℝ) (T : ℝ≥0) :
    (europeanCall K T).value Q (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T Z)
      = bsCallPrice K r σ S T := by
  rw [bsCallPrice, Real.toNNReal_coe]
  exact value_assets_eq_gaussianReal hZ hQ _ (by simp [europeanCall, Contract.FixedDated]) r σ S T

/-- Any measurable sample with the standard normal law gives the canonical put price. -/
theorem value_europeanPut_eq_bsPutPrice {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ} (hZ : Measurable Z) (hQ : Q.map Z = gaussianReal 0 1) (K r σ S : ℝ) (T : ℝ≥0) :
    (europeanPut K T).value Q (fun _ _ ↦ Real.exp (-r * T)) (assets S r σ T Z)
      = bsPutPrice K r σ S T := by
  rw [bsPutPrice, Real.toNNReal_coe]
  exact value_assets_eq_gaussianReal hZ hQ _ (by simp [europeanPut, Contract.FixedDated]) r σ S T

end MathFin
