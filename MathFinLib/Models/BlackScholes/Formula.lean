/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Call

/-!
# Black–Scholes closed forms

The European call and put formulas use the normal distribution function at `d₁`
and `d₂`. The pricing module identifies these expressions with the canonical
contract values on the positive-parameter domain.

## Main definitions

* `bsCallFormula` and `bsPutFormula`: the analytic expressions for the European call and put.
* `bsCashDigitalFormula` and `bsAssetDigitalFormula`: the cash and asset digital expressions.

## Main results

* `integral_bsCall_payoff_eq_bsCallFormula`: the call formula as a discounted expectation.
* `bsPutFormula_eq_bsCallFormula`: put–call parity of the formulas.

## References

* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.5.

## Tags

Black–Scholes, call formula, put formula, put–call parity, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real

/-- The Black–Scholes call formula as a function of `(S, τ)` with `τ = T − t`:
`V(S, τ) = S · Φ(d₁) − K · e^{-rτ} · Φ(d₂)`. -/
noncomputable def bsCallFormula (K r σ : ℝ) (S τ : ℝ) : ℝ :=
  S * Phi (bsd1 S K r σ τ) - K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ)

/-- The Black–Scholes call price is the discounted expected call payoff: `bs_call_formula`,
stated for `bsCallFormula`. -/
lemma integral_bsCall_payoff_eq_bsCallFormula {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S_0 K r σ T : ℝ} {Z : Ω → ℝ} (h : BSCallHyp Q S_0 K r σ T Z) :
    ∫ ω, rexp (-r * T) * max (bsTerminal S_0 r σ T (Z ω) - K) 0 ∂Q = bsCallFormula K r σ S_0 T := by
  rw [bs_call_formula h, bsCallFormula, neg_mul]

/-- The Black–Scholes put formula as a function of `(S, τ)`. -/
noncomputable def bsPutFormula (K r σ : ℝ) (S τ : ℝ) : ℝ :=
  K * Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ) - S * Phi (-bsd1 S K r σ τ)

/-- The analytic Black–Scholes expression for a cash-or-nothing digital call. -/
noncomputable def bsCashDigitalFormula (K r σ S τ : ℝ) : ℝ :=
  Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ)

/-- The analytic Black–Scholes expression for an asset-or-nothing digital call. -/
noncomputable def bsAssetDigitalFormula (K r σ S τ : ℝ) : ℝ :=
  S * Phi (bsd1 S K r σ τ)

/-- The put–call parity identity for the closed forms is
`bsPutFormula = bsCallFormula − S + K · e^{-rτ}`. -/
@[pricing =]
lemma bsPutFormula_eq_bsCallFormula (K r σ S τ : ℝ) :
    bsPutFormula K r σ S τ = bsCallFormula K r σ S τ - S + K * Real.exp (-(r * τ)) := by
  unfold bsPutFormula bsCallFormula
  have h_d1 := Phi_add_Phi_neg (bsd1 S K r σ τ)
  have h_d2 := Phi_add_Phi_neg (bsd2 S K r σ τ)
  linear_combination -S * h_d1 + K * Real.exp (-(r * τ)) * h_d2

end MathFinLib
