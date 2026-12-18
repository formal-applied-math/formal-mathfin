/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.Market
public import MathFin.Pricing.AmericanPrice

/-!
# The American call with a cash dividend: the ex-date threshold and Black's bound

TODO: module docstring (written after the statements stabilize).

## Main definitions

## Main results

## References

## Tags
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathFin.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- The exercise right of an American call with strike `K` on a stock paying one cash dividend
`D` at its ex-date `t₁`: at each exercise time `t` the payoff is the call on the stock read on
the market's asset. Up to the ex-date (`t ≤ t₁`) exercising buys the cum-dividend stock, so the
strike is unshifted; after the ex-date (`t > t₁`) the stock has dropped by the dividend grown to
`t` at the money-market rate `r`, which raises the strike by that amount — the reading of
`Models/BlackScholes/DiscreteDividends.lean`, whose market asset is the cum-dividend wealth with
the dividends retained and reinvested. -/
noncomputable def dividendCallExercise (D K r : ℝ) (t₁ t : ℝ≥0) : Payoff Unit :=
  europeanCallPayoff (K + if t₁ < t then D * Real.exp (r * ((t : ℝ) - t₁)) else 0) t

variable (μ hWmeas : ∀ t, Measurable (W t)) (S₀ m r σ : ℝ)

private theorem price_eq_integral_exerciseValue {g : ℝ≥0 → Payoff Unit}
    (M : Market Unit Ω) (Q : Measure Ω) (t : ℝ≥0) :
    M.price Q (.pay t (g t)) = ∫ ω, M.exerciseValue g t ω ∂Q := by
  simp [Market.price_contract, Contract.value_pay, Market.exerciseValue]

end MathFin.Contracts.BlackScholes
