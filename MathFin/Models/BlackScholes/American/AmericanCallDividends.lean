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

variable (hWmeas : ∀ t, Measurable (W t)) (S₀ m r σ : ℝ)

private theorem price_eq_integral_exerciseValue {g : ℝ≥0 → Payoff Unit}
    (M : Market Unit Ω) (Q : Measure Ω) (t : ℝ≥0) :
    M.price Q (.pay t (g t)) = ∫ ω, M.exerciseValue g t ω ∂Q := by
  simp [Market.price_contract, Contract.value_pay, Market.exerciseValue]

/-- **The value of stopping at the ex-date is the European call at the unshifted strike.** At
`t₁` the dividend has not gone ex, so the exercise family is the plain call payoff, and the
expected deflated exercise value is the market's European call price at maturity `t₁`. -/
theorem expectedExercise_exDate_eq_bsCallFormula
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ H : ℝ≥0} (ht₁H : t₁ ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) t₁ ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      = bsCallFormula K r σ S₀ t₁ := by
  have hex : dividendCallExercise D K r t₁ t₁ = europeanCallPayoff K t₁ := by
    simp [dividendCallExercise]
  rw [← price_eq_integral_exerciseValue (market μ hWmeas S₀ m r σ)
    (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) t₁, hex]
  exact price_europeanCall_eq_bsCallFormula hW hWmeas ht₁H hS₀ hK hσ ht₁

/-- **The value of waiting to the horizon is the European call at the shifted strike.** After
the ex-date the stock has dropped by the dividend grown to `T` at the money-market rate, so the
call on the stock is the call on the market's asset at the strike `K + D · e^{r(T − t₁)}` (the
reading of `Models/BlackScholes/DiscreteDividends.lean`), and the expected deflated exercise
value at the horizon is its market price. -/
theorem expectedExercise_expiry_eq_bsCallFormula
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ < T) (hTH : T ≤ H) (hS₀ : 0 < S₀)
    (hKC : 0 < K + D * Real.exp (r * ((T : ℝ) - t₁))) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) T ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      = bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T := by
  have hopen : dividendCallExercise D K r t₁ T
      = europeanCallPayoff (K + D * Real.exp (r * ((T : ℝ) - t₁))) T := by
    simp [dividendCallExercise, ht₁T]
  rw [← price_eq_integral_exerciseValue (market μ hWmeas S₀ m r σ)
    (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) T, hopen]
  exact price_europeanCall_eq_bsCallFormula hW hWmeas hTH hS₀ hKC hσ hT

end MathFin.Contracts.BlackScholes
