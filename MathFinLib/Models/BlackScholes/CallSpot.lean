/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.PriceGreeks
public import MathFinLib.Models.BlackScholes.SpotConvexity

/-!
# The Black–Scholes call as a market price

A call maturing at date zero is worth its immediate payoff. At positive
maturity within the Girsanov horizon, the price and its spot derivatives
are obtained from the closed form on positive spots. Strict convexity and the tangent
bound apply to the market price.

## Main results

* `Contracts.BlackScholes.price_europeanCall_zero`: immediate exercise value at expiry.
* `hasDerivAt_marketPrice_S` and `hasDerivAt_deriv_marketPrice_S`: delta and gamma.
* `strictConvexOn_marketPrice_S` and `marketPrice_spot_tangent_lt`: strict spot
  convexity and the strict supporting tangent.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

Black–Scholes market, European call, delta, gamma, price convexity, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace MathFinLib

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
  {m r σ K S : ℝ} {T H : ℝ≥0}

include hW in
/-- A call expiring at date zero pays its immediate exercise value. -/
theorem Contracts.BlackScholes.price_europeanCall_zero {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : Q ≪ μ) :
    (market μ hWmeas S m r σ).price Q (europeanCall K 0) = max (S - K) 0 := by
  rw [Market.price_europeanCall_of_numeraire_exp
    (show (market μ hWmeas S m r σ).IsMoneyMarket r from ⟨fun _ _ ↦ rfl⟩)]
  have hs : ∀ᵐ ω ∂Q, (market μ hWmeas S m r σ).asset () 0 ω = S :=
    ae_asset_zero_eq hW hWmeas hQ
  rw [integral_congr_ae (hs.mono fun _ hω ↦ by rw [hω]), integral_const]
  simp

open Contracts Contracts.BlackScholes

variable [IsProbabilityMeasure μ]

private theorem marketPrice_eqOn_bsCallFormula (hTH : T ≤ H) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) :
    Set.EqOn (fun s ↦ (market μ hWmeas s m r σ).price
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T))
      (fun s ↦ bsCallFormula K r σ s T) (Set.Ioi 0) :=
  fun _ hs ↦ price_europeanCall_eq_bsCallFormula hW hWmeas hTH hs hK hσ hT

/-- The spot derivative of the Black–Scholes market call price is its delta. -/
theorem hasDerivAt_marketPrice_S (hTH : T ≤ H) (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) :
    HasDerivAt (fun s ↦ (market μ hWmeas s m r σ).price
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T))
      (Phi (bsd1 S K r σ T)) S := by
  simpa only [price_europeanCall_eq_bsCallPrice hW hWmeas hTH hσ.ne' hT] using
    hasDerivAt_bsCallPrice_S (r := r) hK hσ hS hT

/-- The second spot derivative of the market call price is its gamma. -/
theorem hasDerivAt_deriv_marketPrice_S (hTH : T ≤ H) (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) :
    HasDerivAt (deriv fun s ↦ (market μ hWmeas s m r σ).price
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T))
      (bsGamma K r S T σ) S := by
  simpa only [price_europeanCall_eq_bsCallPrice hW hWmeas hTH hσ.ne' hT] using
    hasDerivAt_deriv_bsCallPrice_S (r := r) hK hσ hS hT

/-- The Black–Scholes market call price is strictly convex on positive spots. -/
theorem strictConvexOn_marketPrice_S (hTH : T ≤ H) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun s ↦ (market μ hWmeas s m r σ).price
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (europeanCall K T)) :=
  (strictConvexOn_bsCallFormula_S hK hσ hT).congr
    (marketPrice_eqOn_bsCallFormula (m := m) (r := r) hW hWmeas hTH hK hσ hT).symm

/-- The market call price lies strictly above its delta tangent at other positive spots. -/
theorem marketPrice_spot_tangent_lt (hTH : T ≤ H) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ))
    {s : ℝ} (hS : 0 < S) (hs : 0 < s) (hne : s ≠ S) :
    (market μ hWmeas S m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanCall K T) + Phi (bsd1 S K r σ T) * (s - S) <
      (market μ hWmeas s m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (europeanCall K T) := by
  have eqOn := marketPrice_eqOn_bsCallFormula (m := m) (r := r) hW hWmeas hTH hK hσ hT
  simpa only [← eqOn hS, ← eqOn hs] using bsCallFormula_spot_tangent_lt (r := r) hK hσ hT hS hs hne

end MathFinLib
