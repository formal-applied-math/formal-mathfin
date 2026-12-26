/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.LocalVol.CallTimeValue
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice

/-!
# The time value of a Black–Scholes call is half the mean local time at the strike

`Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime` asks for a unit numéraire,
a continuous asset, a pricing measure and a complete filtration. The Black–Scholes market of the
completed Wiener space with the usual filtration and rate zero,
`brownianUsualTotalReturnMarket S 0 σ`, has all of these.

## Main results

* `brownianUsualMarket_price_europeanCall_sub_eq_integral_localTime`: in this market the call price
  less the intrinsic value `(S - K)⁺` is half the mean local time of the stock at the strike.

## References

* [P. Carr and R. Jarrow, *The stop-loss start-gain paradox and option valuation: a new
  decomposition into intrinsic and time value*][CarrJarrow1990]

## Tags

call option, time value, local time, Black–Scholes, usual conditions, MSC 91G20, MSC 60J55,
JEL G13
-/

@[expose] public section

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory MathFinLib.BlackScholes.AmericanPut.Stopping
open scoped NNReal MathFinLib.BlackScholes.AmericanPut.Stopping.TotalReturnMarket

/-- **The time value of a call in the Black–Scholes market.** In the market of the completed Wiener
space with the usual filtration and rate zero, the Wiener measure is a pricing measure, the stock
frozen at `T` has a local time `L`, and the price of the call with strike `K` and maturity `T`,
less the intrinsic value `(S - K)⁺`, is half the mean of `L^K_T`. -/
theorem brownianUsualMarket_price_europeanCall_sub_eq_integral_localTime (S σ K : ℝ) (T : ℝ≥0) :
    let M := brownianUsualTotalReturnMarket S 0 σ
    M.IsPricingMeasure T M.P ∧ ∃ L, IsLocalTime M.𝓕 M.P (fun t ↦ M.asset () (min t T)) L ∧
      Integrable (L K T) M.P ∧
      M.price M.P (europeanCall K T) - max (S - K) 0 = (∫ ω, L K T ω ∂M.P) / 2 := by
  intro M
  have : M.𝓕.IsComplete M.P := brownianUsualFiltration_isComplete
  have hQ : M.IsPricingMeasure T M.P := (brownianUsualAmericanPut_market 0 0 0 σ S T).1
  have hN : M.IsMoneyMarket 0 := isMoneyMarket_brownianUsualTotalReturnMarket S 0 σ
  have hSc (ω : ℝ≥0 → ℝ) : Continuous (M.asset () · ω) := by
    change Continuous fun t : ℝ≥0 ↦ gbmValue S 0 σ t (brownian t ω)
    have := continuous_brownian ω
    unfold gbmValue
    fun_prop
  obtain ⟨L, hL⟩ := hQ.exists_isLocalTime hN hSc
  obtain ⟨hi, he⟩ := hQ.price_europeanCall_sub_eq_integral_localTime hN hSc hL K
  have := hQ.isProb
  have h0 : ∫ ω, max (M.asset () 0 ω - K) 0 ∂M.P = max (S - K) 0 := by
    have hz : ∀ᵐ ω ∂M.P, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
    rw [integral_congr_ae (g := fun _ ↦ max (S - K) 0) (hz.mono fun ω hω ↦ ?_), integral_const,
      probReal_univ, one_smul]
    change max (gbmValue S 0 σ ((0 : ℝ≥0) : ℝ) (brownian 0 ω) - K) 0 = max (S - K) 0
    simp [gbmValue, hω]
  rw [h0] at he
  exact ⟨hQ, L, hL, hi, he⟩

end MathFinLib.Contracts.BlackScholes
