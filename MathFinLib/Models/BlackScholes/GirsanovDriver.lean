/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity

/-!
# The driver of the Black–Scholes Girsanov measure

For `σ ≠ 0` the Girsanov measure `Q*` of the market price of risk `θ = (m − r)/σ` is a pricing
measure of the Black–Scholes market (`isPricingMeasure_constGirsanovMeasure`), and its driver
`W*_u = W_u + θ min(u, H)` (`girsanovDriver`) is a pre-Brownian motion under `Q*`
(`isPreBrownianReal_girsanovDriver`). The driver has the natural filtration of `W`. On `[0, H]` the
deflated asset is pointwise `S₀ exp(σ W*_u − σ²u/2)`; the stock is the risk-neutral stock driven by
`W*` (`pathAssets_eq_girsanovDriver`). The density of `Q*` is the Wald density
`exp(−θ W_H − θ²H/2)`.

That every pricing measure agrees with `Q*` at maturity is
`MathFinLib.Models.BlackScholes.Completeness`.

## Main results

* `BlackScholes.natFiltration_girsanovDriver`: the driver generates the filtration of `W`.
* `BlackScholes.deflated_market_eq_girsanovDriver`: the deflated asset in terms of the driver.
* `BlackScholes.constGirsanovMeasure_eq_withDensity_wald`: the density of `Q*` is
  `exp(−θ W_H − θ²H/2)`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.5

## Tags

Black–Scholes market, risk-neutral measure, Girsanov theorem, Wald density, Brownian motion,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathFinLib ItoIntegralL2

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The driver and `W` generate the same filtration: it is a deterministic shift at each time. -/
lemma natFiltration_girsanovDriver (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ) (H : ℝ≥0) :
    natFiltration (measurable_girsanovDriver hWmeas θ H) = natFiltration hWmeas :=
  natFiltration_add_const hWmeas fun u ↦ θ * (min u H : ℝ≥0)

variable (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

variable {S_0 m r σ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- On `[0, H]` the deflated asset is `S₀ exp(σ W*_u − σ²u/2)`, the discounted geometric Brownian
motion of the driver: the drift `m − r` is `σθ`. -/
lemma deflated_market_eq_girsanovDriver (hσ : σ ≠ 0) {H u : ℝ≥0} (hu : u ≤ H) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).deflated () u ω
      = S_0 * Real.exp (-(σ ^ 2 / 2) * u + σ * girsanovDriver W ((m - r) / σ) H u ω) := by
  rw [deflated_market, girsanovDriver, min_eq_left hu]
  congr 2
  field_simp
  ring

include hW in
/-- **One constant-`θ` Girsanov measure.** `constGirsanovMeasure` is `μ.withDensity` of the Wald
density `exp(−θW_H − ½θ²H)`, the measure of `Btheta_isBrownianOn`. -/
lemma constGirsanovMeasure_eq_withDensity_wald (θ : ℝ) (H : ℝ≥0) :
    constGirsanovMeasure hW hWmeas θ H
      = μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-θ * W H ω - θ ^ 2 * (H : ℝ) / 2)) :=
  withDensity_congr_ae ((ZTpred_const_ae_eq (hW.isFilteredPreBrownian hWmeas) θ H).mono fun _ h ↦
      congrArg ENNReal.ofReal h)

end MathFinLib.Contracts.BlackScholes
