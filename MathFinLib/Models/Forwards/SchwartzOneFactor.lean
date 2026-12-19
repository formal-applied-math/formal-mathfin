/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.Vasicek
public import MathFinLib.Models.Rates.VasicekSDEGaussian
public import MathFinLib.Models.Forwards.SchwartzSmith

/-!
# Schwartz one-factor commodity futures

In the Schwartz (1997) one-factor model the log spot price of a commodity is
mean-reverting under the pricing measure:

  `d ln S_t = κ(θ − ln S_t) dt + σ dB_t`.

This is the Ornstein–Uhlenbeck dynamics of the Vasicek short rate, so, carrying
`ln S_T` in its Wiener representation (the SDE bridge is cited, not proven — see
`schwartzFuturesPrice_eq_integral`), it has the Gaussian law `N(m_T, v_T)` with
`m_T = vasicekSDEMean` and `v_T = vasicekSDEVariance` (`vasicekShortRate_hasLaw_gaussian`),
for `κ > 0`. The futures
price is `F(0,T) = E[S_T] = E[e^{ln S_T}]`, the Gaussian moment-generating
function at `1`:

  `F(0,T) = exp(m_T + v_T / 2)`.

The one-date market is the zero-rate Schwartz–Smith market with constant equilibrium
level `θ`, initial deviation `x₀ - θ` and no stochastic equilibrium factor. Its price of
spot delivery is `schwartzFuturesPrice`. Under a probability measure carrying a Brownian
motion, `schwartzFuturesPrice_eq_integral` identifies this price with the expected spot
in the one-factor Wiener representation.

As `T → ∞` (for `κ > 0`) the closed form flattens to `exp(θ + σ² / (4κ))`, independent of
the current spot.

This formalizes only the constant-parameter Schwartz (1997) model; Hull's
time-dependent level `q(t)` (the Hull–White-form drift calibrated to the
quoted futures curve) is out of scope.

## Main definitions

* `schwartzFuturesPrice`: the zero-rate price of spot delivery at `T`, through
  `schwartzSmithFuturesPrice` with a constant equilibrium level.

## Main results

* `schwartzFuturesPrice_eq_formula`: the closed form `exp(m_T + v_T / 2)` for `T ≥ 0` and `κ > 0`.
* `schwartzFuturesPrice_eq_integral` — the price equals `E[S_T]` for the log spot in its
  Wiener representation (the SDE bridge is cited, not proven).
* `tendsto_schwartzFuturesPrice_atTop` — for `κ > 0`, the long-maturity flattening limit
  `exp(θ + σ²/(4κ))`.

## References

* [E. S. Schwartz, *The Stochastic Behavior of Commodity Prices: Implications for Valuation
  and Hedging*][Schwartz1997], §I.A, equations (4)–(7).
* [E. S. Schwartz and J. E. Smith, *Short-Term Variations and Long-Term Dynamics in Commodity
  Prices*][SchwartzSmith2000], §3.1, equations (8)–(9).
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull] (the time-dependent `q(t)`
  extension).

## Tags

Schwartz model, commodity futures, mean-reverting spot, Ornstein-Uhlenbeck, convenience yield,
futures curve, MSC 91G20, MSC 60J60, JEL Q02
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal
open WienerIntegralL2

/-- The zero-rate value of spot delivery with initial log spot `x₀` and constant
equilibrium level `θ`. The maturity is `T.toNNReal`. -/
noncomputable def schwartzFuturesPrice (x₀ θ κ σ T : ℝ) : ℝ :=
  schwartzSmithFuturesPrice κ σ 0 (x₀ - θ) θ 0 0 T.toNNReal

/-- A constant equilibrium level reduces the Schwartz–Smith spot mean to the
one-factor Gaussian exponential moment. -/
theorem schwartzFuturesPrice_eq_formula (x₀ θ σ : ℝ) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) :
    schwartzFuturesPrice x₀ θ κ σ T =
      Real.exp (vasicekSDEMean x₀ θ κ T + vasicekSDEVariance σ κ T / 2) := by
  rw [schwartzFuturesPrice, schwartzSmithFuturesPrice_eq_spotMean _ _ _ _ _ _ _ hκ (by norm_num)]
  simp only [schwartzSmithSpotMean, schwartzSmithTotalVariance, Real.coe_toNNReal _ hT,
    zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, vasicekSDEMean]
  congr 1
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **Schwartz futures price = expected terminal spot.** With the log spot
carried in its Wiener representation `ln S_T = m_T + σ ∫₀ᵀ e^{−κ(T−s)} dB_s`
(the OU solution representation of `vasicekShortRate_hasLaw_gaussian` — the
modelling bridge from the SDE is cited, not proven here) and `κ > 0`, `E[S_T] =
schwartzFuturesPrice`, the expectation taken under the given probability measure `μ`. -/
theorem schwartzFuturesPrice_eq_integral (hB : IsPreBrownianReal B μ)
    (x₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (T : ℝ≥0) :
    ∫ ω, Real.exp (vasicekSDEMean x₀ θ κ (T : ℝ)
        + σ * (wienerIntegralLp B hB T (vasicekKernelLp κ hκ.le T) ω)) ∂μ
      = schwartzFuturesPrice x₀ θ κ σ T := by
  have h := integral_exp_mul_of_hasLaw_gaussianReal
    (vasicekShortRate_hasLaw_gaussian hB x₀ θ σ hκ T) 1
  simp only [one_mul, mul_one, one_pow] at h
  rw [h, schwartzFuturesPrice_eq_formula x₀ θ σ hκ T.coe_nonneg,
    Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ hκ T.coe_nonneg)]

/-- **Long-maturity flattening**: as `T → ∞` the Schwartz futures price tends
to `exp(θ + σ² / (4κ))`, independent of the initial spot. -/
theorem tendsto_schwartzFuturesPrice_atTop (x₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (schwartzFuturesPrice x₀ θ κ σ) atTop
      (𝓝 (Real.exp (θ + σ ^ 2 / (4 * κ)))) := by
  have hm : Tendsto (fun t ↦ vasicekSDEMean x₀ θ κ t) atTop (𝓝 θ) :=
    (vasicekDeterministic_tendsto_mean x₀ θ κ hκ).congr fun t ↦
      (vasicekSDEMean_eq_deterministic x₀ θ κ t).symm
  have hv := tendsto_vasicekSDEVariance_atTop σ hκ
  have hlim : θ + σ ^ 2 / (2 * κ) / 2 = θ + σ ^ 2 / (4 * κ) := by ring
  rw [← hlim]
  refine (Real.continuous_exp.tendsto _ |>.comp (hm.add (hv.div_const 2))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (schwartzFuturesPrice_eq_formula x₀ θ σ hκ ht).symm

end MathFinLib
