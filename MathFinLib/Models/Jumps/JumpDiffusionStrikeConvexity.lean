/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionDigital
public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Models.BlackScholes.StrikeConvexity

/-!
# The jump-diffusion call price is strictly convex in the strike

The call price is convex in the strike under any law (`convexOn_integral_call`), and strictly
convex wherever the law charges every interval of strikes (`strictConvexOn_integral_call`), since a
butterfly spread pays a positive amount when the price ends strictly between its outer strikes.

With a Gaussian part (`σ ≠ 0`, `τ > 0`) the log-return density of a jump-diffusion is positive
(`jumpDiffusionDensity_pos`), so for a spot `S > 0` the price `Seʸ` charges every interval of
positive strikes (`jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero`), whatever the jump law.

* `convexOn_jumpDiffusionCallPrice_strike`: the call price is convex in the strike, for every
  jump-diffusion with a finite forward, `σ = 0` included.
* `strictConvexOn_jumpDiffusionCallPrice_strike`: with a Gaussian part and `S > 0` it is strictly
  convex on `(0, ∞)`, for any jump law: every butterfly spread with distinct positive strikes has
  a positive price.
* `strictConvexOn_bsCallFormula_K`: so is the Black–Scholes call price, the jump-diffusion call
price
  without jumps (`jumpDiffusionCallPrice_zero`).
* `mertonCallFormula_strictConvexOn_strike`: so is Merton's series, the jump-diffusion call price
  with Gaussian log-jumps (`jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula`), at every
  expected jump count.

With `σ = 0` the call price is convex but has a kink at the strike `Se^{bτ}`
(`not_differentiableAt_jumpDiffusionCallPrice_strike`). No strike derivative is taken here; the
spot-side counterparts `strictConvexOn_bsCallFormula_S` and `mertonCallFormula_strictConvexOn_spot`
come
from the second spot derivative.

## Main results

* `convexOn_jumpDiffusionCallPrice_strike`: the jump-diffusion call price is convex in the strike,
  for any drift, any `σ` (`σ = 0` included), any jump law and a finite forward.
* `strictConvexOn_jumpDiffusionCallPrice_strike`: for `σ ≠ 0`, `τ > 0`, `S > 0` and a finite
  forward, it is strictly convex on `(0, ∞)` for any jump law.
* `strictConvexOn_bsCallFormula_K`: the Black–Scholes call price is strictly convex in the strike on
  `(0, ∞)`, for `S, σ, τ > 0`.
* `mertonCallFormula_strictConvexOn_strike`: Merton's call series is strictly convex in the strike
  on `(0, ∞)`, for `S, σ, T > 0`, `k > −1` and every expected jump count `Λ`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

strict convexity in strike, butterfly spread, call price convexity, jump-diffusion, no-arbitrage,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace MathFinLib

/-- **The jump-diffusion call price is convex in the strike.** For any drift, any `σ` (`σ = 0`
included), any jump law and a finite forward, `k ↦ C(S, k, τ)` is convex: it is the discount factor
times the call transform of the law of the price `Seʸ`
(`jumpDiffusionCallPrice_eq_mul_callTransform`), convex under any law
(`convexOn_integral_call`). -/
theorem convexOn_jumpDiffusionCallPrice_strike (S r b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (τ : ℝ≥0)
    (hY : Integrable rexp (jumpDiffusionIncrementLaw b σ Λ ν τ)) :
    ConvexOn ℝ univ fun k ↦ jumpDiffusionCallPrice S k r b σ Λ ν τ :=
  have hmeas : AEMeasurable (fun y : ℝ ↦ S * rexp y) (jumpDiffusionIncrementLaw b σ Λ ν τ) :=
    by fun_prop
  ((convexOn_integral_call (hY.const_mul S)).smul (Real.exp_pos (-r * τ)).le).congr fun k _ ↦ by
    simpa only [smul_eq_mul, callTransform_map hmeas] using
      (jumpDiffusionCallPrice_eq_mul_callTransform S k r b σ Λ ν τ).symm

/-- **With a Gaussian part the call price is strictly convex in the strike.** For `σ ≠ 0`, `τ > 0`,
a spot `S > 0` and a finite forward, `k ↦ C(S, k, τ)` is strictly convex on `(0, ∞)`, for any jump
law: every butterfly spread with distinct positive strikes has a positive price. The price `Seʸ`
charges every interval of positive strikes (`jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero`), so
its undiscounted call price is strictly convex there (`strictConvexOn_integral_call`), and the
discount factor is positive (`StrictConvexOn.smul`). -/
theorem strictConvexOn_jumpDiffusionCallPrice_strike {S r b σ : ℝ} (hS : 0 < S) (hσ : σ ≠ 0)
    {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] {τ : ℝ≥0}
    (hY : Integrable rexp (jumpDiffusionIncrementLaw b σ Λ ν τ)) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Ioi 0) fun k ↦ jumpDiffusionCallPrice S k r b σ Λ ν τ := by
  have hmeas : AEMeasurable (fun y : ℝ ↦ S * rexp y) (jumpDiffusionIncrementLaw b σ Λ ν τ) :=
    by fun_prop
  exact ((strictConvexOn_integral_call (hY.const_mul S) (convex_Ioi 0) fun _ hk₁ _ _ hk ↦
      jumpDiffusionIncrementLaw_price_mem_Ioo_ne_zero b hσ Λ ν hτ hS (mem_Ioi.1 hk₁).le hk).smul
    (Real.exp_pos (-r * τ))).congr fun k _ ↦ by
    simpa only [smul_eq_mul, callTransform_map hmeas] using
      (jumpDiffusionCallPrice_eq_mul_callTransform S k r b σ Λ ν τ).symm

/-- **The Black–Scholes call price is strictly convex in the strike** on `(0, ∞)`, for `S, σ > 0`
and `τ > 0`: it is the jump-diffusion call price without jumps at the drift `r − σ²/2`
(`jumpDiffusionCallPrice_zero`). Its convexity is `convexOn_bsCallFormula_K`. -/
theorem strictConvexOn_bsCallFormula_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Ioi 0) fun K ↦ bsCallFormula K r σ S τ := by
  lift τ to ℝ≥0 using hτ.le
  replace hτ : 0 < τ := NNReal.coe_pos.1 hτ
  exact (strictConvexOn_jumpDiffusionCallPrice_strike (r := r) hS hσ.ne'
    (integrable_exp_jumpDiffusionIncrementLaw_zero (r - σ ^ 2 / 2) σ (Measure.dirac 0) τ)
    hτ).congr fun K hK ↦ jumpDiffusionCallPrice_zero hS (mem_Ioi.1 hK) hσ (Measure.dirac 0) hτ

/-- With positive spot, volatility and maturity, the canonical Black–Scholes call price
is strictly convex in the positive strike, by the zero-jump special case. -/
theorem strictConvexOn_bsCallPrice_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Ioi 0) fun K ↦ bsCallPrice K r σ S τ :=
  (strictConvexOn_bsCallFormula_K hS hσ hτ).congr
    (fun _ hK ↦ (bsCallPrice_eq_formula hS hK hσ hτ).symm)

/-- **Merton's call series is strictly convex in the strike** on `(0, ∞)`, for `S, σ, T > 0` and
`k > −1`, at every expected jump count `Λ`: it is the jump-diffusion call price over `T` with
Gaussian log-jumps `N(log(1 + k) − δ²/2, δ²)`, the jump rate `Λ/T` and the compensated drift
(`jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula`). The spot-side statement is
`mertonCallFormula_strictConvexOn_spot`. -/
theorem mertonCallFormula_strictConvexOn_strike {S r σ T k δ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    (hT : 0 < T) (hk : -1 < k) (Λ : ℝ≥0) :
    StrictConvexOn ℝ (Ioi 0) fun K ↦ mertonCallFormula S K r σ T k δ Λ := by
  lift T to ℝ≥0 using hT.le
  replace hT : 0 < T := NNReal.coe_pos.1 hT
  refine (strictConvexOn_jumpDiffusionCallPrice_strike (r := r)
    (b := r - σ ^ 2 / 2 - (Λ / T : ℝ≥0) * k) hS hσ.ne'
    (integrable_exp_jumpDiffusionIncrementLaw _ σ (Λ / T)
      (integrable_exp_gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) T) hT).congr
    fun K hK ↦ ?_
  dsimp only
  rw [jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula hS (mem_Ioi.1 hK) hσ hk rfl hT,
    div_mul_cancel₀ Λ hT.ne']

end MathFinLib
