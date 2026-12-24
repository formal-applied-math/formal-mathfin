/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionStrikeConvexity
public import MathFinLib.Models.Jumps.Market

/-!
# European contract values in Merton's lognormal-jump model

Merton's call, put and cash digital are the values of their European contracts in the
one-date jump-diffusion market with compensated drift. The model takes an expected jump count
`Λ` over the horizon, in the same units as the closed-form series. At positive maturity the
intensity is `Λ / T`. Nonpositive maturities use immediate settlement.

## Main definitions

* `mertonMarket`: the one-date market with the Gaussian log-jump law.
* `mertonCallPrice`, `mertonPutPrice`, `mertonDigitalPrice`: values under its reference law.

## Main results

* `isPricingMeasure_mertonMarket`: the compensated reference law prices the market for `k > -1`.
* `mertonCallPrice_eq_formula`, `mertonPutPrice_eq_formula`, `mertonDigitalPrice_eq_formula`:
  the series at positive spot, strike, diffusion volatility and maturity.
* `mertonCallPrice_sub_putPrice`: put–call parity; `bsCallPrice_le_mertonCallPrice`: the
  matched Black–Scholes call value is at most the Merton call value.
* `hasDerivAt_mertonCallPrice_spot`, `hasDerivAt_deriv_mertonCallPrice_spot`,
  `hasDerivAt_mertonCallPrice_sigma`: delta, gamma and vega of the value.
* `hasDerivAt_mertonCallPrice_strike`, `hasDerivAt_deriv_mertonCallPrice_strike`: the first
  strike derivative is minus the digital value and the second is the discounted terminal
  density.
* `mertonCallPrice_strictMonoOn_spot`, `mertonCallPrice_strictConvexOn_spot`,
  `mertonCallPrice_strictMonoOn_sigma`, `mertonCallPrice_strictConvexOn_strike`: monotonicity
  and strict convexity.

## References

* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976],
  §5, equation (18) for the call series.
* [Breeden and Litzenberger, *Prices of state-contingent claims implicit in option
  prices*][BreedenLitzenberger1978], for the strike derivatives.

## Tags

Merton jump diffusion, compensated drift, lognormal jumps, European options, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Set Contracts
open scoped NNReal Topology

/-- The mean of the proportional jump is `k` when `k > -1`, and the log-jump
has standard deviation `|δ|`. -/
noncomputable def mertonLogJumpLaw (k δ : ℝ) : Measure ℝ :=
  gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal

instance (k δ : ℝ) : IsProbabilityMeasure (mertonLogJumpLaw k δ) :=
  inferInstanceAs (IsProbabilityMeasure
    (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal))

/-- The one-date Merton market with an expected count `Λ` over `T`. The expiry uses the
nonnegative date `T.toNNReal`, and the drift compensates the jumps of mean proportional size
`k`. -/
noncomputable def mertonMarket (S r σ T k δ : ℝ) (Λ : ℝ≥0) : Market Unit ℝ :=
  let intensity := Λ / T.toNNReal
  JumpDiffusion.market (r - σ ^ 2 / 2 - intensity * k) σ intensity (mertonLogJumpLaw k δ) S r
    T.toNNReal

/-- The compensated lognormal-jump reference law is a pricing measure of the one-date market. -/
theorem isPricingMeasure_mertonMarket (S r σ T : ℝ) {k : ℝ} (hk : -1 < k) (δ : ℝ) (Λ : ℝ≥0) :
    (mertonMarket S r σ T k δ Λ).IsPricingMeasure T.toNNReal (mertonMarket S r σ T k δ Λ).P :=
  JumpDiffusion.isPricingMeasure_market_self_of_compensated (integrable_exp_gaussianReal _ _)
    (mertonJump_compensated hk δ rfl)

/-- The European call in the canonical Merton market. -/
noncomputable def mertonCallPrice (S K r σ T k δ : ℝ) (Λ : ℝ≥0) : ℝ :=
  let M := mertonMarket S r σ T k δ Λ
  M.price M.P (europeanCall K T.toNNReal)

/-- The European put in the canonical Merton market. -/
noncomputable def mertonPutPrice (S K r σ T k δ : ℝ) (Λ : ℝ≥0) : ℝ :=
  let M := mertonMarket S r σ T k δ Λ
  M.price M.P (europeanPut K T.toNNReal)

/-- The cash digital call in the canonical Merton market. -/
noncomputable def mertonDigitalPrice (S K r σ T k δ : ℝ) (Λ : ℝ≥0) : ℝ :=
  let M := mertonMarket S r σ T k δ Λ
  M.price M.P (digitalCall K T.toNNReal)

/-- At positive maturity the call value equals Merton's Poisson mixture. -/
theorem mertonCallPrice_eq_formula {S K r σ T k δ : ℝ} {Λ : ℝ≥0} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (hk : -1 < k) :
    mertonCallPrice S K r σ T k δ Λ = mertonCallFormula S K r σ T k δ Λ := by
  have hτ : 0 < T.toNNReal := by simpa using hT
  have h := jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula (r := r) (δ := δ)
    (Λ := Λ / T.toNNReal) hS hK hσ hk rfl hτ
  simpa only [jumpDiffusionCallPrice, mertonCallPrice, mertonMarket, mertonLogJumpLaw,
    Real.coe_toNNReal _ hT.le, div_mul_cancel₀ _ hτ.ne'] using h

/-- At positive maturity the put value equals Merton's Poisson mixture. -/
theorem mertonPutPrice_eq_formula {S K r σ T k δ : ℝ} {Λ : ℝ≥0} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (hk : -1 < k) :
    mertonPutPrice S K r σ T k δ Λ = mertonPutFormula S K r σ T k δ Λ := by
  have hτ : 0 < T.toNNReal := by simpa using hT
  have h := jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula (r := r) (δ := δ)
    (Λ := Λ / T.toNNReal) hS hK hσ hk rfl hτ
  simpa only [jumpDiffusionPutPrice, mertonPutPrice, mertonMarket, mertonLogJumpLaw,
    Real.coe_toNNReal _ hT.le, div_mul_cancel₀ _ hτ.ne'] using h

/-- At positive maturity the digital value equals the Poisson mixture of digitals. -/
theorem mertonDigitalPrice_eq_formula {S K r σ T k δ : ℝ} {Λ : ℝ≥0} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (hk : -1 < k) :
    mertonDigitalPrice S K r σ T k δ Λ = mertonDigitalFormula S K r σ T k δ Λ := by
  have hτ : 0 < T.toNNReal := by simpa using hT
  have h := jumpDiffusionDigitalPrice_gaussian_eq_mertonDigitalFormula (r := r) (δ := δ)
    (Λ := Λ / T.toNNReal) hS hK hσ hk rfl hτ
  simpa only [jumpDiffusionDigitalPrice, mertonDigitalPrice, mertonMarket, mertonLogJumpLaw,
    Real.coe_toNNReal _ hT.le, div_mul_cancel₀ _ hτ.ne'] using h

section PriceProperties

variable {S K r σ T k δ : ℝ} {Λ : ℝ≥0}

/-- The Merton market's call and put values satisfy put–call parity. -/
theorem mertonCallPrice_sub_putPrice (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (hk : -1 < k) :
    mertonCallPrice S K r σ T k δ Λ - mertonPutPrice S K r σ T k δ Λ =
      S - K * Real.exp (-(r * T)) := by
  rw [mertonCallPrice_eq_formula hS hK hσ hT hk, mertonPutPrice_eq_formula hS hK hσ hT hk]
  simpa only [neg_mul] using merton_put_call_parity (r := r) δ Λ hS hK hσ hT hk

/-- The matched Black–Scholes call value is bounded above by the Merton call value. -/
theorem bsCallPrice_le_mertonCallPrice (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (hk : -1 < k) :
    bsCallPrice K r σ S T ≤ mertonCallPrice S K r σ T k δ Λ := by
  rw [bsCallPrice_eq_formula hS hK hσ hT, mertonCallPrice_eq_formula hS hK hσ hT hk]
  exact bsCallFormula_le_mertonCallFormula δ Λ hS hK hσ hT hk

/-- The delta series differentiates the Merton call value in spot. -/
theorem hasDerivAt_mertonCallPrice_spot (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) (hS : 0 < S) :
    HasDerivAt (fun s ↦ mertonCallPrice s K r σ T k δ Λ) (mertonDelta S K r σ T k δ Λ) S :=
  (hasDerivAt_mertonCallFormula_spot hK hσ hT hk hS).congr_of_eventuallyEq <|
    (eventually_gt_nhds hS).mono fun _ hs ↦ mertonCallPrice_eq_formula hs hK hσ hT hk

/-- The gamma series is the second spot derivative of the Merton call value. -/
theorem hasDerivAt_deriv_mertonCallPrice_spot (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (hk : -1 < k) (hS : 0 < S) :
    HasDerivAt (deriv fun s ↦ mertonCallPrice s K r σ T k δ Λ) (mertonGamma S K r σ T k δ Λ) S :=
  hasDerivAt_deriv_of_eventually
    ((eventually_gt_nhds hS).mono fun _ hs ↦ hasDerivAt_mertonCallPrice_spot hK hσ hT hk hs)
    (hasDerivAt_mertonDelta hK hσ hT hk hS)

/-- The vega series differentiates the Merton call value in diffusion volatility with jump
parameters fixed. -/
theorem hasDerivAt_mertonCallPrice_sigma (hS : 0 < S) (hK : 0 < K) (hT : 0 < T)
    (hk : -1 < k) (hσ : 0 < σ) :
    HasDerivAt (fun s ↦ mertonCallPrice S K r s T k δ Λ) (mertonVega S K r σ T k δ Λ) σ :=
  (hasDerivAt_mertonCallFormula_sigma hS hK hT hk hσ).congr_of_eventuallyEq <|
    (eventually_gt_nhds hσ).mono fun _ hs ↦ mertonCallPrice_eq_formula hS hK hs hT hk

/-- The strike derivative of the call value is minus the cash digital value. -/
theorem hasDerivAt_mertonCallPrice_strike (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) (hK : 0 < K) :
    HasDerivAt (fun x ↦ mertonCallPrice S x r σ T k δ Λ)
      (-mertonDigitalPrice S K r σ T k δ Λ) K := by
  rw [mertonDigitalPrice_eq_formula hS hK hσ hT hk]
  exact (hasDerivAt_mertonCallFormula_strike hS hσ hT hk hK).congr_of_eventuallyEq <|
    (eventually_gt_nhds hK).mono fun _ hx ↦ mertonCallPrice_eq_formula hS hx hσ hT hk

/-- The digital value's strike derivative is minus the discounted terminal density. -/
theorem hasDerivAt_mertonDigitalPrice_strike (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) (hK : 0 < K) :
    HasDerivAt (fun x ↦ mertonDigitalPrice S x r σ T k δ Λ)
      (-(Real.exp (-(r * T)) * mertonTerminalPDF S r σ T k δ Λ K)) K :=
  (hasDerivAt_mertonDigitalFormula_strike hS hσ hT hk hK).congr_of_eventuallyEq <|
    (eventually_gt_nhds hK).mono fun _ hx ↦ mertonDigitalPrice_eq_formula hS hx hσ hT hk

/-- The call value's second strike derivative is the discounted terminal density. -/
theorem hasDerivAt_deriv_mertonCallPrice_strike (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) (hK : 0 < K) :
    HasDerivAt (deriv fun x ↦ mertonCallPrice S x r σ T k δ Λ)
      (Real.exp (-(r * T)) * mertonTerminalPDF S r σ T k δ Λ K) K :=
  hasDerivAt_deriv_of_eventually
    ((eventually_gt_nhds hK).mono fun _ hx ↦ hasDerivAt_mertonCallPrice_strike hS hσ hT hk hx)
    ((hasDerivAt_mertonDigitalPrice_strike hS hσ hT hk hK).fun_neg.congr_deriv (neg_neg _))

/-- The Merton call value increases strictly on the positive spot axis. -/
theorem mertonCallPrice_strictMonoOn_spot (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) : StrictMonoOn (fun s ↦ mertonCallPrice s K r σ T k δ Λ) (Ioi 0) := by
  intro x hx y hy hxy
  change mertonCallPrice x K r σ T k δ Λ < mertonCallPrice y K r σ T k δ Λ
  rw [mertonCallPrice_eq_formula hx hK hσ hT hk, mertonCallPrice_eq_formula hy hK hσ hT hk]
  exact mertonCallFormula_strictMonoOn_spot hK hσ hT hk hx hy hxy

/-- The Merton call value is strictly convex on the positive spot axis. -/
theorem mertonCallPrice_strictConvexOn_spot (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) :
    StrictConvexOn ℝ (Ioi 0) (fun s ↦ mertonCallPrice s K r σ T k δ Λ) :=
  (mertonCallFormula_strictConvexOn_spot hK hσ hT hk).congr fun _ hs ↦
    (mertonCallPrice_eq_formula hs hK hσ hT hk).symm

/-- The Merton call value increases strictly with positive diffusion volatility. -/
theorem mertonCallPrice_strictMonoOn_sigma (hS : 0 < S) (hK : 0 < K) (hT : 0 < T)
    (hk : -1 < k) : StrictMonoOn (fun s ↦ mertonCallPrice S K r s T k δ Λ) (Ioi 0) := by
  intro x hx y hy hxy
  change mertonCallPrice S K r x T k δ Λ < mertonCallPrice S K r y T k δ Λ
  rw [mertonCallPrice_eq_formula hS hK hx hT hk, mertonCallPrice_eq_formula hS hK hy hT hk]
  exact mertonCallFormula_strictMonoOn_sigma hS hK hT hk hx hy hxy

/-- The Merton call value is strictly convex on the positive strike axis. -/
theorem mertonCallPrice_strictConvexOn_strike (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T)
    (hk : -1 < k) :
    StrictConvexOn ℝ (Ioi 0) (fun x ↦ mertonCallPrice S x r σ T k δ Λ) :=
  (mertonCallFormula_strictConvexOn_strike hS hσ hT hk Λ).congr fun _ hx ↦
    (mertonCallPrice_eq_formula hS hx hσ hT hk).symm

end PriceProperties

end MathFinLib
