/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Classical.ClassicalContact
public import MathFinLib.Models.BlackScholes.American.Stopping.Classical.ClassicalBridge

/-!
# The remaining stochastic obligations on the constructed Brownian model

The contact rule is constructed, not hypothesized. Canonical-boundary curvature
still depends on proving the candidate supermartingale and its first-contact
stopped martingale, as well as existence of the classical pair.

## Main definitions

* `brownianClassicalContactRule`: the classical first-contact rule `classicalContactRule`,
  instantiated on the constructed Brownian model and its raw natural filtration.

## Main results

* `brownian_price_identification_of_martingales`: for a `DividendPutSolution` with `0 < K`,
  `0 ≤ r`, `0 < S`, if the discounted candidate is a supermartingale and its stop at the
  contact rule is a martingale, the Brownian American put equals `K*p` at the initial state.
* `brownian_boundary_curvature_of_martingales`: for `0 < K`, `0 ≤ r`, `0 < σ`, if the two
  martingale hypotheses hold for every maturity and spot, the exercise boundary has strictly
  positive second derivative at every `τ > 0`.

## Tags

verification obligations, contact rule, price identification, boundary curvature, supermartingale,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory Boundary
open scoped NNReal

/-- The classical first-contact rule `classicalContactRule`, instantiated on the constructed
Brownian model and its raw natural filtration. -/
noncomputable def brownianClassicalContactRule (K S : ℝ) {r q σ : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (T : ℝ≥0) : StoppingRule brownianFiltration T :=
  classicalContactRule K r q σ S hp.toPutEnvelope brownian_adapted continuous_brownian T

theorem brownian_price_identification_of_martingales {K r q σ S : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {T : ℝ≥0}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S)
    (hsuper : Supermartingale (classicalCandidate brownian K r q σ S p T)
        brownianFiltration gaussianLimit)
    (hmart : Martingale (fun t ω => classicalCandidate brownian K r q σ S p T
      (min t ((brownianClassicalContactRule K S hp T).time ω)) ω) brownianFiltration
          gaussianLimit) :
    brownianAmericanPut K r q σ S T = K*p (Real.log (S/K)) (σ^2/2*(T : ℝ)) :=
  classical_price_eq_value_of_contact_verification hp.toPutEnvelope
    measurable_brownian_uncurry brownian_adapted continuous_brownian
    isBrownianReal_brownian.eval_zero_ae_eq_zero hK hr hS hsuper hmart

/-- The stochastic/PDE bridge with the remaining obligations exposed for the
precise candidate and contact rule on the constructed probability space. -/
theorem brownian_boundary_curvature_of_martingales {K r q σ : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ)
    (hsuper : ∀ (T : ℝ≥0) (S : ℝ), 0 < S →
      Supermartingale (classicalCandidate brownian K r q σ S p T) brownianFiltration gaussianLimit)
    (hmart : ∀ (T : ℝ≥0) (S : ℝ) (hS : 0 < S),
      Martingale (fun t ω => classicalCandidate brownian K r q σ S p T
        (min t ((brownianClassicalContactRule K S hp T).time ω)) ω)
            brownianFiltration gaussianLimit)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < deriv (deriv (fun s : ℝ => exerciseThreshold gaussianLimit brownianFiltration brownian
        K r q σ s.toNNReal)) τ := by
  apply brownian_boundary_curvature_of_price_identification hp hK hr hσ _ hτ
  intro u hu S hS
  simpa only [Real.coe_toNNReal u hu.le] using
    brownian_price_identification_of_martingales hp hK hr hS (hsuper u.toNNReal S hS)
        (hmart u.toNNReal S hS)

end MathFinLib.BlackScholes.AmericanPut.Stopping
