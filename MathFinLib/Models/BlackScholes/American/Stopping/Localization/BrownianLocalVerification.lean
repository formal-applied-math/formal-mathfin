/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Models.BlackScholes.American.Stopping.Localization.BrownianVerification
public import MathFinLib.Probability.Martingales.CompletedFiltration

/-!
# Bounded stopped-candidate promotion and raw-filtration transfer

The classical contract supplies the boundedness and adaptation needed to promote
a stopped local martingale of the Brownian filtration to a martingale. The local
hypothesis is explicit
in this module; `ContactMartingale` later assembles the Ito representations and
proves the raw contact-martingale property without that extra hypothesis.

## Main results

* `stoppedClassicalCandidate_stronglyAdapted`: for a `DividendPutSolution`, an adapted
  continuous-path `W` and any stopping rule `θ`, the stopped classical candidate is strongly
  adapted.
* `brownian_stoppedCandidate_martingale_of_local`: for a `DividendPutSolution` at the normalized
  rates, `0 < K` and `0 ≤ r`, if the candidate stopped at a rule `θ` is a local martingale of the
  Brownian filtration, it is a martingale.
* `brownian_price_identification_of_localMartingale`: if in addition `0 < S`, the candidate is a
  supermartingale and the candidate stopped at the classical contact rule is a local martingale,
  then `brownianAmericanPut K r q σ S T = K * p (log (S/K)) (σ²/2 * T)`.
* `brownian_boundary_curvature_of_localMartingales`: if those two hypotheses hold for all `T`
  and `S > 0`, and `0 < σ`, then for `τ > 0` the second derivative of the Brownian exercise
  boundary, as a function of the remaining time, is positive at `τ`.

## Tags

local martingale, stopped candidate, Brownian filtration, verification, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory Boundary
open scoped NNReal

theorem stoppedClassicalCandidate_stronglyAdapted {Ω : Type*} [MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ}
    {k h K r q σ S : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {T : ℝ≥0}
    (hp : DividendPutSolution k h p b) (hadapt : Adapted 𝓕 W)
    (hpaths : ∀ ω, Continuous (fun t => W t ω)) (θ : StoppingRule 𝓕 T) :
    StronglyAdapted 𝓕 (fun t ω => classicalCandidate W K r q σ S p T (min t (θ.time ω)) ω) := by
  have hA : StronglyAdapted 𝓕 (classicalCandidate W K r q σ S p T) :=
    fun t => (classicalCandidate_adapted hp.toPutEnvelope hadapt T t).stronglyMeasurable
  convert! hA.stoppedProcess (classicalCandidate_continuous hp.toPutEnvelope hpaths T)
    θ.stopping using 1

theorem brownian_stoppedCandidate_martingale_of_local {K r q σ S : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {T : ℝ≥0}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (θ : StoppingRule brownianFiltration T)
    (hlocal : IsLocalMartingale (fun t ω => classicalCandidate brownian K r q σ S p T
      (min t (θ.time ω)) ω) brownianFiltration
          gaussianLimit) :
    Martingale (fun t ω => classicalCandidate brownian K r q σ S p T
      (min t (θ.time ω)) ω) brownianFiltration gaussianLimit := by
  apply bounded_localMartingale_is_martingale hlocal (stoppedClassicalCandidate_stronglyAdapted
    (K := K) (r := r) (q := q) (σ := σ) (S := S) hp brownian_adapted continuous_brownian θ) (C := K)
  intro t ω
  obtain ⟨hlo,hhi⟩ := classicalCandidate_bounds (q := q) (σ := σ) (S := S)
    hp.toPutEnvelope brownian hK.le hr T (min t (θ.time ω)) ω
  simpa only [Real.norm_eq_abs,abs_of_nonneg hlo] using hhi

theorem brownian_price_identification_of_localMartingale {K r q σ S : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {T : ℝ≥0}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S)
    (hsuper : Supermartingale (classicalCandidate brownian K r q σ S p T)
        brownianFiltration gaussianLimit)
    (hlocal : IsLocalMartingale (fun t ω => classicalCandidate brownian K r q σ S p T
      (min t ((brownianClassicalContactRule K S hp T).time ω)) ω) brownianFiltration
          gaussianLimit) :
    brownianAmericanPut K r q σ S T = K*p (Real.log (S/K)) (σ^2/2*(T : ℝ)) :=
  brownian_price_identification_of_martingales hp hK hr hS hsuper
    (brownian_stoppedCandidate_martingale_of_local hp hK hr _ hlocal)

theorem brownian_boundary_curvature_of_localMartingales {K r q σ : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ)
    (hsuper : ∀ (T : ℝ≥0) (S : ℝ), 0 < S →
      Supermartingale (classicalCandidate brownian K r q σ S p T) brownianFiltration gaussianLimit)
    (hlocal : ∀ (T : ℝ≥0) (S : ℝ) (hS : 0 < S),
      IsLocalMartingale (fun t ω => classicalCandidate brownian K r q σ S p T
        (min t ((brownianClassicalContactRule K S hp T).time ω)) ω)
            brownianFiltration gaussianLimit)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < deriv (deriv (fun s : ℝ => exerciseThreshold gaussianLimit brownianFiltration brownian
        K r q σ s.toNNReal)) τ :=
  brownian_boundary_curvature_of_martingales hp hK hr hσ hsuper
    (fun T S hS => brownian_stoppedCandidate_martingale_of_local hp hK hr _ (hlocal T S hS)) hτ

end MathFinLib.BlackScholes.AmericanPut.Stopping
