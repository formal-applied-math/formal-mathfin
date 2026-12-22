/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
public import MathFinLib.Risk.FiniteExponentialHedging

/-!
# Entropy duality for discrete trading strategies

In a finite-horizon market, bounded predictable strategies generate the existing
`tradedGainsSubmodule`. Pricing these gains at zero implies the martingale property by
testing single-period indicator holdings. Under the integrability and moment hypotheses below,
the exponential tilt of the optimal residual loss is an equivalent martingale measure and
maximizes the entropy-penalized claim value over equivalent martingale measures with finite
entropy.

## Main results

* `exponentialHedge_duality_tradedGains_of_isMinOn`: in general states, attainment
  and exponential moments in trading directions give the optimal martingale law.
* `exponentialHedge_duality_tradedGains_of_finite`: in finite states, absence of
  arbitrage and full physical support give attainment and the dual martingale law.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.2 and §5.2.

## Tags

discrete trading, exponential utility, martingale measure, relative entropy,
MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ} {H g : Ω → ℝ} {γ : ℝ}

private theorem exponentialHedge_duality_tradedGains_of_tilt (hγ : 0 < γ)
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hg : g ∈ entropicHedgeDomain P (tradedGainsSubmodule 𝓕 S T) H γ)
    (hI : ∀ t ≤ T, Integrable (S t) (P.tilted fun ω ↦ γ * (H - g) ω))
    (hH : Integrable H (P.tilted fun ω ↦ γ * (H - g) ω))
    (hFair : ∀ k ∈ tradedGainsSubmodule 𝓕 S T,
      Integrable k (P.tilted fun ω ↦ γ * (H - g) ω) ∧
        (∫ ω, k ω ∂(P.tilted fun ν ↦ γ * (H - g) ν)) = 0) :
    let R := P.tilted fun ω ↦ γ * (H - g) ω
    IsEMM 𝓕 P S T R ∧ klDiv R P ≠ ∞ ∧
      (∫ ω, H ω ∂R) - γ⁻¹ * (klDiv R P).toReal =
        hedgedEntropicRisk P (tradedGainsSubmodule 𝓕 S T) H γ ∧
      IsGreatest ((fun Q ↦ (∫ ω, H ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal) ''
        {Q | IsEMM 𝓕 P S T Q ∧ klDiv Q P ≠ ∞ ∧ Integrable H Q})
        (hedgedEntropicRisk P (tradedGainsSubmodule 𝓕 S T) H γ) := by
  let R := P.tilted fun ω ↦ γ * (H - g) ω
  obtain ⟨hR, heq, _, hdual⟩ := exponentialHedge_duality_of_tilt hγ hg hH hFair
  have hprob : IsProbabilityMeasure R := hR.1
  have hEMM : IsEMM 𝓕 P S T R :=
    ⟨⟨hprob, tilted_absolutelyContinuous _ _, absolutelyContinuous_tilted hg.2⟩,
      martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable hS hI
        (fun k hk ↦ (hFair k hk).2)⟩
  refine ⟨hEMM, hR.2.1, heq, ⟨R, ⟨hEMM, hR.2.1, hH⟩, heq⟩, ?_⟩
  rintro v ⟨Q, ⟨hQ, hK, hHQ⟩, rfl⟩
  exact hdual.2 ⟨Q, ⟨⟨hQ.isProb, hK, fun k hk ↦ hQ.integrable_and_integral_gains hk⟩, hHQ⟩, rfl⟩

/-- On an arbitrary state space, a minimizer with a two-sided exponential moment in each
trading direction gives an equivalent martingale measure attaining the entropy dual.
The discounted prices and the claim must be integrable under the residual tilt. -/
theorem exponentialHedge_duality_tradedGains_of_isMinOn (hγ : 0 < γ)
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hg : g ∈ entropicHedgeDomain P (tradedGainsSubmodule 𝓕 S T) H γ)
    (hmin : IsMinOn (fun k ↦ entropicRisk (H - k) P γ)
      (entropicHedgeDomain P (tradedGainsSubmodule 𝓕 S T) H γ) g)
    (hI : ∀ t ≤ T, Integrable (S t) (P.tilted fun ω ↦ γ * (H - g) ω))
    (hH : Integrable H (P.tilted fun ω ↦ γ * (H - g) ω))
    (hmom : ∀ k ∈ tradedGainsSubmodule 𝓕 S T,
      0 ∈ interior (integrableExpSet k (P.tilted fun ω ↦ γ * (H - g) ω))) :
    let R := P.tilted fun ω ↦ γ * (H - g) ω
    IsEMM 𝓕 P S T R ∧ klDiv R P ≠ ∞ ∧
      (∫ ω, H ω ∂R) - γ⁻¹ * (klDiv R P).toReal =
        hedgedEntropicRisk P (tradedGainsSubmodule 𝓕 S T) H γ ∧
      IsGreatest ((fun Q ↦ (∫ ω, H ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal) ''
        {Q | IsEMM 𝓕 P S T Q ∧ klDiv Q P ≠ ∞ ∧ Integrable H Q})
        (hedgedEntropicRisk P (tradedGainsSubmodule 𝓕 S T) H γ) :=
  exponentialHedge_duality_tradedGains_of_tilt hγ hS hg hI hH
    (integrable_and_integral_eq_zero_of_isMinOn_entropicHedge hγ hg hmin hmom)

/-- A finite-state arbitrage-free market with full physical support has an optimal hedge.
Its tilted law is an equivalent martingale measure attaining the entropy-penalized value. -/
theorem exponentialHedge_duality_tradedGains_of_finite [Finite Ω] [MeasurableSingletonClass Ω]
    (hγ : 0 < γ) (hP : ∀ ω, 0 < P {ω}) (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNA : NoArbitrage 𝓕 P S T) (H : Ω → ℝ) :
    ∃ g ∈ tradedGainsSubmodule 𝓕 S T, let R := P.tilted fun ω ↦ γ * (H - g) ω
      IsEMM 𝓕 P S T R ∧ klDiv R P ≠ ∞ ∧
      (∫ ω, H ω ∂R) - γ⁻¹ * (klDiv R P).toReal =
        hedgedEntropicRisk P (tradedGainsSubmodule 𝓕 S T) H γ ∧
      IsGreatest ((fun Q ↦ (∫ ω, H ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal) ''
        {Q | IsEMM 𝓕 P S T Q})
        (hedgedEntropicRisk P (tradedGainsSubmodule 𝓕 S T) H γ) := by
  classical
  let := Fintype.ofFinite Ω
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨Q, hQ⟩ := (ftap_finite_tradedGains hS hP).1 hNA
  obtain ⟨g, ⟨hg, hmin⟩, _⟩ :=
    existsUnique_entropicHedge_of_finite hP hQ.mem_pricingProbVectorsForGains
      (hQ.positive_state_weights hP) hγ H
  let R := P.tilted fun ω ↦ γ * (H - g) ω
  have hR : IsProbabilityMeasure R := isProbabilityMeasure_tilted (by exact Integrable.of_finite)
  have hmass := real_singleton_tilted_mem_pricingProbVectorsForGains hP hγ hg hmin
  have hzero := real_singleton_mem_pricingProbVectorsForGains_iff.1 hmass
  obtain ⟨hEMM, hK, heq, hdual⟩ := exponentialHedge_duality_tradedGains_of_tilt (P := P)
    hγ hS ⟨hg, Integrable.of_finite⟩ (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite
    (fun k hk ↦ ⟨Integrable.of_finite, hzero k hk⟩)
  refine ⟨g, hg, hEMM, hK, heq, ⟨R, hEMM, heq⟩, ?_⟩
  rintro v ⟨Q', hQ', rfl⟩
  have := hQ'.isProb
  exact hdual.2 ⟨Q', ⟨hQ', klDiv_ne_top_of_finite_fullSupport hP, Integrable.of_finite⟩, rfl⟩

end MathFinLib
