/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Bachelier.BachelierMarket
public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleHedge

/-!
# Uniqueness and completeness of the Bachelier market

The asset `S₀ + σ W` with numéraire one is a martingale under the reference
measure. When `σ ≠ 0`, the Brownian representation argument in `BachelierMarket`
identifies all terminal pricing laws with a square-integrable density.
The general uniqueness test in `PricingLaw` extends this identification to
every pricing law. This gives the value of the unbounded call as well as
bounded replication of all bounded terminal claims.

## Main results

* `existsUnique_localPricingLaw` and `existsUnique_pricingLaw` give uniqueness at maturity.
* `trim_eq_of_isPricingMeasure` identifies the terminal law with the reference measure.
* `price_europeanCall_of_isPricingMeasure` gives Bachelier's formula for any pricing measure.
* `boundedReplication_of_measurable` replicates bounded claims at their expectation.
* `exists_admissibleGain_europeanCall` gives an admissible hedge at the Bachelier price.

## References

* [L. Bachelier, *Théorie de la spéculation*][Bachelier1900]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Bachelier, arithmetic Brownian motion, completeness, pricing measure, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open MathFinLib.Market MathFinLib.Contracts MathFinLib.ItoIntegralL2

namespace MathFinLib.Bachelier

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω)
    {S_0 σ : ℝ} {T : ℝ≥0} {Q : Measure Ω}

include hWcont

omit [IsProbabilityMeasure μ] in
/-- The paths of the deflated asset are continuous. -/
lemma continuousOn_deflated_market (i : Unit) (ω : Ω) :
    ContinuousOn (fun t ↦ (market μ hWmeas S_0 σ).deflated i t ω) (Icc 0 T) := by
  cases i
  simp only [deflated_market]
  exact (continuous_const.add (continuous_const.mul (hWcont ω))).continuousOn

include hW

/-- All equivalent local martingale laws agree at maturity. -/
theorem existsUnique_localPricingLaw (hσ : σ ≠ 0) :
    let M := market μ hWmeas S_0 σ
    ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim (M.𝓕.le T) = ν := by
  let M := market μ hWmeas S_0 σ
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hm : M.IsPricingMeasure T μ := isPricingMeasure_market hW hWmeas T
  exact hm.existsUnique_localPricingLaw_of_withDensity
    (continuousOn_deflated_market hWmeas hWcont) ⟨inferInstance, .rfl, .rfl⟩ 2 fun _ hR ↦
      trim_eq_of_isPricingMeasure_withDensity hW hWmeas hWcont hσ hR

/-- There is one pricing law on the information at maturity. -/
theorem existsUnique_pricingLaw (hσ : σ ≠ 0) :
    let M := market μ hWmeas S_0 σ
    ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν := by
  let M := market μ hWmeas S_0 σ
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have he : ∃ R, M.IsPricingMeasure T R := ⟨μ, isPricingMeasure_market hW hWmeas T⟩
  exact (existsUnique_pricingLaw_iff_existsUnique_localPricingLaw
    (continuousOn_deflated_market hWmeas hWcont) he).mpr
      (existsUnique_localPricingLaw hW hWmeas hWcont hσ)

/-- Every pricing measure agrees with the reference measure at maturity. -/
theorem trim_eq_of_isPricingMeasure (hσ : σ ≠ 0)
    (hQ : (market μ hWmeas S_0 σ).IsPricingMeasure T Q) :
    Q.trim ((natFiltration hWmeas).le T) = μ.trim ((natFiltration hWmeas).le T) := by
  have hu := existsUnique_pricingLaw hW hWmeas hWcont (T := T) (S_0 := S_0) hσ
  exact ExistsUnique.unique hu ⟨Q, hQ, rfl⟩ ⟨μ, isPricingMeasure_market hW hWmeas T, rfl⟩

/-- **Bachelier's formula under every pricing measure.** -/
theorem price_europeanCall_of_isPricingMeasure {K : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) (hQ : (market μ hWmeas S_0 σ).IsPricingMeasure T Q) :
    (market μ hWmeas S_0 σ).price Q (europeanCall K T)
      = (S_0 - K) * Phi (bachelierD S_0 K σ T) +
        σ * Real.sqrt T * gaussianPDFReal 0 1 (bachelierD S_0 K σ T) := by
  refine (Market.price_contract_eq_of_trim_eq (c := europeanCall K T) ?_ ?_ ?_
    (market μ hWmeas S_0 σ) (trim_eq_of_isPricingMeasure hW hWmeas hWcont hσ.ne' hQ)).trans
      (price_europeanCall hW hWmeas hK hσ hT)
  · simp [europeanCall, Contract.FixedDated]
  · simp [europeanCall, europeanCallPayoff, Contract.obsList, Payoff.obsList]
  · simp [europeanCall, Contract.dates]

/-- Bounded terminal payoffs admit bounded replication at their reference expectation. -/
theorem boundedReplication_of_measurable (hσ : σ ≠ 0)
    {f : Ω → ℝ} (hm : Measurable[natFiltration hWmeas T] f) (hf : MemLp f ∞ μ) :
    let M := market μ hWmeas S_0 σ
    BoundedReplication (M.intervalFiltration T) μ (M.continuousGains T)
      (fun ω ↦ f ω - ∫ ω, f ω ∂μ) := by
  let M := market μ hWmeas S_0 σ
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hQ : M.IsPricingMeasure T μ := isPricingMeasure_market hW hWmeas T
  exact (hQ.boundedReplication_of_unique (continuousOn_deflated_market hWmeas hWcont)
    hm hf (existsUnique_pricingLaw hW hWmeas hWcont hσ)).2

/-- The Bachelier value finances an admissible hedge of the call under
the original law. The wealth is a martingale under every pricing measure. -/
theorem exists_admissibleGain_europeanCall {K : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < (T : ℝ)) :
    let M := market μ hWmeas S_0 σ
    let a := (S_0 - K) * Phi (bachelierD S_0 K σ T) +
      σ * Real.sqrt T * gaussianPDFReal 0 1 (bachelierD S_0 K σ T)
    ∃ X, IsAdmissibleGain (M.intervalFiltration T) μ (M.continuousGains T) X ∧
      (∀ᵐ ω ∂μ, a + X ⊤ ω = max (S_0 + σ * W T ω - K) 0) ∧
      ∀ R, M.IsPricingMeasure T R →
        Martingale (fun t ω ↦ a + X t ω) (M.intervalFiltration T) R := by
  let M := market μ hWmeas S_0 σ
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hQ : M.IsPricingMeasure T μ := isPricingMeasure_market hW hWmeas T
  obtain ⟨X, hx, he, hv⟩ := hQ.replicates_europeanCall
    (continuousOn_deflated_market hWmeas hWcont)
    (existsUnique_pricingLaw hW hWmeas hWcont hσ.ne') (n₀ := 1) (fun _ ↦ rfl) hK.le
  dsimp only
  rw [← price_europeanCall hW hWmeas (S_0 := S_0) hK hσ hT]
  refine ⟨X, hx, ?_, fun R hR ↦ (hv R hR).1⟩
  filter_upwards [he] with ω hw
  rw [hw, add_sub_cancel, show M.deflator T ω = 1 from deflator_market μ hWmeas S_0 σ T ω,
    one_mul]
  rfl

end MathFinLib.Bachelier
