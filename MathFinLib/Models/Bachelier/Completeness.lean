/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Bachelier.BachelierMarket
public import MathFinLib.Pricing.FTAP.Continuous.AdmissibleHedge
public import MathFinLib.Pricing.FTAP.Continuous.BrownianPricing
public import MathFinLib.Probability.Brownian.Ito.Filtered.ConstantIntegral

/-!
# Uniqueness and completeness of the Bachelier market

The asset `S₀ + σ W` with numéraire one is a martingale under the reference
measure, and its increment over `[0, T]` is the Itô integral of the constant `σ`.
When `σ ≠ 0` this constant never vanishes, so every pricing measure agrees with the
reference measure on the information at maturity
(`trim_eq_of_martingales_of_orthogonal_eq_zero`). No condition on the density is
needed. This gives the value of the unbounded call as well as bounded replication
of all bounded terminal claims.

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
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)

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

/-- **Every pricing measure agrees with the reference measure at maturity.** -/
theorem trim_eq_of_isPricingMeasure (hσ : σ ≠ 0)
    (hQ : (market μ hWmeas S_0 σ).IsPricingMeasure T Q) :
    Q.trim ((natFiltration hWmeas).le T) = μ.trim ((natFiltration hWmeas).le T) := by
  have : IsProbabilityMeasure (market μ hWmeas S_0 σ).P := inferInstanceAs (IsProbabilityMeasure μ)
  have : IsFilteredPreBrownian W (natFiltration hWmeas) μ := hW.isFilteredPreBrownian hWmeas
  -- an equivalent version of `Q`, with the same law at maturity
  obtain ⟨R, hr, hR, he⟩ := hQ.exists_isEquivProbMeasure
  refine he.symm.trans ?_
  have := hr.isProb
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ S_0 + σ * W t ω
  have hX : Martingale X (natFiltration hWmeas) μ :=
    (martingale_const (natFiltration hWmeas) μ S_0).add
      ((IsPreBrownianReal.isMartingale W (natFiltration hWmeas) μ).smul σ)
  have hXR : Martingale (fun t ↦ X (min t T)) (natFiltration hWmeas) R := by
    have h : Martingale (fun t ↦ (market μ hWmeas S_0 σ).deflated () (min t T))
        (natFiltration hWmeas) R := hR.martingale ()
    rwa [show (fun t ↦ (market μ hWmeas S_0 σ).deflated () (min t T)) = fun t ↦ X (min t T) from
      funext fun t ↦ funext (deflated_market μ hWmeas S_0 σ (min t T))] at h
  -- the loading of the asset on the driver is the constant `σ`
  set one := Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hWmeas)) (1 : ℝ) with hone
  have hψ : (fun ω ↦ X T ω - X 0 ω)
      =ᵐ[μ] ItoIntegralCLM.itoIntegralCLM hW T hWmeas (σ • one) := by
    have h1 : W T =ᵐ[μ] ItoIntegralCLM.itoIntegralCLM hW T hWmeas one :=
      itoIntegralCLMT_const_one (hW.isFilteredPreBrownian hWmeas) T
    rw [map_smul]
    filter_upwards [h1, Lp.coeFn_smul σ (ItoIntegralCLM.itoIntegralCLM hW T hWmeas one),
      hW.eval_zero_ae_eq_zero] with ω h1 h2 h0
    simp only [h2, Pi.smul_apply, ← h1, smul_eq_mul, X, h0]
    ring
  have hψ0 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hWmeas)), (σ • one) z ≠ 0 := by
    filter_upwards [Lp.coeFn_smul σ one,
      Lp.coeFn_const 2 (trimMeasureT (μ := μ) T (natFiltration hWmeas)) (1 : ℝ)] with z h1 h2
    rw [h1, Pi.smul_apply, hone, h2]
    simpa using hσ
  exact trim_eq_of_martingales_of_orthogonal_eq_zero hW hWmeas hWcont (J := Unit)
    (X := fun _ ↦ X) (fun _ ↦ hX) (fun _ ↦ σ • one) (fun _ ↦ hψ)
    (fun φ hφ ↦ Lp.eq_zero_iff_ae_eq_zero.2 <| by
      filter_upwards [hφ (), hψ0] with z h1 h2
      simpa [h2] using h1)
    hr.ac fun _ ↦ hXR

/-- There is one pricing law on the information at maturity. -/
theorem existsUnique_pricingLaw (hσ : σ ≠ 0) :
    let M := market μ hWmeas S_0 σ
    ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν := by
  intro M
  have hm : M.IsPricingMeasure T μ := isPricingMeasure_market hW hWmeas T
  refine ⟨μ.trim (M.𝓕.le T), ⟨μ, hm, rfl⟩, ?_⟩
  rintro ν ⟨R, hR, rfl⟩
  exact trim_eq_of_isPricingMeasure hW hWmeas hWcont hσ hR

/-- All equivalent local martingale laws agree at maturity. -/
theorem existsUnique_localPricingLaw (hσ : σ ≠ 0) :
    let M := market μ hWmeas S_0 σ
    ∃! ν, ∃ R ∈ M.localPricingLaws T, R.trim (M.𝓕.le T) = ν := by
  intro M
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  exact (existsUnique_pricingLaw_iff_existsUnique_localPricingLaw
    (continuousOn_deflated_market hWmeas hWcont) ⟨μ, isPricingMeasure_market hW hWmeas T⟩).mp
      (existsUnique_pricingLaw hW hWmeas hWcont hσ)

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
