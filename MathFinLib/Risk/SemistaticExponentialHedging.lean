/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.SemistaticFinite
public import MathFinLib.Risk.ExponentialIndifference

/-!
# Exponential hedging with a quoted terminal law

On finite states with full physical support, a calibrated EMM automatically has finite
relative entropy. Minimizing the exponential risk over admissible semistatic gains produces
a calibrated EMM by tilting the physical law with the optimally hedged liability. With
zero liability this minimizes relative entropy over the calibrated EMMs. For a sold claim,
the exponential indifference price maximizes its calibrated expectation less an entropy
penalty measured from that minimum.

## Main results

* `noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite` gives the finite-state criterion.
* `semistaticExponentialHedge_duality_of_finite` gives an admissible hedge and a calibrated dual
  optimizer.
* `exponentialSellerPrice_isGreatest_calibrated` gives the seller's indifference price and a
  minimum-entropy calibrated EMM.
* `eq_exponentialSellerPrice_iff_semistatic` gives the utility indifference equation for
  the actual admissible strategies.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §4.9.
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], Propositions 1.1–1.2 and Theorem 1.3.
  The results here use full support and a finite state space with bounded predictable holdings.

## Tags

exponential utility, entropy minimization, indifference pricing, terminal marginal,
semistatic strategy, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory InformationTheory
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [Finite Ω] [MeasurableSingletonClass Ω]
  {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω} {S : ℕ → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
/-- On finite states with full physical support all calibrated EMMs have finite entropy. -/
theorem finiteEntropyCalibratedMartingaleMeasures_eq_of_finite (hP : ∀ ω, 0 < P {ω}) :
    finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν = calibratedMartingaleMeasures 𝓕 P S ν := by
  ext R
  exact ⟨fun h ↦ h.1, fun h ↦
    have := h.1.isProb
    ⟨h, klDiv_ne_top_of_finite_fullSupport hP⟩⟩

/-- Finite-state no arbitrage with a complete terminal marginal is equivalent to
existence of a calibrated EMM of finite relative entropy. -/
theorem noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite [IsProbabilityMeasure P]
    (hS : ∀ n ≤ 1, StronglyMeasurable[𝓕 n] (S n)) (hP : ∀ ω, 0 < P {ω}) :
    NoSemistaticArbitrage 𝓕 P S ν ↔
      (finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν).Nonempty := by
  rw [finiteEntropyCalibratedMartingaleMeasures_eq_of_finite hP]
  exact noSemistaticArbitrage_iff_calibrated_of_finite hS hP

omit [MeasurableSingletonClass Ω] in
private theorem finiteEntropyPricing_of_calibrated
    (hR : Q ∈ finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν) :
    Q ∈ finiteEntropyPricingMeasuresForGains P (terminalMarginalGains 𝓕 S ν) := by
  refine ⟨hR.1.1.isProb, hR.2, fun g hg ↦ ?_⟩
  obtain ⟨ψ, hψ, rfl⟩ := mem_terminalMarginalGains_iff.mp hg
  exact integrable_and_integral_semistaticGain hR.1 hψ

/-- There is an admissible semistatic hedge attaining the least entropic risk. Its
residual tilt attains the entropy-penalized maximum over all calibrated EMMs. -/
theorem semistaticExponentialHedge_duality_of_finite [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) (hQ : Q ∈ calibratedMartingaleMeasures 𝓕 P S ν)
    {γ : ℝ} (hγ : 0 < γ) (Y : Ω → ℝ) :
    ∃ ψ : SemistaticStrategy Ω, ψ.Admissible 𝓕 ν ∧
      let R := P.tilted fun ω ↦ γ * (Y - ψ.gain S ν) ω
      R ∈ finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν ∧
      (∫ ω, Y ω ∂R) - γ⁻¹ * (klDiv R P).toReal =
        hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) Y γ ∧
      IsLeast ((fun φ : SemistaticStrategy Ω ↦ entropicRisk (Y - φ.gain S ν) P γ) ''
        {φ | φ.Admissible 𝓕 ν}) (hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) Y γ) ∧
      IsGreatest ((fun R' ↦ (∫ ω, Y ω ∂R') - γ⁻¹ * (klDiv R' P).toReal) ''
        finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν)
        (hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) Y γ) := by
  let _ := Fintype.ofFinite Ω
  have := nonempty_of_isProbabilityMeasure P
  have hC := hQ
  rw [← quoteCalibratedMartingaleMeasures_terminalIndicator] at hC
  obtain ⟨g, hg, hR, hval, hleast, hdual⟩ := exponentialHedge_duality_of_finite hP
    (mem_pricingProbVectorsForGains_of_quoteCalibrated hC) (hQ.1.positive_state_weights hP) hγ Y
  obtain ⟨ψ, hψ, rfl⟩ := mem_terminalMarginalGains_iff.mp hg
  let R := P.tilted fun ω ↦ γ * (Y - ψ.gain S ν) ω
  have hEquiv : IsEquivProbMeasure P R :=
    ⟨hR.1, tilted_absolutelyContinuous _ _, absolutelyContinuous_tilted Integrable.of_finite⟩
  have hRc : R ∈ finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν := by
    refine ⟨?_, hR.2.1⟩
    rw [← quoteCalibratedMartingaleMeasures_terminalIndicator]
    exact (mem_quoteCalibratedMartingaleMeasures_iff_integral_eq_zero
      (fun _ hn ↦ hQ.1.adapted hn) hEquiv).mpr fun k hk ↦ (hR.2.2 k hk).2
  refine ⟨ψ, hψ, hRc, hval, ?_, ⟨⟨R, hRc, hval⟩, ?_⟩⟩
  · constructor
    · obtain ⟨k, hk, hvalue⟩ := hleast.1
      obtain ⟨φ, hφ, rfl⟩ := mem_terminalMarginalGains_iff.mp hk
      exact ⟨φ, hφ, hvalue⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hleast.2 ⟨φ.gain S ν, mem_terminalMarginalGains_iff.mpr ⟨φ, hφ, rfl⟩, rfl⟩
  · rintro _ ⟨R', hR', rfl⟩
    exact hdual.2 ⟨R', finiteEntropyPricing_of_calibrated hR', rfl⟩

/-- Subtracting the optimum with no liability centers the entropy charge at its
calibrated minimum. The seller's exponential indifference price is the largest
expectation after that centered charge. -/
theorem exponentialSellerPrice_isGreatest_calibrated [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) (hQ : Q ∈ calibratedMartingaleMeasures 𝓕 P S ν)
    {γ : ℝ} (hγ : 0 < γ) (Y : Ω → ℝ) :
    ∃ R₀ ∈ finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν,
      IsMinOn (fun R ↦ (klDiv R P).toReal) (finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν) R₀ ∧
      IsGreatest ((fun R ↦ (∫ ω, Y ω ∂R) - γ⁻¹ * ((klDiv R P).toReal - (klDiv R₀ P).toReal)) ''
        finiteEntropyCalibratedMartingaleMeasures 𝓕 P S ν)
        (exponentialSellerPrice P (terminalMarginalGains 𝓕 S ν) Y γ) := by
  obtain ⟨ψ₀, _, hR₀, hval₀, _, hdual₀⟩ :=
    semistaticExponentialHedge_duality_of_finite hP hQ hγ (0 : Ω → ℝ)
  let R₀ := P.tilted fun ω ↦ γ * (0 - ψ₀.gain S ν) ω
  have he : hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) 0 γ =
      -(γ⁻¹ * (klDiv R₀ P).toReal) := by
    change (∫ _ : Ω, (0 : ℝ) ∂R₀) - γ⁻¹ * (klDiv R₀ P).toReal = _ at hval₀
    rw [integral_const, smul_zero, zero_sub] at hval₀
    exact hval₀.symm
  obtain ⟨_, _, _, _, _, hdual⟩ := semistaticExponentialHedge_duality_of_finite hP hQ hγ Y
  refine ⟨R₀, hR₀, ?_, ?_⟩
  · intro R hR
    have hb := hdual₀.2 ⟨R, hR, rfl⟩
    change (∫ _ : Ω, (0 : ℝ) ∂R) - γ⁻¹ * (klDiv R P).toReal ≤ _ at hb
    rw [he, integral_const, smul_zero, zero_sub, neg_le_neg_iff,
      mul_le_mul_iff_right₀ (inv_pos.mpr hγ)] at hb
    exact hb
  · have hshift (R : Measure Ω) : (∫ ω, Y ω ∂R) - γ⁻¹ *
        ((klDiv R P).toReal - (klDiv R₀ P).toReal) =
        ((∫ ω, Y ω ∂R) - γ⁻¹ * (klDiv R P).toReal) -
          hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) 0 γ := by
      rw [he]
      ring
    constructor
    · obtain ⟨R, hR, hval⟩ := hdual.1
      exact ⟨R, hR, (hshift R).trans (congrArg (· -
        hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) 0 γ) hval)⟩
    · rintro _ ⟨R, hR, rfl⟩
      change (∫ ω, Y ω ∂R) - γ⁻¹ * ((klDiv R P).toReal - (klDiv R₀ P).toReal) ≤ _
      rw [hshift, exponentialSellerPrice]
      exact sub_le_sub_right (hdual.2 ⟨R, hR, rfl⟩) _

/-- The seller's indifference payment is the unique payment for which the maximum
expected utility of selling the claim equals the maximum expected utility with no
liability. Both maximizations are over the existing admissible semistatic strategies. -/
theorem eq_exponentialSellerPrice_iff_semistatic [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) (hQ : Q ∈ calibratedMartingaleMeasures 𝓕 P S ν)
    {γ : ℝ} (hγ : 0 < γ) (Y : Ω → ℝ) {x m : ℝ} :
    m = exponentialSellerPrice P (terminalMarginalGains 𝓕 S ν) Y γ ↔ ∃ u,
      IsGreatest ((fun ψ : SemistaticStrategy Ω ↦
        ∫ ω, caraUtility γ (x + m + ψ.gain S ν ω - Y ω) ∂P) '' {ψ | ψ.Admissible 𝓕 ν}) u ∧
      IsGreatest ((fun ψ : SemistaticStrategy Ω ↦
        ∫ ω, caraUtility γ (x + ψ.gain S ν ω) ∂P) '' {ψ | ψ.Admissible 𝓕 ν}) u := by
  have himage (f : (Ω → ℝ) → ℝ) (W : Ω → ℝ) :
      f '' entropicHedgeDomain P (terminalMarginalGains 𝓕 S ν) W γ =
        (fun ψ : SemistaticStrategy Ω ↦ f (ψ.gain S ν)) '' {ψ | ψ.Admissible 𝓕 ν} := by
    rw [entropicHedgeDomain_eq_of_finite]
    ext a
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨ψ, hψ, rfl⟩ := mem_terminalMarginalGains_iff.mp hg
      exact ⟨ψ, hψ, rfl⟩
    · rintro ⟨ψ, hψ, rfl⟩
      exact ⟨_, mem_terminalMarginalGains_iff.mpr ⟨ψ, hψ, rfl⟩, rfl⟩
  obtain ⟨_, _, _, _, hY, _⟩ := semistaticExponentialHedge_duality_of_finite hP hQ hγ Y
  obtain ⟨_, _, _, _, hzero, _⟩ :=
    semistaticExponentialHedge_duality_of_finite hP hQ hγ (0 : Ω → ℝ)
  have h₁ : IsLeast ((fun g ↦ entropicRisk (Y - g) P γ) ''
      entropicHedgeDomain P (terminalMarginalGains 𝓕 S ν) Y γ)
      (hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) Y γ) := by
    rwa [himage]
  have h₀ : IsLeast ((fun g ↦ entropicRisk (-g) P γ) ''
      entropicHedgeDomain P (terminalMarginalGains 𝓕 S ν) 0 γ)
      (hedgedEntropicRisk P (terminalMarginalGains 𝓕 S ν) 0 γ) := by
    rw [himage]
    simpa only [zero_sub] using hzero
  simpa only [himage] using eq_exponentialSellerPrice_iff (x := x) (m := m) hγ h₁ h₀

end MathFinLib
