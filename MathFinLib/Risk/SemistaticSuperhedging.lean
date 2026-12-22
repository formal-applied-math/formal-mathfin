/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.SemistaticFinite
public import MathFinLib.Risk.SuperhedgingForGains

/-!
# Calibrated superhedging on finite states

Static quotes restrict the equivalent martingale measures used to value a claim. With a
full-support reference law and a calibrated witness, the supremum of these valuations
equals the least capital needed to cover the claim with dynamic gains and finitely many
quoted claims. The capital is attained, even if the supremum over equivalent measures
is approached only at the boundary of the probability simplex.

## Main results

* `superhedgingPriceForGains_isLUB_quoteCalibrated` gives the duality for a static quote menu.
* `exists_quotedSuperhedge_at_price` provides predictable holdings and finite static positions.
* `semistaticSuperhedging_isLeast` gives the least capital for the existing
  `SemistaticStrategy` with a prescribed terminal law in the two-date market.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.3 and §7.4.
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], equation (1.2) and §1 for terminal calibration.

## Tags

semistatic superhedging, static quotes, calibrated martingale measure, terminal marginal,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped ENNReal

variable {Ω F κ : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [Finite Ω] [MeasurableSingletonClass Ω]
  {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ} {P Q : Measure Ω}
  {H : κ → Ω → ℝ} {p : κ → ℝ}

/-- The least capital for dynamic trading with a menu of static quotes equals the supremum
of expectations under all equivalent martingale measures that respect those quotes. -/
theorem superhedgingPriceForGains_isLUB_quoteCalibrated (hP : ∀ ω, 0 < P {ω})
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T H p) (Y : Ω → ℝ) :
    IsLUB ((fun R ↦ ∫ ω, Y ω ∂R) '' quoteCalibratedMartingaleMeasures 𝓕 P S T H p)
      (superhedgingPriceForGains (quotedGainsSubmodule 𝓕 S T H p) Y) := by
  let _ := Fintype.ofFinite Ω
  have hL := superhedgingPriceForGains_isLUB_positive
    (mem_pricingProbVectorsForGains_of_quoteCalibrated hQ) (hQ.1.positive_state_weights hP) Y
  refine ⟨?_, fun b hb ↦ hL.2 ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    have := hR.1.isProb
    change (∫ ω, Y ω ∂R) ≤ _
    rw [integral_fintype (μ := R) (f := Y) Integrable.of_finite]
    simpa only [smul_eq_mul] using hL.1 ⟨fun ω ↦ R.real {ω},
      ⟨mem_pricingProbVectorsForGains_of_quoteCalibrated hR, hR.1.positive_state_weights hP⟩, rfl⟩
  · rintro _ ⟨q, ⟨hq, hqpos⟩, rfl⟩
    obtain ⟨R, hR, hmass⟩ := exists_quoteCalibratedMartingaleMeasures_of_pricingProbVector
      (fun _ hn ↦ hQ.1.adapted hn) hP hq hqpos
    have := hR.1.isProb
    refine hb ⟨R, hR, ?_⟩
    change (∫ ω, Y ω ∂R) = ∑ ω, q ω * Y ω
    rw [integral_fintype (μ := R) (f := Y) Integrable.of_finite]
    simp only [smul_eq_mul, hmass]

/-- On the full-support finite state space a genuine trading strategy attains the hedge
capital, with bounded predictable holdings and finitely many static positions. -/
theorem exists_quotedSuperhedge_at_price (hP : ∀ ω, 0 < P {ω})
    (hQ : Q ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T H p) (Y : Ω → ℝ) :
    ∃ (φ : ℕ → Ω → F) (θ : κ →₀ ℝ), (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      ∀ ω, Y ω ≤ superhedgingPriceForGains (quotedGainsSubmodule 𝓕 S T H p) Y +
        (martingaleTransform φ S T ω + ∑ k ∈ θ.support, θ k * (H k ω - p k)) := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨g, hg, hwealth⟩ := exists_gain_at_superhedgingPriceForGains
    (mem_pricingProbVectorsForGains_of_quoteCalibrated hQ) (hQ.1.positive_state_weights hP) Y
  obtain ⟨φ, θ, hφ, hb, rfl⟩ := mem_quotedGainsSubmodule_iff.mp hg
  exact ⟨φ, θ, hφ, hb, hwealth⟩

/-- In the two-date market with a quoted terminal law, the calibrated expectation
supremum is the least cash capital of an admissible semistatic superhedge. -/
theorem semistaticSuperhedging_isLeast {S : ℕ → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hP : ∀ ω, 0 < P {ω}) (hQ : Q ∈ calibratedMartingaleMeasures 𝓕 P S ν) (Y : Ω → ℝ) :
    IsLeast {x | ∃ ψ : SemistaticStrategy Ω, ψ.Admissible 𝓕 ν ∧ ∀ ω, Y ω ≤ x + ψ.gain S ν ω}
      (sSup ((fun R ↦ ∫ ω, Y ω ∂R) '' calibratedMartingaleMeasures 𝓕 P S ν)) := by
  have hcal := hQ
  rw [← quoteCalibratedMartingaleMeasures_terminalIndicator] at hcal
  have hL := superhedgingPriceForGains_isLUB_quoteCalibrated hP hcal Y
  rw [quoteCalibratedMartingaleMeasures_terminalIndicator] at hL
  rw [hL.csSup_eq ⟨_, ⟨Q, hQ, rfl⟩⟩]
  obtain ⟨φ, θ, hφ, hb, hY⟩ := exists_quotedSuperhedge_at_price hP hcal Y
  let g (ω : Ω) := martingaleTransform φ S 1 ω +
    ∑ A ∈ θ.support, θ A * (terminalIndicator (S 1) A ω - ν.real A.1)
  have hg : g ∈ terminalMarginalGains 𝓕 S ν :=
    mem_quotedGainsSubmodule_iff.mpr ⟨φ, θ, hφ, hb, rfl⟩
  obtain ⟨ψ, hψ, he⟩ := mem_terminalMarginalGains_iff.mp hg
  refine ⟨⟨ψ, hψ, by simpa only [← he] using hY⟩, ?_⟩
  rintro x ⟨φ, hφ, hbound⟩
  apply hL.2
  rintro _ ⟨R, hR, rfl⟩
  have := hR.1.isProb
  obtain ⟨hI, hzero⟩ := integrable_and_integral_semistaticGain hR hφ
  calc
    (∫ ω, Y ω ∂R) ≤ ∫ ω, x + φ.gain S ν ω ∂R :=
      integral_mono Integrable.of_finite ((integrable_const _).add hI) hbound
    _ = x := by
      rw [integral_add (integrable_const _) hI, integral_const, probReal_univ, one_smul,
        hzero, add_zero]

end MathFinLib
