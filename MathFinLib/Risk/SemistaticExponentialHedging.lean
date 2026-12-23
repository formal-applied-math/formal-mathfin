/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Pricing.Calibration.Problem
public import MathFinLib.Pricing.FTAP.SemistaticFinite
public import MathFinLib.Risk.ExponentialIndifference
import MathFinLib.Pricing.Calibration.Potentials

/-!
# Exponential hedging with a quoted terminal law

On finite states with full physical support, a calibrated EMM automatically has finite
relative entropy. Minimizing the exponential risk over admissible semistatic gains produces
a calibrated EMM by tilting the physical law with the optimally hedged liability. With
zero liability this minimizes relative entropy over the calibrated EMMs. For a sold claim,
the exponential indifference price maximizes its calibrated expectation less an entropy
penalty measured from that minimum.

The last section has no finiteness. It is about the calibration to three marginals and a conditional
mean of `Pricing/Calibration/Problem.lean`, without a liability. If a calibrated law `Q` has
integrable Schrödinger potentials relative to the investor's view `R`, then `-1/γ` times these
potentials is the optimal portfolio, and its entropic risk is `-H(Q | R) / γ`. For a martingale with
one quoted law this duality is due to Nutz, Wiesel and Zhao. For which laws there are integrable
potentials is the question of `Pricing/Calibration/Potentials.lean`.

## Main definitions

* `CalibrationProblem.semistaticGains` is the space of the gains of semistatic portfolios that are
  bought at the prices of three smiles.

## Main results

* `noSemistaticArbitrage_iff_finiteEntropyCalibrated_of_finite` gives the finite-state criterion.
* `semistaticExponentialHedge_duality_of_finite` gives an admissible hedge and a calibrated dual
  optimizer.
* `exponentialSellerPrice_isGreatest_calibrated` gives the seller's indifference price and a
  minimum-entropy calibrated EMM.
* `eq_exponentialSellerPrice_iff_semistatic` gives the utility indifference equation for
  the actual admissible strategies.
* `CalibrationProblem.IsPotential.isLeast_entropicRisk` gives the optimal portfolio for exponential
  utility from Schrödinger potentials.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §4.9.
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], Propositions 1.1–1.2 and Theorem 1.3.
  The results on `calibratedMartingaleMeasures` use full support and a finite state space with
  bounded predictable holdings.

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

/-! ### Three marginals and a conditional mean, on any state space -/

namespace CalibrationProblem

variable {𝒳 𝒱 𝒴 E : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {R Q : Measure ((𝒳 × 𝒱) × 𝒴)}

/-- The gains of the semistatic portfolios that are bought at the prices of the smiles: the payoff
less `∫ f dμ + ∫ g dθ + ∫ h dν`. The static payoffs are integrable, and the gain of the dynamic
position is integrable under `Q`. -/
noncomputable def semistaticGains (C : CalibrationProblem 𝒳 𝒱 𝒴 E) (Q : Measure ((𝒳 × 𝒱) × 𝒴)) :
    Submodule ℝ ((𝒳 × 𝒱) × 𝒴 → ℝ) where
  carrier := {k | ∃ (f : 𝒳 → ℝ) (g : 𝒱 → ℝ) (h : 𝒴 → ℝ) (p : 𝒳 × 𝒱 → E →L[ℝ] ℝ), Measurable p ∧
    Integrable f C.μ ∧ Integrable g C.θ ∧ Integrable h C.ν ∧ Integrable (C.gain p) Q ∧
    k = fun ω ↦ C.payoff f g h p ω - (∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν)}
  zero_mem' := ⟨0, 0, 0, 0, measurable_const, integrable_zero _ _ _, integrable_zero _ _ _,
    integrable_zero _ _ _, (integrable_zero _ _ _).congr (.of_forall fun ω ↦ by simp [gain]),
    by ext ω; simp [payoff, gain]⟩
  add_mem' := by
    rintro _ _ ⟨f, g, h, p, hp, hf, hg, hh, hi, rfl⟩ ⟨f', g', h', p', hp', hf', hg', hh', hi', rfl⟩
    refine ⟨f + f', g + g', h + h', p + p', hp.add hp', hf.add hf', hg.add hg', hh.add hh',
      (hi.add hi').congr (.of_forall fun ω ↦ by simp [gain]), ?_⟩
    ext ω
    simp only [Pi.add_apply, payoff, gain, integral_add hf hf', integral_add hg hg',
      integral_add hh hh', add_apply]
    ring
  smul_mem' := by
    rintro c _ ⟨f, g, h, p, hp, hf, hg, hh, hi, rfl⟩
    refine ⟨c • f, c • g, c • h, c • p, hp.const_smul c, hf.smul c, hg.smul c, hh.smul c,
      (hi.smul c).congr (.of_forall fun ω ↦ by simp [gain]), ?_⟩
    ext ω
    simp only [Pi.smul_apply, payoff, gain, smul_eq_mul, smul_apply, integral_const_mul]
    ring

omit [BorelSpace E] in
/-- **Schrödinger potentials are the optimal hedge for exponential utility.** An investor with the
view `R` and the risk aversion `γ` buys semistatic portfolios at the prices of the smiles. Let `Q`
be a calibrated law of finite entropy with potentials whose static parts are integrable, and let `R`
charge nothing that `μ ⊗ θ ⊗ ν` does not charge. Then no portfolio has a smaller entropic risk than
`-1/γ` times the potentials, and that risk is `-H(Q | R) / γ`. The normalised marginal utility of
the optimal gain is the density of `Q`. -/
theorem IsPotential.isLeast_entropicRisk {C : CalibrationProblem 𝒳 𝒱 𝒴 E} [IsProbabilityMeasure R]
    {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {h : 𝒴 → ℝ} {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (H : C.IsPotential R Q f g h p)
    (hRP : R ≪ C.prior) (hQ : Q ∈ C.laws) (hfin : klDiv Q R ≠ ∞) (hf : Integrable f C.μ)
    (hg : Integrable g C.θ) (hh : Integrable h C.ν) (hi : Integrable (C.gain p) Q) {γ : ℝ}
    (hγ : 0 < γ) :
    let k := fun ω ↦ -(C.payoff f g h p ω - (∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν)) / γ
    k ∈ entropicHedgeDomain R (C.semistaticGains Q) 0 γ ∧
      (R.tilted fun ω ↦ γ * (0 - k) ω) = Q ∧
      entropicRisk (0 - k) R γ = -(klDiv Q R).toReal / γ ∧
      IsLeast ((fun k ↦ entropicRisk (0 - k) R γ) ''
        entropicHedgeDomain R (C.semistaticGains Q) 0 γ) (-(klDiv Q R).toReal / γ) := by
  intro k
  have := C.isProbabilityMeasure_of_mem_laws hQ
  have hQR : Q ≪ R := (klDiv_ne_top_iff.1 hfin).1
  have hexp := H.integral_exp hRP hQR
  set c := ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν
  have hk : (fun ω ↦ γ * (0 - k) ω) = fun ω ↦ C.payoff f g h p ω - c := by
    ext ω
    simp only [k, Pi.sub_apply, Pi.zero_apply]
    field_simp
    ring
  have hmem : k ∈ C.semistaticGains Q := by
    have : k = -γ⁻¹ • fun ω ↦ C.payoff f g h p ω - c := by
      ext ω
      simp only [k, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ ⟨f, g, h, p, H.measurable_p, hf, hg, hh, hi, rfl⟩
  have hdom : k ∈ entropicHedgeDomain R (C.semistaticGains Q) 0 γ := by
    refine ⟨hmem, (hexp.1.div_const (Real.exp c)).congr (.of_forall fun ω ↦ ?_)⟩
    simp only [congr_fun hk ω, Real.exp_sub]
  have htilt : (R.tilted fun ω ↦ γ * (0 - k) ω) = Q := by
    rw [hk, Measure.tilted, ← Measure.withDensity_rnDeriv_eq Q R hQR]
    refine withDensity_congr_ae ?_
    filter_upwards [hRP.ae_le H.rnDeriv_eq] with ω hω
    rw [hω]
    congr 1
    simp only [Real.exp_sub, integral_div, hexp.2]
    field_simp
  have hfair (k' : (𝒳 × 𝒱) × 𝒴 → ℝ) (hk' : k' ∈ C.semistaticGains Q) :
      Integrable k' Q ∧ ∫ ω, k' ω ∂Q = 0 := by
    obtain ⟨f', g', h', p', hp', hf', hg', hh', hi', rfl⟩ := hk'
    obtain ⟨h₁, h₂⟩ := C.integrable_and_integral_payoff hQ hf' hg' hh' hp' hi'
    refine ⟨h₁.sub (integrable_const _), ?_⟩
    rw [integral_sub h₁ (integrable_const _), h₂, integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨-, h₁, h₂, -⟩ := exponentialHedge_duality_of_tilt hγ hdom (integrable_zero _ _ _)
    (by rw [htilt]; exact hfair)
  have hval : entropicRisk (0 - k) R γ = -(klDiv Q R).toReal / γ := by
    rw [htilt] at h₁
    rw [← h₂.csInf_eq, ← hedgedEntropicRisk, ← h₁]
    simp [div_eq_inv_mul]
  exact ⟨hdom, htilt, hval, hval ▸ h₂⟩

end CalibrationProblem

end MathFinLib
