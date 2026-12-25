/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.Calibration.Problem
public import MathFinLib.Probability.Laws.Entropy.Projection
import MathFinLib.Probability.Analysis.MarginalIntegrals
import MathFinLib.Probability.Analysis.PrescribedMean
import MathFinLib.Probability.Analysis.SuperlinearWeight
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The calibrated laws and their relative entropy

What the entropy projection needs to know about the set of calibrated laws, two reductions for
the reference law, and a test on the three marginals under which a calibrated law exists.

*The constraints.* The calibrated laws form a convex set, which is closed under `L¹` convergence of
densities, and countably many test functions describe it. Closedness needs no bound on the
entropies: all laws of the set have the same marginals, so the integrals of `T(Y)`, `s₁(X)`, `s₂(V)`
over an event converge with its probability (`tendsto_setIntegral_comp_of_map_eq`).

*Restriction.* Let the reference law `R` have the null sets of some product measure. If a coupling
of `μ`, `θ`, `ν` is absolutely continuous with respect to `R`, then `μ ⊗ θ ⊗ ν` is, and every such
coupling is absolutely continuous with respect to `μ ⊗ θ ⊗ ν`. So only the part of `R` inside the
supports of the marginals matters.

*Tilting.* `R` can be replaced by a law `R'` with density `exp (-(w₁(X) + w₂(V) + w₃(Y)))`, where
the weights are integrable for the marginals and grow so fast that `R'` has all exponential
moments of `T(Y)`, `s₁(X)`, `s₂(V)`. All couplings change their entropy by the same constant, so
the law of least entropy stays the same, and the potentials change by the weights.

*A test on the marginals.* A calibrated law is wanted that charges all that `μ ⊗ θ ⊗ ν` charges. The
simplest candidate has a density that is affine in `S(X, V)`: let `m` be the mean of `T(Y)` and
take `1 + ψ(Y) (S(X, V) - m)`, where the bounded function `ψ` has values in the dual space, mean
zero, and `ψ(Y) e T(Y)` has the mean `e`. With this density `T(Y)` has the conditional mean
`m + (S(X, V) - m)`, and the marginals do not change if `S(X, V)` has the mean `m`. What remains to
be checked is that the density is positive (`IsCalibratingWeight`). There is always such a `ψ` if
the law of `T(Y)` is not carried by a hyperplane, and the density is then positive as soon as
`S(X, V)` is close enough to `m`. The test is only sufficient; it implies that `S(X, V)` is
bounded. For the calibration to SPX and VIX with compact smiles this is Theorem 1.1 of Liu (2026),
with the covariance `Σ` of `T(Y)` and `ψ(y) = Σ⁻¹ (T(y) - m)`.

## Main definitions

* `CalibrationProblem.IsCalibratingWeight`: the test.
* `CalibrationProblem.weightedLaw`: the law with the density `1 + ψ(Y) (S(X, V) - m)`.

## Main results

* `CalibrationProblem.convex_laws`, `CalibrationProblem.isEntropyClosed_laws`: the calibrated laws
  form a convex set, and an `L¹(R)` limit of their densities is the density of a calibrated law.
* `CalibrationProblem.exists_tests`: countably many bounded payoffs decide whether a law is
  calibrated.
* `CalibrationProblem.condExp_gain`: an integrable gain has conditional mean zero.
* `CalibrationProblem.integrable_and_integral_payoff`: the price of a semistatic portfolio.
* `CalibrationProblem.prior_ac_of_isEquivProd`, `CalibrationProblem.ac_prior_of_isEquivProd`:
  restriction.
* `CalibrationProblem.exists_isTiltedReference`,
  `CalibrationProblem.IsTiltedReference.toReal_klDiv`,
  `CalibrationProblem.IsTiltedReference.isPotential`: tilting.
* `CalibrationProblem.IsPotential.prior_ac`: a law with potentials charges every event that
  `μ ⊗ θ ⊗ ν` charges.
* `CalibrationProblem.integral_T_eq_of_mem_laws`: `T(Y)` and `S(X, V)` must have the same mean.
* `CalibrationProblem.IsCalibratingWeight.weightedLaw_mem_laws`,
  `CalibrationProblem.IsCalibratingWeight.smul_prior_le_weightedLaw`,
  `CalibrationProblem.IsCalibratingWeight.exists_weightedLaw_le`,
  `CalibrationProblem.IsCalibratingWeight.klDiv_weightedLaw_ne_top`: with a calibrating weight the
  weighted law is calibrated, its density lies between two positive constants, and it has finite
  entropy as soon as `μ ⊗ θ ⊗ ν` has.
* `CalibrationProblem.IsCalibratingWeight.nondegenerate`,
  `CalibrationProblem.IsCalibratingWeight.exists_norm_S_le`: what a calibrating weight implies.
* `CalibrationProblem.Nondegenerate.exists_isCalibratingWeight`: one weight serves all laws of `X`
  and `V` for which `S(X, V)` has the right mean and a small spread.

## References

* [M. Nutz and J. Wiesel, *On the martingale Schrödinger bridge between two
  distributions*][NutzWiesel2024]

* [Z. Liu, *Integrable potentials for joint SPX and VIX calibration*][Liu2026SpxVix], Theorem
  1.1, preprint

## Tags

calibration, entropy projection, relative entropy, exponential tilting, reference measure,
Schrödinger potentials, MSC 94A17, MSC 60E05, MSC 91G20, JEL G13
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal

namespace MathFinLib

namespace CalibrationProblem

variable {𝒳 𝒱 𝒴 E : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [MeasurableSpace E]

section Laws

variable [NormedSpace ℝ E] (C : CalibrationProblem 𝒳 𝒱 𝒴 E) {Q R : Measure ((𝒳 × 𝒱) × 𝒴)}

omit [NormedSpace ℝ E] in
/-- `T(Y) - S(X, V)` is integrable under every coupling. -/
theorem integrable_T_sub_S (hQ : IsCoupling C.μ C.θ C.ν Q) :
    Integrable (fun ω ↦ C.T ω.2 - C.S ω.1) Q :=
  (hQ.integrable_Y C.integrable_T).sub
    ((hQ.integrable_X C.integrable_s₁).add (hQ.integrable_V C.integrable_s₂))

/-- Mixtures of calibrated laws are calibrated. -/
theorem convex_laws : Convex ℝ≥0∞ C.laws := by
  intro Q hQ Q' hQ' a b _ _ hab
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  refine ⟨⟨?_, ?_, ?_⟩, fun A hA ↦ ?_⟩
  · rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul, hQ.1.map_X,
      hQ'.1.map_X, ← add_smul, hab, one_smul] <;> fun_prop
  · rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul, hQ.1.map_V,
      hQ'.1.map_V, ← add_smul, hab, one_smul] <;> fun_prop
  · rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul, hQ.1.map_Y,
      hQ'.1.map_Y, ← add_smul, hab, one_smul] <;> fun_prop
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, integral_add_measure
    ((C.integrable_T_sub_S hQ.1).integrableOn.smul_measure ha)
    ((C.integrable_T_sub_S hQ'.1).integrableOn.smul_measure hb), integral_smul_measure,
    integral_smul_measure, hQ.2 A hA, hQ'.2 A hA, smul_zero, smul_zero, add_zero]

/-- The conditional mean of `T(Y) - S(X, V)` under a calibrated law is zero. -/
theorem condExp_T_sub_S [CompleteSpace E] (hQ : Q ∈ C.laws) :
    Q[fun ω ↦ C.T ω.2 - C.S ω.1 | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0 := by
  have := C.isProbabilityMeasure_of_mem_laws hQ
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
    (C.integrable_T_sub_S hQ.1) (fun _ _ _ ↦ integrableOn_zero) ?_
    aestronglyMeasurable_zero).symm
  rintro _ ⟨A, hA, rfl⟩ -
  simp [hQ.2 A hA]

variable [FiniteDimensional ℝ E]

/-- Under a calibrated law an integrable gain has conditional mean zero. The position need not be
bounded. -/
theorem condExp_gain (hQ : Q ∈ C.laws) {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (hp : Measurable p)
    (hi : Integrable (C.gain p) Q) :
    Q[C.gain p | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.proper_real (E →L[ℝ] ℝ)
  have hp' : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      fun ω : (𝒳 × 𝒱) × 𝒴 ↦ p ω.1 :=
    hp.stronglyMeasurable.comp_measurable (comap_measurable _)
  refine (condExp_bilin_of_stronglyMeasurable_left (.id ℝ (E →L[ℝ] ℝ)) hp' hi
    (C.integrable_T_sub_S hQ.1)).trans ?_
  filter_upwards [C.condExp_T_sub_S hQ] with ω hω
  simp [hω]

/-- Under a calibrated law an integrable gain has mean zero. -/
theorem integral_gain_eq_zero (hQ : Q ∈ C.laws) {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (hp : Measurable p)
    (hi : Integrable (C.gain p) Q) : ∫ ω, C.gain p ω ∂Q = 0 := by
  have := C.isProbabilityMeasure_of_mem_laws hQ
  rw [← integral_condExp measurable_fst.comap_le, integral_congr_ae (C.condExp_gain hQ hp hi)]
  simp

/-- The price of a payoff with integrable static part and integrable gain, under any calibrated
law: the dynamic position does not contribute. -/
theorem integrable_and_integral_payoff (hQ : Q ∈ C.laws) {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {h : 𝒴 → ℝ}
    {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (hf : Integrable f C.μ) (hg : Integrable g C.θ)
    (hh : Integrable h C.ν) (hp : Measurable p) (hi : Integrable (C.gain p) Q) :
    Integrable (C.payoff f g h p) Q ∧
      ∫ ω, C.payoff f g h p ω ∂Q = ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν := by
  have h₁ := hQ.1.integrable_X hf
  have h₂ := hQ.1.integrable_V hg
  have h₃ := hQ.1.integrable_Y hh
  have he : C.payoff f g h p =
    (((fun ω ↦ f ω.1.1) + fun ω ↦ g ω.1.2) + fun ω ↦ h ω.2) + C.gain p := rfl
  refine ⟨((h₁.add h₂).add h₃).add hi, ?_⟩
  rw [he, integral_add' ((h₁.add h₂).add h₃) hi, integral_add' (h₁.add h₂) h₃,
    integral_add' h₁ h₂, hQ.1.integral_X hf.1, hQ.1.integral_V hg.1, hQ.1.integral_Y hh.1,
    C.integral_gain_eq_zero hQ hp hi, add_zero]

/-- The price of a payoff with integrable static part and bounded position, under any calibrated
law. -/
theorem integral_payoff [BorelSpace E] (hQ : Q ∈ C.laws) {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {h : 𝒴 → ℝ}
    {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (hf : Integrable f C.μ) (hg : Integrable g C.θ)
    (hh : Integrable h C.ν) (hp : Measurable p) (hb : ∃ K, ∀ z, ‖p z‖ ≤ K) :
    ∫ ω, C.payoff f g h p ω ∂Q = ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν :=
  (C.integrable_and_integral_payoff hQ hf hg hh hp (C.integrable_gain hQ.1 hp hb)).2

/-! ### Closedness -/

/-- **The constraints are closed**: an `L¹(R)` limit of densities of calibrated laws is the density
of a calibrated law. -/
theorem isEntropyClosed_laws [IsFiniteMeasure R] : IsEntropyClosed R C.laws := by
  have := FiniteDimensional.completeSpace ℝ E
  refine .of_forall_tendsto fun Q Q₀ hQ hQR _ hQ₀R hlim ↦ ?_
  have hprob (n : ℕ) := C.isProbabilityMeasure_of_mem_laws (hQ n)
  -- the probability of every event converges
  have hev (B : Set ((𝒳 × 𝒱) × 𝒴)) (hB : MeasurableSet B) :
      Tendsto (fun n ↦ (Q n).real B) atTop (𝓝 (Q₀.real B)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim)
    have h₁ : Integrable (fun ω ↦ ((Q n).rnDeriv R ω).toReal) R := Measure.integrable_toReal_rnDeriv
    have h₂ : Integrable (fun ω ↦ (Q₀.rnDeriv R ω).toReal) R := Measure.integrable_toReal_rnDeriv
    rw [← Measure.setIntegral_toReal_rnDeriv (hQR n), ← Measure.setIntegral_toReal_rnDeriv hQ₀R,
      ← integral_sub h₁.integrableOn h₂.integrableOn]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral (h₁.sub h₂).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _))
  have hX := map_eq_of_tendsto (by fun_prop) hev fun n ↦ (hQ n).1.map_X
  have hV := map_eq_of_tendsto (by fun_prop) hev fun n ↦ (hQ n).1.map_V
  have hY := map_eq_of_tendsto (by fun_prop) hev fun n ↦ (hQ n).1.map_Y
  have hQ₀ : IsCoupling C.μ C.θ C.ν Q₀ := ⟨hX, hV, hY⟩
  refine ⟨hQ₀, fun A hA ↦ ?_⟩
  -- so do the integrals of `T(Y)`, `s₁(X)` and `s₂(V)` over an event
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set ((𝒳 × 𝒱) × 𝒴)) := measurable_fst hA
  have h₁ := tendsto_setIntegral_comp_of_map_eq (by fun_prop) (fun n ↦ (hQ n).1.map_X) hX hev
    C.integrable_s₁ hA'
  have h₂ := tendsto_setIntegral_comp_of_map_eq (by fun_prop) (fun n ↦ (hQ n).1.map_V) hV hev
    C.integrable_s₂ hA'
  have h₃ := tendsto_setIntegral_comp_of_map_eq (by fun_prop) (fun n ↦ (hQ n).1.map_Y) hY hev
    C.integrable_T hA'
  have hsplit {Q' : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ' : IsCoupling C.μ C.θ C.ν Q') :
      ∫ ω in Prod.fst ⁻¹' A, (C.T ω.2 - C.S ω.1) ∂Q' = ∫ ω in Prod.fst ⁻¹' A, C.T ω.2 ∂Q' -
        (∫ ω in Prod.fst ⁻¹' A, C.s₁ ω.1.1 ∂Q' + ∫ ω in Prod.fst ⁻¹' A, C.s₂ ω.1.2 ∂Q') := by
    have h₁ := (hQ'.integrable_X C.integrable_s₁).integrableOn (s := Prod.fst ⁻¹' A)
    have h₂ := (hQ'.integrable_V C.integrable_s₂).integrableOn (s := Prod.fst ⁻¹' A)
    have h₃ := (hQ'.integrable_Y C.integrable_T).integrableOn (s := Prod.fst ⁻¹' A)
    rw [← integral_add h₁ h₂]
    exact integral_sub h₃ (h₁.add h₂)
  rw [hsplit hQ₀]
  refine tendsto_nhds_unique (h₃.sub (h₁.add h₂)) ?_
  simp_rw [← fun n ↦ hsplit (hQ n).1, fun n ↦ (hQ n).2 A hA]
  exact tendsto_const_nhds

/-! ### Countably many test functions -/

section Tests

variable [BorelSpace E]

/-- The indicator of an event minus its probability. -/
private noncomputable def centredIndicator {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    (A : Set α) (a : α) : ℝ :=
  A.indicator 1 a - ρ.real A

private lemma measurable_centredIndicator {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    {A : Set α} (hA : MeasurableSet A) : Measurable (centredIndicator ρ A) :=
  (measurable_one.indicator hA).sub_const _

private lemma abs_centredIndicator_le {α : Type*} [MeasurableSpace α] (ρ : Measure α) (A : Set α)
    (a : α) : |centredIndicator ρ A a| ≤ 1 + |ρ.real A| := by
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  by_cases h : a ∈ A <;> simp [h]

/-- The centred indicator has mean zero. -/
private lemma integrable_centredIndicator {𝒲 : Type*} [MeasurableSpace 𝒲] (ρ : Measure 𝒲)
    [IsProbabilityMeasure ρ] {A : Set 𝒲} (hA : MeasurableSet A) :
    Integrable (centredIndicator ρ A) ρ ∧ ∫ w, centredIndicator ρ A w ∂ρ = 0 := by
  have h₁ : Integrable (A.indicator (1 : 𝒲 → ℝ)) ρ :=
    (integrable_const (1 : ℝ)).indicator hA
  refine ⟨h₁.sub (integrable_const _), ?_⟩
  simp only [centredIndicator]
  rw [integral_sub h₁ (integrable_const _), integral_indicator_one hA]
  simp

/-- Events of a π-system that generates the σ-algebra determine the law of `π`. -/
private lemma map_eq_of_forall_integral_centredIndicator {Ω 𝒲 : Type*} [MeasurableSpace Ω]
    [m𝒲 : MeasurableSpace 𝒲] {Q : Measure Ω} [IsProbabilityMeasure Q] {ρ : Measure 𝒲}
    [IsProbabilityMeasure ρ] {π : Ω → 𝒲} (hπ : Measurable π) {S : Set (Set 𝒲)} (hS : IsPiSystem S)
    (hm : m𝒲 = MeasurableSpace.generateFrom S)
    (h : ∀ A ∈ S, ∫ ω, centredIndicator ρ A (π ω) ∂Q = 0) : Q.map π = ρ := by
  have : IsProbabilityMeasure (Q.map π) := inferInstance
  refine ext_of_generate_finite S hm hS (fun A hA ↦ ?_) (by simp)
  have hA' : MeasurableSet A := hm ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hi : Integrable (fun ω ↦ A.indicator (1 : 𝒲 → ℝ) (π ω)) Q :=
    .of_bound ((measurable_one.indicator hA').comp hπ).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by by_cases h : π ω ∈ A <;> simp [h])
  have h₁ : ∫ ω, A.indicator (1 : 𝒲 → ℝ) (π ω) ∂Q = Q.real (π ⁻¹' A) :=
    integral_indicator_one (hπ hA')
  have h₂ : ∫ ω, (A.indicator (1 : 𝒲 → ℝ) (π ω) - ρ.real A) ∂Q = 0 := h A hA
  rw [integral_sub hi (integrable_const _), h₁, integral_const, probReal_univ, one_smul,
    sub_eq_zero, ← map_measureReal_apply hπ hA'] at h₂
  exact (measureReal_eq_measureReal_iff).1 h₂

/-- The test function that checks the probability of `{X ∈ A}`. -/
private noncomputable def testX (A : Set 𝒳) : (𝒳 × 𝒱) × 𝒴 → ℝ :=
  C.payoff (centredIndicator C.μ A) 0 0 0

/-- The test function that checks the probability of `{V ∈ A}`. -/
private noncomputable def testV (A : Set 𝒱) : (𝒳 × 𝒱) × 𝒴 → ℝ :=
  C.payoff 0 (centredIndicator C.θ A) 0 0

/-- The test function that checks the probability of `{Y ∈ A}`. -/
private noncomputable def testY (A : Set 𝒴) : (𝒳 × 𝒱) × 𝒴 → ℝ :=
  C.payoff 0 0 (centredIndicator C.ν A) 0

/-- The test function that checks the mean of `ℓ (T(Y) - S(X, V))` on `{(X, V) ∈ A}`. -/
private noncomputable def testZ (A : Set (𝒳 × 𝒱)) (ℓ : E →L[ℝ] ℝ) : (𝒳 × 𝒱) × 𝒴 → ℝ :=
  C.payoff 0 0 0 (A.indicator fun _ ↦ ℓ)

omit [BorelSpace E] in
private lemma testX_mem {A : Set 𝒳} (hA : MeasurableSet A) : C.testX A ∈ C.boundedPayoffs :=
  ⟨_, 0, 0, 0, ⟨measurable_centredIndicator _ hA, measurable_const, measurable_const,
    measurable_const, ⟨_, abs_centredIndicator_le _ A⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩,
    rfl⟩

omit [BorelSpace E] in
private lemma testV_mem {A : Set 𝒱} (hA : MeasurableSet A) : C.testV A ∈ C.boundedPayoffs :=
  ⟨0, _, 0, 0, ⟨measurable_const, measurable_centredIndicator _ hA, measurable_const,
    measurable_const, ⟨0, by simp⟩, ⟨_, abs_centredIndicator_le _ A⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩,
    rfl⟩

omit [BorelSpace E] in
private lemma testY_mem {A : Set 𝒴} (hA : MeasurableSet A) : C.testY A ∈ C.boundedPayoffs :=
  ⟨0, 0, _, 0, ⟨measurable_const, measurable_const, measurable_centredIndicator _ hA,
    measurable_const, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨_, abs_centredIndicator_le _ A⟩, ⟨0, by simp⟩⟩,
    rfl⟩

omit [BorelSpace E] in
private lemma testZ_mem {A : Set (𝒳 × 𝒱)} (hA : MeasurableSet A) (ℓ : E →L[ℝ] ℝ) :
    C.testZ A ℓ ∈ C.boundedPayoffs :=
  ⟨0, 0, 0, _, ⟨measurable_const, measurable_const, measurable_const,
    measurable_const.indicator hA, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩,
    ⟨‖ℓ‖, fun z ↦ by by_cases h : z ∈ A <;> simp [h]⟩⟩, rfl⟩

/-- **Countably many test functions** decide whether a law under which `size` is integrable is
calibrated. -/
theorem exists_tests [MeasurableSpace.CountablyGenerated 𝒳] [MeasurableSpace.CountablyGenerated 𝒱]
    [MeasurableSpace.CountablyGenerated 𝒴] :
    ∃ u : ℕ → (𝒳 × 𝒱) × 𝒴 → ℝ, (∀ i, u i ∈ C.boundedPayoffs) ∧
      ∀ Q : Measure ((𝒳 × 𝒱) × 𝒴), IsProbabilityMeasure Q → Integrable C.size Q →
        (Q ∈ C.laws ↔ ∀ i, ∫ ω, u i ω ∂Q = 0) := by
  obtain ⟨S₁, hc₁, hπ₁, hu₁, hm₁⟩ := exists_countable_isPiSystem 𝒳
  obtain ⟨S₂, hc₂, hπ₂, hu₂, hm₂⟩ := exists_countable_isPiSystem 𝒱
  obtain ⟨S₃, hc₃, hπ₃, hu₃, hm₃⟩ := exists_countable_isPiSystem 𝒴
  obtain ⟨S₄, hc₄, hπ₄, hu₄, hm₄⟩ := exists_countable_isPiSystem (𝒳 × 𝒱)
  have hS₁ {A} (hA : A ∈ S₁) : MeasurableSet A :=
    hm₁ ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hS₂ {A} (hA : A ∈ S₂) : MeasurableSet A :=
    hm₂ ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hS₃ {A} (hA : A ∈ S₃) : MeasurableSet A :=
    hm₃ ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hS₄ {A} (hA : A ∈ S₄) : MeasurableSet A := by
    rw [hm₄]; exact MeasurableSpace.measurableSet_generateFrom hA
  -- the coordinates of `E`
  let b := Module.finBasis ℝ E
  let ℓ (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let U : Set ((𝒳 × 𝒱) × 𝒴 → ℝ) := C.testX '' S₁ ∪ C.testV '' S₂ ∪ C.testY '' S₃ ∪
    ⋃ i, (fun A ↦ C.testZ A (ℓ i)) '' S₄
  have hUc : U.Countable := ((hc₁.image _).union (hc₂.image _)).union (hc₃.image _) |>.union
    (countable_iUnion fun i ↦ hc₄.image _)
  have hUm (φ) (hφ : φ ∈ U) : φ ∈ C.boundedPayoffs := by
    rcases hφ with ((⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩) | ⟨A, hA, rfl⟩) | hφ
    · exact C.testX_mem (hS₁ hA)
    · exact C.testV_mem (hS₂ hA)
    · exact C.testY_mem (hS₃ hA)
    · obtain ⟨i, A, hA, rfl⟩ := mem_iUnion.1 hφ
      exact C.testZ_mem (hS₄ hA) _
  obtain ⟨u, hu⟩ := hUc.exists_eq_range ⟨_, .inl (.inl (.inl ⟨univ, hu₁, rfl⟩))⟩
  refine ⟨u, fun i ↦ hUm _ (hu ▸ mem_range_self i), fun Q hQp hQi ↦ ?_⟩
  suffices Q ∈ C.laws ↔ ∀ φ ∈ U, ∫ ω, φ ω ∂Q = 0 by rw [this, hu, forall_mem_range]
  constructor
  · intro hQ φ hφ
    rcases hφ with ((⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩) | ⟨A, hA, rfl⟩) | hφ
    · obtain ⟨h₁, h₂⟩ := integrable_centredIndicator C.μ (hS₁ hA)
      exact (C.integral_payoff hQ h₁ (integrable_zero _ _ _) (integrable_zero _ _ _)
        (p := 0) measurable_const ⟨0, by simp⟩).trans (by simp [h₂])
    · obtain ⟨h₁, h₂⟩ := integrable_centredIndicator C.θ (hS₂ hA)
      exact (C.integral_payoff hQ (integrable_zero _ _ _) h₁ (integrable_zero _ _ _)
        (p := 0) measurable_const ⟨0, by simp⟩).trans (by simp [h₂])
    · obtain ⟨h₁, h₂⟩ := integrable_centredIndicator C.ν (hS₃ hA)
      exact (C.integral_payoff hQ (integrable_zero _ _ _) (integrable_zero _ _ _) h₁
        (p := 0) measurable_const ⟨0, by simp⟩).trans (by simp [h₂])
    · obtain ⟨i, A, hA, rfl⟩ := mem_iUnion.1 hφ
      exact (C.integral_payoff hQ (integrable_zero _ _ _) (integrable_zero _ _ _)
        (integrable_zero _ _ _) (measurable_const.indicator (hS₄ hA))
        ⟨‖ℓ i‖, fun z ↦ by by_cases h : z ∈ A <;> simp [h]⟩).trans (by simp)
  · intro h
    have hX := map_eq_of_forall_integral_centredIndicator (Q := Q) (ρ := C.μ) (π := fun ω ↦ ω.1.1)
      (by fun_prop) hπ₁ hm₁ fun A hA ↦ by
        simpa [testX, payoff, gain] using h _ (.inl (.inl (.inl ⟨A, hA, rfl⟩)))
    have hV := map_eq_of_forall_integral_centredIndicator (Q := Q) (ρ := C.θ) (π := fun ω ↦ ω.1.2)
      (by fun_prop) hπ₂ hm₂ fun A hA ↦ by
        simpa [testV, payoff, gain] using h _ (.inl (.inl (.inr ⟨A, hA, rfl⟩)))
    have hY := map_eq_of_forall_integral_centredIndicator (Q := Q) (ρ := C.ν) (π := fun ω ↦ ω.2)
      (by fun_prop) hπ₃ hm₃ fun A hA ↦ by
        simpa [testY, payoff, gain] using h _ (.inl (.inr ⟨A, hA, rfl⟩))
    have hQ : IsCoupling C.μ C.θ C.ν Q := ⟨hX, hV, hY⟩
    refine ⟨hQ, fun A hA ↦ b.ext_elem fun i ↦ ?_⟩
    have hi := C.integrable_T_sub_S hQ
    have hG : Integrable (fun ω ↦ ℓ i (C.T ω.2 - C.S ω.1)) Q := (ℓ i).integrable_comp hi
    have hbasic (A : Set (𝒳 × 𝒱)) (hA : A ∈ S₄) :
        ∫ ω in Prod.fst ⁻¹' A, ℓ i (C.T ω.2 - C.S ω.1) ∂Q = 0 := by
      rw [← h _ (.inr (mem_iUnion.2 ⟨i, A, hA, rfl⟩)),
        ← integral_indicator (measurable_fst (hS₄ hA))]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω.1 ∈ A <;> simp [testZ, payoff, gain, hω]
    -- the mean of the `i`-th coordinate is zero on every event of the π-system, hence on all
    have hall : ∫ ω in Prod.fst ⁻¹' A, ℓ i (C.T ω.2 - C.S ω.1) ∂Q = 0 := by
      induction A, hA using MeasurableSpace.induction_on_inter hm₄ hπ₄ with
      | empty => simp
      | basic A hA => exact hbasic A hA
      | compl A hA hA0 =>
        have h₁ := integral_add_compl (measurable_fst hA) hG
        have h₂ := hbasic univ hu₄
        rw [preimage_univ, setIntegral_univ] at h₂
        rwa [hA0, h₂, zero_add] at h₁
      | iUnion A hd hA hA0 =>
        rw [preimage_iUnion, integral_iUnion (fun n ↦ measurable_fst (hA n))
          (fun m n hmn ↦ (hd hmn).preimage _) hG.integrableOn]
        simp only [hA0, tsum_zero]
    have := (ℓ i).integral_comp_comm (hi.integrableOn (s := Prod.fst ⁻¹' A))
    rw [hall] at this
    simpa [ℓ] using this.symm

end Tests

end Laws

section Reference

variable {C : CalibrationProblem 𝒳 𝒱 𝒴 E} {Q R R' : Measure ((𝒳 × 𝒱) × 𝒴)}

/-! ### Restriction to the marginals -/

/-- The marginals are absolutely continuous with respect to the factors of a product measure, if
some law with these marginals is absolutely continuous with respect to the product. -/
private lemma marginals_ac {ρ₁ : Measure 𝒳} {ρ₂ : Measure 𝒱} {ρ₃ : Measure 𝒴}
    (hQ : IsCoupling C.μ C.θ C.ν Q) (h : Q ≪ (ρ₁.prod ρ₂).prod ρ₃) :
    C.μ ≪ ρ₁ ∧ C.θ ≪ ρ₂ ∧ C.ν ≪ ρ₃ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hQ.map_X]
    exact (h.map (by fun_prop)).trans (Measure.quasiMeasurePreserving_fst.comp
      Measure.quasiMeasurePreserving_fst).absolutelyContinuous
  · rw [← hQ.map_V]
    exact (h.map (by fun_prop)).trans (Measure.quasiMeasurePreserving_snd.comp
      Measure.quasiMeasurePreserving_fst).absolutelyContinuous
  · rw [← hQ.map_Y]
    exact (h.map (by fun_prop)).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous

/-- If `R` is equivalent to a product measure and some coupling is absolutely continuous with
respect to `R`, so is the product of the marginals. -/
theorem prior_ac_of_isEquivProd (hR : IsEquivProd R) (hQ : IsCoupling C.μ C.θ C.ν Q)
    (hQR : Q ≪ R) : C.prior ≪ R := by
  obtain ⟨ρ₁, ρ₂, ρ₃, _, _, _, hRρ, hρR⟩ := hR
  obtain ⟨h₁, h₂, h₃⟩ := marginals_ac hQ (hQR.trans hRρ)
  exact ((h₁.prod h₂).prod h₃).trans hρR

/-- There is an event that every coupling has with probability one, and on which `R` is absolutely
continuous with respect to the product of the marginals. -/
private lemma exists_restrict_ac_prior (hR : IsEquivProd R) (hPR : C.prior ≪ R) :
    ∃ D, MeasurableSet D ∧ (∀ Q, IsCoupling C.μ C.θ C.ν Q → Q Dᶜ = 0) ∧
      R.restrict D ≪ C.prior := by
  obtain ⟨ρ₁, ρ₂, ρ₃, _, _, _, hRρ, hρR⟩ := hR
  obtain ⟨h₁, h₂, h₃⟩ := marginals_ac C.isCoupling_prior (hPR.trans hRρ)
  obtain ⟨A₁, hA₁, hA₁', hac₁⟩ := exists_restrict_absolutelyContinuous h₁
  obtain ⟨A₂, hA₂, hA₂', hac₂⟩ := exists_restrict_absolutelyContinuous h₂
  obtain ⟨A₃, hA₃, hA₃', hac₃⟩ := exists_restrict_absolutelyContinuous h₃
  refine ⟨(A₁ ×ˢ A₂) ×ˢ A₃, (hA₁.prod hA₂).prod hA₃, fun Q hQ ↦ ?_, ?_⟩
  · have hX : ∀ᵐ ω ∂Q, ω.1.1 ∈ A₁ := hQ.measurePreserving_X.quasiMeasurePreserving.ae hA₁'
    have hV : ∀ᵐ ω ∂Q, ω.1.2 ∈ A₂ := hQ.measurePreserving_V.quasiMeasurePreserving.ae hA₂'
    have hY : ∀ᵐ ω ∂Q, ω.2 ∈ A₃ := hQ.measurePreserving_Y.quasiMeasurePreserving.ae hA₃'
    have : ∀ᵐ ω ∂Q, ω ∈ (A₁ ×ˢ A₂) ×ˢ A₃ := by
      filter_upwards [hX, hV, hY] with ω h₁ h₂ h₃
      exact ⟨⟨h₁, h₂⟩, h₃⟩
    exact this
  · refine (hRρ.restrict _).trans ?_
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
    exact (hac₁.prod hac₂).prod hac₃

/-- In that case every coupling that is absolutely continuous with respect to `R` is so with
respect to the product of the marginals. -/
theorem ac_prior_of_isEquivProd (hR : IsEquivProd R) (hQ : IsCoupling C.μ C.θ C.ν Q)
    (hQR : Q ≪ R) : Q ≪ C.prior := by
  obtain ⟨D, hD, hD', hac⟩ := exists_restrict_ac_prior hR (prior_ac_of_isEquivProd hR hQ hQR)
  have h : Q.restrict D = Q := Measure.restrict_eq_self_of_ae_mem (hD' Q hQ)
  exact h ▸ (hQR.restrict D).trans hac

/-! ### Tilting -/

/-- **Tilting**: there is a reference law with all exponential moments of `size`. -/
theorem exists_isTiltedReference [OpensMeasurableSpace E] [IsProbabilityMeasure R]
    (hR : IsEquivProd R) (hPR : C.prior ≪ R) :
    ∃ R' w₁ w₂ w₃, C.IsTiltedReference R R' w₁ w₂ w₃ := by
  obtain ⟨D, hD, hD', hac⟩ := exists_restrict_ac_prior hR hPR
  have hPD : C.prior ≪ R.restrict D := by
    rw [← Measure.restrict_eq_self_of_ae_mem (hD' _ C.isCoupling_prior)]
    exact hPR.restrict D
  have hne : NeZero (R.restrict D) := ⟨fun h ↦ by
    have h₁ : C.prior = 0 := Measure.absolutelyContinuous_zero_iff.1 (h ▸ hPD)
    exact IsProbabilityMeasure.ne_zero C.prior h₁⟩
  obtain ⟨G₁, -, hc₁, -, hn₁, hi₁, hg₁⟩ := exists_superlinear_weight C.integrable_s₁
  obtain ⟨G₂, -, hc₂, -, hn₂, hi₂, hg₂⟩ := exists_superlinear_weight C.integrable_s₂
  obtain ⟨G₃, -, hc₃, -, hn₃, hi₃, hg₃⟩ := exists_superlinear_weight C.integrable_T
  have hm₁ : Measurable fun x ↦ G₁ ‖C.s₁ x‖ := hc₁.measurable.comp C.measurable_s₁.norm
  have hm₂ : Measurable fun v ↦ G₂ ‖C.s₂ v‖ := hc₂.measurable.comp C.measurable_s₂.norm
  have hm₃ : Measurable fun y ↦ G₃ ‖C.T y‖ := hc₃.measurable.comp C.measurable_T.norm
  let Φ (ω : (𝒳 × 𝒱) × 𝒴) : ℝ := -(G₁ ‖C.s₁ ω.1.1‖ + G₂ ‖C.s₂ ω.1.2‖ + G₃ ‖C.T ω.2‖)
  have hΦm : Measurable Φ := (((hm₁.comp (measurable_fst.comp measurable_fst)).add
    (hm₂.comp (measurable_snd.comp measurable_fst))).add (hm₃.comp measurable_snd)).neg
  have hΦ (ω) : Φ ω ≤ 0 := by
    have h₁ := hn₁ ‖C.s₁ ω.1.1‖
    have h₂ := hn₂ ‖C.s₂ ω.1.2‖
    have h₃ := hn₃ ‖C.T ω.2‖
    simp only [Φ]
    linarith
  have hexp : Integrable (fun ω ↦ Real.exp (Φ ω)) (R.restrict D) :=
    .of_bound hΦm.exp.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by simpa using hΦ ω)
  set Z := ∫ ω, Real.exp (Φ ω) ∂R.restrict D with hZ
  have hZ0 : 0 < Z := integral_exp_pos hexp
  refine ⟨(R.restrict D).tilted Φ, fun x ↦ G₁ ‖C.s₁ x‖ + Real.log Z, fun v ↦ G₂ ‖C.s₂ v‖,
    fun y ↦ G₃ ‖C.T y‖, isProbabilityMeasure_tilted hexp,
    (tilted_absolutelyContinuous _ _).trans hac, hPD.trans (absolutelyContinuous_tilted hexp),
    hm₁.add_const _, hm₂, hm₃, hi₁.add (integrable_const _), hi₂, hi₃, ?_, fun t ↦ ?_⟩
  · have hd : (R.restrict D).tilted Φ =
        R.withDensity (D.indicator fun ω ↦ ENNReal.ofReal (Real.exp (Φ ω) / Z)) := by
      rw [withDensity_indicator hD]; rfl
    have h₁ := Measure.rnDeriv_withDensity R
      ((hΦm.exp.div_const Z).ennreal_ofReal.indicator hD)
    rw [← hd] at h₁
    have h₂ : ∀ᵐ ω ∂C.prior, ω ∈ D := hD' _ C.isCoupling_prior
    filter_upwards [hPR.ae_le h₁, h₂] with ω h h'
    rw [h, indicator_of_mem h']
    congr 1
    rw [div_eq_mul_inv, ← Real.exp_log hZ0, ← Real.exp_neg, ← Real.exp_add, Real.exp_log hZ0]
    congr 1
    simp only [Φ]
    ring
  · obtain ⟨C₁, hC₁⟩ := hg₁ t
    obtain ⟨C₂, hC₂⟩ := hg₂ t
    obtain ⟨C₃, hC₃⟩ := hg₃ t
    rw [integrable_tilted_iff hexp]
    refine .of_bound (hΦm.exp.smul (C.measurable_size.const_mul t).exp).aestronglyMeasurable
      (Real.exp (C₁ + C₂ + C₃)) (ae_of_all _ fun ω ↦ ?_)
    rw [smul_eq_mul, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have h₁ := hC₁ _ (norm_nonneg (C.s₁ ω.1.1))
    have h₂ := hC₂ _ (norm_nonneg (C.s₂ ω.1.2))
    have h₃ := hC₃ _ (norm_nonneg (C.T ω.2))
    simp only [Φ, size]
    linarith

namespace IsTiltedReference

variable {w₁ : 𝒳 → ℝ} {w₂ : 𝒱 → ℝ} {w₃ : 𝒴 → ℝ}

theorem ac (h : C.IsTiltedReference R R' w₁ w₂ w₃) (hPR : C.prior ≪ R) : R' ≪ R :=
  h.ac_prior.trans hPR

variable [IsProbabilityMeasure R]

/-- `log dQ/dR' = log dQ/dR + w₁(X) + w₂(V) + w₃(Y)`. -/
theorem llr_eq (h : C.IsTiltedReference R R' w₁ w₂ w₃) (hPR : C.prior ≪ R)
    (hQ : IsCoupling C.μ C.θ C.ν Q) (hQP : Q ≪ C.prior) :
    llr Q R' =ᵐ[Q] fun ω ↦ llr Q R ω + (w₁ ω.1.1 + w₂ ω.1.2 + w₃ ω.2) := by
  have := h.isProbabilityMeasure
  have := hQ.isProbabilityMeasure
  filter_upwards [llr_add_llr (hQP.trans h.prior_ac) (h.ac hPR), hQP.ae_le h.rnDeriv_eq]
    with ω h₁ h₂
  rw [← h₁, llr_def R' R]
  simp only [h₂, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  ring

omit [IsProbabilityMeasure R] in
/-- The weights are integrable under every coupling. -/
theorem integrable_weights (h : C.IsTiltedReference R R' w₁ w₂ w₃)
    (hQ : IsCoupling C.μ C.θ C.ν Q) :
    Integrable (fun ω ↦ w₁ ω.1.1 + w₂ ω.1.2 + w₃ ω.2) Q :=
  ((hQ.integrable_X h.integrable_w₁).add (hQ.integrable_V h.integrable_w₂)).add
    (hQ.integrable_Y h.integrable_w₃)

/-- The tilt does not change which couplings have finite entropy. -/
theorem klDiv_ne_top_iff (h : C.IsTiltedReference R R' w₁ w₂ w₃) (hPR : C.prior ≪ R)
    (hQ : IsCoupling C.μ C.θ C.ν Q) (hQP : Q ≪ C.prior) : klDiv Q R' ≠ ∞ ↔ klDiv Q R ≠ ∞ := by
  have hw := h.integrable_weights hQ
  rw [InformationTheory.klDiv_ne_top_iff, InformationTheory.klDiv_ne_top_iff,
    integrable_congr (h.llr_eq hPR hQ hQP)]
  refine ⟨fun hi ↦ ⟨hQP.trans hPR, ?_⟩, fun hi ↦ ⟨hQP.trans h.prior_ac, hi.2.add hw⟩⟩
  exact (hi.2.sub hw).congr (ae_of_all _ fun ω ↦ add_sub_cancel_right _ _)

/-- **The tilt adds a constant to the entropy** of every coupling. -/
theorem toReal_klDiv (h : C.IsTiltedReference R R' w₁ w₂ w₃) (hPR : C.prior ≪ R)
    (hQ : IsCoupling C.μ C.θ C.ν Q) (hQP : Q ≪ C.prior) (hfin : klDiv Q R ≠ ∞) :
    (klDiv Q R').toReal =
      (klDiv Q R).toReal + (∫ x, w₁ x ∂C.μ + ∫ v, w₂ v ∂C.θ + ∫ y, w₃ y ∂C.ν) := by
  have := h.isProbabilityMeasure
  have := hQ.isProbabilityMeasure
  have h₁ := hQ.integrable_X h.integrable_w₁
  have h₂ := hQ.integrable_V h.integrable_w₂
  have h₃ := hQ.integrable_Y h.integrable_w₃
  rw [toReal_klDiv_of_measure_eq (hQP.trans h.prior_ac) (by simp),
    toReal_klDiv_of_measure_eq (hQP.trans hPR) (by simp), integral_congr_ae (h.llr_eq hPR hQ hQP),
    integral_add (InformationTheory.klDiv_ne_top_iff.1 hfin).2 (h.integrable_weights hQ),
    ← hQ.integral_X h.integrable_w₁.1, ← hQ.integral_V h.integrable_w₂.1,
    ← hQ.integral_Y h.integrable_w₃.1, ← integral_add h₁ h₂]
  exact congrArg _ (integral_add (h₁.add h₂) h₃)

/-- Potentials relative to `R'` give potentials relative to `R`. -/
theorem isPotential [NormedSpace ℝ E] [IsProbabilityMeasure Q]
    (h : C.IsTiltedReference R R' w₁ w₂ w₃) (hPR : C.prior ≪ R) (hQP : Q ≪ C.prior)
    (hPQ : C.prior ≪ Q) {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {k : 𝒴 → ℝ} {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) (hp : Measurable p)
    (heq : llr Q R' =ᵐ[C.prior] C.payoff f g k p) :
    C.IsPotential R Q (fun x ↦ f x - w₁ x) (fun v ↦ g v - w₂ v) (fun y ↦ k y - w₃ y) p := by
  have := h.isProbabilityMeasure
  refine ⟨hf.sub h.measurable_w₁, hg.sub h.measurable_w₂, hk.sub h.measurable_w₃, hp, ?_⟩
  filter_upwards [heq, h.rnDeriv_eq, h.prior_ac.ae_le (Measure.rnDeriv_pos' (h.ac_prior.trans hPQ)),
    h.prior_ac.ae_le (Q.rnDeriv_ne_top R'),
    hPR.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) (hQP.trans h.prior_ac))] with ω h₁ h₂ h₃ h₄ h₅
  have h₆ : Q.rnDeriv R' ω = ENNReal.ofReal (Real.exp (C.payoff f g k p ω)) := by
    rw [← h₁, llr, Real.exp_log (ENNReal.toReal_pos h₃.ne' h₄), ENNReal.ofReal_toReal h₄]
  rw [← h₅, Pi.mul_apply, h₆, h₂, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  simp only [payoff]
  ring

end IsTiltedReference

/-- A law with potentials charges every event that the product of the marginals charges. -/
theorem IsPotential.prior_ac [NormedSpace ℝ E] {f : 𝒳 → ℝ}
    {g : 𝒱 → ℝ} {h : 𝒴 → ℝ} {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (H : C.IsPotential R Q f g h p)
    (hPR : C.prior ≪ R) : C.prior ≪ Q := by
  refine .mk fun A hA hQA ↦ ?_
  have h₁ : ∫⁻ ω in A, Q.rnDeriv R ω ∂R = 0 :=
    le_antisymm ((Measure.setLIntegral_rnDeriv_le A).trans_eq hQA) zero_le
  rw [setLIntegral_eq_zero_iff hA (Measure.measurable_rnDeriv Q R)] at h₁
  have h₂ : ∀ᵐ ω ∂C.prior, ω ∉ A := by
    filter_upwards [hPR.ae_le h₁, H.rnDeriv_eq] with ω h₃ h₄ hω
    rw [h₃ hω] at h₄
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne h₄
  simpa [ae_iff] using h₂

end Reference

/-! ### A calibrated law with a density that is linear in `S(X, V)` -/

section CalibratingWeight

variable [NormedSpace ℝ E] {C : CalibrationProblem 𝒳 𝒱 𝒴 E} {ψ : 𝒴 → E →L[ℝ] ℝ} {δ : ℝ}

/-- **The means agree.** If there is a calibrated law, `T(Y)` and `S(X, V)` have the same mean. -/
theorem integral_T_eq_of_mem_laws {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : Q ∈ C.laws) :
    ∫ y, C.T y ∂C.ν = ∫ x, C.s₁ x ∂C.μ + ∫ v, C.s₂ v ∂C.θ := by
  have h₁ := hQ.1.integrable_X C.integrable_s₁
  have h₂ := hQ.1.integrable_V C.integrable_s₂
  have h : ∫ ω, (C.T ω.2 - C.S ω.1) ∂Q = 0 := by simpa using hQ.2 univ .univ
  have h' := (integral_sub (hQ.1.integrable_Y C.integrable_T) (h₁.add h₂)).symm.trans h
  rw [sub_eq_zero, hQ.1.integral_Y C.integrable_T.1] at h'
  rw [h', ← hQ.1.integral_X C.integrable_s₁.1, ← hQ.1.integral_V C.integrable_s₂.1]
  exact integral_add h₁ h₂

/-- `ψ` is a *calibrating weight* with margin `δ > 0`. Let `m` be the mean of `T(Y)`. Then `S(X, V)`
has the mean `m` too, `ψ` is measurable and bounded with values in the dual space, `ψ(Y) e` has mean
zero and `ψ(Y) e T(Y)` has mean `e` for every `e`, and `1 + ψ(Y) (S(X, V) - m) ≥ δ` almost surely if
`X`, `V` and `Y` are independent.

These are conditions on the three marginals. By `IsCalibratingWeight.weightedLaw_mem_laws` the law
with the density `1 + ψ(Y) (S(X, V) - m)` relative to `μ ⊗ θ ⊗ ν` is then calibrated. Liu (2026,
Theorem 1.1) has this density for SPX and VIX, with `ψ(y) = Σ⁻¹ (T(y) - m)` and the covariance `Σ`
of `T(Y)`. -/
structure IsCalibratingWeight (C : CalibrationProblem 𝒳 𝒱 𝒴 E) (ψ : 𝒴 → E →L[ℝ] ℝ) (δ : ℝ) :
    Prop where
  integral_T : ∫ y, C.T y ∂C.ν = ∫ x, C.s₁ x ∂C.μ + ∫ v, C.s₂ v ∂C.θ
  measurable : Measurable ψ
  bounded : ∃ K, ∀ y, ‖ψ y‖ ≤ K
  integral_eq_zero (e : E) : ∫ y, ψ y e ∂C.ν = 0
  integral_smul (e : E) : ∫ y, ψ y e • C.T y ∂C.ν = e
  pos : 0 < δ
  le_density : ∀ᵐ ω ∂C.prior, δ ≤ 1 + ψ ω.2 (C.S ω.1 - ∫ y, C.T y ∂C.ν)

/-- The measure with the density `1 + ψ(Y) (S(X, V) - m)` relative to `μ ⊗ θ ⊗ ν`, where `m` is the
mean of `T(Y)`. -/
noncomputable def weightedLaw (C : CalibrationProblem 𝒳 𝒱 𝒴 E) (ψ : 𝒴 → E →L[ℝ] ℝ) :
    Measure ((𝒳 × 𝒱) × 𝒴) :=
  C.prior.withDensity fun ω ↦ ENNReal.ofReal (1 + ψ ω.2 (C.S ω.1 - ∫ y, C.T y ∂C.ν))

namespace IsCalibratingWeight

/-- If `X`, `V`, `Y` are independent, then almost surely `1 + ψ(y) (S(X, V) - m) ≥ δ` for
`ν`-almost every `y`. -/
theorem ae_ae_le (H : C.IsCalibratingWeight ψ δ) :
    ∀ᵐ z ∂C.μ.prod C.θ, ∀ᵐ y ∂C.ν, δ ≤ 1 + ψ y (C.S z - ∫ y, C.T y ∂C.ν) :=
  Measure.ae_ae_of_ae_prod H.le_density

/-- `ψ(Y) e` is integrable. -/
theorem integrable_apply (H : C.IsCalibratingWeight ψ δ) (e : E) :
    Integrable (fun y ↦ ψ y e) C.ν := by
  obtain ⟨K, hK⟩ := H.bounded
  exact .of_bound (H.measurable.apply_continuousLinearMap e).aestronglyMeasurable (K * ‖e‖)
    (ae_of_all _ fun y ↦ (ψ y).le_of_opNorm_le (hK y) e)

/-- The density of the weighted law is at least `δ`. -/
theorem smul_prior_le_weightedLaw (H : C.IsCalibratingWeight ψ δ) :
    ENNReal.ofReal δ • C.prior ≤ C.weightedLaw ψ := by
  rw [← withDensity_const]
  exact withDensity_mono (H.le_density.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)

/-- The weighted law charges every event that `μ ⊗ θ ⊗ ν` charges. -/
theorem prior_ac_weightedLaw (H : C.IsCalibratingWeight ψ δ) : C.prior ≪ C.weightedLaw ψ :=
  (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 H.pos).ne').trans
    (Measure.absolutelyContinuous_of_le H.smul_prior_le_weightedLaw)

/-- **The mean of `T(Y)` under a linear density**: with the density `1 + ψ(y) (w - m)` relative to
`ν`, where `m` is the mean of `T(Y)`, the mean becomes `w`. -/
theorem integral_density_smul [CompleteSpace E] (H : C.IsCalibratingWeight ψ δ) (w : E) :
    Integrable (fun y ↦ (1 + ψ y (w - ∫ y, C.T y ∂C.ν)) • (C.T y - w)) C.ν ∧
      ∫ y, (1 + ψ y (w - ∫ y, C.T y ∂C.ν)) • (C.T y - w) ∂C.ν = 0 := by
  obtain ⟨K, hK⟩ := H.bounded
  set m : E := ∫ y, C.T y ∂C.ν with hm
  have h₁ : Integrable (C.T - fun _ ↦ w) C.ν := C.integrable_T.sub (integrable_const _)
  have h₂ : Integrable (fun y ↦ ψ y (w - m) • C.T y) C.ν :=
    C.integrable_T.bdd_smul (K * ‖w - m‖) (H.integrable_apply _).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (ψ y).le_of_opNorm_le (hK y) _)
  have h₃ : Integrable (fun y ↦ ψ y (w - m) • w) C.ν := (H.integrable_apply _).smul_const _
  have h₄ : (fun y ↦ (1 + ψ y (w - m)) • (C.T y - w)) = (C.T - fun _ ↦ w) +
      ((fun y ↦ ψ y (w - m) • C.T y) - fun y ↦ ψ y (w - m) • w) := by
    ext y
    simp only [add_smul, one_smul, smul_sub, Pi.add_apply, Pi.sub_apply]
    abel
  rw [h₄]
  refine ⟨h₁.add (h₂.sub h₃), ?_⟩
  rw [integral_add' h₁ (h₂.sub h₃), integral_sub' C.integrable_T (integrable_const _),
    integral_sub' h₂ h₃, H.integral_smul, integral_smul_const, H.integral_eq_zero]
  simp [hm]

variable [FiniteDimensional ℝ E]

/-- A calibrating weight exists only if the law of `T(Y)` is not carried by a hyperplane. -/
theorem nondegenerate (H : C.IsCalibratingWeight ψ δ) : C.Nondegenerate := by
  intro A hA
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, hK⟩ := H.bounded
  let L : E →L[ℝ] ℝ := A.linear.toContinuousLinearMap
  have hdec (w : E) : A w = L w + A 0 := congr($(A.decomp) w)
  -- the linear part vanishes: integrate `A (T y)` against `ψ y e`
  have hL (e : E) : L e = 0 := by
    have hi : Integrable (fun y ↦ ψ y e • C.T y) C.ν :=
      C.integrable_T.bdd_smul (K * ‖e‖) (H.integrable_apply e).aestronglyMeasurable
        (ae_of_all _ fun y ↦ (ψ y).le_of_opNorm_le (hK y) e)
    have h₁ : ∫ y, (L (ψ y e • C.T y) + ψ y e * A 0) ∂C.ν = 0 := by
      refine integral_eq_zero_of_ae (hA.mono fun y hy ↦ ?_)
      rw [hdec] at hy
      simp only [map_smul, smul_eq_mul, ← mul_add, hy, mul_zero, Pi.zero_apply]
    rwa [integral_add (L.integrable_comp hi) ((H.integrable_apply e).mul_const _),
      L.integral_comp_comm hi, H.integral_smul, integral_mul_const, H.integral_eq_zero, zero_mul,
      add_zero] at h₁
  obtain ⟨y, hy⟩ := hA.exists
  rw [hdec, hL, zero_add] at hy
  ext w
  rw [hdec, hL, hy, add_zero]
  rfl

/-- A calibrating weight exists only if `S(X, V)` is bounded. -/
theorem exists_norm_S_le (H : C.IsCalibratingWeight ψ δ) :
    ∃ K, ∀ᵐ z ∂C.μ.prod C.θ, ‖C.S z - ∫ y, C.T y ∂C.ν‖ ≤ K := by
  -- the mean of `|ψ(Y) e|` is a norm on `E`, because `ψ(Y) e T(Y)` has the mean `e`
  let L : E →ₗ[ℝ] (𝒴 →₁[C.ν] ℝ) :=
    { toFun := fun e ↦ (H.integrable_apply e).toL1 _
      map_add' := fun e e' ↦ by
        rw [← Integrable.toL1_add]
        congr 1
        ext y
        simp
      map_smul' := fun c e ↦ by
        rw [RingHom.id_apply, ← Integrable.toL1_smul]
        congr 1
        ext y
        simp }
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun e he ↦ ?_
    have h₁ : (fun y ↦ ψ y e) =ᵐ[C.ν] 0 :=
      (Integrable.toL1_eq_toL1_iff _ _ (H.integrable_apply e) (integrable_zero _ _ _)).1 he
    rw [← H.integral_smul e]
    refine integral_eq_zero_of_ae (h₁.mono fun y hy ↦ ?_)
    simp [show ψ y e = 0 from hy]
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith hL
  refine ⟨K * 2, H.ae_ae_le.mono fun z hz ↦ ?_⟩
  set e := C.S z - ∫ y, C.T y ∂C.ν
  have h₁ : ∫ y, |ψ y e| ∂C.ν ≤ 2 := by
    calc ∫ y, |ψ y e| ∂C.ν ≤ ∫ y, (ψ y e + 2) ∂C.ν := by
          refine integral_mono_ae (H.integrable_apply e).abs
            ((H.integrable_apply e).add (integrable_const 2)) (hz.mono fun y hy ↦ ?_)
          have := H.pos
          exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = 2 := by
          rw [integral_add (H.integrable_apply e) (integrable_const 2), H.integral_eq_zero]
          simp
  refine (hK.le_mul_norm (map_zero L) e).trans ?_
  gcongr
  rwa [show L e = (H.integrable_apply e).toL1 _ from rfl, L1.norm_of_fun_eq_integral_norm]

/-- The density `1 + ψ(Y) (S(X, V) - m)` is bounded. -/
theorem exists_density_le (H : C.IsCalibratingWeight ψ δ) :
    ∃ c, ∀ᵐ ω ∂C.prior, 1 + ψ ω.2 (C.S ω.1 - ∫ y, C.T y ∂C.ν) ≤ c := by
  obtain ⟨K, hK⟩ := H.bounded
  obtain ⟨a, ha⟩ := H.exists_norm_S_le
  have hp : ∀ᵐ ω ∂C.prior, ‖C.S ω.1 - ∫ y, C.T y ∂C.ν‖ ≤ a :=
    Measure.quasiMeasurePreserving_fst.ae ha
  refine ⟨1 + K * a, hp.mono fun ω hω ↦ ?_⟩
  gcongr
  exact (le_abs_self _).trans (((ψ ω.2).le_of_opNorm_le (hK ω.2) _).trans
    (mul_le_mul_of_nonneg_left hω ((norm_nonneg _).trans (hK ω.2))))

/-- The density of the weighted law is bounded. -/
theorem exists_weightedLaw_le (H : C.IsCalibratingWeight ψ δ) :
    ∃ c : ℝ, C.weightedLaw ψ ≤ ENNReal.ofReal c • C.prior := by
  obtain ⟨c, hc⟩ := H.exists_density_le
  refine ⟨c, ?_⟩
  rw [← withDensity_const]
  exact withDensity_mono (hc.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)

variable [BorelSpace E]

/-- The density `1 + ψ(Y) (S(X, V) - m)` is measurable. -/
theorem measurable_density (H : C.IsCalibratingWeight ψ δ) :
    Measurable fun ω : (𝒳 × 𝒱) × 𝒴 ↦ 1 + ψ ω.2 (C.S ω.1 - ∫ y, C.T y ∂C.ν) := by
  have := FiniteDimensional.proper_real E
  exact measurable_const.add
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.measurable.comp
      ((H.measurable.comp measurable_snd).prodMk
        ((C.measurable_S.comp measurable_fst).sub_const _)))

/-- **The weighted law is calibrated.** If `ψ` is a calibrating weight, the measure with the density
`1 + ψ(Y) (S(X, V) - m)` relative to `μ ⊗ θ ⊗ ν` is a calibrated law. -/
theorem weightedLaw_mem_laws (H : C.IsCalibratingWeight ψ δ) : C.weightedLaw ψ ∈ C.laws := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨c, hc⟩ := H.exists_density_le
  set m : E := ∫ y, C.T y ∂C.ν with hm
  let D : (𝒳 × 𝒱) × 𝒴 → ℝ := fun ω ↦ 1 + ψ ω.2 (C.S ω.1 - m)
  have hD : Measurable D := H.measurable_density
  have hD0 : ∀ᵐ ω ∂C.prior, 0 ≤ D ω := H.le_density.mono fun ω hω ↦ H.pos.le.trans hω
  have hSi : Integrable C.S (C.μ.prod C.θ) :=
    (C.integrable_s₁.comp_fst _).add (C.integrable_s₂.comp_snd _)
  -- the density has mean one over `y`, for every `z`, and over `z`, for every `y`
  have hy (z : 𝒳 × 𝒱) : ∫ y, D (z, y) ∂C.ν = 1 := by
    change ∫ y, (1 + ψ y (C.S z - m)) ∂C.ν = 1
    rw [integral_add (integrable_const 1) (H.integrable_apply _), H.integral_eq_zero]
    simp
  have hz (y : 𝒴) : ∫ z, D (z, y) ∂C.μ.prod C.θ = 1 := by
    have h₁ : Integrable (fun z ↦ C.S z - m) (C.μ.prod C.θ) := hSi.sub (integrable_const m)
    change ∫ z, (1 + ψ y (C.S z - m)) ∂C.μ.prod C.θ = 1
    rw [integral_add (integrable_const 1) ((ψ y).integrable_comp h₁),
      (ψ y).integral_comp_comm h₁, integral_sub hSi (integrable_const m)]
    have h₂ : ∫ z, C.S z ∂C.μ.prod C.θ = m := by
      rw [hm, H.integral_T]
      exact (integral_add (C.integrable_s₁.comp_fst _) (C.integrable_s₂.comp_snd _)).trans
        (by rw [integral_fun_fst, integral_fun_snd]; simp)
    simp [h₂]
  have hfst : (C.weightedLaw ψ).map Prod.fst = C.μ.prod C.θ := by
    refine map_fst_withDensity_prod hD.ennreal_ofReal ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hD0] with z h
    exact lintegral_ofReal_eq_one h (hy z)
  have hsnd : (C.weightedLaw ψ).map Prod.snd = C.ν := by
    refine map_snd_withDensity_prod hD.ennreal_ofReal ?_
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hD0)] with y h
    exact lintegral_ofReal_eq_one h (hz y)
  refine ⟨⟨?_, ?_, hsnd⟩, fun A hA ↦ ?_⟩
  · rw [← Measure.fst_prod (μ := C.μ) (ν := C.θ), Measure.fst, ← hfst,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [← Measure.snd_prod (μ := C.μ) (ν := C.θ), Measure.snd, ← hfst,
      Measure.map_map measurable_snd measurable_fst]
    rfl
  -- given `z`, the mean of `T(Y) - S(z)` under the density is zero
  have hi : Integrable (fun ω ↦ D ω • (C.T ω.2 - C.S ω.1)) C.prior := by
    refine (C.integrable_T_sub_S C.isCoupling_prior).bdd_smul c hD.aestronglyMeasurable ?_
    filter_upwards [hD0, hc] with ω h₁ h₂
    rwa [Real.norm_of_nonneg h₁]
  rw [weightedLaw, setIntegral_withDensity_eq_setIntegral_toReal_smul hD.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ (measurable_fst hA)]
  have h₁ : ∫ ω in Prod.fst ⁻¹' A, D ω • (C.T ω.2 - C.S ω.1) ∂C.prior =
      ∫ z in A, ∫ y in univ, D (z, y) • (C.T y - C.S z) ∂C.ν ∂C.μ.prod C.θ := by
    rw [← prod_univ]
    exact setIntegral_prod _ hi.integrableOn
  rw [setIntegral_congr_ae (g := fun ω ↦ D ω • (C.T ω.2 - C.S ω.1)) (measurable_fst hA)
    (hD0.mono fun ω h _ ↦ by rw [ENNReal.toReal_ofReal h]), h₁]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
  change ∫ y in univ, D (z, y) • (C.T y - C.S z) ∂C.ν = 0
  rw [Measure.restrict_univ]
  exact (H.integral_density_smul (C.S z)).2

/-- The weighted law has finite entropy relative to every reference law for which `μ ⊗ θ ⊗ ν` has
finite entropy. -/
theorem klDiv_weightedLaw_ne_top (H : C.IsCalibratingWeight ψ δ) {R : Measure ((𝒳 × 𝒱) × 𝒴)}
    [SigmaFinite R] (hR : klDiv C.prior R ≠ ∞) : klDiv (C.weightedLaw ψ) R ≠ ∞ := by
  have := C.isProbabilityMeasure_of_mem_laws H.weightedLaw_mem_laws
  obtain ⟨c, hc⟩ := H.exists_weightedLaw_le
  exact klDiv_ne_top_of_le_smul hc hR

end IsCalibratingWeight

/-- **A small spread is enough.** Suppose that the law of `T(Y)` is not carried by a hyperplane, and
let `0 < δ < 1`. There are a measurable function `ψ` and an `ε > 0`, which depend on the law of `Y`,
on `T` and on `δ` only, such that `ψ` is a calibrating weight with margin `δ` for all laws of `X`
and `V` for which `S(X, V)` has the same mean as `T(Y)` and is almost surely at most `ε` away from
it. -/
theorem Nondegenerate.exists_isCalibratingWeight [FiniteDimensional ℝ E] [BorelSpace E]
    (hC : C.Nondegenerate) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (ψ : 𝒴 → E →L[ℝ] ℝ) (ε : ℝ), Measurable ψ ∧ 0 < ε ∧
      ∀ C' : CalibrationProblem 𝒳 𝒱 𝒴 E, C'.ν = C.ν → C'.T = C.T →
      ∫ y, C'.T y ∂C'.ν = ∫ x, C'.s₁ x ∂C'.μ + ∫ v, C'.s₂ v ∂C'.θ →
      (∀ᵐ z ∂C'.μ.prod C'.θ, ‖C'.S z - ∫ y, C'.T y ∂C'.ν‖ ≤ ε) → C'.IsCalibratingWeight ψ δ := by
  obtain ⟨ψ, K, hψ, hK, h⟩ := exists_bounded_dual_functions C.integrable_T hC
  refine ⟨ψ, (1 - δ) / (|K| + 1), hψ, div_pos (sub_pos.2 hδ1) (by positivity),
    fun C' hν hT hm hS ↦ ⟨hm, hψ, ⟨K, hK⟩, fun e ↦ hν ▸ (h e).1, fun e ↦ hν ▸ hT ▸ (h e).2, hδ,
      ?_⟩⟩
  have hp : ∀ᵐ ω ∂C'.prior, ‖C'.S ω.1 - ∫ y, C'.T y ∂C'.ν‖ ≤ (1 - δ) / (|K| + 1) :=
    Measure.quasiMeasurePreserving_fst.ae hS
  refine hp.mono fun ω hω ↦ ?_
  have h₁ : |ψ ω.2 (C'.S ω.1 - ∫ y, C'.T y ∂C'.ν)| ≤ 1 - δ := by
    calc _ ≤ (|K| + 1) * ((1 - δ) / (|K| + 1)) :=
          (ψ ω.2).le_of_opNorm_le_of_le ((hK _).trans ((le_abs_self K).trans (by simp))) hω
      _ = 1 - δ := by field_simp
  linarith [neg_le_of_abs_le h₁]

end CalibratingWeight

end CalibrationProblem

end MathFinLib
