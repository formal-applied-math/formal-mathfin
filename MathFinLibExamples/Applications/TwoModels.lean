/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# An investor who trusts neither of two models

Two models `Q₁` and `Q₂` of the same market agree on what is possible but not on how likely it is,
for example two estimates of the drift. An investor with an Inada utility `U` trusts neither. The
investor judges a strategy by the smaller of its two expected utilities, and chooses the strategy
for which this number is largest:

`sup_k min (E₁[U(x + k)], E₂[U(x + k)])`.

Can the investor's value be computed with a single model? Yes, with one mixture
`(1 - p) Q₁ + p Q₂`. The largest value of the smaller expected utility is the ordinary utility value
of the market under this mixture. The weight `p` is one for which the ordinary value is smallest. A
strategy which is best for the doubtful investor is also best for an investor who believes in the
mixture.

The proof applies the minimax theorem for robust utility to the set of all mixtures of the two
models. Doubt about all mixtures is the same as doubt about the two models, since the expected
utility under a mixture is at least the smaller of the two expected utilities.

**What this does not say.**

* The weight is not a probability that `Q₂` is right. It comes from the market, the utility and the
  wealth, and another wealth may need another weight.
* The mixture may be one of the two models. Then the value is the ordinary one for this model.
* No strategy is shown to attain the value for the doubtful investor. An optimal strategy for the
  mixture is not shown to be optimal for the doubtful investor.
* Both values may be infinite. Then the statement holds but says little.

## Main definitions

* `mixture`: the mixture of two models with the weight `p` on the second one.
* `twoModelValue`: the largest value of the smaller of the two expected utilities.

## Main results

* `isPriorSet_mixtures`: the mixtures of two models are a set of priors.
* `twoModelValue_eq`: doubt about two models is doubt about their mixtures.
* `exists_mixture`: one mixture gives the value of the doubtful investor, in every market with
  superhedging duality.
* `exists_mixture_localizedGains`: one mixture gives the value for continuous prices.

## References

* [A. Schied and C.-T. Wu, *Duality theory for optimal investments under model
  uncertainty*][SchiedWu2005]

## Tags

model uncertainty, robust utility maximisation, mixture of models, least favourable measure,
MSC 91G10, MSC 91B06, JEL D81, JEL G11
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib
open scoped ENNReal Topology

namespace MathFinLib.Examples.TwoModels

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q₁ Q₂ : Measure Ω} {K : Set (Ω → ℝ)}
  {𝓜 : Set (Measure Ω)} {U : ℝ → ℝ} {x p : ℝ}

/-- The mixture `(1 - p) Q₁ + p Q₂` of two models. -/
noncomputable def mixture (Q₁ Q₂ : Measure Ω) (p : ℝ) : Measure Ω :=
  ENNReal.ofReal (1 - p) • Q₁ + ENNReal.ofReal p • Q₂

/-- The value for an investor who trusts neither model: the largest value over the gains `k ∈ K`
with `x + k ≥ 0` of the smaller of the expected utilities under `Q₁` and `Q₂`. -/
noncomputable def twoModelValue (P Q₁ Q₂ : Measure Ω) (U : ℝ → ℝ) (K : Set (Ω → ℝ)) (x : ℝ) :
    EReal :=
  ⨆ k ∈ {k | k ∈ K ∧ ∀ᵐ ω ∂P, 0 ≤ x + k ω},
    min (erealIntegral Q₁ fun ω ↦ extendedUtility U (x + k ω))
      (erealIntegral Q₂ fun ω ↦ extendedUtility U (x + k ω))

/-- A mixture of two models which are equivalent to `P` is equivalent to `P`. -/
theorem isEquivProbMeasure_mixture (h₁ : IsEquivProbMeasure P Q₁) (h₂ : IsEquivProbMeasure P Q₂)
    (hp : p ∈ Icc (0 : ℝ) 1) : IsEquivProbMeasure P (mixture Q₁ Q₂ p) := by
  have := h₁.isProb
  have := h₂.isProb
  have hw : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨⟨by simp [mixture, hw]⟩, (h₁.ac.smul_left _).add_left (h₂.ac.smul_left _), ?_⟩
  refine .mk fun A _ hA ↦ ?_
  simp only [mixture, add_apply, smul_apply, smul_eq_mul, add_eq_zero,
    mul_eq_zero] at hA
  by_cases h0 : ENNReal.ofReal p = 0
  · rw [h0, add_zero] at hw
    exact h₁.ac' (hA.1.resolve_left (by simp [hw]))
  · exact h₂.ac' (hA.2.resolve_left h0)

/-- The mixtures of two models are their mixtures in the sense of `mixtureSet`. -/
theorem mixtureSet_pair (Q₁ Q₂ : Measure Ω) :
    mixtureSet ![Q₁, Q₂] = mixture Q₁ Q₂ '' Icc 0 1 := by
  ext Q
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw
    have h0 : w 0 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ le_self_add)
    have h1 : w 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ le_add_self)
    have hr : (w 0).toReal + (w 1).toReal = 1 := by
      rw [← ENNReal.toReal_add h0 h1, hw, ENNReal.toReal_one]
    refine ⟨(w 1).toReal, ⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩
    · linarith [ENNReal.toReal_nonneg (a := w 0)]
    · simp [mixture, Fin.sum_univ_two, ← eq_sub_of_add_eq hr, h0, h1]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨![ENNReal.ofReal (1 - p), ENNReal.ofReal p], ?_, by simp [mixture, Fin.sum_univ_two]⟩
    simp [Fin.sum_univ_two, ← ENNReal.ofReal_add (sub_nonneg.2 hp.2) hp.1]

/-- **The mixtures of two models are a set of priors**, if both models are equivalent to `P`. -/
theorem isPriorSet_mixtures [IsFiniteMeasure P] (h₁ : IsEquivProbMeasure P Q₁)
    (h₂ : IsEquivProbMeasure P Q₂) : IsPriorSet P (mixture Q₁ Q₂ '' Icc 0 1) :=
  mixtureSet_pair Q₁ Q₂ ▸ isPriorSet_mixtureSet (Fin.forall_fin_two.2 ⟨h₁.isProb, h₂.isProb⟩)
    (Fin.forall_fin_two.2 ⟨h₁.ac, h₂.ac⟩) fun _ _ h ↦ h₁.ac' (h 0)

/-- The smallest expectation under the mixtures is the smaller of the two expectations. -/
theorem iInf_erealIntegral_mixtures (Q₁ Q₂ : Measure Ω) (f : Ω → EReal) :
    ⨅ Q ∈ mixture Q₁ Q₂ '' Icc 0 1, erealIntegral Q f =
      min (erealIntegral Q₁ f) (erealIntegral Q₂ f) := by
  rw [← mixtureSet_pair, iInf_erealIntegral_mixtureSet, Matrix.range_cons, Matrix.range_cons,
    Matrix.range_empty, union_empty, singleton_union, iInf_pair]

/-- **Doubt about two models is doubt about their mixtures.** -/
theorem twoModelValue_eq : twoModelValue P Q₁ Q₂ U K x =
    robustGainUtilityValue P (mixture Q₁ Q₂ '' Icc 0 1) U K x := by
  simp only [twoModelValue, robustGainUtilityValue, iInf_erealIntegral_mixtures]

/-- **One mixture is enough.** Let superhedging duality hold for the gains `K`, let both models be
equivalent to `P`, let `U` be an Inada utility and `x > 0`. Then for some weight `p`:

* the value for the investor who trusts neither model is the utility value of the market under the
  mixture with the weight `p`,
* this mixture has the smallest utility value among all mixtures,
* a gain which attains the value for the doubtful investor also attains the utility value under the
  mixture. -/
theorem exists_mixture [IsProbabilityMeasure P] (h : IsSuperhedgingPair P K 𝓜)
    (h₁ : IsEquivProbMeasure P Q₁) (h₂ : IsEquivProbMeasure P Q₂) (hU : IsInadaUtility U)
    (hx : 0 < x) :
    ∃ p ∈ Icc (0 : ℝ) 1, twoModelValue P Q₁ Q₂ U K x = gainUtilityValue (mixture Q₁ Q₂ p) U K x ∧
      (∀ q ∈ Icc (0 : ℝ) 1,
        gainUtilityValue (mixture Q₁ Q₂ p) U K x ≤ gainUtilityValue (mixture Q₁ Q₂ q) U K x) ∧
      ∀ k ∈ K, (∀ᵐ ω ∂P, 0 ≤ x + k ω) →
        min (erealIntegral Q₁ fun ω ↦ extendedUtility U (x + k ω))
          (erealIntegral Q₂ fun ω ↦ extendedUtility U (x + k ω)) = twoModelValue P Q₁ Q₂ U K x →
        erealIntegral (mixture Q₁ Q₂ p) (fun ω ↦ extendedUtility U (x + k ω)) =
          gainUtilityValue (mixture Q₁ Q₂ p) U K x := by
  have h𝒬 := isPriorSet_mixtures h₁ h₂
  have hval {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
      robustGainUtilityValue P {mixture Q₁ Q₂ q} U K x =
        gainUtilityValue (mixture Q₁ Q₂ q) U K x :=
    have hq := isEquivProbMeasure_mixture h₁ h₂ hq
    robustGainUtilityValue_singleton hq.ac hq.ac' U K x
  obtain ⟨_, ⟨p, hp, rfl⟩, heq⟩ := h.exists_robustGainUtilityValue_eq h𝒬 hU hx
  rw [← twoModelValue_eq, hval hp] at heq
  refine ⟨p, hp, heq, fun q hq ↦ ?_, fun k hk h0 hopt ↦ ?_⟩
  · rw [← heq, twoModelValue_eq, h.robustGainUtilityValue_eq_iInf h𝒬 hU hx, ← hval hq]
    exact iInf₂_le (mixture Q₁ Q₂ q) ⟨q, hq, rfl⟩
  · rw [← hval hp]
    refine erealIntegral_eq_robustGainUtilityValue_singleton (𝒬 := mixture Q₁ Q₂ '' Icc 0 1)
      ⟨p, hp, rfl⟩ hk h0 ?_ ?_
    · rw [← twoModelValue_eq, heq, hval hp]
    · rw [iInf_erealIntegral_mixtures, hopt, twoModelValue_eq]

/-- **Continuous prices.** Let `S` be any family of continuous adapted prices with at least one
equivalent local martingale law, and let both models be equivalent to `P`. An investor with an Inada
utility and the wealth `x > 0` chooses an admissible gain and judges it by the smaller of its
expected utilities under the two models. The largest value is the ordinary utility value of the
market under one mixture of the two models. -/
theorem exists_mixture_localizedGains {I J : Type*} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] {𝓕 : Filtration I mΩ} {S : J → I → Ω → ℝ} [IsProbabilityMeasure P]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous fun t ↦ S j t ω)
    (hne : (localMartingaleLaws 𝓕 P S).Nonempty) (h₁ : IsEquivProbMeasure P Q₁)
    (h₂ : IsEquivProbMeasure P Q₂) (hU : IsInadaUtility U) (hx : 0 < x)
    (hK : K = {k | ∃ G, ProbabilityTheory.IsAdmissibleGain 𝓕 P (localizedGains 𝓕 S) G ∧
      k = G ⊤}) :
    ∃ p ∈ Icc (0 : ℝ) 1,
      twoModelValue P Q₁ Q₂ U K x = gainUtilityValue (mixture Q₁ Q₂ p) U K x := by
  subst hK
  obtain ⟨p, hp, h, -⟩ :=
    exists_mixture (isSuperhedgingPair_localizedGains ha hc hne) h₁ h₂ hU hx
  exact ⟨p, hp, h⟩

end MathFinLib.Examples.TwoModels
