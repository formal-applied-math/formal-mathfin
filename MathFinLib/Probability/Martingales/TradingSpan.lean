/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.MomentDensity
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# The elementary trading span on arbitrary dates

The gain on an interval, conditional on an event observable at its start, is a
martingale test. Include cash and work in `L¹` of a **pricing** probability. The
assets may be unbounded and there is no integrability condition under the reference
probability. Integrability at each date is imposed by the martingale property.

## Main definitions

* `Filtration.eventIncrements` consists of individual trades on observable events.
* `Filtration.tradingSpan` spans their integrable representatives and cash under a given law.

## Main results

* `martingale_of_integral_eventIncrements_eq_zero` recovers the martingale identities.
* `exists_martingale_midpoint` combines two common martingale laws with a density bound.
* `exists_martingales_of_orthogonal` constructs the two laws from a bounded variable.
* `exists_martingales_of_notMem_closure_tradingSpan` gives different prices to a claim
  outside the closed trading span while preserving all martingale identities.

## References

* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

trading span, martingale measures, density, JEL G13, MSC 60G44, MSC 46E30
-/

@[expose] public section

open Filter Set MathFinLib
open scoped ENNReal

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P Q R S : Measure Ω}

/-- One asset, one interval and an event known at the earlier date. -/
def Filtration.eventIncrements (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) : Set (Ω → ℝ) :=
  {g | ∃ (j : J) (s t : ι), s ≤ t ∧ ∃ A : Set Ω, MeasurableSet[𝓕 s] A ∧
    g = A.indicator (fun ω ↦ X j t ω - X j s ω)}

/-- Cash and finite linear combinations of event-restricted gains, modulo null sets
of `Q`. The assets and the trading dates may belong to infinite index sets. -/
noncomputable def Filtration.tradingSpan (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) (Q : Measure Ω) [IsProbabilityMeasure Q] :
    Submodule ℝ (Lp ℝ 1 Q) :=
  momentSpan Q (fun g : 𝓕.eventIncrements X ↦ g.val)

/-- An elementary trade gives an integrable gain of mean zero under a common
martingale probability. -/
theorem integrable_integral_eq_zero_of_mem_eventIncrements [IsFiniteMeasure Q]
    (h : ∀ j, Martingale (X j) 𝓕 Q) {g : Ω → ℝ} (hg : g ∈ 𝓕.eventIncrements X) :
    Integrable g Q ∧ (∫ ω, g ω ∂Q) = 0 := by
  obtain ⟨j, s, t, hst, A, hA, rfl⟩ := hg
  have hi := (h j).integrable
  refine ⟨((hi t).sub (hi s)).indicator (𝓕.le s _ hA), ?_⟩
  rw [integral_indicator (𝓕.le s _ hA),
    integral_sub (hi t).integrableOn (hi s).integrableOn,
    (h j).setIntegral_eq hst hA, sub_self]

/-- The zero mean tests characterize the martingale property for adapted processes
integrable at each date. -/
theorem martingale_of_integral_eventIncrements_eq_zero [IsFiniteMeasure Q]
    (ha : ∀ j, StronglyAdapted 𝓕 (X j)) (hi : ∀ j t, Integrable (X j t) Q)
    (hz : ∀ g ∈ 𝓕.eventIncrements X, (∫ ω, g ω ∂Q) = 0) :
    ∀ j, Martingale (X j) 𝓕 Q := by
  intro j
  refine martingale_iff_setIntegral_eq.mpr ⟨ha j, hi j, fun s t hst A hA ↦ ?_⟩
  have h := hz _ ⟨j, s, t, hst, A, hA, rfl⟩
  rw [integral_indicator (𝓕.le s _ hA),
    integral_sub (hi j t).integrableOn (hi j s).integrableOn] at h
  exact (sub_eq_zero.mp h).symm

/-- A common martingale family remains one under any finite nonnegative
linear combination of the two laws. -/
theorem martingale_smul_add_measure [IsFiniteMeasure R] [IsFiniteMeasure S]
    {a b : ℝ≥0∞} (h₁ : a ≠ ∞) (h₂ : b ≠ ∞)
    (hR : ∀ j, Martingale (X j) 𝓕 R) (hS : ∀ j, Martingale (X j) 𝓕 S) :
    ∀ j, Martingale (X j) 𝓕 (a • R + b • S) := by
  have := R.smul_finite h₁
  have := S.smul_finite h₂
  refine martingale_of_integral_eventIncrements_eq_zero (fun j ↦ (hR j).1)
    (fun j t ↦ (((hR j).integrable t).smul_measure h₁).add_measure
      (((hS j).integrable t).smul_measure h₂)) ?_
  intro g hg
  obtain ⟨hi, he⟩ := integrable_integral_eq_zero_of_mem_eventIncrements hR hg
  obtain ⟨hi', he'⟩ := integrable_integral_eq_zero_of_mem_eventIncrements hS hg
  rw [integral_add_measure (hi.smul_measure h₁) (hi'.smul_measure h₂),
    integral_smul_measure, integral_smul_measure, he, he', smul_zero, smul_zero, add_zero]

/-- Two common martingale laws admit a common martingale midpoint. Both original
laws have density bounded by two relative to that midpoint. -/
theorem exists_martingale_midpoint [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hr : R ≪ P) (hr' : P ≪ R) (hs : S ≪ P)
    (hR : ∀ j, Martingale (X j) 𝓕 R) (hS : ∀ j, Martingale (X j) 𝓕 S) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ j, Martingale (X j) 𝓕 Q) ∧ R + S = (2 : ℝ≥0∞) • Q := by
  let Q := (2 : ℝ≥0∞)⁻¹ • (R + S)
  have hQ : IsProbabilityMeasure Q := by
    constructor
    unfold Q
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  refine ⟨Q, hQ, (hr.add_left hs).smul_left _,
    (hr'.add_right S).smul_right (by norm_num), ?_, ?_⟩
  · unfold Q
    rw [smul_add]
    exact martingale_smul_add_measure (by norm_num) (by norm_num) hR hS
  · unfold Q
    rw [smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

lemma martingale_of_bounded_change [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hm : ∀ j, Martingale (X j) 𝓕 Q) (hr : R ≤ (2 : ℝ≥0∞) • Q)
    (he : ∀ g ∈ 𝓕.eventIncrements X, (∫ ω, g ω ∂R) = ∫ ω, g ω ∂Q) :
    ∀ j, Martingale (X j) 𝓕 R := by
  refine martingale_of_integral_eventIncrements_eq_zero (fun j ↦ (hm j).1)
    (fun j t ↦ (((hm j).integrable t).smul_measure (by norm_num)).mono_measure hr) ?_
  exact fun g hg ↦ (he g hg).trans (integrable_integral_eq_zero_of_mem_eventIncrements hm hg).2

lemma martingales_of_midpoint_of_eventIncrements [IsProbabilityMeasure Q]
    (hm : ∀ j, Martingale (X j) 𝓕 Q) (hR : IsEquivProbMeasure Q R)
    (hS : IsEquivProbMeasure Q S) (he : R + S = (2 : ℝ≥0∞) • Q)
    (hy : ∀ f : 𝓕.eventIncrements X,
      (Integrable f.val R ∧ (∫ ω, f.val ω ∂R) = ∫ ω, f.val ω ∂Q) ∧
      (Integrable f.val S ∧ (∫ ω, f.val ω ∂S) = ∫ ω, f.val ω ∂Q)) :
    (∀ j, Martingale (X j) 𝓕 R) ∧ (∀ j, Martingale (X j) 𝓕 S) := by
  have := hR.isProb
  have := hS.isProb
  refine ⟨?_, ?_⟩
  · exact martingale_of_bounded_change hm (he ▸ Measure.le_add_right le_rfl)
      fun f hf ↦ (hy ⟨f, hf⟩).1.2
  · exact martingale_of_bounded_change hm (he ▸ Measure.le_add_left le_rfl)
      fun f hf ↦ (hy ⟨f, hf⟩).2.2

/-- A bounded centered variable orthogonal to all elementary gains
separates any integrable payoff with positive covariance into a higher
and a lower price under equivalent martingale probabilities. -/
theorem exists_martingales_of_orthogonal [IsProbabilityMeasure Q]
    (hm : ∀ j, Martingale (X j) 𝓕 Q) {z g : Ω → ℝ} {C : ℝ}
    (hz : Measurable z) (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (he : (∫ ω, z ω ∂Q) = 0)
    (ho : ∀ f ∈ 𝓕.eventIncrements X, (∫ ω, z ω * f ω ∂Q) = 0)
    (hi : Integrable g Q) (hg : 0 < ∫ ω, z ω * g ω ∂Q) :
    ∃ c : ℝ, 0 < c ∧ |c| * C < 1 ∧
      let R := affineTilt Q z c
      let S := affineTilt Q z (-c)
      IsEquivProbMeasure Q R ∧ IsEquivProbMeasure Q S ∧ R + S = (2 : ℝ≥0∞) • Q ∧
      (∀ j, Martingale (X j) 𝓕 R) ∧ (∀ j, Martingale (X j) 𝓕 S) ∧
      (∫ ω, g ω ∂S) < (∫ ω, g ω ∂Q) ∧ (∫ ω, g ω ∂Q) < (∫ ω, g ω ∂R) := by
  obtain ⟨c, hc, hs, hR, hS, ha, hlo, hhi, hy⟩ :=
    exists_tilt_of_orthogonal (Y := fun f : 𝓕.eventIncrements X ↦ f.val)
      (fun f ↦ (integrable_integral_eq_zero_of_mem_eventIncrements hm f.property).1)
      hz hb he (fun f ↦ ho f.val f.property) hi hg
  have ⟨u, v⟩ := martingales_of_midpoint_of_eventIncrements hm hR hS ha hy
  exact ⟨c, hc, hs, hR, hS, ha, u, v, hlo, hhi⟩

/-- If a payoff is outside the closed trading span, two equivalent common
martingale laws give strictly higher and lower values than the original law.
They can be chosen with the original law as midpoint. -/
theorem exists_martingales_of_notMem_closure_tradingSpan [IsProbabilityMeasure Q]
    (hm : ∀ j, Martingale (X j) 𝓕 Q)
    {g : Lp ℝ 1 Q} (hd : g ∉ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q))) :
    ∃ R S : Measure Ω, IsEquivProbMeasure Q R ∧ IsEquivProbMeasure Q S ∧
      R + S = (2 : ℝ≥0∞) • Q ∧
      (∀ j, Martingale (X j) 𝓕 R) ∧ (∀ j, Martingale (X j) 𝓕 S) ∧
      (∫ ω, g ω ∂S) < (∫ ω, g ω ∂Q) ∧ (∫ ω, g ω ∂Q) < (∫ ω, g ω ∂R) := by
  have hi (f : 𝓕.eventIncrements X) : Integrable f.val Q :=
    (integrable_integral_eq_zero_of_mem_eventIncrements hm f.property).1
  obtain ⟨R, S, hR, hS, he, hlo, hhi, hy⟩ :=
    exists_tilt_of_notMem_closure_momentSpan (Y := fun f : 𝓕.eventIncrements X ↦ f.val) hi hd
  have ⟨u, v⟩ := martingales_of_midpoint_of_eventIncrements hm hR hS he hy
  exact ⟨R, S, hR, hS, he, u, v, hlo, hhi⟩

end MeasureTheory
