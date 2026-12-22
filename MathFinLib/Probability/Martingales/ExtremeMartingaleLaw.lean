/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.MartingaleLawUniqueness
public import MathFinLib.Probability.Martingales.EquivMeasure
public import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme martingale laws and density of elementary trades

Take the common martingale probabilities equivalent to a reference measure, with arbitrary
index sets of assets and ordered dates. A law in this convex set is extreme precisely when
cash and elementary trading gains span a dense subspace in its own `L¹`. The convex weights
live in `ℝ≥0∞`, the scalars of measures. Their sum is one, so both weights are finite.

For a point inside an open segment, each endpoint has bounded density relative to that point.
Agreement on the trading span therefore extends to all claims when the span is dense.
In the other direction one missing claim produces an explicit nontrivial segment of
equivalent measures with the original law at its midpoint.

This is the density criterion for deterministic-date elementary trades. It does not identify
a stochastic integral with their limits.

## Main results

* `convex_equivalentMartingaleLaws` proves convexity of the set of laws.
* `mem_extremePoints_iff_dense_tradingSpan` characterises its extreme points.
* `dense_tradingSpan_of_unique` specialises the criterion to a singleton.

## References

* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

extreme point, equivalent martingale measure, trading span, JEL G13, MSC 46E30, MSC 60G44
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace MathFinLib

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P Q : Measure Ω}

/-- Mixtures of two equivalent common martingale laws are again such laws. -/
theorem convex_equivalentMartingaleLaws (P : Measure Ω) (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) :
    Convex ℝ≥0∞ {Q : Measure Ω | IsEquivProbMeasure P Q ∧ ∀ j, Martingale (X j) 𝓕 Q} := by
  rintro R ⟨hRP, hR⟩ S ⟨hSP, hS⟩ a b _ _ hab
  by_cases ha : a = 0
  · rw [ha, zero_add] at hab
    rw [ha, hab, zero_smul, zero_add, one_smul]
    exact ⟨hSP, hS⟩
  have := hRP.isProb
  have := hSP.isProb
  have h₁ : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add : a ≤ 1)
  have h₂ : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self : b ≤ 1)
  have h : IsProbabilityMeasure (a • R + b • S) := by
    constructor
    simp [hab]
  refine ⟨⟨h, (hRP.ac.smul_left a).add_left (hSP.ac.smul_left b),
    (hRP.ac'.smul_right ha).add_right _⟩, ?_⟩
  exact fun j ↦ (hR j).smul_add_measure h₁ h₂ (hS j)

/-- **Extremality criterion for a common martingale law.** The span contains cash and
the gains from trading one asset on one interval on an event observed at its start. -/
theorem mem_extremePoints_iff_dense_tradingSpan [IsProbabilityMeasure Q]
    (hQP : IsEquivProbMeasure P Q) (hQ : ∀ j, Martingale (X j) 𝓕 Q) :
    Q ∈ Set.extremePoints ℝ≥0∞
      {R : Measure Ω | IsEquivProbMeasure P R ∧ ∀ j, Martingale (X j) 𝓕 R} ↔
      Dense (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)) := by
  constructor
  · intro h g
    by_contra hg
    obtain ⟨R, S, hR, hS, he, hm, hn, _, hgt⟩ :=
      exists_martingales_of_notMem_closure_tradingSpan hQ hg
    have heq : R = Q := by
      refine h.2 (x₁ := R) ⟨hR.comp hQP, hm⟩ (x₂ := S) ⟨hS.comp hQP, hn⟩
        ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, ?_, ?_⟩
      · rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      · rw [← smul_add, he, smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
    exact hgt.ne (by rw [heq])
  · rintro hd
    refine ⟨⟨hQP, hQ⟩, ?_⟩
    rintro R ⟨hRP, hR⟩ S _ ⟨a, b, ha, _, hab, he⟩
    have h₁ : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add : a ≤ 1)
    have hr : R ≤ a⁻¹ • Q := by
      rw [← he, smul_add, smul_smul, ENNReal.inv_mul_cancel ha.ne' h₁, one_smul]
      exact Measure.le_add_right le_rfl
    have := hRP.isProb
    exact eq_of_dense_momentSpan (Y := fun g : 𝓕.eventIncrements X ↦ g.val)
      hd (ENNReal.inv_ne_top.mpr ha.ne') hr (agree_increment hR hQ)

/-- A unique equivalent common martingale law is extreme and has dense trading span. -/
theorem dense_tradingSpan_of_unique [IsProbabilityMeasure Q]
    (hQP : IsEquivProbMeasure P Q) (hQ : ∀ j, Martingale (X j) 𝓕 Q)
    (hu : ∀ R : Measure Ω, IsEquivProbMeasure P R → (∀ j, Martingale (X j) 𝓕 R) → R = Q) :
    Dense (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)) := by
  apply (mem_extremePoints_iff_dense_tradingSpan hQP hQ).mp
  refine ⟨⟨hQP, hQ⟩, ?_⟩
  rintro R ⟨hRP, hR⟩ _ _ _
  exact hu R hRP hR

end MathFinLib
