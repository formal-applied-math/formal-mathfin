/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.TradingSpan

/-!
# Price agreement and uniqueness for arbitrary trading dates

Given at least one equivalent common martingale law, a claim has a unique common
expectation under all such laws exactly when it can be approximated in `L¹` under
each of them. As a market-wide statement, uniqueness of the law is equivalent to
density of the trading span under every such law.

For the reverse implications, compare two laws through their midpoint. Both are
dominated by twice the midpoint, so equality on the trading span passes to its
closure even if the two laws have unbounded density relative to one another.

Every approximant uses finitely many assets, dates and past events. The statements
concern approximation in mean absolute error, with no assertion of an exact
stochastic integral representation.

## Main results

* `existsUnique_price_iff_mem_closure_tradingSpan` characterises price agreement by
  approximation of the individual claim.
* `existsUnique_equivalent_martingale_iff_dense_tradingSpan` characterises uniqueness of
  the common law by density under every such law, assuming existence.

## References

* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

martingale measure, completeness, price uniqueness, JEL G13, MSC 60G44, MSC 46E30
-/

@[expose] public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P Q R : Measure Ω}

lemma agree_increment [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hR : ∀ j, Martingale (X j) 𝓕 R) (hQ : ∀ j, Martingale (X j) 𝓕 Q)
    (y : 𝓕.eventIncrements X) : (∫ ω, y.val ω ∂R) = ∫ ω, y.val ω ∂Q :=
  (integrable_integral_eq_zero_of_mem_eventIncrements hR y.property).2.trans
    (integrable_integral_eq_zero_of_mem_eventIncrements hQ y.property).2.symm

lemma agree_claim [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hR : ∀ j, Martingale (X j) 𝓕 R) (hQ : ∀ j, Martingale (X j) 𝓕 Q)
    (hr : R ≤ (2 : ℝ≥0∞) • Q) {f : Ω → ℝ}
    (hf : ∃ g ∈ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)), g =ᵐ[Q] f) :
    (∫ ω, f ω ∂R) = ∫ ω, f ω ∂Q := by
  obtain ⟨g, hg, he⟩ := hf
  have h := (Measure.absolutelyContinuous_of_le hr).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  rw [← integral_congr_ae (h.ae_eq he), ← integral_congr_ae he]
  exact integral_eq_of_mem_closure_momentSpan (Y := fun y : 𝓕.eventIncrements X ↦ y.val)
    (by norm_num) hr (agree_increment hR hQ) hg

/-- **A single claim at arbitrary dates.** Given existence, there is a unique
common price, with integrability under every equivalent common martingale law,
exactly when the claim belongs to the `L¹` closure of the trading span under
each of those laws. -/
theorem existsUnique_price_iff_mem_closure_tradingSpan
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (X j) 𝓕 Q) (f : Ω → ℝ) :
    (∃! a : ℝ, ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) → Integrable f Q ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) →
        ∃ g ∈ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)), g =ᵐ[Q] f := by
  constructor
  · rintro ⟨a, ha, _⟩ Q hQ hqp hpq hM
    obtain ⟨hi, he⟩ := ha Q hQ hqp hpq hM
    refine ⟨hi.toL1 f, ?_, hi.coeFn_toL1⟩
    by_contra hd
    obtain ⟨R, _, hR, _, _, hm, _, _, hgt⟩ :=
      exists_martingales_of_notMem_closure_tradingSpan hM hd
    have hu := (ha R hR.isProb (hR.ac.trans hqp) (hpq.trans hR.ac') hm).2
    rw [integral_congr_ae hi.coeFn_toL1, integral_congr_ae (hR.ac.ae_eq hi.coeFn_toL1),
      he, hu] at hgt
    exact lt_irrefl _ hgt
  · intro hd
    obtain ⟨R, hR, hr, hr', hm⟩ := hex
    refine ⟨∫ ω, f ω ∂R, ?_, fun a ha ↦ (ha R hR hr hr' hm).2.symm⟩
    intro S hS hs hs' hn
    obtain ⟨g, _, hg⟩ := hd S hS hs hs' hn
    refine ⟨(L1.integrable_coeFn g).congr hg, ?_⟩
    obtain ⟨M, hM, hmp, hpm, ht, he⟩ := exists_martingale_midpoint hr hr' hs hm hn
    have hf := hd M hM hmp hpm ht
    exact (agree_claim hn ht (he ▸ Measure.le_add_left le_rfl) hf).trans
      (agree_claim hm ht (he ▸ Measure.le_add_right le_rfl) hf).symm

/-- **Second FTAP at arbitrary dates.** Conditional on existence, uniqueness of the
equivalent common martingale probability is equivalent to `L¹` density of cash and
elementary gains under every equivalent common martingale probability. -/
theorem existsUnique_equivalent_martingale_iff_dense_tradingSpan
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (X j) 𝓕 Q) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (X j) 𝓕 Q) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) → Dense (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)) := by
  constructor
  · intro hu Q hQ hqp hpq hM g
    by_contra hd
    obtain ⟨R, _, hR, _, _, hm, _, _, hgt⟩ :=
      exists_martingales_of_notMem_closure_tradingSpan hM hd
    have he : R = Q := hu.unique
      ⟨hR.isProb, hR.ac.trans hqp, hpq.trans hR.ac', hm⟩ ⟨hQ, hqp, hpq, hM⟩
    exact hgt.ne (by rw [he])
  · intro hd
    obtain ⟨R, hR, hr, hr', hm⟩ := hex
    refine ⟨R, ⟨hR, hr, hr', hm⟩, ?_⟩
    rintro S ⟨hS, hs, _, hn⟩
    obtain ⟨M, hM, hmp, hpm, ht, he⟩ := exists_martingale_midpoint hr hr' hs hm hn
    have hd' := hd M hM hmp hpm ht
    have hi (y : 𝓕.eventIncrements X) : Integrable y.val M :=
      (integrable_integral_eq_zero_of_mem_eventIncrements ht y.property).1
    have h := (dense_momentSpan_iff (Y := fun y : 𝓕.eventIncrements X ↦ y.val) hi).mp
      hd' R S hR hS he (agree_increment hm ht) (agree_increment hn ht)
    exact h.2.trans h.1.symm

end MeasureTheory
