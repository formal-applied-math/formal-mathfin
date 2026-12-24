/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.PriceTransfer
public import MathFinLib.Pricing.FTAP.Continuous.ExtremePricingLaw
public import MathFinLib.Pricing.FTAP.Continuous.LowerBoundedClaims

/-!
# When does a given law attain the highest price?

Fix an equivalent local martingale law `Q`. A claim outside the `L¹(Q)` closure
of cash and trading gains admits two pricing laws averaging to `Q` that give
strictly higher and lower prices. This part needs only integrability under `Q`.

If the claim is bounded below, approximation gives a superhedge at its mean
under `Q`. Thus the highest valuation is attained at `Q` precisely when all
laws with density bounded by two relative to `Q` agree with it. For an unbounded
claim this test gives an upper bound on other valuations.

## Main results

* `exists_localMartingaleLaws_of_notMem_closure_tradingSpan` gives two strict inequalities.
* `mem_closure_tradingSpan_iff_bounded_changes` tests approximation under one law.
* `mem_closure_tradingSpan_iff_maximal_valuation` identifies an attained upper price.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

martingale law, upper price, superhedging, separation, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {𝓕 : Filtration I m} {S : J → I → Ω → ℝ} {P Q : Measure Ω} {f : Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hQ : Q ∈ localMartingaleLaws 𝓕 P S)

include ha hc hQ

/-- Failure of approximation produces a pair of pricing laws with mean `Q`.
Their valuations lie on opposite sides of the one under `Q`. -/
theorem exists_localMartingaleLaws_of_notMem_closure_tradingSpan (hi : Integrable f Q)
    (hd : let _ := hQ.1.isProb
          hi.toL1 f ∉ closure (𝓕.tradingSpan (exitFamily S) Q : Set (Lp ℝ 1 Q))) :
    ∃ R ∈ localMartingaleLaws 𝓕 P S, ∃ U ∈ localMartingaleLaws 𝓕 P S,
      R + U = (2 : ℝ≥0∞) • Q ∧
      (∫ ω, f ω ∂U) < (∫ ω, f ω ∂Q) ∧ (∫ ω, f ω ∂Q) < (∫ ω, f ω ∂R) := by
  have := hQ.1.isProb
  obtain ⟨R, U, hr, hu, he, hm, hn, hlo, hhi⟩ :=
    exists_martingales_of_notMem_closure_tradingSpan
      ((isLocalMartingale_iff_martingale_exitFamily ha hc).mp hQ.2) hd
  rw [integral_congr_ae hi.coeFn_toL1, integral_congr_ae (hu.ac.ae_eq hi.coeFn_toL1)] at hlo
  rw [integral_congr_ae hi.coeFn_toL1, integral_congr_ae (hr.ac.ae_eq hi.coeFn_toL1)] at hhi
  rw [localMartingaleLaws_eq_exitFamily ha hc]
  exact ⟨R, ⟨hr.comp hQ.1, hm⟩, U, ⟨hu.comp hQ.1, hn⟩, he, hlo, hhi⟩

/-- Cash and stopped trades approximate a `Q`-integrable claim in `L¹(Q)`
exactly when its mean is unchanged under all pricing laws dominated by `2 • Q`. -/
theorem mem_closure_tradingSpan_iff_bounded_changes (hi : Integrable f Q) :
    let _ := hQ.1.isProb
    hi.toL1 f ∈ closure (𝓕.tradingSpan (exitFamily S) Q : Set (Lp ℝ 1 Q)) ↔
    ∀ R ∈ localMartingaleLaws 𝓕 P S, R ≤ (2 : ℝ≥0∞) • Q →
      (∫ ω, f ω ∂R) = ∫ ω, f ω ∂Q := by
  have := hQ.1.isProb
  constructor
  · intro hd R hR hr
    have := hR.1.isProb
    exact agree_claim ((isLocalMartingale_iff_martingale_exitFamily ha hc).mp hR.2)
      ((isLocalMartingale_iff_martingale_exitFamily ha hc).mp hQ.2) hr
      ⟨_, hd, hi.coeFn_toL1⟩
  intro h
  by_contra hd
  obtain ⟨R, hR, _, _, he, _, hhi⟩ :=
    exists_localMartingaleLaws_of_notMem_closure_tradingSpan ha hc hQ hi hd
  exact hhi.ne (h R hR (he ▸ Measure.le_add_right le_rfl)).symm

variable [OrderTop I]

omit hQ in
/-- Each event-restricted increment of an exited price is a terminal gain. -/
lemma exists_gain_of_mem_eventIncrements_exitFamily (y : 𝓕.eventIncrements (exitFamily S)) :
    ∃ X ∈ localizedGains 𝓕 S, X ⊤ = y.val := by
  rcases y with ⟨_, j, s, t, hst, A, hA, rfl⟩
  have hg := isStableProcessSpace_localizedGains ha hc
  have hx : exitFamily S j - (fun _ ↦ exitFamily S j ⊥) ∈ localizedGains 𝓕 S :=
    SimpleGain.coord j
  obtain ⟨X, hx', he⟩ := hg.exists_gain_indicator hx hst hA
  exact ⟨X, hx', by simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using he⟩

variable [IsProbabilityMeasure P]

/-- **A one-law test for the highest valuation.** For a measurable claim bounded
below and integrable under `Q`, approximation in `L¹(Q)` already implies
integrability under all equivalent local martingale laws. Their valuations
are then bounded above by the `Q` valuation. -/
theorem mem_closure_tradingSpan_iff_maximal_valuation {b : ℝ}
    (hf : Measurable f) (hb : ∀ᵐ ω ∂P, b ≤ f ω) (hi : Integrable f Q) :
    let _ := hQ.1.isProb
    hi.toL1 f ∈ closure (𝓕.tradingSpan (exitFamily S) Q : Set (Lp ℝ 1 Q)) ↔
    ∀ R ∈ localMartingaleLaws 𝓕 P S,
      Integrable f R ∧ (∫ ω, f ω ∂R) ≤ ∫ ω, f ω ∂Q := by
  have := hQ.1.isProb
  constructor
  · intro hd
    have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
      ⟨Q, hQ⟩
    apply (covered_sub_const_iff_of_bddBelow ha hc hf hb hn _).mp
    exact (isStableProcessSpace_localizedGains ha hc).covered_of_mem_closure_momentSpan
      (Y := fun y : 𝓕.eventIncrements (exitFamily S) ↦ y.val) hQ.1.ac hQ.1.ac'
      ((integral_zero_localizedGains_iff hQ.1.ac ha hc).mpr hQ.2)
      (exists_gain_of_mem_eventIncrements_exitFamily ha hc) hb hi.coeFn_toL1 hd
  intro h
  by_contra hd
  obtain ⟨R, hR, _, _, _, _, hhi⟩ :=
    exists_localMartingaleLaws_of_notMem_closure_tradingSpan ha hc hQ hi hd
  exact hhi.not_ge (h R hR).2

end MathFinLib
