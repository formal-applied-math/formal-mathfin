/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ValuationTest
public import MathFinLib.Pricing.FTAP.Continuous.ExactReplication

/-!
# One local martingale law suffices for pricing tests

Fix an equivalent local martingale law `Q`. In a continuous market, bounded
replication of a bounded claim at its `Q` price can be tested in the `L¹`
space of that law alone. If approximation fails, a bounded change of density
moves the price. If it succeeds, stopping at a common floor and passing to
the Fatou closure gives an exact bounded hedge.

Thus to prove uniqueness on an information set one only has to rule out
other prices under laws dominated by twice `Q`. The resulting uniqueness
has no density bound. In particular an extreme equivalent local martingale
law is the only equivalent local martingale law.

## Main results

* `boundedReplication_of_mem_closure_tradingSpan` turns approximation into replication.
* `boundedReplication_iff_bounded_changes` tests agreement under bounded changes.
* `existsUnique_trim_localMartingaleLaw_of_bounded_changes` removes the density restriction.
* `existsUnique_localMartingaleLaw_iff_exists_extreme` needs a single extreme point.

## References

* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

extreme point, completeness, martingale law, bounded replication, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ} {P Q : Measure Ω}
    [IsProbabilityMeasure P]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hQ : Q ∈ localMartingaleLaws 𝓕 P S) {f : Ω → ℝ}

include ha hc hQ

/-- Approximation by cash and elementary trades in the stopped prices in the
mean of one law gives bounded replication at that law's valuation. -/
theorem boundedReplication_of_mem_closure_tradingSpan (hf : MemLp f ∞ P)
    {v : Lp ℝ 1 Q} (hv : v =ᵐ[Q] f)
    (hd : let _ := hQ.1.isProb
          v ∈ closure (𝓕.tradingSpan (exitFamily S) Q : Set (Lp ℝ 1 Q))) :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - ∫ ω, f ω ∂Q) := by
  have := hQ.1.isProb
  have hg := isStableProcessSpace_localizedGains ha hc
  refine hg.boundedReplication_of_mem_closure_momentSpan
    (Y := fun x : 𝓕.eventIncrements (exitFamily S) ↦ x.val) hQ.1.ac hQ.1.ac'
    ((integral_zero_localizedGains_iff hQ.1.ac ha hc).mpr hQ.2)
    (exists_gain_of_mem_eventIncrements_exitFamily ha hc) hf hv hd

/-- A bounded claim has an exact hedge at its `Q` price if and only if every
equivalent local martingale law dominated by `2 • Q` gives it that price. -/
theorem boundedReplication_iff_bounded_changes (hf : MemLp f ∞ P) :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - ∫ ω, f ω ∂Q) ↔
    ∀ R ∈ localMartingaleLaws 𝓕 P S, R ≤ (2 : ℝ≥0∞) • Q →
      (∫ ω, f ω ∂R) = ∫ ω, f ω ∂Q := by
  have := hQ.1.isProb
  have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
    ⟨Q, hQ⟩
  constructor
  · intro h R hR _
    exact (boundedReplication_iff_forall_local_martingales ha hc hn hf _).mp h R hR
  intro h
  have hi := hf.integrable_of_ac_top hQ.1.ac
  exact boundedReplication_of_mem_closure_tradingSpan ha hc hQ hf hi.coeFn_toL1
    ((mem_closure_tradingSpan_iff_bounded_changes ha hc hQ hi).mpr h)

/-- **Uniqueness under arbitrary changes of law.** It suffices to check
the terminal information under changes with density bounded by two. -/
theorem existsUnique_trim_localMartingaleLaw_of_bounded_changes
    {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    (hu : ∀ R ∈ localMartingaleLaws 𝓕 P S, R ≤ (2 : ℝ≥0∞) • Q → R.trim hm = Q.trim hm) :
    ∃! ν, ∃ R ∈ localMartingaleLaws 𝓕 P S, R.trim hm = ν := by
  refine (existsUnique_trim_localMartingaleLaw_iff_boundedReplication ha hc hm).mpr
    ⟨(exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp ⟨Q, hQ⟩, ?_⟩
  intro f hmf hf
  refine ⟨_, (boundedReplication_iff_bounded_changes ha hc hQ hf).mpr ?_⟩
  intro R hR hb
  exact hmf.stronglyMeasurable.integral_eq_of_trim_eq (hu R hR hb)

omit hQ in
/-- The convex set of equivalent local martingale laws contains an extreme
point exactly when it is a singleton. -/
theorem existsUnique_localMartingaleLaw_iff_exists_extreme :
    (∃! Q, Q ∈ localMartingaleLaws 𝓕 P S) ↔
    (Set.extremePoints ℝ≥0∞ (localMartingaleLaws 𝓕 P S)).Nonempty := by
  constructor
  · intro hu
    obtain ⟨Q, hQ⟩ := hu.exists
    exact ⟨Q, ((existsUnique_localMartingaleLaw_iff_extreme ha hc).mp hu).2 Q hQ⟩
  rintro ⟨Q, he⟩
  have hQ := he.1
  have := hQ.1.isProb
  have hd := (mem_extremePoints_localMartingaleLaws_iff ha hc hQ).mp he
  refine (existsUnique_equivalent_local_martingale_iff_boundedReplication ha hc).mpr
    ⟨(exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp ⟨Q, hQ⟩, ?_⟩
  intro f _ hf
  have hi := hf.integrable_of_ac_top hQ.1.ac
  exact ⟨_, boundedReplication_of_mem_closure_tradingSpan ha hc hQ hf hi.coeFn_toL1 (hd _)⟩

end MathFinLib
