/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.ExtremeMartingaleLaw
public import MathFinLib.Pricing.FTAP.Continuous.LocalizedGains

/-!
# Extreme local martingale laws and completeness

The integer exit times of continuous prices work simultaneously under every
equivalent law. Thus the convex set of local martingale laws equals the set of
martingale laws of one family of bounded processes. Extremality tests the
density of cash and elementary gains in the `L¹` space of the law being tested.

## Main results

* `convex_localMartingaleLaws` proves convexity with no integrability hypothesis on prices.
* `mem_extremePoints_localMartingaleLaws_iff` characterizes an individual extreme law.
* `existsUnique_localMartingaleLaw_iff_extreme` characterizes uniqueness by NFLVR
  and extremality of every law.

## References

* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977], Theorem (1.5) for the
  link between extremality and representation. Here completeness is tested by the density
  of cash and elementary gains in L¹.
* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]

## Tags

extreme point, martingale law, second FTAP, JEL G13, MSC 60G44, MSC 46E30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {𝓕 : Filtration I m} {S : J → I → Ω → ℝ} {P Q : Measure Ω}

/-- Exit at fixed absolute levels turns the local martingale problem into a
single martingale problem without changing its set of solutions. -/
theorem localMartingaleLaws_eq_exitFamily
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) :
    localMartingaleLaws 𝓕 P S =
      {Q | IsEquivProbMeasure P Q ∧ ∀ k, Martingale (exitFamily S k) 𝓕 Q} := by
  ext Q
  refine and_congr_right fun hQP ↦ ?_
  have := hQP.isProb
  exact isLocalMartingale_iff_martingale_exitFamily ha hc

/-- Mixtures preserve the local martingale property for continuous assets. -/
theorem convex_localMartingaleLaws (P : Measure Ω)
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) :
    Convex ℝ≥0∞ (localMartingaleLaws 𝓕 P S) := by
  rw [localMartingaleLaws_eq_exitFamily ha hc]
  exact convex_equivalentMartingaleLaws P 𝓕 (exitFamily S)

/-- A common local martingale law is extreme precisely when cash and elementary
gains from the stopped assets are dense in its `L¹` space. -/
theorem mem_extremePoints_localMartingaleLaws_iff
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hQ : Q ∈ localMartingaleLaws 𝓕 P S) :
    let _ := hQ.1.isProb
    Q ∈ Set.extremePoints ℝ≥0∞ (localMartingaleLaws 𝓕 P S) ↔
      Dense (𝓕.tradingSpan (exitFamily S) Q : Set (Lp ℝ 1 Q)) := by
  have := hQ.1.isProb
  rw [localMartingaleLaws_eq_exitFamily ha hc]
  exact mem_extremePoints_iff_dense_tradingSpan hQ.1
    ((isLocalMartingale_iff_martingale_exitFamily ha hc).mp hQ.2)

/-- In a market with no free lunch with vanishing risk, uniqueness is equivalent
to every local martingale law being extreme. -/
theorem existsUnique_localMartingaleLaw_iff_extreme [OrderTop I] [IsProbabilityMeasure P]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) :
    (∃! Q, Q ∈ localMartingaleLaws 𝓕 P S) ↔
    NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S) ∧
    ∀ Q ∈ localMartingaleLaws 𝓕 P S, Q ∈ Set.extremePoints ℝ≥0∞ (localMartingaleLaws 𝓕 P S) := by
  rw [existsUnique_equivalent_local_martingale_iff_noFreeLunchVanishingRisk_and_dense ha hc]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hQ ↦
    (mem_extremePoints_localMartingaleLaws_iff ha hc hQ).symm

end MathFinLib
