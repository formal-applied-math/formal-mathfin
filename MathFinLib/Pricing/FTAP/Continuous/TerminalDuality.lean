/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ExactReplication
public import MathFinLib.Pricing.FTAP.Continuous.ExtremePricingLaw
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# The interval of valuations and the least cost of a superhedge

Take a bounded claim on continuous assets and suppose there is no free lunch
with vanishing risk. A least superhedging capital always exists. It is the
supremum of valuations by equivalent local martingale laws. If one of those
laws attains either endpoint, every law gives the same price and the claim
has an exact bounded hedge. Otherwise the valuations fill the open interval
between their infimum and supremum.

## Main definitions

* `localMartingaleValues` collects the expectations of the claim under all
  equivalent local martingale laws.

## Main results

* `isLeast_superhedge_sSup` proves the minimum on the hedging side of the duality.
* `isGreatest_iff_boundedReplication` and `isLeast_iff_boundedReplication` characterize
  attainment on the valuation side by replication at the specified capital.
* `localMartingaleValues_eq_Ioo_of_not_replicable` gives the entire price range when
  no exact bounded hedge exists.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]

## Tags

superhedging duality, open price interval, incomplete markets, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [TopologicalSpace I] [OrderTopology I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P : Measure Ω} {f : Ω → ℝ} {a : ℝ}

/-- Integrals of a deflated claim over the equivalent local martingale laws.
The integral is zero off integrability. For these numbers to be valuations,
the claim must be integrable under each law. -/
noncomputable def localMartingaleValues (𝓕 : Filtration I m) (P : Measure Ω)
    (S : J → I → Ω → ℝ) (f : Ω → ℝ) : Set ℝ :=
  (fun Q : Measure Ω ↦ ∫ ω, f ω ∂Q) '' localMartingaleLaws 𝓕 P S

/-- The essential bound controls valuations uniformly over all equivalent laws. -/
lemma localMartingaleValues_subset (hf : MemLp f ∞ P) :
    localMartingaleValues 𝓕 P S f ⊆ Icc (-lpNorm f ∞ P) (lpNorm f ∞ P) := by
  rintro _ ⟨Q, hQ, rfl⟩
  have := hQ.1.isProb
  have h := norm_integral_le_of_norm_le_const (hQ.1.ac.ae_le (ae_le_lpNorm_exponent_top hf))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact abs_le.mp h

variable [SecondCountableTopology I] [DenselyOrdered I]

/-- Mixing two laws realizes every convex combination of their valuations. -/
theorem convex_localMartingaleValues
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hi : ∀ Q ∈ localMartingaleLaws 𝓕 P S, Integrable f Q) :
    Convex ℝ (localMartingaleValues 𝓕 P S f) := by
  rintro _ ⟨Q, hQ, rfl⟩ _ ⟨R, hR, rfl⟩ u v hu hv huv
  have := hQ.1.isProb
  have := hR.1.isProb
  refine ⟨ENNReal.ofReal u • Q + ENNReal.ofReal v • R,
    convex_localMartingaleLaws P ha hc hQ hR bot_le bot_le ?_, ?_⟩
  · rw [← ENNReal.ofReal_add hu hv, huv, ENNReal.ofReal_one]
  · dsimp only
    rw [integral_add_measure ((hi Q hQ).smul_measure ENNReal.ofReal_ne_top)
      ((hi R hR).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal hv]

/-- Any value strictly between the bounds occurs. The claim only needs to
be integrable under every law in the nonempty family. -/
theorem Ioo_subset_localMartingaleValues
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hi : ∀ Q ∈ localMartingaleLaws 𝓕 P S, Integrable f Q)
    (he : (localMartingaleValues 𝓕 P S f).Nonempty)
    (hl : BddBelow (localMartingaleValues 𝓕 P S f))
    (hu : BddAbove (localMartingaleValues 𝓕 P S f)) :
    let V := localMartingaleValues 𝓕 P S f
    Ioo (sInf V) (sSup V) ⊆ V :=
  ((convex_localMartingaleValues ha hc hi).isConnected he).Ioo_csInf_csSup_subset hl hu

variable [OrderTop I] [IsProbabilityMeasure P]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hn : NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S)) (hf : MemLp f ∞ P)

include ha hc hn hf

/-- Superhedging costs form the set of upper bounds of equivalent valuations. -/
theorem isLeast_superhedge_iff_isLUB :
    IsLeast {b : ℝ | Covered 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - b)} a ↔
      IsLUB (localMartingaleValues 𝓕 P S f) a := by
  have he : {b : ℝ | Covered 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - b)} =
      upperBounds (localMartingaleValues 𝓕 P S f) := by
    ext b
    refine (covered_sub_const_iff_forall_local_martingales ha hc hn hf b).trans ?_
    exact ⟨fun h _ ⟨Q, hQ, he⟩ ↦ he ▸ h Q hQ, fun h Q hQ ↦ h ⟨Q, hQ, rfl⟩⟩
  rw [he]
  rfl

/-- **Attained superhedging duality.** The supremum of equivalent valuations
is itself a feasible cost, even when no law realizes this supremum. -/
theorem isLeast_superhedge_sSup :
    IsLeast {b : ℝ | Covered 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - b)}
      (sSup (localMartingaleValues 𝓕 P S f)) := by
  have hex := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn
  exact (isLeast_superhedge_iff_isLUB ha hc hn hf).mpr
    (isLUB_csSup (hex.image _) (bddAbove_Icc.mono (localMartingaleValues_subset hf)))

/-- An exact bounded hedge at `a` is equivalent to the set of valuations being `{a}`. -/
theorem boundedReplication_iff_localMartingaleValues_eq_singleton :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) ↔
      localMartingaleValues 𝓕 P S f = {a} := by
  rw [boundedReplication_iff_forall_local_martingales ha hc hn hf a]
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn
    exact Subset.antisymm (by rintro _ ⟨R, hR, rfl⟩; exact h R hR)
      (singleton_subset_iff.mpr ⟨Q, hQ, h Q hQ⟩)
  · intro h Q hQ
    have hm : (∫ ω, f ω ∂Q) ∈ localMartingaleValues 𝓕 P S f := ⟨Q, hQ, rfl⟩
    rwa [h, mem_singleton_iff] at hm

/-- Attainment of the greatest valuation forces replication and conversely. -/
theorem isGreatest_iff_boundedReplication :
    IsGreatest (localMartingaleValues 𝓕 P S f) a ↔
      BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) := by
  constructor
  · rintro ⟨⟨Q, hQ, he⟩, hu⟩
    exact boundedReplication_of_maximal_valuation ha hc hQ hf a he
      (fun R hR ↦ hu ⟨R, hR, rfl⟩)
  · intro h
    rw [(boundedReplication_iff_localMartingaleValues_eq_singleton ha hc hn hf).mp h]
    exact isGreatest_singleton

/-- The same result holds at the lower endpoint by applying the upper test
to the opposite payoff. -/
theorem isLeast_iff_boundedReplication :
    IsLeast (localMartingaleValues 𝓕 P S f) a ↔
      BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) := by
  constructor
  · rintro ⟨⟨Q, hQ, he⟩, hl⟩
    have hneg (R : Measure Ω) : (∫ ω, (-f) ω ∂R) = -(∫ ω, f ω ∂R) := integral_neg _
    have h := boundedReplication_of_maximal_valuation ha hc hQ hf.neg (-a)
      ((hneg Q).trans (congrArg Neg.neg he)) (fun R hR ↦ by
        rw [hneg]
        exact neg_le_neg (hl ⟨R, hR, rfl⟩))
    rw [boundedReplication_iff_forall_local_martingales ha hc hn hf.neg] at h
    rw [boundedReplication_iff_forall_local_martingales ha hc hn hf]
    exact fun R hR ↦ neg_injective ((hneg R).symm.trans (h R hR))
  · intro h
    rw [(boundedReplication_iff_localMartingaleValues_eq_singleton ha hc hn hf).mp h]
    exact isLeast_singleton

/-- **The open price interval.** If a bounded claim has no exact bounded hedge,
every value strictly between the two bounds is realized, and neither endpoint is. -/
theorem localMartingaleValues_eq_Ioo_of_not_replicable
    (h : ¬ ∃ a : ℝ, BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a)) :
    let V := localMartingaleValues 𝓕 P S f
    V = Ioo (sInf V) (sSup V) := by
  intro V
  have hl : BddBelow V := bddBelow_Icc.mono (localMartingaleValues_subset hf)
  have hu : BddAbove V := bddAbove_Icc.mono (localMartingaleValues_subset hf)
  have he : V.Nonempty :=
    ((exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn).image _
  refine Subset.antisymm (fun x hx ↦ ⟨?_, ?_⟩) ?_
  · refine (csInf_le hl hx).lt_of_ne fun heq ↦ h ⟨x, ?_⟩
    exact (isLeast_iff_boundedReplication ha hc hn hf).mp
      ⟨hx, heq ▸ (isGLB_csInf he hl).1⟩
  · refine (le_csSup hu hx).lt_of_ne fun heq ↦ h ⟨x, ?_⟩
    exact (isGreatest_iff_boundedReplication ha hc hn hf).mp
      ⟨hx, heq.symm ▸ (isLUB_csSup he hu).1⟩
  · apply Ioo_subset_localMartingaleValues ha hc _ he hl hu
    intro R hR
    have := hR.1.isProb
    exact hf.integrable_of_ac_top hR.1.ac

end MathFinLib
