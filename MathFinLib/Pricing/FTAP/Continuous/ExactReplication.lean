/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ReplicationValue
import MathFinLib.Pricing.ReplicationPricing
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith

/-!
# Exact replication and the second fundamental theorem

A bounded claim whose upper price is attained under an equivalent local
martingale law has an exact hedge with a uniform wealth bound. Under NFLVR,
a bounded claim admits bounded replication at a given cost iff all equivalent valuations
agree with that cost. The second theorem follows by applying this to indicators.

The portfolios converge uniformly along almost every path. This is stronger
than a statement about terminal approximation in the mean of an individual law.

## Main results

* `boundedReplication_of_maximal_valuation` constructs a hedge at an attained upper price.
* `boundedReplication_iff_forall_local_martingales` characterizes replication by agreement.
* `trim_eq_of_boundedReplication` compares even absolutely continuous local martingale laws.
* `existsUnique_trim_localMartingaleLaw_iff_boundedReplication` is the second FTAP
  for bounded claims measurable with respect to any chosen information set.
* `existsUnique_equivalent_local_martingale_iff_boundedReplication` takes all events.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

complete market, bounded replication, second FTAP, JEL G13, MSC 60G44
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

open MathFinLib

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P Q : Measure Ω} {G : Submodule ℝ (I → Ω → ℝ)}

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    [IsProbabilityMeasure P]

/-- If a single equivalent local martingale law attains an upper bound on all
valuations, a bounded hedge delivers the claim at that price. -/
theorem boundedReplication_of_maximal_valuation
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hQ : Q ∈ localMartingaleLaws 𝓕 P S)
    {f : Ω → ℝ} (hf : MemLp f ∞ P) (a : ℝ) (he : (∫ ω, f ω ∂Q) = a)
    (hu : ∀ R ∈ localMartingaleLaws 𝓕 P S, (∫ ω, f ω ∂R) ≤ a) :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) := by
  have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
    ⟨Q, hQ⟩
  have := hQ.1.isProb
  have hqp := hQ.1.ac
  have hg := isStableProcessSpace_localizedGains ha hc
  have hi := (hf.integrable_of_ac_top hqp).sub (integrable_const a)
  have hint := hf.integral_sub_const_of_ac hqp a
  refine hg.boundedReplication_of_covered hqp hQ.1.ac'
    ((integral_zero_localizedGains_iff hqp ha hc).mpr hQ.2) hi
    (hint.trans (sub_eq_zero.mpr he))
    (show 0 < lpNorm f ∞ P + |a| + 1 from
      add_pos_of_nonneg_of_pos (add_nonneg lpNorm_nonneg (abs_nonneg a)) one_pos) ?_ ?_
  · filter_upwards [ae_le_lpNorm_exponent_top hf] with ω hω
    linarith only [neg_le_abs a, (le_abs_self (f ω)).trans hω]
  · exact (covered_sub_const_iff_forall_local_martingales ha hc hn hf a).mpr hu

/-- Under NFLVR a bounded claim is exactly replicable at cost `a` if and only if all
equivalent local martingale probabilities assign it that value. -/
theorem boundedReplication_iff_forall_local_martingales
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hn : NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S))
    {f : Ω → ℝ} (hf : MemLp f ∞ P) (a : ℝ) :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) ↔
    ∀ Q ∈ localMartingaleLaws 𝓕 P S, (∫ ω, f ω ∂Q) = a := by
  constructor
  · intro h Q hQ
    have := hQ.1.isProb
    obtain ⟨hi, he⟩ := h.integrable_and_integral_eq_zero
      (isStableProcessSpace_localizedGains ha hc) hQ.1.ac
      ((integral_zero_localizedGains_iff hQ.1.ac ha hc).mpr hQ.2)
    exact integral_eq_of_replicates hQ.1.ac hi he (ae_of_all _ fun _ ↦ (add_sub_cancel _ _).symm)
  · intro h
    obtain ⟨Q, hQ⟩ := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn
    exact boundedReplication_of_maximal_valuation ha hc hQ hf a (h Q hQ)
      (fun R hR ↦ (h R hR).le)

omit [IsProbabilityMeasure P] in
/-- **Completeness fixes even dominated local laws.** Two probability laws
absolutely continuous with respect to `P` under which the assets are local
martingales agree on all the information for which bounded replication holds. -/
theorem trim_eq_of_boundedReplication {R : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    (hr : ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ a : ℝ,
      BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a))
    (hqp : Q ≪ P) (hrp : R ≪ P)
    (hQ : ∀ j, IsLocalMartingale (S j) 𝓕 Q)
    (hR : ∀ j, IsLocalMartingale (S j) 𝓕 R) :
    Q.trim hm = R.trim hm := by
  have hg := isStableProcessSpace_localizedGains ha hc
  refine Measure.ext fun A hA ↦ ?_
  rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA]
  refine measure_eq_of_replicates hqp hrp
    (Gains := {g | BoundedReplication 𝓕 P (localizedGains 𝓕 S) g})
    (fun _ h ↦ BoundedReplication.integrable_and_integral_eq_zero h hg hqp
      ((integral_zero_localizedGains_iff hqp ha hc).mpr hQ))
    (fun _ h ↦ BoundedReplication.integrable_and_integral_eq_zero h hg hrp
      ((integral_zero_localizedGains_iff hrp ha hc).mpr hR)) hm ?_ hA
  intro A hA
  have hi := (memLp_top_const (μ := P) (1 : ℝ)).indicator (hm _ hA).nullMeasurableSet
  obtain ⟨a, he⟩ := hr _ (measurable_const.indicator hA) hi
  exact ⟨a, _, he, ae_of_all _ fun _ ↦ (add_sub_cancel _ _).symm⟩

/-- **Second FTAP on an information set.** Uniqueness of the law on the chosen
σ-algebra is equivalent to NFLVR and replication of all its bounded claims.
In particular the σ-algebra can be the information at the last trading date. -/
theorem existsUnique_trim_localMartingaleLaw_iff_boundedReplication
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    {m' : MeasurableSpace Ω} (hm : m' ≤ m) :
    (∃! ν, ∃ Q ∈ localMartingaleLaws 𝓕 P S, Q.trim hm = ν) ↔
    NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S) ∧
    ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ a : ℝ,
      BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) := by
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, hu⟩
    have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
      ⟨Q, hQ⟩
    refine ⟨hn, fun f hfm hf ↦ ⟨∫ ω, f ω ∂Q,
      (boundedReplication_iff_forall_local_martingales ha hc hn hf _).mpr ?_⟩⟩
    intro R hR
    exact hfm.stronglyMeasurable.integral_eq_of_trim_eq (hu _ ⟨R, hR, rfl⟩)
  · rintro ⟨hn, hr⟩
    obtain ⟨Q, hQ⟩ := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn
    refine ⟨Q.trim hm, ⟨Q, hQ, rfl⟩, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    have := hQ.1.isProb
    have := hR.1.isProb
    exact trim_eq_of_boundedReplication ha hc hm hr hR.1.ac hQ.1.ac hR.2 hQ.2

/-- **Second FTAP with exact replication.** Taking all ambient events as the
information set gives uniqueness of the law itself. -/
theorem existsUnique_equivalent_local_martingale_iff_boundedReplication
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) :
    (∃! Q, Q ∈ localMartingaleLaws 𝓕 P S) ↔
    NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S) ∧
    ∀ f : Ω → ℝ, Measurable f → MemLp f ∞ P → ∃ a : ℝ,
      BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) := by
  simpa only [trim_eq_self, exists_eq_right] using
    existsUnique_trim_localMartingaleLaw_iff_boundedReplication (P := P) ha hc (le_refl m)

end ProbabilityTheory
