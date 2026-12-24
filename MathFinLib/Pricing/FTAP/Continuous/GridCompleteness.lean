/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.GridCompleteness
public import MathFinLib.Pricing.FTAP.Continuous.AtomicModel
public import MathFinLib.Pricing.FTAP.Continuous.Market
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.Lindelof

/-!
# A complete finite grid inside a continuous market

A complete arbitrage-free grid with finitely many assets leaves only finitely
many possible values, up to a null event, for every observable at the last date.
In particular this applies to the entire continuous price path of each asset.
If continuous trading satisfies NFLVR, each trajectory of positive mass is flat.
Every grid gain therefore vanishes and a replicated indicator must be constant.

The converse only needs grid no-arbitrage. If terminal events all have probability
zero or one, every equivalent martingale measure gives them the same probabilities.
The discrete second FTAP then gives completeness.

## Main results

* `Market.deflated_eq_initial_of_complete_grid` forces constant deflated paths.
* `Market.isCompleteMarket_onGrid_iff_zero_one` characterizes grid completeness by
  triviality of terminal events under the grid and continuous no-arbitrage hypotheses.
* `Market.IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one` obtains both no-arbitrage
  hypotheses from one pricing measure.

## References

* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

market completeness, finite trading grid, continuous trading, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {M : Market ι Ω}
    [IsProbabilityMeasure M.P] {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ}
    (hc : ∀ i ω, ContinuousOn (fun u ↦ M.deflated i u ω) (Icc 0 (t N)))
    (hn : NoFreeLunchVanishingRisk (M.intervalFiltration (t N)) M.P (M.continuousGains (t N)))
    (hna : M.NoArbitrage ht N)

include hc hn hna

/-- Continuous price paths observable by the last grid date have finite support
under grid completeness and no arbitrage. NFLVR then forces every asset to stay
at its initial deflated price, simultaneously at all dates up to the last one. -/
theorem deflated_eq_initial_of_complete_grid
    (hcomp : IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 ht)
      M.P (fun n ↦ M.deflatedVector (t n)) N) :
    ∀ᵐ ω ∂M.P, ∀ i, ∀ u ≤ t N, M.deflated i u ω = M.deflated i 0 ω := by
  obtain ⟨Q, hQ⟩ := (MathFinLib.noArbitrage_iff_exists_isEMM
    (𝓕 := ContinuousMarket.sampledFiltration M.𝓕 ht) (S := fun n ↦ M.deflatedVector (t n))
    (fun n _ ↦ stronglyMeasurable_toLp_pi fun i ↦ M.stronglyAdapted_deflated i (t n))).mp hna
  have hu := hQ.existsUnique_trim_of_isCompleteMarket hcomp
  let S (i : ι) (u : Icc 0 (t N)) := M.deflated i u
  have hc' (i : ι) (ω : Ω) : Continuous (fun u ↦ S i u ω) :=
    continuousOn_iff_continuous_domRestrict.mp (hc i ω)
  have hp (i : ι) : ∃ B : Set (Icc 0 (t N) → ℝ), B.Countable ∧
      ∀ᵐ ω ∂M.P, (fun u ↦ S i u ω) ∈ B := by
    let X : Ω → C(Icc 0 (t N), ℝ) := fun ω ↦ ⟨fun u ↦ S i u ω, hc' i ω⟩
    have hm : Measurable[M.𝓕 (t N)] X := by
      have hX (u : Icc 0 (t N)) : Measurable[M.𝓕 (t N)] (fun ω ↦ X ω u) :=
        ((M.stronglyAdapted_deflated i u).mono (M.𝓕.mono u.2.2)).measurable
      let _ := M.𝓕 (t N)
      exact ContinuousMap.measurable_iff_eval.mpr hX
    have hs := finite_of_encard_le_coe
      (encard_support_map_le_of_existsUnique_isEMM (M.𝓕.le (t N)) le_rfl hu hm)
    refine ⟨_, hs.countable.image (fun x ↦ ⇑x), ?_⟩
    have ha : ∀ᵐ ω ∂M.P, X ω ∈ (M.P.map X).support :=
      ae_of_ae_map (hm.mono (M.𝓕.le _) le_rfl).aemeasurable Measure.support_mem_ae
    exact ha.mono fun ω hω ↦ ⟨X ω, hω, rfl⟩
  have hflat := (noFreeLunchVanishingRisk_iff_constant_of_countable_paths
    (M.stronglyAdapted_interval (t N)) hc' hp).mp hn
  refine ae_all_iff.mpr fun i ↦ ?_
  filter_upwards [hflat i] with ω hw u hu
  exact hw ⟨u, zero_le, hu⟩

/-- **Completeness on a finite grid** in a continuous market with NFLVR
is possible exactly when every terminal event is trivial, provided the grid
itself has no arbitrage. -/
theorem isCompleteMarket_onGrid_iff_zero_one :
    IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 ht)
      M.P (fun n ↦ M.deflatedVector (t n)) N ↔
    ∀ A : Set Ω, MeasurableSet[M.𝓕 (t N)] A → M.P A = 0 ∨ M.P A = 1 := by
  constructor
  · intro hcomp A hA
    have hflat := deflated_eq_initial_of_complete_grid ht hc hn hna hcomp
    let H := A.indicator (fun _ ↦ (1 : ℝ))
    obtain ⟨a, φ, _, _, he⟩ := hcomp H (stronglyMeasurable_const.indicator hA)
      ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [H, h]⟩
    have hconst : ∀ᵐ ω ∂M.P, H ω = a := by
      filter_upwards [he, hflat] with ω hw hω
      have hz (k : ℕ) (hk : k ≤ N) : M.deflatedVector (t k) ω = M.deflatedVector 0 ω := by
        ext i
        exact hω i _ (ht hk)
      rw [hw, add_eq_left]
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.mp hk
      dsimp only
      rw [hz (k + 1) hk', hz k hk'.le, sub_self, inner_zero_right]
    by_cases ha : a = 0
    · left
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hconst] with ω hw hω
      exact one_ne_zero ((indicator_of_mem hω _).symm.trans (hw.trans ha))
    · right
      apply (mem_ae_iff_prob_eq_one (M.𝓕.le _ _ hA)).mp
      filter_upwards [hconst] with ω hw
      exact by_contra fun hω ↦ ha (hw.symm.trans (indicator_of_notMem hω _))
  · intro h
    have hS : ∀ n ≤ N, StronglyMeasurable[ContinuousMarket.sampledFiltration M.𝓕 ht n]
        (M.deflatedVector (t n)) :=
      fun n _ ↦ stronglyMeasurable_toLp_pi fun i ↦ M.stronglyAdapted_deflated i (t n)
    have hu (Q) (hQ : IsEMM (ContinuousMarket.sampledFiltration M.𝓕 ht)
        M.P (fun n ↦ M.deflatedVector (t n)) N Q) :
        Q.trim (M.𝓕.le (t N)) = M.P.trim (M.𝓕.le (t N)) := by
      have := hQ.isProb
      refine @Measure.ext _ (M.𝓕 (t N)) _ _ fun A hA ↦ ?_
      rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA]
      rcases h A hA with hz | ho
      · exact (hQ.ac hz).trans hz.symm
      · have hm := M.𝓕.le _ _ hA
        have he := hQ.ac ((prob_compl_eq_zero_iff hm).mpr ho)
        exact ((prob_compl_eq_zero_iff hm).mp he).trans ho.symm
    obtain ⟨Q, hQ⟩ := (MathFinLib.noArbitrage_iff_exists_isEMM
      (S := fun n ↦ M.deflatedVector (t n)) hS).mp hna
    refine ((noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM
      (S := fun n ↦ M.deflatedVector (t n)) (P := M.P) hS).mpr
        ⟨M.P.trim (M.𝓕.le (t N)), ⟨Q, hQ, hu Q hQ⟩, ?_⟩).2
    rintro _ ⟨R, hR, rfl⟩
    exact hu R hR

omit hn hna in
/-- With continuous deflated prices and a pricing measure, a nontrivial event
at maturity rules out completeness on every finite grid ending at that date. -/
theorem IsPricingMeasure.isCompleteMarket_onGrid_iff_zero_one
    {Q : Measure Ω} (hQ : M.IsPricingMeasure (t N) Q) :
    IsCompleteMarket (ContinuousMarket.sampledFiltration M.𝓕 ht)
      M.P (fun n ↦ M.deflatedVector (t n)) N ↔
    ∀ A : Set Ω, MeasurableSet[M.𝓕 (t N)] A → M.P A = 0 ∨ M.P A = 1 :=
  Market.isCompleteMarket_onGrid_iff_zero_one ht hc (hQ.noFreeLunchVanishingRisk hc)
    (hQ.noArbitrage ht le_rfl)

end MathFinLib.Market
