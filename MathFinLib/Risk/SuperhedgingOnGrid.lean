/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.MarketFTAP
public import MathFinLib.Pricing.UpperPrice
public import MathFinLib.Risk.Superhedging

/-!
# Superhedging on a one-period trading grid

On a two-date grid with trivial initial information, the martingale probabilities of the
excess-return matrix price the sampled market when their weights are strictly positive.
The first FTAP provides one such vector. Mixing with it approximates the boundary vectors
and gives the same upper price bound over the pricing measures of the sampled market.

## Main results

* `Market.superhedgingPrice_isLUB_price_onGrid`: the superhedging cost of a terminal claim
  equals the supremum over the pricing measures of the market traded on the grid.
* `Market.superPrice_onGrid_eq_superhedgingPrice`: the same identity in the market's upper-price
  interface.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.3.

## Tags

superhedging, pricing measure, finite-state market, trading grid, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory
open scoped NNReal Topology

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

private theorem superhedgingPrice_isLUB_positive {z : ι → Ω → ℝ}
    {q₀ : Ω → ℝ} (hq₀ : q₀ ∈ martingaleProbVectors z) (hpos₀ : ∀ j, 0 < q₀ j)
    (Y : Ω → ℝ) :
    IsLUB ((fun q ↦ ∑ j, q j * Y j) '' {q ∈ martingaleProbVectors z | ∀ j, 0 < q j})
      (superhedgingPrice z Y) := by
  have hLUB := superhedgingPrice_isLUB ⟨q₀, hq₀⟩ Y
  refine ⟨fun _ ⟨q, hq, hv⟩ ↦ hLUB.1 ⟨q, hq.1, hv⟩, fun b hb ↦ hLUB.2 ?_⟩
  rintro v ⟨q, hq, hv⟩
  rw [← hv]
  obtain ⟨p, hp, hfair⟩ := (mem_martingaleProbVectors_iff z q).1 hq
  obtain ⟨p₀, hp₀, hfair₀⟩ := (mem_martingaleProbVectors_iff z q₀).1 hq₀
  let value (ε : ℝ) := ε * (∑ j, q₀ j * Y j) + (1 - ε) * (∑ j, q j * Y j)
  have hlim : Tendsto value (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 (∑ j, q j * Y j)) := by
    have hc : Continuous value := by unfold value; fun_prop
    have hh : Tendsto value (𝓝 (0 : ℝ)) (𝓝 (value 0)) := hc.continuousAt
    simpa only [value, zero_mul, sub_zero, one_mul, zero_add] using
      hh.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  let pε := p₀.mix ε he.1.le he.2 p
  have hmix (f : Ω → ℝ) :
      ∑ j, pε.weights j * f j = ε * (∑ j, q₀ j * f j) + (1 - ε) * (∑ j, q j * f j) := by
    simp only [pε, Convexity.StdSimplex.weights_mix_apply, congrFun hp₀,
      congrFun hp, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have hmem : (⇑pε.weights : Ω → ℝ) ∈ martingaleProbVectors z :=
    (mem_martingaleProbVectors_iff z _).2 ⟨pε, rfl, fun i ↦ by
      rw [hmix (z i), ← hp₀, ← hp, hfair₀ i, hfair i, mul_zero, mul_zero, add_zero]⟩
  have hpos (j : Ω) : 0 < pε.weights j := by
    simp only [pε, Convexity.StdSimplex.weights_mix_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos he.1 (by simpa only [congrFun hp₀] using hpos₀ j))
      (mul_nonneg (sub_nonneg.2 he.2) (p.weights_nonneg j))
  exact (hmix Y).symm.trans_le (hb ⟨_, ⟨hmem, hpos⟩, rfl⟩)

open Contracts

omit [Fintype Ω] in
/-- On a one-period grid with trivial initial information and no arbitrage, the infimum of
superhedging capital for a measurable terminal asset payoff is the supremum over the
pricing measures of the sampled market. The claim and the asset prices are in numéraire units. -/
theorem Market.superhedgingPrice_isLUB_price_onGrid [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (M : Market ι Ω) [IsProbabilityMeasure M.P] {t : ℕ → ℝ≥0}
    (ht : Monotone t) (h₀ : M.𝓕 (t 0) = ⊥) (hP : ∀ ω, M.P {ω} ≠ 0)
    (hNA : M.NoArbitrage ht 1) {pr : ι → ℝ} (hpr : ∀ i ω, M.deflated i (t 0) ω = pr i)
    (c : TerminalClaim ι) (hc : c.maturity = 1) :
    IsLUB {v | ∃ Q, (M.onGrid ht 1).IsPricingMeasure 1 Q ∧
        (M.onGrid ht 1).price Q c = v}
      (superhedgingPrice ((M.onGrid ht 1).excessReturn 1 pr)
        fun ω ↦ c.payoff fun i ↦ (M.onGrid ht 1).asset i 1 ω) := by
  let _ := Fintype.ofFinite Ω
  let G := M.onGrid ht 1
  let z := G.excessReturn 1 pr
  let Y (ω : Ω) := c.payoff fun i ↦ G.asset i 1 ω
  have hN : ∀ ω, G.numeraire 0 ω = 1 := fun _ ↦ rfl
  have hprG (i : ι) (ω : Ω) : G.asset i 0 ω = pr i := by
    have h := M.onGrid_asset_natCast ht 1 i 0 ω
    rw [Nat.cast_zero] at h
    exact h.trans (hpr i ω)
  have hlast (i : ι) (ω : Ω) : G.asset i 1 ω = M.deflated i (t 1) ω := by
    simpa only [Nat.cast_one, min_self] using M.onGrid_asset_natCast ht 1 i 1 ω
  have hprice (Q : Measure Ω) [IsFiniteMeasure Q] : G.price Q c = ∑ ω, Q.real {ω} * Y ω := by
    rw [Market.price_terminalClaim, hc]
    simp only [G, Market.deflator, Market.onGrid_numeraire, div_one, one_mul]
    exact integral_fintype Integrable.of_finite
  obtain ⟨Q, hQ⟩ := (Market.noArbitrage_iff_exists_isPricingMeasure ht).1 hNA
  have : IsFiniteMeasure G.P := inferInstanceAs (IsFiniteMeasure M.P)
  obtain ⟨Q₀, hQP, hQ₀, -⟩ := hQ.exists_isEquivProbMeasure
  have hq₀ : (fun ω ↦ Q₀.real {ω}) ∈ martingaleProbVectors z := by
    simpa only [z, Nat.cast_one] using hQ₀.mem_martingaleProbVectors hN hprG
  have hpos₀ (ω : Ω) : 0 < Q₀.real {ω} := by
    have := hQ₀.isProb
    exact ENNReal.toReal_pos (fun h ↦ hP ω (hQP.ac' h)) (measure_ne_top _ _)
  have hLUB := superhedgingPrice_isLUB_positive hq₀ hpos₀ Y
  refine ⟨fun v ⟨Q', hQ', hv⟩ ↦ ?_, fun b hb ↦ hLUB.2 ?_⟩
  · have := hQ'.isProb
    rw [← hv, hprice]
    have hq' : (fun ω ↦ Q'.real {ω}) ∈ martingaleProbVectors z :=
      hQ'.mem_martingaleProbVectors hN hprG
    exact le_superhedgingPrice hq' Y
  · rintro _ ⟨q, ⟨hq, hpos⟩, rfl⟩
    obtain ⟨Q', hcent, hmass⟩ :=
      exists_isCentringMeasure_real_singleton z M.P hP hpos hq.2.1 hq.2.2
    have := hcent.isProb
    have hz : (fun ω ↦ M.deflatedVector (t 1) ω - M.deflatedVector (t 0) ω) =
        multiStateReturn z := by
      funext ω
      ext i
      change M.deflated i (t 1) ω - M.deflated i (t 0) ω = G.deflator 1 ω * G.asset i 1 ω - pr i
      rw [hpr, hlast]
      simp [G, Market.deflator]
    have hEMM : IsEMM (ContinuousMarket.sampledFiltration M.𝓕 ht) M.P
        (fun n ↦ M.deflatedVector (t n)) 1 Q' := by
      refine (OnePeriodVector.isEMM_one_iff_isCentringMeasure M.P
        (fun n ↦ stronglyMeasurable_toLp_pi fun i ↦ M.stronglyAdapted_deflated i (t n)) h₀).2 ?_
      change OnePeriodVector.IsCentringMeasure M.P
        (fun ω ↦ M.deflatedVector (t 1) ω - M.deflatedVector (t 0) ω) Q'
      rwa [hz]
    have hpriceQ := (Market.isPricingMeasure_onGrid_iff_of_isEquivProbMeasure ht
      hEMM.toIsEquivProbMeasure).2 hEMM
    refine hb ⟨Q', ?_, ?_⟩
    · simpa only [Nat.cast_one] using hpriceQ
    · rw [hprice, Finset.sum_congr rfl (fun ω _ ↦ by rw [hmass])]

omit [Fintype Ω] in
/-- The market upper price on a one-period grid is the finite-state superhedging cost. -/
theorem Market.superPrice_onGrid_eq_superhedgingPrice [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (M : Market ι Ω) [IsProbabilityMeasure M.P] {t : ℕ → ℝ≥0}
    (ht : Monotone t) (h₀ : M.𝓕 (t 0) = ⊥) (hP : ∀ ω, M.P {ω} ≠ 0)
    (hNA : M.NoArbitrage ht 1) {pr : ι → ℝ} (hpr : ∀ i ω, M.deflated i (t 0) ω = pr i)
    (c : TerminalClaim ι) (hc : c.maturity = 1) :
    (M.onGrid ht 1).superPrice 1 c =
      superhedgingPrice ((M.onGrid ht 1).excessReturn 1 pr)
        fun ω ↦ c.payoff fun i ↦ (M.onGrid ht 1).asset i 1 ω := by
  have h := M.superhedgingPrice_isLUB_price_onGrid ht h₀ hP hNA hpr c hc
  simpa only [Market.superPrice, Market.priceRange, Set.inter_univ, Market.pricingMeasures,
    Set.image, Set.mem_ofPred_eq] using h.csSup_eq h.nonempty

end MathFinLib
