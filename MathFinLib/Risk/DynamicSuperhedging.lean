/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
public import MathFinLib.Probability.Laws.FiniteWeights
public import MathFinLib.Risk.SuperhedgingForGains
public import MathFinLib.Risk.SuperhedgingOnGrid

/-!
# Dynamic superhedging on a finite state space

The seller can choose holdings at each trading date using the information available then.
The gains of these self-financing strategies form the subspace to which finite-state
superhedging duality applies. A pricing law for that subspace has zero mean on every
predictable increment test and therefore makes the discounted price vector a martingale.
With no arbitrage and a reference measure charging every state, equivalent martingale
measures give the same supremum as the larger family of martingale probabilities.

## Main definitions

* `dynamicSuperhedgingPrice`: the infimum of cash needed to dominate a claim by trading
  the discounted price process up to the horizon.

## Main results

* `dynamicSuperhedgingPrice_eq_sInf_capital`: the capital infimum is over bounded predictable
  holdings, with terminal wealth given by the martingale transform of the price.
* `dynamicSuperhedgingPrice_isLUB_martingale`: the duality over martingale probabilities.
* `dynamicSuperhedgingPrice_isLUB_emmPriceRange`: the duality over equivalent martingale measures.
* `exists_dynamicSuperhedge_at_price`: a bounded predictable strategy attains the infimum.
* `Market.superPrice_onGrid_eq_dynamicSuperhedgingPrice`: the upper price of a terminal
  payoff in the sampled market equals the dynamic hedging cost.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2 and §7.3.

## Tags

dynamic superhedging, predictable trading, equivalent martingale measure, trading grid,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The infimum of capital `x` at which `x` plus an attainable trading gain dominates `Y`
in every state. The duality theorems provide conditions ensuring the infimum is finite. -/
noncomputable def dynamicSuperhedgingPrice (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F)
    (T : ℕ) (Y : Ω → ℝ) : ℝ :=
  superhedgingPriceForGains (tradedGainsSubmodule 𝓕 S T) Y

/-- Dynamic superhedging uses precisely the bounded predictable strategies of the FTAP. -/
theorem dynamicSuperhedgingPrice_eq_sInf_capital (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F)
    (T : ℕ) (Y : Ω → ℝ) : dynamicSuperhedgingPrice 𝓕 S T Y =
      sInf {x | ∃ φ : ℕ → Ω → F, (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
        (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
        ∀ ω, Y ω ≤ x + martingaleTransform φ S T ω} := by
  unfold dynamicSuperhedgingPrice superhedgingPriceForGains
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨φ, hφ, hb, rfl⟩, h⟩
    exact ⟨φ, hφ, hb, h⟩
  · rintro ⟨φ, hφ, hb, h⟩
    exact ⟨_, martingaleTransform_mem_tradedGains hφ hb, h⟩

section FiniteStates

variable [CompleteSpace F] [MeasurableSingletonClass Ω]
  {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ} {P Q : Measure Ω}

private theorem integral_eq_weighted_sum [Fintype Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (Y : Ω → ℝ) : (∫ ω, Y ω ∂Q) = ∑ ω, Q.real {ω} * Y ω := by
  simpa only [smul_eq_mul] using integral_fintype (f := Y) Integrable.of_finite

private theorem IsEMM.mem_pricingProbVectorsForGains [Fintype Ω] (hQ : IsEMM 𝓕 P S T Q) :
    (fun ω ↦ Q.real {ω}) ∈ pricingProbVectorsForGains (tradedGainsSubmodule 𝓕 S T) := by
  have := hQ.isProb
  refine ⟨fun _ ↦ measureReal_nonneg, by simp, fun g hg ↦ ?_⟩
  rw [← integral_eq_weighted_sum]
  exact (hQ.integrable_and_integral_gains hg).2

variable [Finite Ω]

/-- With a martingale probability, the least dynamic superhedging capital is the supremum
of the expectations under all martingale probabilities, including ones with zero state weights. -/
theorem dynamicSuperhedgingPrice_isLUB_martingale
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n))
    (hM : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Martingale (fun n ↦ S (min n T)) 𝓕 Q)
    (Y : Ω → ℝ) :
    IsLUB ((fun Q ↦ ∫ ω, Y ω ∂Q) ''
        {Q | IsProbabilityMeasure Q ∧ Martingale (fun n ↦ S (min n T)) 𝓕 Q})
      (dynamicSuperhedgingPrice 𝓕 S T Y) := by
  let _ := Fintype.ofFinite Ω
  have hvec {Q : Measure Ω} (hQ : IsProbabilityMeasure Q)
      (h : Martingale (fun n ↦ S (min n T)) 𝓕 Q) :
      (fun ω ↦ Q.real {ω}) ∈ pricingProbVectorsForGains (tradedGainsSubmodule 𝓕 S T) :=
    IsEMM.mem_pricingProbVectorsForGains
      (show IsEMM 𝓕 Q S T Q from ⟨⟨hQ, .rfl, .rfl⟩, h⟩)
  obtain ⟨Q₀, hQ₀, hmart₀⟩ := hM
  have hLUB := superhedgingPriceForGains_isLUB ⟨_, hvec hQ₀ hmart₀⟩ Y
  refine ⟨?_, fun b hb ↦ hLUB.2 ?_⟩
  · rintro _ ⟨Q, ⟨hQ, hmart⟩, rfl⟩
    change (∫ ω, Y ω ∂Q) ≤ _
    rw [integral_eq_weighted_sum]
    exact hLUB.1 ⟨_, hvec hQ hmart, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    let Q := Measure.ofWeights Finset.univ q
    have hQ : IsProbabilityMeasure Q :=
      Measure.isProbabilityMeasure_ofWeights (fun ω _ ↦ hq.1 ω) hq.2.1
    have hvalue (g : Ω → ℝ) : (∫ ω, g ω ∂Q) = ∑ ω, q ω * g ω :=
      Measure.integral_ofWeights Finset.univ (fun ω _ ↦ hq.1 ω) g
    have hmart := martingale_min_of_integral_tradedGainsSubmodule_eq_zero (Q := Q) hS
      fun g hg ↦ (hvalue g).trans (hq.2.2 g hg)
    exact hb ⟨Q, ⟨hQ, hmart⟩, hvalue Y⟩

omit [CompleteSpace F] [MeasurableSingletonClass Ω] [Finite Ω] in
private theorem IsEMM.positive_state_weights (hQ : IsEMM 𝓕 P S T Q)
    (hP : ∀ ω, 0 < P {ω}) (ω : Ω) : 0 < Q.real {ω} :=
  have := hQ.isProb
  ENNReal.toReal_pos (fun h ↦ (hP ω).ne' (hQ.ac' h)) (measure_ne_top _ _)

/-- With an equivalent martingale measure and a full-support reference law, the infimum of
dynamic superhedging capitals equals the supremum over the equivalent martingale measures. -/
theorem dynamicSuperhedgingPrice_isLUB_emmPriceRange (hP : ∀ ω, 0 < P {ω})
    (hQ : IsEMM 𝓕 P S T Q) (Y : Ω → ℝ) :
    IsLUB (emmPriceRange 𝓕 P S T Y) (dynamicSuperhedgingPrice 𝓕 S T Y) := by
  let _ := Fintype.ofFinite Ω
  have := hQ.isProb
  have hLUB := superhedgingPriceForGains_isLUB_positive hQ.mem_pricingProbVectorsForGains
    (hQ.positive_state_weights hP) Y
  refine ⟨?_, fun b hb ↦ hLUB.2 ?_⟩
  · rintro _ ⟨Q', hQ', rfl⟩
    have hQ' : IsEMM 𝓕 P S T Q' := hQ'
    have := hQ'.isProb
    change (∫ ω, Y ω ∂Q') ≤ _
    rw [integral_eq_weighted_sum]
    exact hLUB.1 ⟨_, ⟨hQ'.mem_pricingProbVectorsForGains, hQ'.positive_state_weights hP⟩, rfl⟩
  · rintro _ ⟨q, ⟨hq, hpos⟩, rfl⟩
    obtain ⟨Q', hQ', hmass⟩ := exists_isEMM_real_singleton_tradedGainsSubmodule
      (fun n hn ↦ hQ.adapted hn) hP hpos hq.2.1 hq.2.2
    have := hQ'.isProb
    refine hb ⟨Q', hQ', ?_⟩
    change (∫ ω, Y ω ∂Q') = ∑ ω, q ω * Y ω
    rw [integral_eq_weighted_sum]
    simp only [hmass]

/-- In the presence of an equivalent martingale measure, a bounded predictable strategy
superhedges the claim from the infimum capital on the finite full-support state space. -/
theorem exists_dynamicSuperhedge_at_price (hP : ∀ ω, 0 < P {ω})
    (hQ : IsEMM 𝓕 P S T Q) (Y : Ω → ℝ) :
    ∃ φ : ℕ → Ω → F, (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      ∀ ω, Y ω ≤ dynamicSuperhedgingPrice 𝓕 S T Y + martingaleTransform φ S T ω := by
  let _ := Fintype.ofFinite Ω
  have := hQ.isProb
  obtain ⟨_, ⟨φ, hφ, hb, rfl⟩, h⟩ := exists_gain_at_superhedgingPriceForGains
    hQ.mem_pricingProbVectorsForGains (hQ.positive_state_weights hP) Y
  exact ⟨φ, hφ, hb, h⟩

/-- The pricing-measure inequalities are necessary and sufficient for hedging from
the given capital. This statement includes the boundary capital. -/
theorem exists_dynamicSuperhedge_iff_forall_emm_price_le (hP : ∀ ω, 0 < P {ω})
    (hQ : IsEMM 𝓕 P S T Q) (Y : Ω → ℝ) (x : ℝ) :
    (∃ g ∈ tradedGains 𝓕 S T, ∀ ω, Y ω ≤ x + g ω) ↔
      ∀ Q', IsEMM 𝓕 P S T Q' → (∫ ω, Y ω ∂Q') ≤ x := by
  constructor
  · rintro ⟨g, hg, hgY⟩ Q' hQ'
    let _ := Fintype.ofFinite Ω
    have := hQ'.isProb
    rw [integral_eq_weighted_sum]
    exact gainPricing_le_capital hQ'.mem_pricingProbVectorsForGains hg hgY
  · intro hb
    have hx := (dynamicSuperhedgingPrice_isLUB_emmPriceRange hP hQ Y).2
      (show x ∈ upperBounds (emmPriceRange 𝓕 P S T Y) from by
        rintro _ ⟨Q', hQ', rfl⟩
        exact hb Q' hQ')
    obtain ⟨φ, hφ, hbdd, h⟩ := exists_dynamicSuperhedge_at_price hP hQ Y
    exact ⟨_, martingaleTransform_mem_tradedGains hφ hbdd,
      fun ω ↦ (h ω).trans (add_le_add_left hx _)⟩

end FiniteStates

namespace Market

open Contracts

variable {ι : Type*} [Fintype ι] [Finite Ω] [MeasurableSingletonClass Ω]
  (M : Market ι Ω) [IsProbabilityMeasure M.P] {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ}

/-- On a finite arbitrage-free grid, the dynamic superhedging price of a terminal measurable
claim in numéraire units is the supremum of its expectations over the sampled market's pricing
measures. A pricing measure and its equivalent extension give the same terminal valuation. -/
theorem dynamicSuperhedgingPrice_isLUB_integral_onGrid (hP : ∀ ω, 0 < M.P {ω})
    (hNA : M.NoArbitrage ht N) {Y : Ω → ℝ} (hY : StronglyMeasurable[M.𝓕 (t N)] Y) :
    IsLUB ((fun Q ↦ ∫ ω, Y ω ∂Q) '' (M.onGrid ht N).pricingMeasures N)
      (dynamicSuperhedgingPrice (ContinuousMarket.sampledFiltration M.𝓕 ht)
        (fun n ↦ M.deflatedVector (t n)) N Y) := by
  let G := M.onGrid ht N
  let 𝓖 := ContinuousMarket.sampledFiltration M.𝓕 ht
  let S (n : ℕ) := M.deflatedVector (t n)
  have hT : G.𝓕 N = M.𝓕 (t N) := by
    change M.𝓕 (t ⌊(N : ℝ≥0)⌋₊) = _
    rw [Nat.floor_natCast]
  have hYG : StronglyMeasurable[G.𝓕 N] Y := hT.symm ▸ hY
  have : IsFiniteMeasure G.P := inferInstanceAs (IsFiniteMeasure M.P)
  obtain ⟨Q, hQ⟩ := (M.noArbitrage_iff_exists_isPricingMeasure ht).1 hNA
  obtain ⟨Q₀, hQ₀P, hQ₀, -⟩ := hQ.exists_isEquivProbMeasure
  have hEMM : IsEMM 𝓖 M.P S N Q₀ :=
    (isPricingMeasure_onGrid_iff_of_isEquivProbMeasure (M := M) ht hQ₀P).1 hQ₀
  have hr : (fun Q ↦ ∫ ω, Y ω ∂Q) '' G.pricingMeasures N = emmPriceRange 𝓖 M.P S N Y := by
    ext v
    constructor
    · rintro ⟨Q', hQ', rfl⟩
      have hQ' : G.IsPricingMeasure N Q' := hQ'
      obtain ⟨Q'', hP'', hQ'', htrim⟩ := hQ'.exists_isEquivProbMeasure
      refine ⟨Q'', (isPricingMeasure_onGrid_iff_of_isEquivProbMeasure (M := M) ht hP'').1 hQ'', ?_⟩
      change (∫ ω, Y ω ∂Q'') = ∫ ω, Y ω ∂Q'
      rw [integral_trim (G.𝓕.le N) hYG, htrim, ← integral_trim (G.𝓕.le N) hYG]
    · rintro ⟨Q', hQ', rfl⟩
      have hQ' : IsEMM 𝓖 M.P S N Q' := hQ'
      exact ⟨Q', (isPricingMeasure_onGrid_iff_of_isEquivProbMeasure ht hQ'.toIsEquivProbMeasure).2
        hQ', rfl⟩
  rw [show (M.onGrid ht N) = G from rfl, hr]
  exact dynamicSuperhedgingPrice_isLUB_emmPriceRange hP hEMM Y

/-- The `Market` upper price of a terminal payoff at the last sampled date equals the least
initial capital that superhedges it by trading the original assets along the grid. Both
prices and the payoff in the sampled market are in numéraire units. -/
theorem superPrice_onGrid_eq_dynamicSuperhedgingPrice (hP : ∀ ω, 0 < M.P {ω})
    (hNA : M.NoArbitrage ht N) (c : TerminalClaim ι) (hc : c.maturity = N) :
    (M.onGrid ht N).superPrice N c =
      dynamicSuperhedgingPrice (ContinuousMarket.sampledFiltration M.𝓕 ht)
        (fun n ↦ M.deflatedVector (t n)) N
        (fun ω ↦ c.payoff fun i ↦ (M.onGrid ht N).asset i N ω) := by
  let G := M.onGrid ht N
  let Y (ω : Ω) := c.payoff fun i ↦ G.asset i N ω
  have hT : G.𝓕 N = M.𝓕 (t N) := by
    change M.𝓕 (t ⌊(N : ℝ≥0)⌋₊) = _
    rw [Nat.floor_natCast]
  have hasset (i : ι) : @Measurable Ω ℝ (G.𝓕 N) _ (G.asset i N) :=
    (G.asset_adapted i N).measurable
  have hYG : StronglyMeasurable[G.𝓕 N] Y := by
    let _ : MeasurableSpace Ω := G.𝓕 N
    exact (c.measurable.comp (measurable_pi_iff.2 hasset)).stronglyMeasurable
  have h := M.dynamicSuperhedgingPrice_isLUB_integral_onGrid ht hP hNA (hT ▸ hYG)
  have hr : G.priceRange N c = (fun Q ↦ ∫ ω, Y ω ∂Q) '' G.pricingMeasures N := by
    rw [priceRange, Set.inter_univ]
    refine Set.image_congr fun Q _ ↦ ?_
    rw [price_terminalClaim, hc]
    simp [Y, G, deflator]
  change sSup (G.priceRange N c) = _
  rw [hr]
  exact h.csSup_eq h.nonempty

/-- For two dates with trivial initial information and fixed initial prices, dynamic
superhedging gives the one-period price computed from the asset excess-return matrix. -/
theorem dynamicSuperhedgingPrice_one_eq_superhedgingPrice
    (h₀ : M.𝓕 (t 0) = ⊥) (hP : ∀ ω, 0 < M.P {ω}) (hNA : M.NoArbitrage ht 1)
    {pr : ι → ℝ} (hpr : ∀ i ω, M.deflated i (t 0) ω = pr i)
    (c : TerminalClaim ι) (hc : c.maturity = 1) :
    dynamicSuperhedgingPrice (ContinuousMarket.sampledFiltration M.𝓕 ht)
      (fun n ↦ M.deflatedVector (t n)) 1
      (fun ω ↦ c.payoff fun i ↦ (M.onGrid ht 1).asset i 1 ω) =
    superhedgingPrice ((M.onGrid ht 1).excessReturn 1 pr)
      (fun ω ↦ c.payoff fun i ↦ (M.onGrid ht 1).asset i 1 ω) := by
  have hd := M.superPrice_onGrid_eq_dynamicSuperhedgingPrice ht hP hNA c
    (by simpa only [Nat.cast_one] using hc)
  rw [Nat.cast_one] at hd
  exact hd.symm.trans
    (M.superPrice_onGrid_eq_superhedgingPrice ht h₀ (fun ω ↦ (hP ω).ne') hNA hpr c hc)

end Market

end MathFinLib
