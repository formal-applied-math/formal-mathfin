/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The price range of a call on a three-state stock

A discounted stock trades at 1 today and ends at 0, 1, or 2. For any full-support reference law,
the possible martingale prices of the strike-1 call form the interval (0, 1/2). The lower and
upper endpoints differ, so stock and cash cannot replicate the call. The range is exact because
the equivalent martingale measures have masses (p, 1 - 2p, p), and the call pays 1 only in the
last state. With the strike-1 straddle trading at 1/2, buy half a share and half a straddle
and borrow 1/2 in cash. The two purchases cost 3/4, so this hedge requires 1/4 of initial
capital. Every equivalent martingale measure then prices the call at 1/4.

The prices are illustrative. The market has one trading period and frictionless trading in cash
and the quoted instruments. The example imports the public library umbrella.
-/

@[expose] public section

namespace MathFinLib.Examples.Attainability

open MeasureTheory ProbabilityTheory

/-- The discounted stock price, with the terminal price frozen after date 1. -/
noncomputable def stock (t : ℕ) (ω : Fin 3) : ℝ :=
  if t = 0 then 1 else ![0, 1, 2] ω

/-- Discounted payoff of the European call with strike 1. -/
noncomputable def callPayoff (ω : Fin 3) : ℝ :=
  max (stock 1 ω - 1) 0

private theorem stock_adapted : StronglyAdapted (Filtration.twoStep (Fin 3)) stock := by
  intro t
  by_cases ht : t = 0
  · subst t
    change StronglyMeasurable[Filtration.twoStep (Fin 3) 0] (fun _ : Fin 3 ↦ (1 : ℝ))
    exact stronglyMeasurable_const
  · rw [Filtration.twoStep_of_ne_zero ht]
    exact (measurable_of_finite _).stronglyMeasurable

private theorem call_integral (Q : Measure (Fin 3)) [IsProbabilityMeasure Q] :
    ∫ ω, callPayoff ω ∂Q = Q.real {2} := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  norm_num [callPayoff, stock]

private theorem exists_call_emm {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω})
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) :
    ∃ Q, IsEMM (Filtration.twoStep (Fin 3)) P stock 1 Q ∧ ∫ ω, callPayoff ω ∂Q = p := by
  let q : Fin 3 → ℝ := ![p, 1 - 2 * p, p]
  have hq (i : Fin 3) : 0 < q i := by
    fin_cases i
    · exact hp.1
    · change 0 < 1 - 2 * p
      linarith [hp.2]
    · exact hp.1
  have hsum : ∑ i, q i = 1 := by
    rw [Fin.sum_univ_three]
    change p + (1 - 2 * p) + p = 1
    ring
  have hfair (g : Fin 3 → ℝ) (hg : g ∈ tradedGainsSubmodule (Filtration.twoStep (Fin 3)) stock 1) :
      ∑ i, q i * g i = 0 := by
    obtain ⟨φ, hφ, _, rfl⟩ := mem_tradedGainsSubmodule.mp hg
    have hφ₁ := hφ 0 zero_lt_one
    rw [Filtration.twoStep_zero] at hφ₁
    obtain ⟨a, ha⟩ := stronglyMeasurable_bot_iff.mp hφ₁
    rw [Fin.sum_univ_three]
    simp [martingaleTransform_real, stock, q, ha]
    ring
  obtain ⟨Q, hQ, hmass⟩ := exists_isEMM_real_singleton_tradedGainsSubmodule
    (fun t _ ↦ stock_adapted t) hP hq hsum hfair
  have := hQ.isProb
  exact ⟨Q, hQ, (call_integral Q).trans (hmass 2)⟩

/-- The exact equivalent-martingale-measure price range of the strike-1 call in the three-state
stock market. -/
theorem threeState_call_priceRange {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff = Set.Ioo 0 (1 / 2) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.isProb
    have hpos (i : Fin 3) : 0 < Q.real {i} :=
      ENNReal.toReal_pos (fun h ↦ (hP i).ne' (hQ.ac' h)) (measure_ne_top _ _)
    have hfair := ((isEMM_one_iff_onePeriod (Filtration.twoStep (Fin 3)) P stock
      stock_adapted (Filtration.twoStep_zero (Fin 3))).mp hQ).fair
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three] at hfair
    norm_num [stock] at hfair
    have hsum : Q.real {0} + Q.real {1} + Q.real {2} = 1 := by
      have htotal : ∑ i : Fin 3, Q.real {i} = 1 := by simp
      simpa only [Fin.sum_univ_three] using htotal
    change (∫ ω, callPayoff ω ∂Q) ∈ Set.Ioo 0 (1 / 2)
    rw [call_integral Q]
    exact ⟨hpos 2, by linarith [hpos 1]⟩
  · intro p hp
    exact exists_call_emm hP hp

/-- The stock market is arbitrage-free, but the strike-1 call is unreplicable and has lower and
upper martingale prices 0 and 1/2, respectively. -/
theorem threeState_call_checked {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    NoArbitrage (Filtration.twoStep (Fin 3)) P stock 1 ∧
      ¬ IsAttainableClaim (Filtration.twoStep (Fin 3)) stock 1 callPayoff ∧
      sInf (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 0 ∧
      sSup (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 1 / 2 := by
  obtain ⟨Q, hQ, _⟩ := exists_call_emm hP (p := 1 / 4) (by norm_num)
  have hgap :
      sInf (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 0 ∧
        sSup (emmPriceRange (Filtration.twoStep (Fin 3)) P stock 1 callPayoff) = 1 / 2 := by
    rw [threeState_call_priceRange hP, csInf_Ioo (by norm_num), csSup_Ioo (by norm_num)]
    exact ⟨rfl, rfl⟩
  refine ⟨hQ.noArbitrage, fun h ↦ ?_, hgap⟩
  have hc := (isAttainableClaim_iff_sInf_emmPriceRange_eq_sSup hP hQ).1 h
  rw [hgap.1, hgap.2] at hc
  norm_num at hc

/-- The discounted one-period excess returns of the stock and straddle in the three states. -/
noncomputable def stockAndStraddleReturns : Fin 2 → Fin 3 → ℝ :=
  ![fun ω ↦ stock 1 ω - 1, fun ω ↦ |stock 1 ω - 1| - 1 / 2]

/-- Initial discounted quotes for the stock and the straddle. -/
noncomputable def stockAndStraddleQuotes : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1 / 2]

/-- The stock and the strike-1 straddle, traded at 1 and 1/2 respectively at date 0. -/
noncomputable def stockAndStraddle (t : ℕ) (ω : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then stockAndStraddleQuotes
  else stockAndStraddleQuotes + multiStateReturn stockAndStraddleReturns ω

private theorem stockAndStraddle_increment :
    stockAndStraddle 1 - stockAndStraddle 0 = multiStateReturn stockAndStraddleReturns := by
  funext ω
  simp [stockAndStraddle]

private theorem exists_straddle_emm {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    ∃ Q, IsEMM (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 Q := by
  let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hq (i : Fin 3) : 0 < q i := by fin_cases i <;> norm_num [q]
  have hsum : ∑ i, q i = 1 := by norm_num [Fin.sum_univ_three, q]
  have hfair (k : Fin 2) : ∑ i, q i * stockAndStraddleReturns k i = 0 := by
    fin_cases k <;> norm_num [Fin.sum_univ_three, q, stockAndStraddleReturns, stock]
  obtain ⟨Q, hQ, _⟩ := exists_isCentringMeasure_real_singleton stockAndStraddleReturns P
    (fun ω ↦ (hP ω).ne') hq hsum hfair
  have hadapt : StronglyAdapted (Filtration.twoStep (Fin 3)) stockAndStraddle := by
    intro t
    by_cases ht : t = 0
    · subst t
      change StronglyMeasurable[Filtration.twoStep (Fin 3) 0]
        (fun _ : Fin 3 ↦ stockAndStraddleQuotes)
      exact stronglyMeasurable_const
    · rw [Filtration.twoStep_of_ne_zero ht]
      exact (measurable_of_finite _).stronglyMeasurable
  refine ⟨Q, (OnePeriodVector.isEMM_one_iff_isCentringMeasure P hadapt
    (Filtration.twoStep_zero (Fin 3))).2 ?_⟩
  rwa [stockAndStraddle_increment]

/-- Buy half a share and half a straddle priced at 1/2, financing 1/2 of the purchase
by borrowing. This replicates the call from initial wealth 1/4. An equivalent martingale
measure exists, and every such measure prices the call at the hedge cost. -/
theorem threeState_straddle_fixes_call_price {P : Measure (Fin 3)} (hP : ∀ ω, 0 < P {ω}) :
    IsAttainableClaim (Filtration.twoStep (Fin 3)) stockAndStraddle 1 callPayoff ∧
      emmPriceRange (Filtration.twoStep (Fin 3)) P stockAndStraddle 1 callPayoff = {1 / 4} := by
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1 / 2
  let g := martingaleTransform (fun _ _ ↦ θ) stockAndStraddle 1
  have hg : g ∈ tradedGainsSubmodule (Filtration.twoStep (Fin 3)) stockAndStraddle 1 :=
    martingaleTransform_mem_tradedGains (fun _ _ ↦ stronglyMeasurable_const)
      ⟨‖θ‖, fun _ _ _ ↦ le_rfl⟩
  have hrep : callPayoff = fun ω ↦ 1 / 4 + g ω := by
    funext ω
    have hgain : g ω = ∑ k, θ k * stockAndStraddleReturns k ω := by
      change martingaleTransform (fun _ _ ↦ θ) stockAndStraddle 1 ω = _
      rw [martingaleTransform, Finset.sum_range_one, ← Pi.sub_apply, stockAndStraddle_increment,
        inner_multiStateReturn]
    rw [hgain, Fin.sum_univ_two]
    fin_cases ω <;> norm_num [θ, callPayoff, stock, stockAndStraddleReturns]
  refine ⟨(mem_sup_span_one_iff _ _).2 ⟨1 / 4, g, hg, hrep⟩, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_straddle_emm hP
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
    ⟨Q, hQ, hQ.integral_eq_of_traded_replication hg hrep⟩)
  rintro _ ⟨Q', hQ', rfl⟩
  exact Set.mem_singleton_iff.2 (hQ'.integral_eq_of_traded_replication hg hrep)

end MathFinLib.Examples.Attainability
