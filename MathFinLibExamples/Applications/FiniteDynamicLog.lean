/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Rebalancing a log-optimal portfolio at an intermediate date

A discounted stock starts at two and moves by one in either direction on each of two
dates. The four paths have physical probabilities `7/16` for two up moves and `3/16`
for each other path. Equal pricing probabilities make the stock a martingale.

From one unit of initial cash, buy one quarter of a share. After an up move increase
the position to one half of a share, and after a down move sell the whole position.
The strategy ends with wealth `7/4` after two up moves and `3/4` on each other path.
The physical state weight divided by the terminal wealth is `1/4` in every state,
certifying log optimality. The conditional physical price at date one of terminal
cash in units of the optimum is `4/5` after an up move and `4/3` after a down move.

## Scope

The two-date price tree and physical weights are illustrative. The initial capital,
gains and intermediate wealth are in units of the original cash numéraire.
-/

@[expose] public section

namespace MathFinLib.Examples.FiniteDynamicLog

open MathFinLib MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-- The two stock moves, with `true` recording an up move. -/
abbrev State := Bool × Bool

/-- A record of the observations at a given date. -/
def observed (n : ℕ) (ω : State) : State :=
  if n = 0 then (false, false) else if n = 1 then (ω.1, false) else ω

/-- Both moves are unknown initially. Each move is observed on its date. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace State) where
  seq n := MeasurableSpace.comap (observed n) inferInstance
  mono' j k hjk := by
    have h : observed j = observed j ∘ observed k := by
      funext ω
      simp only [Function.comp_apply, observed]
      split_ifs <;> simp_all
      omega
    dsimp only
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (measurable_of_finite _))
  le' n := (measurable_of_finite (observed n)).comap_le

/-- The signed price increment represented by an observed move. -/
noncomputable def step (b : Bool) : ℝ := if b then 1 else -1

/-- The discounted quote computed from the recorded moves. -/
noncomputable def quote (n : ℕ) (ω : State) : ℝ :=
  if n = 0 then 2 else if n = 1 then 2 + step ω.1 else 2 + step ω.1 + step ω.2

/-- The discounted stock price as a function of the observed history. -/
noncomputable def stock (n : ℕ) (ω : State) : ℝ := quote n (observed n ω)

/-- The holdings for the first period and the position chosen at the rebalancing date. -/
noncomputable def holdings (n : ℕ) (ω : State) : ℝ :=
  if n = 1 then 1 / 4 else if n = 2 ∧ ω.1 then 1 / 2 else 0

/-- Wealth of the self-financing strategy, including the initial unit of cash. -/
noncomputable def wealth (n : ℕ) (ω : State) : ℝ := 1 + martingaleTransform holdings stock n ω

/-- Physical probability of the recorded path. -/
noncomputable def physicalWeight (ω : State) : ℝ := if ω.1 ∧ ω.2 then 7 / 16 else 3 / 16

/-- The physical law of the two stock moves. -/
noncomputable def physical : Measure State := Measure.ofWeights Finset.univ physicalWeight

private noncomputable def fair : Measure State :=
  Measure.ofWeights Finset.univ (fun _ ↦ 1 / 4)

private theorem p_pos (ω : State) : 0 < physicalWeight ω := by
  simp only [physicalWeight]
  split_ifs <;> norm_num

private theorem p_sum : ∑ ω, physicalWeight ω = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, physicalWeight]

private theorem q_sum : ∑ _ : State, (1 / 4 : ℝ) = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

noncomputable instance : IsProbabilityMeasure physical :=
  Measure.isProbabilityMeasure_ofWeights (fun ω _ ↦ (p_pos ω).le) p_sum

private theorem physical_fullSupport (ω : State) : 0 < physical {ω} := by
  rw [physical, Measure.ofWeights_singleton, ENNReal.ofReal_pos]
  exact p_pos ω

private theorem physical_real (ω : State) : physical.real {ω} = physicalWeight ω := by
  rw [measureReal_def, physical, Measure.ofWeights_singleton, ENNReal.toReal_ofReal (p_pos ω).le]

private theorem fair_real (ω : State) : fair.real {ω} = 1 / 4 := by
  rw [measureReal_def, fair, Measure.ofWeights_singleton, ENNReal.toReal_ofReal (by norm_num)]

private theorem stock_adapted (n : ℕ) : StronglyMeasurable[information n] (stock n) :=
  ((measurable_of_finite (quote n)).comp (comap_measurable (observed n))).stronglyMeasurable

private theorem holdings_predictable (n : ℕ) (hn : n < 2) :
    StronglyMeasurable[information n] (holdings (n + 1)) := by
  interval_cases n
  · change StronglyMeasurable[information 0] (fun _ : State ↦ (1 / 4 : ℝ))
    exact stronglyMeasurable_const
  · let f (ω : State) : ℝ := if ω.1 then 1 / 2 else 0
    have h : StronglyMeasurable[MeasurableSpace.comap (observed 1) _] (f ∘ observed 1) :=
      ((measurable_of_finite f).comp (comap_measurable (observed 1))).stronglyMeasurable
    have he : f ∘ observed 1 = holdings (1 + 1) := by
      ext ω
      simp [holdings, Function.comp_apply, observed, f]
    exact he ▸ h

private theorem holdings_bounded :
    ∃ K : ℝ, ∀ n ≤ 2, ∀ ω, ‖holdings n ω‖ ≤ K := by
  refine ⟨1 / 2, fun n _ ω ↦ ?_⟩
  simp only [holdings]
  split_ifs <;> norm_num

private theorem fair_isEMM : IsEMM information physical stock 2 fair := by
  have hprob : IsProbabilityMeasure fair :=
    Measure.isProbabilityMeasure_ofWeights (fun _ _ ↦ by norm_num) q_sum
  refine ⟨⟨hprob, Measure.ofWeights_absolutelyContinuous_of_pos p_pos,
    Measure.ofWeights_absolutelyContinuous_of_pos (fun _ ↦ by norm_num)⟩, ?_⟩
  refine martingale_min_of_condExp_succ (fun n _ ↦ stock_adapted n)
    (fun _ _ ↦ Integrable.of_finite) fun n hn ↦ ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (information.le n) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) (fun A hA _ ↦ ?_) (stock_adapted n).aestronglyMeasurable
  change MeasurableSet[MeasurableSpace.comap (observed n) _] A at hA
  obtain ⟨B, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  have hzero : ∫ ω in observed n ⁻¹' B, (stock (n + 1) ω - stock n ω) ∂fair = 0 := by
    rw [← integral_indicator (information.le n _ hA), fair,
      Measure.integral_ofWeights _ (fun _ _ ↦ by norm_num),
      Fintype.sum_prod_type, Fintype.sum_bool]
    interval_cases n
    · by_cases hb : (false, false) ∈ B <;>
        norm_num [stock, quote, step, observed, Set.indicator_apply, Set.mem_preimage, hb]
    · by_cases h₀ : (false, false) ∈ B <;> by_cases h₁ : (true, false) ∈ B <;>
        norm_num [stock, quote, step, observed, Set.indicator_apply, Set.mem_preimage, h₀, h₁]
  rw [integral_sub Integrable.of_finite Integrable.of_finite] at hzero
  exact (sub_eq_zero.1 hzero).symm

private theorem wealth_two (ω : State) : wealth 2 ω = if ω.1 ∧ ω.2 then 7 / 4 else 3 / 4 := by
  obtain ⟨i, j⟩ := ω
  cases i <;> cases j <;>
    norm_num [wealth, martingaleTransform, holdings, stock, quote, step, observed,
      Finset.sum_range_succ, Real.inner_apply]

private theorem wealth_one (ω : State) : wealth 1 ω = if ω.1 then 5 / 4 else 3 / 4 := by
  obtain ⟨i, j⟩ := ω
  cases i <;> cases j <;>
    norm_num [wealth, martingaleTransform, holdings, stock, quote, step, observed,
      Finset.sum_range_succ, Real.inner_apply]

private theorem wealth_pos (ω : State) : 0 < wealth 2 ω := by
  rw [wealth_two]
  split_ifs <;> norm_num

private theorem wealth_feasible :
    wealth 2 ∈ wealthsFromGains (tradedGainsSubmodule information stock 2) 1 ∩
      {Y | ∀ ω, 0 < Y ω} :=
  ⟨mem_wealthsFromGains_iff.2
    ⟨_, martingaleTransform_mem_tradedGains holdings_predictable holdings_bounded, rfl⟩, wealth_pos⟩

private theorem wealth_optimal :
    IsMaxOn (fun Y ↦ ∫ ω, Real.log (Y ω) ∂physical)
      (wealthsFromGains (tradedGainsSubmodule information stock 2) 1 ∩
        {Y | ∀ ω, 0 < Y ω}) (wealth 2) := by
  have hp (ω : State) : 0 < physical.real {ω} := physical_real ω ▸ p_pos ω
  have hq (ω : State) : physical.real {ω} * 1 / wealth 2 ω = fair.real {ω} := by
    rw [physical_real, fair_real, wealth_two]
    unfold physicalWeight
    split_ifs <;> norm_num
  have hqmem := fair_isEMM.mem_pricingProbVectorsForGains
  rw [← funext hq] at hqmem
  simpa only [expectedUtility_univ_real_eq_integral, Function.comp_apply] using
    (isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains hp (by simp) wealth_feasible).2 hqmem

/-- The rebalanced portfolio produces a log-optimal terminal payoff, every log-optimal terminal
payoff equals it, and some equivalent martingale law gives two up moves probability one
quarter. -/
theorem rebalanced_wealth_unique_and_prices_allUp :
    (∀ ω, wealth 2 ω = if ω.1 ∧ ω.2 then 7 / 4 else 3 / 4) ∧
    IsMaxOn (fun Y ↦ ∫ ω, Real.log (Y ω) ∂physical)
      (wealthsFromGains (tradedGainsSubmodule information stock 2) 1 ∩ {Y | ∀ ω, 0 < Y ω})
      (wealth 2) ∧
    (∀ Y ∈ wealthsFromGains (tradedGainsSubmodule information stock 2) 1 ∩
        {Y | ∀ ω, 0 < Y ω},
      IsMaxOn (fun Y ↦ ∫ ω, Real.log (Y ω) ∂physical)
        (wealthsFromGains (tradedGainsSubmodule information stock 2) 1 ∩
          {Y | ∀ ω, 0 < Y ω}) Y → Y = wealth 2) ∧
    (∃ Q, IsEMM information physical stock 2 Q ∧ Q.real {(true, true)} = 1 / 4) := by
  refine ⟨wealth_two, wealth_optimal, ?_, ?_⟩
  · obtain ⟨_, _, hUnique⟩ := (noArbitrage_iff_existsUnique_dynamicLogOptimal
      (w := 1) (fun n _ ↦ stock_adapted n) physical_fullSupport (by norm_num)).1
        fair_isEMM.noArbitrage
    exact fun Y hY hmax ↦ (hUnique Y ⟨hY, hmax⟩).trans
      (hUnique _ ⟨wealth_feasible, wealth_optimal⟩).symm
  · obtain ⟨Q, hQ, hmass⟩ := exists_isEMM_of_dynamicLogOptimal (fun n _ ↦ stock_adapted n)
      physical_fullSupport (by norm_num) wealth_feasible wealth_optimal
    refine ⟨Q, hQ, ?_⟩
    rw [hmass, physical_real, wealth_two]
    norm_num [physicalWeight]

/-- At the rebalancing date the physical conditional expectation of terminal cash in
log-optimal wealth units is `4/5` after an up move and `4/3` after a down move. -/
theorem conditional_cash_price :
    physical[fun ω ↦ 1 / wealth 2 ω | information 1] =ᵐ[physical]
      fun ω ↦ if ω.1 then 4 / 5 else 4 / 3 := by
  have hR := (martingale_div_dynamicLogOptimal (fun n _ ↦ stock_adapted n) physical_fullSupport
    (by norm_num : (0 : ℝ) < 1) holdings_predictable holdings_bounded wealth_pos wealth_optimal).2
    1 (fun _ _ ↦ 0) (fun _ _ ↦ stronglyMeasurable_zero) ⟨0, fun _ _ _ ↦ by simp⟩
  have h := hR.condExp_ae_eq (show (1 : ℕ) ≤ 2 by decide)
  have hzero (n : ℕ) (ω : State) : martingaleTransform (fun _ _ ↦ (0 : ℝ)) stock n ω = 0 := by
    simp [martingaleTransform]
  have he : physical[fun ω ↦ 1 / wealth 2 ω | information 1] =ᵐ[physical]
      fun ω ↦ 1 / wealth 1 ω := by
    simpa only [min_eq_left (show (1 : ℕ) ≤ 2 by decide), min_self, hzero, add_zero, wealth] using h
  refine he.mono fun ω hω ↦ ?_
  rw [hω]
  change 1 / wealth 1 ω = (if ω.1 then 4 / 5 else 4 / 3)
  rw [wealth_one]
  split_ifs <;> norm_num

end MathFinLib.Examples.FiniteDynamicLog
