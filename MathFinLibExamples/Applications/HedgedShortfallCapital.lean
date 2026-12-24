/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Expected-shortfall capital for a claim that cannot be replicated

A desk owes one unit if the best of three equally likely states occurs, and nothing otherwise. It
can trade one asset, whose price changes by `2`, `1` or `-1`. Cash and the asset do not replicate
the claim. The desk holds expected-shortfall capital at level `1/2`; rates are zero.

Without trading the capital is `2/3`. With the best hedge it is `1/3`, and holding `1/3` of the
asset attains it. The value comes from the pricing side: the pricing vectors are
`q = (t, (1 - 3t)/2, (1 + t)/2)`, the cap `q_ω ≤ 2/3` of expected shortfall leaves
`t ∈ [0, 1/3]`, and the claim is worth `t` under `q`.

At level `1/4` the cap is `4/9`, every pricing vector violates it, and the required capital is not
bounded below: the desk's own risk measure sees a good deal in the asset. The probabilities are
illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.HedgedShortfallCapital

open MeasureTheory Set

/-- The three states are equally likely. -/
noncomputable def P : Measure (Fin 3) :=
  (PMF.ofFintype (fun _ ↦ (3 : ENNReal)⁻¹) (by
    simp [ENNReal.mul_inv_cancel])).toMeasure

instance : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _

theorem real_singleton (i : Fin 3) : P.real {i} = 1 / 3 := by
  rw [measureReal_def, P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  simp

/-- The change in the asset price. -/
def move : Fin 3 → ℝ := ![2, 1, -1]

/-- The desk's liability. -/
def claim : Fin 3 → ℝ := ![1, 0, 0]

/-- The zero-cost gains: any number of units of the asset. -/
def gains : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {move}

theorem mem_pricing_iff (q : Fin 3 → ℝ) :
    q ∈ pricingProbVectorsForGains gains ↔
      (∀ i, 0 ≤ q i) ∧ q 0 + q 1 + q 2 = 1 ∧ 2 * q 0 + q 1 - q 2 = 0 := by
  have hmove : ∑ i, q i * move i = 2 * q 0 + q 1 - q 2 := by
    simp [Fin.sum_univ_three, move]; ring
  constructor
  · rintro ⟨h0, h1, hg⟩
    rw [Fin.sum_univ_three] at h1
    exact ⟨h0, h1, hmove ▸ hg move (Submodule.mem_span_singleton_self _)⟩
  · rintro ⟨h0, h1, hm⟩
    refine ⟨h0, by rwa [Fin.sum_univ_three], fun g hg ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hmove, hm, mul_zero]

/-- No holding of cash and the asset pays the claim. -/
theorem claim_not_replicable : ¬ ∃ x θ : ℝ, ∀ i, claim i = x + θ * move i := by
  rintro ⟨x, θ, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [claim, move] at h0 h1 h2
  linarith

private theorem level : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

/-- **The capital with the best hedge is `1/3`.** -/
theorem hedged_capital :
    hedgedRisk (fun L ↦ expectedShortfall L P (1 / 2)) gains claim = 1 / 3 := by
  have hbest : (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) ∈ pricingProbVectorsForGains gains ∧
      ∀ i, (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) i ≤ (1 - 1 / 2)⁻¹ * P.real {i} := by
    refine ⟨(mem_pricing_iff _).2 ⟨fun i ↦ ?_, by norm_num, by norm_num⟩, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num
    · rw [real_singleton]
      fin_cases i <;> norm_num
  have h := isGreatest_hedgedRisk_expectedShortfall P level ⟨_, hbest⟩ claim
  refine h.unique ⟨⟨_, hbest, by simp [Fin.sum_univ_three, claim]⟩, ?_⟩
  rintro _ ⟨q, ⟨hq, hcap⟩, rfl⟩
  obtain ⟨h0, h1, hm⟩ := (mem_pricing_iff q).1 hq
  have h2 := hcap 2
  rw [real_singleton] at h2
  have hv : ∑ i, q i * claim i = q 0 := by simp [Fin.sum_univ_three, claim]
  change ∑ i, q i * claim i ≤ 1 / 3
  rw [hv]
  linarith [h0 1]

/-- **The capital without trading is `2/3`.** -/
theorem unhedged_capital : expectedShortfall claim P (1 / 2) = 2 / 3 := by
  have h := expectedShortfall_isLUB_representingSet P level claim
  rw [representingSet_expectedShortfall P level] at h
  refine h.unique (IsGreatest.isLUB ⟨⟨![2 / 3, 1 / 3, 0], ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩, ?_⟩, ?_⟩)
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · rw [real_singleton]
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three, claim]
  · rintro _ ⟨q, ⟨-, -, hcap⟩, rfl⟩
    have h0 := hcap 0
    rw [real_singleton] at h0
    have hv : ∑ i, q i * claim i = q 0 := by simp [Fin.sum_univ_three, claim]
    change ∑ i, q i * claim i ≤ 2 / 3
    rw [hv]
    linarith

/-- **Holding a third of the asset attains the hedged capital.** -/
theorem hedge_attains :
    expectedShortfall (claim - (1 / 3 : ℝ) • move) P (1 / 2) = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · refine (expectedShortfall_isLUB_representingSet P level _).2 ?_
    rw [representingSet_expectedShortfall P level]
    rintro _ ⟨q, ⟨hq0, hq1, -⟩, rfl⟩
    rw [Fin.sum_univ_three] at hq1
    change ∑ i, q i * (claim - (1 / 3 : ℝ) • move) i ≤ 1 / 3
    simp [Fin.sum_univ_three, claim, move]
    linarith [hq0 1]
  · rw [← hedged_capital]
    have hbest : (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) ∈ pricingProbVectorsForGains gains :=
      (mem_pricing_iff _).2 ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num⟩
    have hcap : (![1 / 3, 0, 2 / 3] : Fin 3 → ℝ) ∈
        representingSet fun L : Fin 3 → ℝ ↦ expectedShortfall L P (1 / 2) := by
      rw [representingSet_expectedShortfall P level]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three], fun i ↦ ?_⟩
      rw [real_singleton]
      fin_cases i <;> norm_num
    have hρ := expectedShortfall_isCoherentRiskMeasure (P := P) level
    exact hedgedRisk_le hρ (risk_neg_nonneg_of_mem hρ hcap hbest) claim
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- **At level `1/4` the asset is a good deal**: for every amount `b` some holding leaves an
expected shortfall below `b`. -/
theorem no_floor_at_quarter (b : ℝ) :
    ∃ g ∈ gains, expectedShortfall (claim - g) P (1 / 4) < b := by
  have hl : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine exists_gain_lt_of_not_nonempty (expectedShortfall_isCoherentRiskMeasure hl) ?_ claim b
  rw [representingSet_expectedShortfall_inter P hl]
  rintro ⟨q, hq, hcap⟩
  obtain ⟨h0, h1, hm⟩ := (mem_pricing_iff q).1 hq
  have h2 := hcap 2
  rw [real_singleton] at h2
  norm_num at h2
  linarith [h0 0]

end MathFinLib.Examples.HedgedShortfallCapital
