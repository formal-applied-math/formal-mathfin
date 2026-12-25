/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib

/-!
# A complete-market discount factor from log utility

Use the library's two-state Kelly market with even odds and physical win probability
three quarters. Cash and the bet span both states. The fair probability is one half
in each state, so the complete-market utility theorem gives optimal wealth
`(3/2, 1/2)` from one unit of capital. This is the payoff of one unit of cash and a stake
of one half on the bet, the Kelly portfolio. The stochastic discount factor `(2/3, 2)`
is the library's Kelly numéraire theorem, `kellyMarket_numeraire_portfolio`, evaluated at
these numbers.

The bet costs nothing and yet gains one half on average. The factor accounts for this: it is low
on a win and high on a loss, and its covariance with the payoff of the bet is minus one half
(`even_money_covariance`), which cancels the mean gain.

## Scope

The inputs are illustrative, and all terminal wealths compared in the optimization are
positive in both states.
-/

@[expose] public section

namespace MathFinLib.Examples.CompleteLogMarket

open MathFinLib MathFinLib.Market MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

/-- The gain per unit staked at even odds. -/
def bet : Fin 2 → ℝ := ![1, -1]

/-- The investor's physical probabilities of a win and a loss. -/
noncomputable def belief : Fin 2 → ℝ := ![3 / 4, 1 / 4]

private noncomputable def fair : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private theorem fair_pos (ω : Fin 2) : 0 < fair ω := by fin_cases ω <;> norm_num [fair]

private theorem fair_prices : fair ∈ pricingProbVectorsForGains (ℝ ∙ bet) := by
  refine ⟨fun ω ↦ (fair_pos ω).le, by norm_num [fair, Fin.sum_univ_two], ?_⟩
  intro g hg
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
  norm_num [fair, bet, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]

private theorem cash_and_bet_span :
    (ℝ ∙ bet) ⊔ (ℝ ∙ (1 : Fin 2 → ℝ)) = ⊤ := by
  refine top_unique fun X _ ↦ Submodule.mem_sup.2 ?_
  refine ⟨((X 0 - X 1) / 2) • bet, Submodule.mem_span_singleton.2 ⟨_, rfl⟩,
    ((X 0 + X 1) / 2) • (1 : Fin 2 → ℝ), Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_⟩
  ext ω
  fin_cases ω <;> norm_num [bet, Pi.add_apply, Pi.smul_apply] <;> ring

/-- From one unit of capital the log investor's optimal terminal wealth is `3/2` on a win and
`1/2` on a loss, among all positive wealths reachable by cash and the bet. -/
theorem even_money_log_optimum :
    IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.log ∘ Y) belief)
      (wealthsFromGains (ℝ ∙ bet) 1 ∩ {Y | ∀ ω, 0 < Y ω}) ![3 / 2, 1 / 2] := by
  have hp (ω : Fin 2) : 0 < belief ω := by fin_cases ω <;> norm_num [belief]
  have h := isMaxOn_logUtility_of_complete hp (by norm_num [belief, Fin.sum_univ_two])
    (by norm_num : (0 : ℝ) < 1) cash_and_bet_span fair_prices fair_pos
  have he : (fun ω ↦ 1 * belief ω / fair ω) = ![3 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [belief, fair]
  dsimp only at h
  rw [he] at h
  exact h.2

/-- The even-money Kelly market with win probability three quarters has stochastic
discount factor two thirds on a win and two on a loss. -/
theorem even_money_sdf (ω : Fin 2) :
    (kellyMarket (3 / 4) 1).sdf (kellyFairLaw 1) 1 ω = ![2 / 3, 2] ω := by
  rw [(kellyMarket_numeraire_portfolio (by norm_num) (by norm_num) (by norm_num)).1 ω]
  fin_cases ω <;> norm_num [kellyFraction, kellyPayoff_win, kellyPayoff_lose]

/-- **Why a free bet may have a positive mean.** The bet has price zero and mean payoff one half
under the investor's law, and the factor has mean one, because cash costs one and pays one. By
`IsPricingMeasure.price_eq_expectation_add_cov` the covariance of its payoff with the discount
factor is therefore minus one half. -/
theorem even_money_covariance :
    cov[(kellyMarket (3 / 4) 1).sdf (kellyFairLaw 1) 1, (kellyMarket (3 / 4) 1).asset 1 1;
      (kellyMarket (3 / 4) 1).P] = -(1 / 2) := by
  have hQ := kellyFairLaw_isPricingMeasure (p := 3 / 4) (b := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have hlaw : IsProbabilityMeasure (kellyLaw (3 / 4)) :=
    isProbabilityMeasure_kellyLaw (by norm_num) (by norm_num)
  have hP : IsProbabilityMeasure (kellyMarket (3 / 4) 1).P := hlaw
  have hbond (ω : Fin 2) : (kellyMarket (3 / 4) 1).asset 0 1 ω = 1 := by simp [kellyMarket]
  have hN (ω : Fin 2) : (kellyMarket (3 / 4) 1).numeraire 0 ω = 1 := by
    simp [kellyMarket, kellyBetMarket, Market.oneDate]
  have hprice := hQ.price_eq_expectation_add_cov ((kellyMarket (3 / 4) 1).asset_adapted 1 1)
    .of_discrete .of_discrete
  have hsdf : ∫ ω, (kellyMarket (3 / 4) 1).sdf (kellyFairLaw 1) 1 ω
      ∂(kellyMarket (3 / 4) 1).P = 1 := by
    simpa [hbond, kellyPrice] using
      hQ.integral_sdf_mul_asset hN 0 (kellyMarket_asset_zero 0)
  have hmean : ∫ ω, (kellyMarket (3 / 4) 1).asset 1 1 ω ∂(kellyMarket (3 / 4) 1).P = 1 / 2 := by
    change ∫ ω, (kellyMarket (3 / 4) 1).asset 1 1 ω ∂(kellyLaw (3 / 4)) = 1 / 2
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two,
      kellyLaw_real_singleton _ (by norm_num) (by norm_num),
      kellyLaw_real_singleton _ (by norm_num) (by norm_num)]
    norm_num [kellyMarket_asset_one, kellyPayoff]
  rw [hQ.integral_deflator_mul_asset_of_ae_eq hN 1 (.of_forall (kellyMarket_asset_zero 1)) le_rfl,
    hsdf, hmean] at hprice
  norm_num [kellyPrice] at hprice
  linarith

end MathFinLib.Examples.CompleteLogMarket
