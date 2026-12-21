/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A complete-market discount factor from log utility

Use the library's two-state Kelly market with even odds and physical win probability
three quarters. Cash and the bet span both states. The fair probability is one half
in each state, so the complete-market utility theorem gives optimal wealth
`(3/2, 1/2)) from one unit of capital. Substituting the optimum into the complete
market theorem for the stochastic discount factor gives `(2/3, 2)`.

## Scope

The portfolio contains one unit of cash and a stake of one half on the bet. These inputs
are illustrative and all portfolios compared in the optimization have positive wealth in
both states.
-/

@[expose] public section

namespace MathFinLib.Examples.CompleteLogMarket

open MathFinLib MathFinLib.Market MeasureTheory Set
open scoped Matrix NNReal

private def bet : Fin 2 → ℝ := ![1, -1]

private noncomputable def market := kellyMarket (3 / 4) 1

private noncomputable def belief : Fin 2 → ℝ := ![3 / 4, 1 / 4]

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

private theorem paid_from_cash_and_bet {θ : Fin 2 → ℝ} (hc : portfolioCost kellyPrice θ = 1) :
    portfolioPayoff (kellyPayoff 1) θ ∈ wealthsFromGains (ℝ ∙ bet) 1 := by
  have hz : θ 0 = 1 := (kellyCost θ).symm.trans hc
  refine mem_wealthsFromGains_iff.2 ⟨θ 1 • bet, Submodule.mem_span_singleton.2 ⟨_, rfl⟩,
    funext fun ω ↦ ?_⟩
  fin_cases ω <;> simp [kellyPayoff_win, kellyPayoff_lose, hz, bet, Pi.smul_apply, smul_eq_mul,
    sub_eq_add_neg]

/-- The even-money Kelly market with win probability three quarters has stochastic
discount factor two thirds on a win and two on a loss. -/
theorem even_money_sdf (ω : Fin 2) :
    (kellyMarket (3 / 4) 1).sdf (kellyFairLaw 1) 1 ω = ![2 / 3, 2] ω := by
  have hp (ω : Fin 2) : 0 < belief ω := by fin_cases ω <;> norm_num [belief]
  have hopt := isMaxOn_logUtility_of_complete hp (by norm_num [belief, Fin.sum_univ_two])
    (by norm_num : (0 : ℝ) < 1) cash_and_bet_span fair_prices fair_pos
  have he : (fun ω ↦ 1 * belief ω / fair ω) = portfolioPayoff (kellyPayoff 1) ![1, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [belief, fair, kellyPayoff_win, kellyPayoff_lose]
  dsimp only at hopt
  rw [he] at hopt
  have hP : IsProbabilityMeasure market.P :=
    isProbabilityMeasure_kellyLaw (by norm_num) (by norm_num)
  have hbelief : (fun i ↦ market.P.real {i}) = belief := by
    ext i
    change (kellyLaw (3 / 4)).real {i} = belief i
    rw [kellyLaw_real_singleton _ (by norm_num) (by norm_num)]
    fin_cases i <;> norm_num [belief]
  have hpay : (fun j ↦ market.asset j 1) = kellyPayoff 1 :=
    funext fun j ↦ funext (kellyMarket_asset_one j)
  have hmax : IsMaxOn
      (fun η ↦ ∫ i, Real.log (portfolioPayoff (fun j ↦ market.asset j 1) η i) ∂market.P)
      {η | portfolioCost kellyPrice η = 1 ∧
        ∀ i, 0 < portfolioPayoff (fun j ↦ market.asset j 1) η i} ![1, 1 / 2] := by
    rw [hpay]
    intro η hη
    have h := hopt.2 ⟨paid_from_cash_and_bet hη.1, hη.2⟩
    change expectedUtility Finset.univ (Real.log ∘ portfolioPayoff (kellyPayoff 1) η) belief ≤
      expectedUtility Finset.univ
        (Real.log ∘ portfolioPayoff (kellyPayoff 1) ![1, 1 / 2]) belief at h
    simp only [← hbelief, expectedUtility_univ_real_eq_integral] at h
    exact h
  have hQ : market.IsPricingMeasure 1 (kellyFairLaw 1) :=
    kellyFairLaw_isPricingMeasure (by norm_num) (by norm_num) (by norm_num)
  have hS : market.IsFiniteComplete 1 1 kellyPrice :=
    kellyMarket_isFiniteComplete (by norm_num) (by norm_num) (by norm_num)
  have hpos (i : Fin 2) : 0 < portfolioPayoff (fun j ↦ market.asset j 1) ![1, 1 / 2] i :=
    hpay.symm ▸ hopt.1.2 i
  have h := hQ.sdf_eq_div_of_isMaxOn_logUtility hS (by norm_num)
    (by rw [kellyCost]; norm_num) hpos hmax ω
  rw [hpay] at h
  change market.sdf (kellyFairLaw 1) 1 ω = _
  rw [h]
  fin_cases ω <;> norm_num [kellyPayoff_win, kellyPayoff_lose]

end MathFinLib.Examples.CompleteLogMarket
