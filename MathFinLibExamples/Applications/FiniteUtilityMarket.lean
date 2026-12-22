/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Optimal wealth and an unspanned digital in a three-state market

The bond costs and pays one. Two stocks cost two each and both pay three in state zero
and one in the other states. The physical weights are `(3/4, 1/6, 1/12)`.

* From one unit of cash a log investor optimally ends with `(3/2, 1/2, 1/2)`. Either
  stock can be used to attain this wealth.
* The state-one digital has value `1/3` under the log investor's pricing probability
  and `1/4` under another equivalent pricing probability. The two prices rule out
  replication at any capital.
* With two investors and only cash initially outstanding, opposite views on the first state
  support clearing in both stocks and the bond at the quoted prices.
* For square-root utility the payoff `(9, 1, 1)` maximizes expected utility over positive
  terminal wealths from five units. The attained dual certificate proves that five is the
  least capital with a positive terminal wealth that can reach expected utility `5/2`.

## What the library supplies

Finite-market existence, wealth uniqueness, optimality by marginal-utility pricing,
and the attained affine-majorant dual certificate.

## Scope

Initial prices, payoffs and beliefs are illustrative. Terminal wealth is in units of the
traded bond. Holdings may be signed and the trades occur at one date.
-/

@[expose] public section

namespace MathFinLib.Examples.FiniteUtilityMarket

open MathFinLib Set
open scoped Matrix

/-- Initial prices of the unit bond and the two stocks. -/
def quotes : Fin 3 → ℝ := ![1, 2, 2]

/-- Terminal payoffs of the unit bond and the two stocks, in units of the bond. -/
def payoffs : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![3, 1, 1], ![3, 1, 1]]

/-- Prices and payoffs give the three rows of excess returns. -/
def excess : Matrix (Fin 3) (Fin 3) ℝ := fun i ω ↦ payoffs i ω - quotes i

/-- Zero-cost gains available by trading the bond and stocks. -/
noncomputable def gains : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ (Set.range excess.row)

/-- The investor's physical probabilities. -/
noncomputable def beliefs : Fin 3 → ℝ := ![3 / 4, 1 / 6, 1 / 12]

/-- The pricing vector selected by the log investor. -/
noncomputable def marginalPrices : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- Another strictly positive pricing vector. -/
noncomputable def alternativePrices : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

private theorem beliefs_pos (ω : Fin 3) : 0 < beliefs ω := by
  fin_cases ω <;> norm_num [beliefs]

private theorem beliefs_total : ∑ ω, beliefs ω = 1 := by
  norm_num [beliefs, Fin.sum_univ_succ]

private theorem marginalPrices_pos (ω : Fin 3) : 0 < marginalPrices ω := by
  fin_cases ω <;> norm_num [marginalPrices]

private theorem marginalPrices_pricing : marginalPrices ∈ pricingProbVectorsForGains gains := by
  change marginalPrices ∈ pricingProbVectorsForGains (Submodule.span ℝ (Set.range excess.row))
  rw [pricingProbVectorsForGains_span_range]
  refine ⟨fun ω ↦ (marginalPrices_pos ω).le, ?_, fun i ↦ ?_⟩
  · norm_num [marginalPrices, Fin.sum_univ_succ]
  · fin_cases i <;> norm_num [marginalPrices, excess, payoffs, quotes, Fin.sum_univ_succ]

private theorem alternativePrices_pricing :
    alternativePrices ∈ pricingProbVectorsForGains gains := by
  change alternativePrices ∈ pricingProbVectorsForGains (Submodule.span ℝ (Set.range excess.row))
  rw [pricingProbVectorsForGains_span_range]
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [alternativePrices]
  · norm_num [alternativePrices, Fin.sum_univ_succ]
  · fin_cases i <;> norm_num [alternativePrices, excess, payoffs, quotes, Fin.sum_univ_succ]

private theorem lift_portfolio_payoff {w : ℝ} {θ : Fin 3 → ℝ} (hθ : portfolioCost quotes θ = w) :
    portfolioPayoff payoffs θ ∈ wealthsFromGains gains w :=
  (mem_wealthsFromGains_excessPayoffs_iff (b := 0) (by norm_num [quotes])
    (fun ω ↦ by fin_cases ω <;> norm_num [payoffs])).2 ⟨θ, hθ, rfl⟩

/-- The log investor's wealth at the trading horizon. -/
noncomputable def logWealth : Fin 3 → ℝ := ![3 / 2, 1 / 2, 1 / 2]

private theorem logWealth_eq_firstStock :
    portfolioPayoff payoffs ![0, 1 / 2, 0] = logWealth := by
  ext ω
  fin_cases ω <;>
    norm_num [portfolioPayoff, payoffs, logWealth, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

private theorem logWealth_eq_secondStock :
    portfolioPayoff payoffs ![0, 0, 1 / 2] = logWealth := by
  ext ω
  fin_cases ω <;>
    norm_num [portfolioPayoff, payoffs, logWealth, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

private theorem logWealth_feasible :
    logWealth ∈ wealthsFromGains gains 1 ∩ {Y | ∀ ω, 0 < Y ω} := by
  refine ⟨?_, fun ω ↦ ?_⟩
  · rw [← logWealth_eq_firstStock]
    exact lift_portfolio_payoff (by norm_num [portfolioCost, quotes, dotProduct, Fin.sum_univ_succ])
  · fin_cases ω <;> norm_num [logWealth]

private theorem logWealth_prices (ω : Fin 3) :
    beliefs ω * 1 / logWealth ω = marginalPrices ω := by
  fin_cases ω <;> norm_num [beliefs, logWealth, marginalPrices]

private theorem logWealth_optimal :
    IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.log ∘ Y) beliefs)
      (wealthsFromGains gains 1 ∩ {Y | ∀ ω, 0 < Y ω}) logWealth := by
  refine (isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains beliefs_pos beliefs_total
    logWealth_feasible).2 ?_
  simpa only [funext logWealth_prices] using marginalPrices_pricing

/-- Two distinct stock holdings maximize portfolio utility. Every positive log-optimal
portfolio of cost one has payoff `(3/2, 1/2, 1/2)`. -/
theorem portfolios_optimal_with_redundant_stock :
    let feasible := {θ : Fin 3 → ℝ | portfolioCost quotes θ = 1 ∧
      ∀ ω, 0 < portfolioPayoff payoffs θ ω}
    IsMaxOn (portfolioUtility beliefs Real.log payoffs) feasible ![0, 1 / 2, 0] ∧
    IsMaxOn (portfolioUtility beliefs Real.log payoffs) feasible ![0, 0, 1 / 2] ∧
    ∀ θ ∈ feasible, IsMaxOn (portfolioUtility beliefs Real.log payoffs) feasible θ →
      portfolioPayoff payoffs θ = logWealth := by
  intro feasible
  have hcomp {θ : Fin 3 → ℝ} (hθ : portfolioPayoff payoffs θ = logWealth) :
      IsMaxOn (portfolioUtility beliefs Real.log payoffs) feasible θ := by
    intro η hη
    have h := logWealth_optimal ⟨lift_portfolio_payoff hη.1, hη.2⟩
    change expectedUtility Finset.univ (Real.log ∘ portfolioPayoff payoffs η) beliefs ≤
      expectedUtility Finset.univ (Real.log ∘ logWealth) beliefs at h
    change portfolioUtility beliefs Real.log payoffs η ≤ portfolioUtility beliefs Real.log payoffs θ
    rw [portfolioUtility, portfolioUtility, hθ]
    exact h
  refine ⟨hcomp logWealth_eq_firstStock, hcomp logWealth_eq_secondStock, ?_⟩
  have hNA : ¬ HasArbitrageMultiState excess :=
    noArbitrage_of_emm_multi excess
      ((hasEMMMultiState_iff_exists_pos_mem excess).2
        ⟨marginalPrices, by
          rw [← pricingProbVectorsForGains_span_range]
          exact marginalPrices_pricing, marginalPrices_pos⟩)
  obtain ⟨_, _, huniq⟩ := existsUnique_logOptimal_portfolioPayoff (A := payoffs) (pr := quotes)
    (p := beliefs) (w := 1) (b := 0) (by norm_num [quotes])
    (fun ω ↦ by fin_cases ω <;> norm_num [payoffs])
    beliefs_pos (by norm_num) hNA
  intro θ hθ hmax
  exact (huniq _ ⟨θ, hθ.1, rfl, hθ.2, hmax⟩).trans
    (huniq _ ⟨![0, 1 / 2, 0],
      by norm_num [portfolioCost, quotes, dotProduct, Fin.sum_univ_succ],
      logWealth_eq_firstStock, logWealth_feasible.2, hcomp logWealth_eq_firstStock⟩).symm

/-- The unspanned digital pays one in state one and zero in the other states. -/
def digital : Fin 3 → ℝ := ![0, 1, 0]

/-- In units of log-optimal wealth the digital has physical expectation `1/3`.
Another pricing vector values it at `1/4`, ruling out replication at any capital. -/
theorem digital_has_distinct_prices :
    (∑ ω, beliefs ω * (digital ω / logWealth ω)) = 1 / 3 ∧
      (∑ ω, alternativePrices ω * digital ω) = 1 / 4 ∧
      ∀ v, digital ∉ wealthsFromGains gains v := by
  have hm : (∑ ω, marginalPrices ω * digital ω) = 1 / 3 := by
    norm_num [marginalPrices, digital, Fin.sum_univ_succ]
  have ha : (∑ ω, alternativePrices ω * digital ω) = 1 / 4 := by
    norm_num [alternativePrices, digital, Fin.sum_univ_succ]
  refine ⟨?_, ha, fun v hv ↦ ?_⟩
  · rw [← hm]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [← logWealth_prices, mul_one,
      div_mul_eq_mul_div, mul_div_assoc]
  · have h₁ := sum_mul_eq_capital_of_mem_wealthsFromGains marginalPrices_pricing hv
    have h₂ := sum_mul_eq_capital_of_mem_wealthsFromGains alternativePrices_pricing hv
    linarith

/-- The payoff of four shares of the first stock financed with three borrowed units. -/
def squareRootWealth : Fin 3 → ℝ := ![9, 1, 1]

private theorem squareRootWealth_at_cost :
    squareRootWealth ∈ wealthsFromGains gains 5 ∩ {Y | ∀ ω, Y ω ∈ Ioi (0 : ℝ)} := by
  have he : portfolioPayoff payoffs ![-3, 4, 0] = squareRootWealth := by
    ext ω
    fin_cases ω <;> norm_num [portfolioPayoff, payoffs, squareRootWealth, Matrix.vecMul,
      dotProduct, Fin.sum_univ_succ]
  refine ⟨?_, fun ω ↦ ?_⟩
  · rw [← he]
    exact lift_portfolio_payoff (by norm_num [portfolioCost, quotes, dotProduct, Fin.sum_univ_succ])
  · fin_cases ω <;> norm_num [squareRootWealth]

private theorem sqrt_nine : Real.sqrt 9 = 3 := by
  convert Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num) using 1; norm_num

private theorem squareRootWealth_deriv (ω : Fin 3) :
    deriv Real.sqrt (squareRootWealth ω) = ![1 / 6, 1 / 2, 1 / 2] ω := by
  rw [(Real.hasDerivAt_sqrt (ne_of_gt (squareRootWealth_at_cost.2 ω))).deriv]
  fin_cases ω <;> norm_num [squareRootWealth, sqrt_nine]

private theorem squareRootWealth_value :
    expectedUtility Finset.univ (Real.sqrt ∘ squareRootWealth) beliefs = 5 / 2 := by
  norm_num [expectedUtility, beliefs, squareRootWealth, Fin.sum_univ_succ, sqrt_nine]

/-- The payoff `(9, 1, 1)` maximizes expected square-root utility over positive terminal
wealths from five units, and five is the minimum capital at which a positive terminal wealth
can achieve expected utility at least `5/2`. The supporting prices and a strictly positive
multiplier from the attained dual at five bound the utility at all lower budgets. -/
theorem squareRoot_minimum_capital :
    IsMaxOn (fun Y ↦ expectedUtility Finset.univ (Real.sqrt ∘ Y) beliefs)
        (wealthsFromGains gains 5 ∩ {Y | ∀ ω, Y ω ∈ Ioi (0 : ℝ)}) squareRootWealth ∧
      IsLeast {w : ℝ | ∃ Y ∈ wealthsFromGains gains w ∩ {Y | ∀ ω, 0 < Y ω},
        5 / 2 ≤ expectedUtility Finset.univ (Real.sqrt ∘ Y) beliefs} 5 := by
  have hc : ConcaveOn ℝ (Ioi 0) Real.sqrt :=
    Real.strictConcaveOn_sqrt.concaveOn.subset (fun _ h ↦ (le_of_lt h)) (convex_Ioi _)
  have hder (ω : Fin 3) : 0 < deriv Real.sqrt (squareRootWealth ω) := by
    rw [squareRootWealth_deriv]
    fin_cases ω <;> norm_num
  have hprices : marginalUtilityPricingVector beliefs Real.sqrt squareRootWealth =
      marginalPrices := by
    ext ω
    fin_cases ω <;> norm_num [marginalUtilityPricingVector, squareRootWealth_deriv,
      beliefs, marginalPrices, Fin.sum_univ_succ]
  have hmax := (isMaxOn_expectedUtility_iff_mem_pricingProbVectorsForGains isOpen_Ioi
    hc beliefs_pos hder squareRootWealth_at_cost).2 (hprices.symm ▸ marginalPrices_pricing)
  have hdual := isLeast_expectedUtility_affine_bounds isOpen_Ioi hc beliefs_pos hder
    squareRootWealth_at_cost hmax
  obtain ⟨q, l, a, hq, hl, hmajor, hvalue⟩ := hdual.1
  refine ⟨hmax, ⟨squareRootWealth, squareRootWealth_at_cost, squareRootWealth_value.ge⟩, ?_⟩
  rintro w ⟨Y, hY, htarget⟩
  have hupper : expectedUtility Finset.univ (Real.sqrt ∘ Y) beliefs ≤
      l * w + ∑ ω, beliefs ω * a ω := calc
    ∑ ω, beliefs ω * Real.sqrt (Y ω) ≤ ∑ ω, beliefs ω *
        (a ω + (l * q ω / beliefs ω) * Y ω) :=
      Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
        (hmajor ω _ (hY.2 ω)) (beliefs_pos ω).le
    _ = l * w + ∑ ω, beliefs ω * a ω := by
      rw [add_comm, ← sum_mul_eq_capital_of_mem_wealthsFromGains hq hY.1,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ ↦ by field_simp [(beliefs_pos ω).ne']
  rw [squareRootWealth_value] at hvalue
  by_contra! h
  have hlt := mul_lt_mul_of_pos_left h hl
  linarith [htarget.trans hupper]

/-- At every positive budget, the square-root investor can choose a portfolio
maximizing expected utility over all nonnegative portfolio payoffs. Its payoff is
positive in every state. -/
theorem squareRoot_portfolio_positive {w : ℝ} (hw : 0 < w) :
    ∃ θ : Fin 3 → ℝ, portfolioCost quotes θ = w ∧
      (∀ ω, 0 < portfolioPayoff payoffs θ ω) ∧
      IsMaxOn (portfolioUtility beliefs Real.sqrt payoffs)
        {η | portfolioCost quotes η = w ∧ ∀ ω, 0 ≤ portfolioPayoff payoffs η ω} θ := by
  obtain ⟨X, hX, hmax⟩ := exists_isMaxOn_sqrtUtility beliefs_pos
    marginalPrices_pricing marginalPrices_pos hw
  have hr :
      X ∈ wealthsFromGains gains w ↔ ∃ θ, portfolioCost quotes θ = w ∧
        portfolioPayoff payoffs θ = X :=
    mem_wealthsFromGains_excessPayoffs_iff (b := 0) (by norm_num [quotes])
      (fun ω ↦ by fin_cases ω <;> norm_num [payoffs])
  obtain ⟨θ, hθ, rfl⟩ := hr.1 hX.1
  exact ⟨θ, hθ, hX.2, fun η hη ↦ hmax ⟨lift_portfolio_payoff hη.1, hη.2⟩⟩

/-- The second investor assigns less probability to the first state. -/
noncomputable def otherBeliefs : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]

/-- Two log investors endowed with one bond each can trade half a share against
each other at the quoted prices. Both budgets bind, both demands are optimal, and
the demand for each security sums to its initial supply. -/
theorem two_investors_clear :
    let feasible := {θ : Fin 3 → ℝ | portfolioCost quotes θ = 1 ∧
      ∀ ω, 0 < portfolioPayoff payoffs θ ω}
    let first : Fin 3 → ℝ := ![0, 1 / 2, 0]
    let second : Fin 3 → ℝ := ![2, -(1 / 2), 0]
    first ∈ feasible ∧ second ∈ feasible ∧
      IsMaxOn (portfolioUtility beliefs Real.log payoffs) feasible first ∧
      IsMaxOn (portfolioUtility otherBeliefs Real.log payoffs) feasible second ∧
      first + second = ![2, 0, 0] := by
  intro feasible first second
  have hfirst : first ∈ feasible := by
    refine ⟨?_, ?_⟩
    · norm_num [first, portfolioCost, quotes, dotProduct, Fin.sum_univ_succ]
    · exact logWealth_eq_firstStock.symm ▸ logWealth_feasible.2
  have hsecond : second ∈ feasible := by
    refine ⟨?_, fun ω ↦ ?_⟩
    · norm_num [second, portfolioCost, quotes, dotProduct, Fin.sum_univ_succ]
    · fin_cases ω <;>
        norm_num [second, portfolioPayoff, payoffs, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have hp (ω : Fin 3) : 0 < otherBeliefs ω := by fin_cases ω <;> norm_num [otherBeliefs]
  have hsum : ∑ ω, otherBeliefs ω = 1 := by norm_num [otherBeliefs, Fin.sum_univ_succ]
  have htilt (ω : Fin 3) :
      otherBeliefs ω * 1 / portfolioPayoff payoffs second ω = marginalPrices ω := by
    fin_cases ω <;> norm_num [otherBeliefs, marginalPrices, second, portfolioPayoff, payoffs,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have hopt := (isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains hp hsum
    ⟨lift_portfolio_payoff hsecond.1, hsecond.2⟩).2 ((funext htilt).symm ▸ marginalPrices_pricing)
  refine ⟨hfirst, hsecond, portfolios_optimal_with_redundant_stock.1,
    fun η hη ↦ hopt ⟨lift_portfolio_payoff hη.1, hη.2⟩, ?_⟩
  ext ω
  fin_cases ω <;> norm_num [first, second, Pi.add_apply]

end MathFinLib.Examples.FiniteUtilityMarket
