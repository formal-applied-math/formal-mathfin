/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.FiniteLogUtility
public import MathFinLib.Choice.Utility.MarketMarginalUtility

/-!
# Portfolio utility maximization and state prices

In a one-period market with a traded unit bond, the payoffs of portfolios of cost `w`
are exactly the wealths from `w` and the span of the asset excess-return rows. Therefore
the finite gains-market existence and uniqueness results apply to the existing portfolio
utility objective. In a complete market the stochastic discount factor is the reciprocal
of optimal log wealth, scaled by the initial wealth.

## Main results

* `mem_wealthsFromGains_excessPayoffs_iff`: the fixed-capital gain representation and the
  portfolio budget describe the same terminal payoffs.
* `existsUnique_logOptimal_portfolioPayoff`: no arbitrage gives a log-optimal portfolio
  with positive terminal wealth, and every such portfolio pays the same wealth.
* `Market.IsPricingMeasure.sdf_eq_div_of_isMaxOn_logUtility`: a global optimum over
  positive budget-feasible portfolios gives the complete-market log SDF identity.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.1.
* [J. B. Long, *The numeraire portfolio*][Long1990].

## Tags

portfolio choice, log utility, incomplete markets, stochastic discount factor,
MSC 91B16, MSC 91G10, JEL G11, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory Set
open scoped Matrix NNReal Topology

variable {N K : ℕ} {A : Fin K → Fin N → ℝ} {pr : Fin K → ℝ} {w : ℝ}

private theorem portfolioPayoff_sub_cost (θ : Fin K → ℝ) :
    portfolioPayoff A θ - (fun _ ↦ portfolioCost pr θ) =
      θ ᵥ* (fun i ω ↦ A i ω - pr i : Matrix (Fin K) (Fin N) ℝ) := by
  ext ω
  simp only [portfolioPayoff, portfolioCost, Matrix.vecMul, dotProduct, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib]

/-- With a traded unit bond, a fixed-budget portfolio payoff is exactly initial cash
plus a gain in the span of the asset excess-return rows. -/
theorem mem_wealthsFromGains_excessPayoffs_iff {b : Fin K}
    (hb : pr b = 1) (hAb : ∀ ω, A b ω = 1) {X : Fin N → ℝ} :
    X ∈ wealthsFromGains
      (Submodule.span ℝ (Set.range (fun i ω ↦ A i ω - pr i))) w ↔
    ∃ θ, portfolioCost pr θ = w ∧ portfolioPayoff A θ = X := by
  classical
  let z : Matrix (Fin K) (Fin N) ℝ := fun i ω ↦ A i ω - pr i
  change X - (fun _ ↦ w) ∈ Submodule.span ℝ (Set.range z.row) ↔ _
  rw [← range_vecMulLinear z]
  constructor
  · rintro ⟨θ, hθ⟩
    change (θ ᵥ* z) = X - (fun _ ↦ w) at hθ
    let bond : Fin K → ℝ := Pi.single b 1
    have hcost : portfolioCost pr bond = 1 := by
      simp [bond, portfolioCost, dotProduct, Pi.single_apply, ite_mul, hb]
    have hpay (ω : Fin N) : portfolioPayoff A bond ω = 1 := by
      simp [bond, portfolioPayoff, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, hAb]
    refine ⟨θ + (w - portfolioCost pr θ) • bond, ?_, funext fun ω ↦ ?_⟩
    · rw [portfolioCost_add_smul, hcost, mul_one, add_sub_cancel]
    · have h := congrFun hθ ω
      change (θ ᵥ* z) ω = X ω - w at h
      rw [← portfolioPayoff_sub_cost (A := A) (pr := pr) θ] at h
      rw [portfolioPayoff_add_smul, hpay, mul_one]
      change portfolioPayoff A θ ω - portfolioCost pr θ = X ω - w at h
      linarith
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨θ, ?_⟩
    change θ ᵥ* z = _
    rw [← portfolioPayoff_sub_cost (A := A) (pr := pr) θ, hθ]

/-- In a finite one-period market with a unit bond, positive capital, full-support beliefs
and no arbitrage, a positive log-optimal portfolio payoff exists and is unique. The
optimizing portfolio itself can be nonunique. -/
theorem existsUnique_logOptimal_portfolioPayoff [NeZero N] {p : Fin N → ℝ} {b : Fin K}
    (hb : pr b = 1) (hAb : ∀ ω, A b ω = 1)
    (hp : ∀ ω, 0 < p ω) (hw : 0 < w)
    (hNA : ¬ HasArbitrageMultiState (fun i ω ↦ A i ω - pr i)) :
    ∃! X : Fin N → ℝ, ∃ θ, portfolioCost pr θ = w ∧ portfolioPayoff A θ = X ∧
      (∀ ω, 0 < X ω) ∧ IsMaxOn (portfolioUtility p Real.log A)
        {θ' | portfolioCost pr θ' = w ∧ ∀ ω, 0 < portfolioPayoff A θ' ω} θ := by
  let z : Matrix (Fin K) (Fin N) ℝ := fun i ω ↦ A i ω - pr i
  let G := Submodule.span ℝ (Set.range z.row)
  obtain ⟨q, hq, hqpos⟩ := (hasEMMMultiState_iff_exists_pos_mem z).1
    (hasEMM_multi_of_not_hasArbitrage z hNA)
  have hprices : q ∈ pricingProbVectorsForGains G := by
    change q ∈ pricingProbVectorsForGains (Submodule.span ℝ (Set.range z.row))
    rwa [pricingProbVectorsForGains_span_range]
  have hiff {Y : Fin N → ℝ} :
      Y ∈ wealthsFromGains G w ↔ ∃ θ, portfolioCost pr θ = w ∧ portfolioPayoff A θ = Y :=
    mem_wealthsFromGains_excessPayoffs_iff hb hAb
  refine (existsUnique_congr fun X ↦ ?_).1 (existsUnique_isMaxOn_logUtility hp hprices hqpos hw)
  constructor
  · rintro ⟨⟨hX, hpos⟩, hmax⟩
    obtain ⟨θ, hc, rfl⟩ := hiff.1 hX
    exact ⟨θ, hc, rfl, hpos, fun η hη ↦ hmax ⟨hiff.2 ⟨η, hη.1, rfl⟩, hη.2⟩⟩
  · rintro ⟨θ, hc, rfl, hpos, hmax⟩
    refine ⟨⟨hiff.2 ⟨θ, hc, rfl⟩, hpos⟩, fun Y hY ↦ ?_⟩
    obtain ⟨η, he, rfl⟩ := hiff.1 hY.1
    exact hmax ⟨he, hY.2⟩

namespace Market

open Contracts

/-- In a complete finite market, the existing SDF of any pricing measure is initial
capital over the payoff of a log-optimal portfolio. The maximization only compares
portfolios of the fixed cost whose terminal wealth is positive in every state. -/
theorem IsPricingMeasure.sdf_eq_div_of_isMaxOn_logUtility [NeZero N]
    {M : Market (Fin K) (Fin N)} [IsProbabilityMeasure M.P] {T : ℝ≥0} {Q : Measure (Fin N)}
    (hQ : M.IsPricingMeasure T Q) {n₀ : ℝ} (hS : M.IsFiniteComplete T n₀ pr)
    (hw : 0 < w) {θ : Fin K → ℝ} (hθ : portfolioCost pr θ = w)
    (hpos : ∀ ω, 0 < portfolioPayoff (fun j ↦ M.asset j T) θ ω)
    (hmax : IsMaxOn
      (fun η ↦ ∫ ω, Real.log (portfolioPayoff (fun j ↦ M.asset j T) η ω) ∂M.P)
      {η | portfolioCost pr η = w ∧ ∀ ω, 0 < portfolioPayoff (fun j ↦ M.asset j T) η ω} θ)
    (ω : Fin N) :
    M.sdf Q T ω = w / portfolioPayoff (fun j ↦ M.asset j T) θ ω := by
  let B := fun j ↦ M.asset j T
  have hc (ω : Fin N) : Continuous fun η ↦ portfolioPayoff B η ω := by
    simp only [portfolioPayoff, Matrix.vecMul, dotProduct]
    fun_prop
  have hposNear : ∀ᶠ η in 𝓝 θ, ∀ ω, 0 < portfolioPayoff B η ω := by
    rw [Filter.eventually_all]
    exact fun ω ↦ (hc ω).continuousAt.eventually (Ioi_mem_nhds (hpos ω))
  have hlocal : IsLocalMaxOn
      (fun η ↦ ∫ ω, Real.log (portfolioPayoff B η ω) ∂M.P)
      {η | portfolioCost pr η = w} θ := by
    filter_upwards [nhdsWithin_le_nhds hposNear, self_mem_nhdsWithin] with η hη hcost
    exact hmax ⟨hcost, hη⟩
  exact hQ.sdf_eq_div_of_logOptimal hS hθ hw hpos
    (foc_of_isLocalMaxOn_log hlocal hθ hpos) ω

end Market

end MathFinLib
