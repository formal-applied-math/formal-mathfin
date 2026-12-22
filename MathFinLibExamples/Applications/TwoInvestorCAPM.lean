/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Equilibrium risk premia with two investors and two stocks

The question: two investors, each with one unit of wealth, hold two stocks in fixed supply. What
excess returns clear the market, what are the stocks' betas, and how does the market premium move
with the second investor's risk aversion?

The data are illustrative. Returns live on four equally likely states: the stocks have volatilities
20% and 10% and correlation 0.6. The supply is 1.2 units of wealth in the first stock and 0.8 in
the second, so the market portfolio has weights 0.6 and 0.4 and the bond is in zero net supply.
The first investor's risk aversion is 2, the second's is `γ > 0`. Each investor maximises the mean
excess return of the position minus half the risk aversion times its variance, with no
constraint on holdings. Excess returns are taken as given by both investors.

The library's market-clearing theorem `meanVariance_equilibrium_iff`, at risk tolerances `1/2`
and `1/γ`, gives exactly one equilibrium, in which the excess returns are `2γ / (γ + 2)` times the
covariance of each stock with the total supply. The beta representation and the market premium come
from `capm_of_market_clearing` and `marketPremium_of_market_clearing`. At `γ = 6` the excess
returns are 8.64% and 3.36% and the market premium is 6.528%. The betas, `45/34` and `35/68`, do
not depend on `γ`; the market premium does.

The model has one period and mean–variance preferences. It does not derive those preferences
from expected utility, and it does not price the bond.

## References

* [W. F. Sharpe, *Capital Asset Prices: A Theory of Market Equilibrium under Conditions of
  Risk*][Sharpe1964]

## Tags

CAPM, market clearing, mean–variance, beta, market risk premium, JEL G12, JEL G11
-/

@[expose] public section

namespace MathFinLib.Examples.TwoInvestorCAPM

open MeasureTheory ProbabilityTheory Matrix

/-- The four states are equally likely. -/
noncomputable def law : Measure (Fin 4) := (4 : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure law := ⟨by
  simp [law, ENNReal.inv_mul_cancel]⟩

/-- The deviations of the two stock returns from their means. -/
noncomputable def shock : Fin 2 → Fin 4 → ℝ :=
  ![![1 / 5, 1 / 5, -(1 / 5), -(1 / 5)], ![7 / 50, -(1 / 50), 1 / 50, -(7 / 50)]]

/-- The stock returns when their means are `m`. -/
noncomputable def returns (m : Fin 2 → ℝ) (i : Fin 2) (ω : Fin 4) : ℝ := m i + shock i ω

/-- The covariance matrix of the two returns. -/
noncomputable def covMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 25, 3 / 250; 3 / 250, 1 / 100]

/-- The supply of the two stocks, in units of wealth. -/
noncomputable def supply : Fin 2 → ℝ := ![6 / 5, 4 / 5]

/-- The weights of the market portfolio. -/
noncomputable def marketWeights : Fin 2 → ℝ := ![3 / 5, 2 / 5]

theorem returns_memLp (m : Fin 2 → ℝ) (i : Fin 2) : MemLp (returns m i) 2 law :=
  MemLp.of_discrete

/-- The covariance of two portfolios of the stocks is given by the covariance matrix. -/
theorem covariance_portfolios (m x y : Fin 2 → ℝ) :
    cov[∑ k, x k • returns m k, ∑ k, y k • returns m k; law] = x ⬝ᵥ (covMatrix *ᵥ y) := by
  have h (f : Fin 4 → ℝ) : ∫ ω, f ω ∂law = (∑ ω, f ω) / 4 := by
    rw [law, integral_smul_measure, integral_count]
    simp [div_eq_inv_mul]
  simp only [covariance, h, returns, shock, covMatrix, Fin.sum_univ_two, Fin.sum_univ_four,
    dotProduct, mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, cons_val]
  ring

/-- Mean excess return of the position `x` minus half the risk aversion times its variance. -/
noncomputable def objective (γ : ℝ) (m e x : Fin 2 → ℝ) : ℝ :=
  x ⬝ᵥ e - γ / 2 * Var[∑ k, x k • returns m k; law]

/-- The covariance matrix is that of the returns. -/
theorem covMatrix_eq (m : Fin 2 → ℝ) :
    covMatrix = Matrix.of fun i j ↦ cov[returns m i, returns m j; law] := by
  ext i j
  have h := covariance_portfolios m (Pi.single i 1) (Pi.single j 1)
  have hs (l : Fin 2) : ∑ k, (Pi.single l 1 : Fin 2 → ℝ) k • returns m k = returns m l := by
    simp [Pi.single_apply, ite_smul]
  rw [hs, hs, single_one_dotProduct, mulVec_single_one] at h
  exact h.symm

theorem covMatrix_posDef : covMatrix.PosDef := by
  have hpsd : covMatrix.PosSemidef :=
    covMatrix_eq 0 ▸ posSemidef_covariance (returns 0) (returns_memLp 0)
  exact hpsd.posDef_iff_isUnit.2 <| (isUnit_iff_isUnit_det _).2 <| isUnit_iff_ne_zero.2 <| by
    norm_num [covMatrix, det_fin_two]

/-- The two risk tolerances. -/
noncomputable def tolerance (γ : ℝ) : Fin 2 → ℝ := ![2⁻¹, γ⁻¹]

/-- The investor of risk aversion `a` has the library's mean–variance objective at risk tolerance
`a⁻¹`. -/
theorem objective_eq (a : ℝ) (m e : Fin 2 → ℝ) :
    objective a m e = fun x ↦ x ⬝ᵥ e - x ⬝ᵥ (covMatrix *ᵥ x) / (2 * a⁻¹) := by
  funext x
  rw [objective, ← covariance_self (by fun_prop), covariance_portfolios]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- An equilibrium at excess returns `e`: both positions are optimal and they absorb the supply. -/
def IsEquilibrium (γ : ℝ) (m e x y : Fin 2 → ℝ) : Prop :=
  IsMaxOn (objective 2 m e) Set.univ x ∧ IsMaxOn (objective γ m e) Set.univ y ∧ x + y = supply

/-- An equilibrium is a market clearing of the library's two mean–variance investors. -/
theorem isEquilibrium_iff_clearing (γ : ℝ) (m e x y : Fin 2 → ℝ) :
    IsEquilibrium γ m e x y ↔
      (∀ k, IsMaxOn (fun z ↦ z ⬝ᵥ e - z ⬝ᵥ (covMatrix *ᵥ z) / (2 * tolerance γ k)) Set.univ
        (![x, y] k)) ∧ ∑ k, ![x, y] k = supply := by
  simp [IsEquilibrium, objective_eq, tolerance, Fin.forall_fin_two, and_assoc]

theorem tolerance_pos {γ : ℝ} (hγ : 0 < γ) (k : Fin 2) : 0 < tolerance γ k := by
  fin_cases k <;> simp [tolerance, hγ]

/-- Exactly one triple of excess returns and positions clears the market. -/
theorem isEquilibrium_iff {γ : ℝ} (hγ : 0 < γ) (m e x y : Fin 2 → ℝ) :
    IsEquilibrium γ m e x y ↔
      e = (2 * γ / (γ + 2)) • (covMatrix *ᵥ supply) ∧
        x = (γ / (γ + 2)) • supply ∧ y = (2 / (γ + 2)) • supply := by
  have hγ0 := hγ.ne'
  have hγ2 : γ + 2 ≠ 0 := by positivity
  have hsum : (∑ k, tolerance γ k)⁻¹ = 2 * γ / (γ + 2) := by
    simp only [tolerance, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
    field_simp
  have h₁ : tolerance γ 0 / ∑ k, tolerance γ k = γ / (γ + 2) := by
    rw [div_eq_mul_inv, hsum]
    simp only [tolerance, cons_val_zero]
    field_simp
  have h₂ : tolerance γ 1 / ∑ k, tolerance γ k = 2 / (γ + 2) := by
    rw [div_eq_mul_inv, hsum]
    simp only [tolerance, cons_val_one, cons_val_fin_one]
    field_simp
  rw [isEquilibrium_iff_clearing,
    meanVariance_equilibrium_iff covMatrix_posDef (tolerance_pos hγ), Fin.forall_fin_two, h₁, h₂,
    hsum]
  rfl

/-- **The CAPM in every equilibrium.** Each stock's excess return is its beta to the market
portfolio times the market premium. The premium is `4γ / (γ + 2)` times the market variance
`0.02176`, and the betas are `45/34` and `35/68` whatever `γ` is. -/
theorem capm_of_isEquilibrium {γ : ℝ} (hγ : 0 < γ) {m e x y : Fin 2 → ℝ}
    (h : IsEquilibrium γ m e x y) :
    let M := ∑ k, marketWeights k • returns m k
    (∀ i, e i = beta cov[returns m i, M; law] Var[M; law] * (marketWeights ⬝ᵥ e)) ∧
      beta cov[returns m 0, M; law] Var[M; law] = 45 / 34 ∧
      beta cov[returns m 1, M; law] Var[M; law] = 35 / 68 ∧
      marketWeights ⬝ᵥ e = 4 * γ / (γ + 2) * (68 / 3125) := by
  intro M
  obtain ⟨hopt, hclear⟩ := (isEquilibrium_iff_clearing γ m e x y).1 h
  rw [covMatrix_eq m] at hopt
  have hcov (i : Fin 2) : cov[returns m i, M; law] = (covMatrix *ᵥ marketWeights) i := by
    have := covariance_portfolios m (Pi.single i 1) marketWeights
    rwa [show ∑ k, (Pi.single i 1 : Fin 2 → ℝ) k • returns m k = returns m i by
      simp [Pi.single_apply, ite_smul], single_one_dotProduct] at this
  have hvar : Var[M; law] = 68 / 3125 := by
    rw [← covariance_self (by fun_prop), covariance_portfolios]
    norm_num [covMatrix, marketWeights, dotProduct, mulVec, Fin.sum_univ_two]
  -- the supply is two units of the market portfolio
  have hsupply : supply = (2 : ℝ) • marketWeights := by
    ext i; fin_cases i <;> norm_num [supply, marketWeights]
  have hS : ∑ i, supply i • returns m i = (2 : ℝ) • M := by
    simp only [hsupply, M, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
  have hvarS : Var[∑ i, supply i • returns m i; law] = 4 * (68 / 3125) := by
    rw [hS, variance_smul, hvar]
    norm_num
  have hprem : marketWeights ⬝ᵥ e = 4 * γ / (γ + 2) * (68 / 3125) := by
    have h := marketPremium_of_market_clearing (returns_memLp m) (tolerance_pos hγ) hopt hclear
    rw [hvarS, hsupply, smul_dotProduct, smul_eq_mul] at h
    have hT : ∑ k, tolerance γ k = (γ + 2) / (2 * γ) := by
      have hγ0 := hγ.ne'
      simp only [tolerance, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
      field_simp
    rw [hT, div_div_eq_mul_div] at h
    linear_combination h / 2
  refine ⟨fun i ↦ ?_, ?_, ?_, hprem⟩
  · have h := capm_of_market_clearing (returns_memLp m) (tolerance_pos hγ) hopt hclear
      (by rw [hvarS]; norm_num) i
    rw [hS, covariance_smul_right, variance_smul, hvar, hsupply, smul_dotProduct,
      smul_eq_mul] at h
    rw [h, hvar, beta, beta]
    ring
  · rw [hcov, hvar]
    norm_num [beta, covMatrix, marketWeights, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hcov, hvar]
    norm_num [beta, covMatrix, marketWeights, mulVec, dotProduct, Fin.sum_univ_two]

/-- With the second investor's risk aversion at 6, an equilibrium exists and the excess returns
are 8.64% and 3.36%. -/
theorem sample_equilibrium (m : Fin 2 → ℝ) :
    (∃ x y, IsEquilibrium 6 m ![54 / 625, 21 / 625] x y) ∧
      ∀ e x y, IsEquilibrium 6 m e x y → e = ![54 / 625, 21 / 625] := by
  have he : (2 * 6 / (6 + 2) : ℝ) • (covMatrix *ᵥ supply) = ![54 / 625, 21 / 625] := by
    ext i
    fin_cases i <;> norm_num [covMatrix, supply, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨_, _, (isEquilibrium_iff (by norm_num) m _ _ _).2 ⟨he.symm, rfl, rfl⟩⟩,
    fun e x y h ↦ ?_⟩
  rw [((isEquilibrium_iff (by norm_num) m e x y).1 h).1, he]

end MathFinLib.Examples.TwoInvestorCAPM
