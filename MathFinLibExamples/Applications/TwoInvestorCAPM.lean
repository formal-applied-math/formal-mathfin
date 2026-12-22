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

Clearing forces the excess returns: the example proves that there is exactly one equilibrium, in
which the excess returns are `2γ / (γ + 2)` times the covariance of each stock with the total
supply. The beta representation then comes from the library's
`capm_from_market_equilibrium_covariance`, whose cross-product condition is derived here from the
two investors' first-order conditions rather than assumed. At `γ = 6` the excess returns are
8.64% and 3.36% and the market premium is 6.528%. The betas, `45/34` and `35/68`, do not depend
on `γ`; the market premium does.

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

/-- A position is optimal exactly when the risk aversion times its covariances with the stocks
equals their excess returns. -/
theorem isMaxOn_objective_iff {γ : ℝ} (hγ : 0 < γ) (m e x : Fin 2 → ℝ) :
    IsMaxOn (objective γ m e) Set.univ x ↔ γ • (covMatrix *ᵥ x) = e := by
  have hvar (z : Fin 2 → ℝ) : Var[∑ k, z k • returns m k; law] = z ⬝ᵥ (covMatrix *ᵥ z) := by
    rw [← covariance_self (by fun_prop), covariance_portfolios]
  have hsq (d : Fin 2 → ℝ) : objective γ m e (x + d) - objective γ m e x
      = d ⬝ᵥ (e - γ • (covMatrix *ᵥ x)) - γ / 2 * (d ⬝ᵥ (covMatrix *ᵥ d)) := by
    rw [objective, objective, hvar, hvar]
    simp only [covMatrix, dotProduct, mulVec, Fin.sum_univ_two, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    ring
  have hform (d : Fin 2 → ℝ) : d ⬝ᵥ (covMatrix *ᵥ d)
      = (d 0) ^ 2 / 25 + 3 * d 0 * d 1 / 125 + (d 1) ^ 2 / 100 := by
    simp only [covMatrix, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  constructor
  · intro h
    set r : Fin 2 → ℝ := e - γ • (covMatrix *ᵥ x) with hr
    have hgain := hsq (γ⁻¹ • r)
    have hle : objective γ m e (x + γ⁻¹ • r) ≤ objective γ m e x := h (Set.mem_univ _)
    have hval : γ⁻¹ • r ⬝ᵥ r - γ / 2 * (γ⁻¹ • r ⬝ᵥ (covMatrix *ᵥ (γ⁻¹ • r)))
        = γ⁻¹ * ((r 0) ^ 2 + (r 1) ^ 2
          - ((r 0) ^ 2 / 25 + 3 * r 0 * r 1 / 125 + (r 1) ^ 2 / 100) / 2) := by
      rw [hform]
      simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [hval] at hgain
    have hnonpos : (r 0) ^ 2 + (r 1) ^ 2
        - ((r 0) ^ 2 / 25 + 3 * r 0 * r 1 / 125 + (r 1) ^ 2 / 100) / 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (inv_pos.2 hγ)
    have h0 : r 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm
      (by nlinarith [sq_nonneg (r 0 - r 1), sq_nonneg (r 1)]) (sq_nonneg _)
    have h1 : r 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm
      (by nlinarith [sq_nonneg (r 0 - r 1), sq_nonneg (r 0)]) (sq_nonneg _)
    refine (sub_eq_zero.1 (?_ : r = 0)).symm
    ext i
    fin_cases i <;> assumption
  · intro h y _
    have := hsq (y - x)
    rw [add_sub_cancel, h, sub_self, dotProduct_zero, zero_sub, hform] at this
    have hpsd : 0 ≤ ((y - x) 0) ^ 2 / 25 + 3 * (y - x) 0 * (y - x) 1 / 125
        + ((y - x) 1) ^ 2 / 100 := by
      nlinarith [sq_nonneg ((y - x) 0 / 5 + 3 * (y - x) 1 / 50), sq_nonneg ((y - x) 1)]
    exact sub_nonpos.1 (this.trans_le (neg_nonpos.2 (mul_nonneg (by positivity) hpsd)))

/-- An equilibrium at excess returns `e`: both positions are optimal and they absorb the supply. -/
def IsEquilibrium (γ : ℝ) (m e x y : Fin 2 → ℝ) : Prop :=
  IsMaxOn (objective 2 m e) Set.univ x ∧ IsMaxOn (objective γ m e) Set.univ y ∧ x + y = supply

/-- Exactly one triple of excess returns and positions clears the market. -/
theorem isEquilibrium_iff {γ : ℝ} (hγ : 0 < γ) (m e x y : Fin 2 → ℝ) :
    IsEquilibrium γ m e x y ↔
      e = (2 * γ / (γ + 2)) • (covMatrix *ᵥ supply) ∧
        x = (γ / (γ + 2)) • supply ∧ y = (2 / (γ + 2)) • supply := by
  have hγ2 : γ + 2 ≠ 0 := by positivity
  unfold IsEquilibrium
  rw [isMaxOn_objective_iff two_pos, isMaxOn_objective_iff hγ]
  constructor
  · rintro ⟨hx, hy, hsum⟩
    have hy' : y = supply - x := by rw [← hsum, add_sub_cancel_left]
    have h : (2 : ℝ) • x = γ • y := by
      have hinj : Function.Injective (covMatrix *ᵥ ·) :=
        mulVec_injective_of_isUnit <| (isUnit_iff_isUnit_det _).2 <| isUnit_iff_ne_zero.2 <| by
          norm_num [covMatrix, det_fin_two]
      apply hinj
      simp only [mulVec_smul]
      rw [hx, hy]
    have hxv : x = (γ / (γ + 2)) • supply := by
      ext i
      have := congrFun h i
      rw [hy'] at this
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      field_simp
      linarith
    refine ⟨?_, hxv, ?_⟩
    · rw [← hx, hxv, mulVec_smul, smul_smul, mul_div_assoc]
    · rw [hy', hxv]
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
  · rintro ⟨he, hx, hy⟩
    subst he hx hy
    refine ⟨?_, ?_, ?_⟩
    · rw [mulVec_smul, smul_smul, mul_div_assoc]
    · rw [mulVec_smul, smul_smul]
      congr 1
      ring
    · rw [← add_smul, ← add_div, div_self hγ2, one_smul]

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
  obtain ⟨he, -, -⟩ := (isEquilibrium_iff hγ m e x y).1 h
  have hcov (i : Fin 2) : cov[returns m i, M; law] = (covMatrix *ᵥ marketWeights) i := by
    have := covariance_portfolios m (Pi.single i 1) marketWeights
    rwa [show ∑ k, (Pi.single i 1 : Fin 2 → ℝ) k • returns m k = returns m i by
      simp [Pi.single_apply, ite_smul], single_one_dotProduct] at this
  have hvar : Var[M; law] = 68 / 3125 := by
    rw [← covariance_self (by fun_prop), covariance_portfolios]
    norm_num [covMatrix, marketWeights, dotProduct, mulVec, Fin.sum_univ_two]
  have he' : e = (4 * γ / (γ + 2)) • (covMatrix *ᵥ marketWeights) := by
    rw [he, show supply = (2 : ℝ) • marketWeights by
        ext i; fin_cases i <;> norm_num [supply, marketWeights], mulVec_smul, smul_smul]
    congr 1
    ring
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · refine capm_from_market_equilibrium_covariance (returns m) (returns_memLp m) marketWeights e i
      (by change Var[M; law] ≠ 0; rw [hvar]; norm_num) fun j k ↦ ?_
    change e k * cov[returns m j, M; law] = e j * cov[returns m k, M; law]
    simp only [hcov, he', Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hcov, hvar]
    norm_num [beta, covMatrix, marketWeights, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hcov, hvar]
    norm_num [beta, covMatrix, marketWeights, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [he', dotProduct_smul, smul_eq_mul]
    norm_num [covMatrix, marketWeights, mulVec, dotProduct, Fin.sum_univ_two]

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
