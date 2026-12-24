/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Two funds are enough

A fund house sells portfolios of three independent assets, each with a volatility of 20%. The
expected returns are 2%, 5% and 8%. Each client names an expected return and wants the portfolio
with the smallest variance that has it. How many funds must the house run?

Two. The **defensive fund** has the least variance for an expected return of 4%, and the **growth
fund** for 6%. For every other expected return `m` the best portfolio is a mix of the two, with the
share `50 (m - 4%)` in the growth fund (`best_iff_mix`). A client who wants 5.5% puts a quarter in
the defensive fund and three quarters in the growth fund, and holds the assets in the proportions
1/4, 1/3 and 5/12 (`isBest_target`).

This is the two-fund theorem. The house has to solve the problem twice and never again.

## What the library supplies

* `MathFinLib.isMin_iff_eq_two_fund`: the two-fund theorem for a positive definite covariance
  matrix.
* `MathFinLib.dotProduct_mulVec_le_of_lagrangian_FOC`: a portfolio which satisfies the first-order
  condition has the least variance. It checks the two funds.

## What it does not supply

The expected returns and the covariances are known and there is one period. A share may be negative:
for a target below 4% or above 6% the mix sells one fund short. There is no cash. The numbers are
illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.TwoFunds

open Matrix

/-- The expected returns of the three assets: 2%, 5% and 8%. -/
noncomputable def returns : Fin 3 → ℝ := ![1 / 50, 1 / 20, 2 / 25]

/-- The covariance matrix of three independent assets with a volatility of 20%. -/
noncomputable def risk : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun _ ↦ 1 / 25

/-- The portfolio `w` is fully invested, has the expected return `m`, and no other such portfolio
has a smaller variance. -/
def IsBest (w : Fin 3 → ℝ) (m : ℝ) : Prop :=
  ∑ i, w i = 1 ∧ w ⬝ᵥ returns = m ∧
    ∀ v : Fin 3 → ℝ, ∑ i, v i = 1 → v ⬝ᵥ returns = m → w ⬝ᵥ (risk *ᵥ w) ≤ v ⬝ᵥ (risk *ᵥ v)

/-- The defensive fund: 1/2, 1/3 and 1/6 in the three assets. -/
noncomputable def defensive : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- The growth fund: 1/6, 1/3 and 1/2 in the three assets. -/
noncomputable def growth : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]

theorem risk_posDef : risk.PosDef :=
  .diagonal fun _ ↦ by norm_num

/-- A portfolio that satisfies the first-order condition is best for its expected return. -/
theorem isBest_of_FOC {w : Fin 3 → ℝ} {m a b : ℝ} (h1 : ∑ i, w i = 1) (hm : w ⬝ᵥ returns = m)
    (h : ∀ i, 1 / 25 * w i = a + b * returns i) : IsBest w m :=
  ⟨h1, hm, fun _ hv1 hvm ↦ dotProduct_mulVec_le_of_lagrangian_FOC risk_posDef.posSemidef h1 hm
    (fun i ↦ (mulVec_diagonal _ _ i).trans (h i)) hv1 hvm⟩

/-- The defensive fund has the least variance for an expected return of 4%. -/
theorem isBest_defensive : IsBest defensive (1 / 25) := by
  refine isBest_of_FOC (a := 11 / 450) (b := -2 / 9) ?_ ?_ fun i ↦ ?_
  · norm_num [Fin.sum_univ_three, defensive]
  · norm_num [dotProduct, Fin.sum_univ_three, defensive, returns]
  · fin_cases i <;> norm_num [defensive, returns]

/-- The growth fund has the least variance for an expected return of 6%. -/
theorem isBest_growth : IsBest growth (3 / 50) := by
  refine isBest_of_FOC (a := 1 / 450) (b := 2 / 9) ?_ ?_ fun i ↦ ?_
  · norm_num [Fin.sum_univ_three, growth]
  · norm_num [dotProduct, Fin.sum_univ_three, growth, returns]
  · fin_cases i <;> norm_num [growth, returns]

/-- **Two funds are enough**: the best portfolio for the expected return `m` is the mix of the two
funds with the share `50 (m - 4%)` in the growth fund. -/
theorem best_iff_mix {w : Fin 3 → ℝ} {m : ℝ} :
    IsBest w m ↔ w = defensive + (50 * (m - 1 / 25)) • (growth - defensive) := by
  have e : (m - 1 / 25) / (3 / 50 - 1 / 25) = 50 * (m - 1 / 25) := by ring
  rw [← e]
  exact isMin_iff_eq_two_fund risk_posDef (by norm_num) isBest_defensive.1 isBest_defensive.2.1
    isBest_defensive.2.2 isBest_growth.1 isBest_growth.2.1 isBest_growth.2.2

/-- For an expected return of 5.5% the best portfolio has the shares 1/4, 1/3 and 5/12. -/
theorem isBest_target : IsBest ![1 / 4, 1 / 3, 5 / 12] (11 / 200) := by
  refine best_iff_mix.2 (funext fun i ↦ ?_)
  fin_cases i <;> norm_num [defensive, growth]

end MathFinLib.Examples.TwoFunds
