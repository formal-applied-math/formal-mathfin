/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Markowitz two-asset portfolio theory

Closed-form results for the two-asset minimum-variance problem. Returns are
modelled by their first two moments only (`σ_1`, `σ_2`, `ρ`) — the classical
mean-variance setting where the covariance matrix is the primitive. That the formula
below is the variance of the random portfolio return `w R₁ + (1 − w) R₂` is proved in
`Choice/Portfolio/MarkowitzLagrangian.lean` (`portfolioVarTwo_eq_variance`), together with the
first-order condition the minimum-variance weight satisfies there
(`covTwo_mulVec_minVarWeightTwo`).

For a two-asset portfolio with weight `w` on asset 1 and `1 - w` on asset 2:

  `Var(w) = w² σ_1² + (1 - w)² σ_2² + 2 w (1 - w) ρ σ_1 σ_2`.

The "completing-the-square" identity

  `Var(w) = D · (w − w*)² + V_min`

with `D = σ_1² − 2 ρ σ_1 σ_2 + σ_2²`,
`w* = (σ_2² − ρ σ_1 σ_2) / D`,
`V_min = σ_1² σ_2² (1 − ρ²) / D`,

makes both the location of the minimum (at `w*`) and its value (`V_min`)
immediate, and avoids any explicit calculus.

## Main definitions

* `portfolioVarTwo`: the variance `w² σ₁² + (1 − w)² σ₂² + 2 w (1 − w) ρ σ₁ σ₂` of the mix with
  weight `w` on asset 1 and `1 − w` on asset 2.
* `covTwo`: the two-asset covariance matrix `!![σ₁², ρσ₁σ₂; ρσ₁σ₂, σ₂²]`.
* `minVarDenom`, `minVarWeightTwo`, `minPortfolioVarTwo`: the denominator
  `D = σ₁² − 2ρσ₁σ₂ + σ₂²`, the weight `w* = (σ₂² − ρσ₁σ₂) / D` and the value
  `V_min = σ₁²σ₂²(1 − ρ²) / D`.

## Main results

* `portfolioVarTwo_eq_dotProduct`: `Var(w)` as the quadratic form of `covTwo` at the weights
  `(w, 1 − w)`.
* `portfolioVarTwo_eq_quad`: for `D ≠ 0`, `Var(w) = D (w − w*)² + V_min`.
* `portfolioVarTwo_at_minVarWeight`: for `D ≠ 0`, `Var(w*) = V_min`.
* `portfolioVarTwo_ge_min`: `Var(w) ≥ V_min` for every `w`, given `D > 0`.
* `portfolioVarTwo_gt_min`: `Var(w) > V_min` for `w ≠ w*`, given `D > 0`.
* `minVarWeightTwo_pos_iff`, `minVarWeightTwo_lt_one_iff`: `w* ∈ (0, 1)` exactly when
  `ρ < min(σ₂/σ₁, σ₁/σ₂)`.
* `minPortfolioVarTwo_lt_sq`: in that range `V_min` is below both `σ₁²` and `σ₂²`.
* `minPortfolioVarTwo_perfect_anticorr`: at `ρ = -1` the closed form `V_min`
  is zero (by `portfolioVarTwo_ge_min` it is the minimum variance whenever `D > 0`: a perfect
  hedge).

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], Ch 7

## Tags

Markowitz, mean-variance, minimum variance portfolio, two-asset portfolio, efficient frontier,
diversification, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Matrix

/-- Portfolio variance for a two-asset mix with weight `w` on asset 1 and
`1 - w` on asset 2. -/
noncomputable def portfolioVarTwo (σ₁ σ₂ ρ : ℝ) (w : ℝ) : ℝ :=
  w ^ 2 * σ₁ ^ 2 + (1 - w) ^ 2 * σ₂ ^ 2 + 2 * w * (1 - w) * ρ * σ₁ * σ₂

/-- The two-asset covariance matrix `!![σ₁², ρσ₁σ₂; ρσ₁σ₂, σ₂²]` for volatilities
`σ₁, σ₂` and correlation `ρ`. -/
noncomputable def covTwo (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ₁ ^ 2, ρ * σ₁ * σ₂; ρ * σ₁ * σ₂, σ₂ ^ 2]

/-- `portfolioVarTwo` is the quadratic form of `covTwo` at the weights `(w, 1 − w)`. -/
lemma portfolioVarTwo_eq_dotProduct (σ₁ σ₂ ρ w : ℝ) :
    portfolioVarTwo σ₁ σ₂ ρ w = ![w, 1 - w] ⬝ᵥ (covTwo σ₁ σ₂ ρ *ᵥ ![w, 1 - w]) := by
  simp [portfolioVarTwo, covTwo, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Denominator of the min-variance weight: `D = σ_1² − 2 ρ σ_1 σ_2 + σ_2²`. -/
noncomputable def minVarDenom (σ₁ σ₂ ρ : ℝ) : ℝ :=
  σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2

/-- Closed-form minimum-variance weight:
`w* = (σ_2² − ρ σ_1 σ_2) / D`. -/
noncomputable def minVarWeightTwo (σ₁ σ₂ ρ : ℝ) : ℝ :=
  (σ₂ ^ 2 - ρ * σ₁ * σ₂) / minVarDenom σ₁ σ₂ ρ

/-- Minimum portfolio variance: `V_min = σ_1² σ_2² (1 − ρ²) / D`. -/
noncomputable def minPortfolioVarTwo (σ₁ σ₂ ρ : ℝ) : ℝ :=
  σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) / minVarDenom σ₁ σ₂ ρ

/-- Two-asset portfolio variance has the closed-form factorization
`Var(w) = D · (w − w*)² + V_min`. -/
lemma portfolioVarTwo_eq_quad {σ₁ σ₂ ρ : ℝ}
    (hD : minVarDenom σ₁ σ₂ ρ ≠ 0) (w : ℝ) :
    portfolioVarTwo σ₁ σ₂ ρ w =
      minVarDenom σ₁ σ₂ ρ * (w - minVarWeightTwo σ₁ σ₂ ρ) ^ 2
      + minPortfolioVarTwo σ₁ σ₂ ρ := by
  unfold portfolioVarTwo minVarWeightTwo minPortfolioVarTwo
  field_simp
  unfold minVarDenom
  ring

/-- Two-asset portfolio variance attains the explicit minimum `V_min` at `w = w*`. -/
lemma portfolioVarTwo_at_minVarWeight {σ₁ σ₂ ρ : ℝ}
    (hD : minVarDenom σ₁ σ₂ ρ ≠ 0) :
    portfolioVarTwo σ₁ σ₂ ρ (minVarWeightTwo σ₁ σ₂ ρ) =
      minPortfolioVarTwo σ₁ σ₂ ρ := by
  rw [portfolioVarTwo_eq_quad hD]
  simp [sub_self]

/-- For any weight, the portfolio variance is at least `V_min`, provided the
denominator `D` is positive (the standard non-degeneracy condition). -/
lemma portfolioVarTwo_ge_min {σ₁ σ₂ ρ : ℝ}
    (hD : 0 < minVarDenom σ₁ σ₂ ρ) (w : ℝ) :
    minPortfolioVarTwo σ₁ σ₂ ρ ≤ portfolioVarTwo σ₁ σ₂ ρ w := by
  rw [portfolioVarTwo_eq_quad hD.ne' w]
  have h_sq : 0 ≤ (w - minVarWeightTwo σ₁ σ₂ ρ) ^ 2 := sq_nonneg _
  have h_term : 0 ≤ minVarDenom σ₁ σ₂ ρ * (w - minVarWeightTwo σ₁ σ₂ ρ) ^ 2 :=
    mul_nonneg hD.le h_sq
  linarith

/-- **The minimum is attained only at `w*`**: for `D > 0`, every weight `w ≠ w*` has
`Var(w) > V_min`, since `Var(w) = D (w − w*)² + V_min` with `D > 0`. -/
lemma portfolioVarTwo_gt_min {σ₁ σ₂ ρ : ℝ} (hD : 0 < minVarDenom σ₁ σ₂ ρ) {w : ℝ}
    (hw : w ≠ minVarWeightTwo σ₁ σ₂ ρ) :
    minPortfolioVarTwo σ₁ σ₂ ρ < portfolioVarTwo σ₁ σ₂ ρ w := by
  rw [portfolioVarTwo_eq_quad hD.ne' w]
  have h_sq : 0 < (w - minVarWeightTwo σ₁ σ₂ ρ) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hw)))
  linarith [mul_pos hD h_sq]

/-- **The minimum-variance weight is long in asset 1 exactly when `ρ < σ₂/σ₁`.** -/
lemma minVarWeightTwo_pos_iff {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hD : 0 < minVarDenom σ₁ σ₂ ρ) : 0 < minVarWeightTwo σ₁ σ₂ ρ ↔ ρ < σ₂ / σ₁ := by
  rw [minVarWeightTwo, div_pos_iff_of_pos_right hD, lt_div_iff₀ hσ₁,
    show σ₂ ^ 2 - ρ * σ₁ * σ₂ = σ₂ * (σ₂ - ρ * σ₁) by ring, mul_pos_iff_of_pos_left hσ₂, sub_pos]

/-- **The minimum-variance weight is long in asset 2 exactly when `ρ < σ₁/σ₂`.** -/
lemma minVarWeightTwo_lt_one_iff {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hD : 0 < minVarDenom σ₁ σ₂ ρ) : minVarWeightTwo σ₁ σ₂ ρ < 1 ↔ ρ < σ₁ / σ₂ := by
  rw [minVarWeightTwo, div_lt_one hD, lt_div_iff₀ hσ₂]
  unfold minVarDenom
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hσ₁.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hσ₁]

/-- **Diversification strictly lowers the variance of both assets**: when `ρ` is below both
`σ₂/σ₁` and `σ₁/σ₂`, the minimum-variance weight `w*` lies in `(0, 1)`, and `V_min` is below the
variance of each asset alone (the endpoints `w = 1` and `w = 0`). -/
theorem minPortfolioVarTwo_lt_sq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hD : 0 < minVarDenom σ₁ σ₂ ρ) (h₁ : ρ < σ₂ / σ₁) (h₂ : ρ < σ₁ / σ₂) :
    minPortfolioVarTwo σ₁ σ₂ ρ < σ₁ ^ 2 ∧ minPortfolioVarTwo σ₁ σ₂ ρ < σ₂ ^ 2 := by
  have h0 := (minVarWeightTwo_pos_iff hσ₁ hσ₂ hD).2 h₁
  have h1 := (minVarWeightTwo_lt_one_iff hσ₁ hσ₂ hD).2 h₂
  have e₁ : portfolioVarTwo σ₁ σ₂ ρ 1 = σ₁ ^ 2 := by unfold portfolioVarTwo; ring
  have e₀ : portfolioVarTwo σ₁ σ₂ ρ 0 = σ₂ ^ 2 := by unfold portfolioVarTwo; ring
  exact ⟨e₁ ▸ portfolioVarTwo_gt_min hD h1.ne', e₀ ▸ portfolioVarTwo_gt_min hD h0.ne⟩

/-- Under perfect anticorrelation the variance of the spread is the square of the
sum of the volatilities, positive when both volatilities are positive. -/
lemma minVarDenom_pos_of_perfect_anticorr {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    0 < minVarDenom σ₁ σ₂ (-1) := by
  rw [show minVarDenom σ₁ σ₂ (-1) = (σ₁ + σ₂) ^ 2 by unfold minVarDenom; ring]
  exact pow_pos (add_pos hσ₁ hσ₂) 2

/-- **Perfect-hedge corollary**: at `ρ = -1` the closed form `V_min` is zero, for any
`σ₁, σ₂`. It is the minimum portfolio variance when `D = (σ₁ + σ₂)² > 0`
(`portfolioVarTwo_ge_min`, `portfolioVarTwo_at_minVarWeight`). -/
lemma minPortfolioVarTwo_perfect_anticorr (σ₁ σ₂ : ℝ) :
    minPortfolioVarTwo σ₁ σ₂ (-1) = 0 := by
  unfold minPortfolioVarTwo
  have h : (1 : ℝ) - (-1) ^ 2 = 0 := by ring
  rw [h]
  ring

end MathFinLib
