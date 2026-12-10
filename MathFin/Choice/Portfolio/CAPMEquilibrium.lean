/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Choice.Portfolio.CAPM
public import MathFin.Choice.Portfolio.MarkowitzNAsset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# CAPM from market equilibrium (first-principles derivation)

The pre-existing `Choice.Portfolio.CAPM` defines `β_i = Cov(R_i, R_M) / Var(R_M)`
and the Security Market Line `SML(β) = R_f + β (E[R_M] − R_f)`, and proves
that the CAPM pricing identity `E[R_i] = SML(β_i)` is equivalent to `α_i = 0`.
It treats CAPM as a definitional algebraic statement.

This file closes the equilibrium-derivation gap. CAPM is *derived* from the
fact that the market portfolio satisfies the tangent-portfolio cross-product
FOC (i.e., in equilibrium, every investor holds the tangent portfolio, so
aggregating gives the market portfolio = tangent portfolio).

## Setup

* `ι` — a finite set of assets.
* `w_M : ι → ℝ` — market portfolio weights.
* `μ_excess : ι → ℝ` — excess expected returns (over the risk-free rate).
* `Sg : Matrix ι ι ℝ` — covariance matrix.
* `Sg *ᵥ w_M` — the marginal variances `(Σw_M)_i = Cov(R_i, R_M)`.
* `w_M ⬝ᵥ (Sg *ᵥ w_M)` — the market variance `Var(R_M)`.
* `w_M ⬝ᵥ μ_excess` — the market excess return `μ_M`.

## The equilibrium hypothesis

`h_FOC`: `∀ j k, μ_excess(k) · (Σw_M)_j = μ_excess(j) · (Σw_M)_k`.

This is exactly the tangent-portfolio cross-product FOC `IsTangentPortfolioN`
from `Choice.Portfolio.TangentPortfolio`, evaluated at `w = w_M`. The economic
content: in equilibrium, the market portfolio satisfies the tangent FOC.

## The CAPM identity (derived, not assumed)

`theorem CAPM_from_market_equilibrium`:

  `μ_excess(i) = β_i · μ_excess(M)`,

where `β_i = (Σw_M)_i / Var(R_M)`. This is the *operational* form of CAPM:
an asset's expected excess return is its beta times the market's expected
excess return.

## Why this is "first principles"

Existing CAPM library content stated the SML and proved consistency
relations (`jensenAlpha_eq_zero_iff`, beta linearity). It did
not derive the SML from a market-equilibrium argument. This file does:
given the equilibrium hypothesis (`h_FOC`, which itself follows from
optimal portfolio choice via `Choice.Portfolio.TangentPortfolio`), the CAPM
pricing identity is a *consequence*, not a definition.

## Main definitions

## Main results

* `CAPM_from_market_equilibrium`: if `w_M` satisfies the tangent-portfolio cross-product
  condition `μ_excess k · (Σw_M)_j = μ_excess j · (Σw_M)_k` and its variance is nonzero,
  then `μ_excess i = ((Σw_M)_i / Var(R_M)) · μ_M`.
* `expectedReturn_eq_SML_from_equilibrium`: with weights summing to one, the same condition for
  `μ − r_f` gives `μ i = securityMarketLine r_f β_i (∑ w_M k · μ k)` with
  `β_i = (Σw_M)_i / Var(R_M)`.

## Tags

capital asset pricing model, market equilibrium, tangent portfolio, security market line,
market portfolio, beta pricing, MSC 91G10, JEL G12, JEL D53
-/

@[expose] public section

namespace MathFin

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- **CAPM from market equilibrium**: under the equilibrium hypothesis that
the market portfolio satisfies the tangent-portfolio cross-product FOC,
every asset's excess return is its beta times the market excess return.

The proof is a discrete-Lagrangian argument:

1. From `h_FOC i j` (with `i` fixed): `μ_excess(j) · (Σw_M)_i = μ_excess(i) · (Σw_M)_j`.
2. Multiply both sides by `w_M(j)` and sum over `j`.
3. LHS becomes `(∑_j w_M(j) μ_excess(j)) · (Σw_M)_i = μ_M · (Σw_M)_i`.
4. RHS becomes `μ_excess(i) · (∑_j w_M(j) (Σw_M)_j) = μ_excess(i) · Var(R_M)`.
5. So `μ_M · (Σw_M)_i = μ_excess(i) · Var(R_M)`, and dividing by `Var(R_M) ≠ 0`
   yields `μ_excess(i) = (Σw_M)_i / Var(R_M) · μ_M = β_i · μ_M`. -/
theorem CAPM_from_market_equilibrium (w_M μ_excess : ι → ℝ) (Sg : Matrix ι ι ℝ) (i : ι)
    (h_var : w_M ⬝ᵥ (Sg *ᵥ w_M) ≠ 0)
    (h_FOC : ∀ j k, μ_excess k * (Sg *ᵥ w_M) j = μ_excess j * (Sg *ᵥ w_M) k) :
    μ_excess i = beta ((Sg *ᵥ w_M) i) (w_M ⬝ᵥ (Sg *ᵥ w_M)) * (w_M ⬝ᵥ μ_excess) := by
  -- Sum w_M(j) · (h_FOC i j) over j
  have h_sum : ∑ j, w_M j * (μ_excess i * (Sg *ᵥ w_M) j) =
      ∑ j, w_M j * (μ_excess j * (Sg *ᵥ w_M) i) :=
    sum_congr rfl fun j _ ↦ by rw [h_FOC i j]
  -- LHS = μ_excess i · Var(R_M)
  have h_LHS : ∑ j, w_M j * (μ_excess i * (Sg *ᵥ w_M) j) =
      μ_excess i * (w_M ⬝ᵥ (Sg *ᵥ w_M)) := by
    rw [dotProduct, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  -- RHS = μ_M · (Σw_M)_i
  have h_RHS : ∑ j, w_M j * (μ_excess j * (Sg *ᵥ w_M) i) =
      (w_M ⬝ᵥ μ_excess) * (Sg *ᵥ w_M) i := by
    rw [dotProduct, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h_LHS, h_RHS] at h_sum
  -- h_sum: μ_excess i * Var(R_M) = μ_M * (Σw_M)_i
  rw [beta, div_mul_eq_mul_div, eq_div_iff h_var]
  linarith

/-- **CAPM equilibrium ⟹ Security Market Line**: the equilibrium CAPM
identity in the standard SML form `E[R_i] = R_f + β_i (E[R_M] − R_f)`.

This packages `CAPM_from_market_equilibrium` together with the relations
`μ_excess(i) = E[R_i] − R_f` and `μ_excess(M) = E[R_M] − R_f`. -/
theorem expectedReturn_eq_SML_from_equilibrium (w_M μ : ι → ℝ) (rf : ℝ) (Sg : Matrix ι ι ℝ)
    (i : ι) (h_weights : ∑ k, w_M k = 1) (h_var : w_M ⬝ᵥ (Sg *ᵥ w_M) ≠ 0)
    (h_FOC : ∀ j k, (μ k - rf) * (Sg *ᵥ w_M) j = (μ j - rf) * (Sg *ᵥ w_M) k) :
    μ i = securityMarketLine rf (beta ((Sg *ᵥ w_M) i) (w_M ⬝ᵥ (Sg *ᵥ w_M))) (w_M ⬝ᵥ μ) := by
  unfold securityMarketLine
  have h := CAPM_from_market_equilibrium w_M (fun k ↦ μ k - rf) Sg i h_var h_FOC
  -- h: μ i - rf = β_i · (∑ k w_M(k) (μ k - rf))
  -- We want: μ i = rf + β_i · ((∑ k w_M(k) μ k) - rf)
  have h_mu_M : (w_M ⬝ᵥ fun k ↦ μ k - rf) = (w_M ⬝ᵥ μ) - rf := by
    simp only [dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, h_weights, one_mul]
  rw [h_mu_M] at h
  linarith

end MathFin
