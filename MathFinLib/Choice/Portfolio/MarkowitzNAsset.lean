/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.Markowitz
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# N-asset Markowitz portfolio variance (sum form)

The `n`-asset portfolio variance is Mathlib's matrix quadratic form `w ⬝ᵥ (Σ *ᵥ w)`, with `Σ` the
covariance matrix; its marginal contributions are the entries of `Σ *ᵥ w`. This file unfolds it
to the textbook double sum

  `Var(w) = ∑ᵢ ∑ⱼ wᵢ · wⱼ · σᵢⱼ`

(`dotProduct_mulVec_eq_sum`) and proves the core identities from there.

## Main results

* `dotProduct_mulVec_eq_sum`: the quadratic form `w ⬝ᵥ (A *ᵥ w)` is the double sum
  `∑ᵢ ∑ⱼ wᵢ wⱼ Aᵢⱼ`.
* `smul_dotProduct_mulVec_smul`: scaling `Var(c · w) = c² · Var(w)`.
* `dotProduct_mulVec_of_offDiag_eq_zero`: when `A` is diagonal (`Aᵢⱼ = 0` for `i ≠ j`),
  `Var(w) = ∑ wᵢ² · Aᵢᵢ`.
* `dotProduct_mulVec_const_of_diag`: equal-weights / iid case gives
  `Var(c · 1) = c² · n · σ²` (a diversification scaling identity).

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], Ch 7; Ch 7.2; Ch 7.3; Ch 7.4

## Tags

Markowitz, portfolio variance, covariance matrix, n-asset portfolio, diversification, MSC 91G10,
JEL G11
-/

@[expose] public section

namespace MathFinLib

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- **The quadratic form is the double sum**: `w ⬝ᵥ (A *ᵥ w) = ∑ᵢ ∑ⱼ wᵢ wⱼ Aᵢⱼ`, the textbook
form of the `n`-asset portfolio variance `Var(w) = ∑ᵢⱼ wᵢ wⱼ σᵢⱼ`. -/
lemma dotProduct_mulVec_eq_sum (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ (A *ᵥ w) = ∑ i, ∑ j, w i * w j * A i j := by
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Quadratic scaling**: `Var(c · w) = c² · Var(w)`. -/
lemma smul_dotProduct_mulVec_smul (A : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) :
    (c • w) ⬝ᵥ (A *ᵥ (c • w)) = c ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Diagonal covariance**: when `Aᵢⱼ = 0` for `i ≠ j`, the portfolio variance collapses to
`∑ wᵢ² · Aᵢᵢ`. -/
lemma dotProduct_mulVec_of_offDiag_eq_zero (A : Matrix ι ι ℝ) (w : ι → ℝ)
    (h_diag : ∀ i j, i ≠ j → A i j = 0) :
    w ⬝ᵥ (A *ᵥ w) = ∑ i, w i ^ 2 * A i i := by
  classical
  rw [dotProduct_mulVec_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h_inner (j : ι) : w i * w j * A i j = if j = i then w i ^ 2 * A i i else 0 := by
    by_cases hij : j = i
    · subst hij; simp [sq]
    · rw [h_diag i j (Ne.symm hij)]; simp [hij]
  rw [sum_congr rfl fun j _ ↦ h_inner j, sum_ite_eq' univ i]
  simp

/-- **Diversification under iid assets**: equal weights `c` across `n` assets, with zero
cross-covariances and common variance `σ²`, gives `Var(c · 1) = c² · n · σ²`. -/
lemma dotProduct_mulVec_const_of_diag (c σ_sq : ℝ) (A : Matrix ι ι ℝ)
    (h_diag : ∀ i j, i ≠ j → A i j = 0) (h_var : ∀ i, A i i = σ_sq) :
    (fun _ ↦ c) ⬝ᵥ (A *ᵥ fun _ ↦ c) = c ^ 2 * Fintype.card ι * σ_sq := by
  rw [dotProduct_mulVec_of_offDiag_eq_zero A _ h_diag]
  simp only [h_var, sum_const, card_univ, nsmul_eq_mul]
  ring

end MathFinLib
