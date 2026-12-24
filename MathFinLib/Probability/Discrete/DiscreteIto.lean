/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The discrete Itô formula

Let `f(t, x)` be a function of time and space, and let `f_t`, `f_x`, `f_xx` be functions that
stand for its derivatives. The remainder of a step from `(t₀, x)` to `(t₁, y)` is the increment of
`f` less its Taylor terms at the start of the step, of first order in time and second order in
space.
Summing over the steps of a path gives

  `f(t_N, X_N) − f(t₀, X₀) = ∑ f_t Δt + ∑ f_x ΔX + ½ ∑ f_xx (ΔX)² + ∑ R_k`.

This is an identity for every sequence. It needs no derivative and no probability, because the
remainder is defined by it. Itô's formula follows from it in the limit of fine partitions: there the
squares `(ΔX)²` have the quadratic variation as limit, and for a smooth `f` the remainders vanish
(`Probability/Brownian/Ito/ItoFormulaRemainder.lean`,
`Probability/Brownian/Ito/ItoFormulaTDRemainder.lean`). A function of space alone is the case in
which time does not move.

## Main definitions

* `discreteTaylorRemainder2D`: the remainder of a step in time and space.
* `discreteTaylorRemainder`: the remainder of a step for a function of space.

## Main results

* `discrete_ito_formula_2d`: the identity above.
* `discrete_ito_formula`: the identity for a function of space.

## References

* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981], where the formula is proved path by
  path
* [T. Nagy, *From Itô to Black--Scholes: A Machine-Verified Derivation in Lean 4*][Nagy2026], §3, an
  earlier Lean proof for a function of space, from which `discreteTaylorRemainder` and the statement
  of `discrete_ito_formula` come

## Tags

Itô's lemma, Taylor remainder, telescoping sum, Itô correction, discrete calculus, MSC 60H05,
MSC 91G20
-/

@[expose] public section

namespace MathFinLib

/-- The remainder of a step from `(t₀, x)` to `(t₁, y)`: the increment of `f` less its Taylor terms
at `(t₀, x)`, of first order in time and second order in space. -/
noncomputable def discreteTaylorRemainder2D (f f_t f_x f_xx : ℝ → ℝ → ℝ) (t₀ t₁ x y : ℝ) : ℝ :=
  f t₁ y - f t₀ x - f_t t₀ x * (t₁ - t₀) - f_x t₀ x * (y - x) - (1 / 2) * (f_xx t₀ x * (y - x) ^ 2)

/-- The remainder of a step from `x` to `y`: the increment of `f` less its Taylor terms of first and
second order at `x`. -/
noncomputable def discreteTaylorRemainder (f f' f'' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f y - f x - f' x * (y - x) - (1 / 2) * (f'' x * (y - x) ^ 2)

/-- For a function of space alone the two remainders are the same. -/
theorem discreteTaylorRemainder2D_of_space (f f' f'' : ℝ → ℝ) (t₀ t₁ x y : ℝ) :
    discreteTaylorRemainder2D (fun _ ↦ f) (fun _ _ ↦ 0) (fun _ ↦ f') (fun _ ↦ f'') t₀ t₁ x y
      = discreteTaylorRemainder f f' f'' x y := by
  simp only [discreteTaylorRemainder2D, discreteTaylorRemainder, zero_mul, sub_zero]

/-- **The discrete Itô formula in time and space**, for every time grid `t` and every path `X`. -/
theorem discrete_ito_formula_2d (N : ℕ) (t X : ℕ → ℝ) (f f_t f_x f_xx : ℝ → ℝ → ℝ) :
    f (t N) (X N) - f (t 0) (X 0) =
      (∑ k ∈ Finset.range N, f_t (t k) (X k) * (t (k + 1) - t k)) +
      (∑ k ∈ Finset.range N, f_x (t k) (X k) * (X (k + 1) - X k)) +
      (1 / 2) *
        (∑ k ∈ Finset.range N, f_xx (t k) (X k) * (X (k + 1) - X k) ^ 2) +
      ∑ k ∈ Finset.range N,
        discreteTaylorRemainder2D f f_t f_x f_xx (t k) (t (k + 1)) (X k) (X (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [discreteTaylorRemainder2D]
    linear_combination ih

/-- **The discrete Itô formula** for a function of space, the case of `discrete_ito_formula_2d` in
which time does not move. -/
theorem discrete_ito_formula (N : ℕ) (X : ℕ → ℝ) (f f' f'' : ℝ → ℝ) :
    f (X N) - f (X 0) =
      (∑ k ∈ Finset.range N, f' (X k) * (X (k + 1) - X k)) +
      (1 / 2) * (∑ k ∈ Finset.range N, f'' (X k) * (X (k + 1) - X k) ^ 2) +
      ∑ k ∈ Finset.range N, discreteTaylorRemainder f f' f'' (X k) (X (k + 1)) := by
  simpa only [discreteTaylorRemainder2D_of_space, zero_mul, Finset.sum_const_zero, zero_add] using
    discrete_ito_formula_2d N (fun _ ↦ 0) X (fun _ ↦ f) (fun _ _ ↦ 0) (fun _ ↦ f') fun _ ↦ f''

end MathFinLib
