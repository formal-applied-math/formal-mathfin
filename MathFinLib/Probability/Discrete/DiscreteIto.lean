/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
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
* `abs_discreteTaylorRemainder_le_of_abs_sub_le`, `abs_discreteTaylorRemainder2D_le_of_osc`: the
  remainder of a step is small if the derivatives oscillate little on the step.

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

/-! ### The remainder of a smooth function -/

open Set in
/-- **The Taylor remainder under an oscillation bound on `f''`**: if `f''` stays within `η` of
`f''(x)` between `x` and `y`, the remainder is at most `η (y − x)²`, by two applications of the mean
value inequality. The derivatives have to exist between `x` and `y` only. -/
theorem abs_discreteTaylorRemainder_le_of_abs_sub_le {f f' f'' : ℝ → ℝ}
    {x y η : ℝ} (hf : ∀ u ∈ uIcc x y, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ uIcc x y, HasDerivAt f' (f'' u) u)
    (hη : ∀ t ∈ uIcc x y, |f'' t - f'' x| ≤ η) :
    |discreteTaylorRemainder f f' f'' x y| ≤ η * (y - x) ^ 2 := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη x left_mem_uIcc)
  have hd1 (u : ℝ) (hu : u ∈ uIcc x y) :
      HasDerivAt (fun s ↦ f' s - f' x - f'' x * (s - x)) (f'' u - f'' x) u := by
    have h := ((hf' u hu).sub_const (f' x)).sub
      (((hasDerivAt_id u).sub_const x).const_mul (f'' x))
    simp only [id_eq] at h
    convert h using 1; ring
  have hL1 (t : ℝ) (ht : t ∈ uIcc x y) : |f' t - f' x - f'' x * (t - x)| ≤ η * |y - x| := by
    have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hd1 u hu).hasDerivWithinAt) (fun u hu ↦ (Real.norm_eq_abs _).trans_le (hη u hu))
      left_mem_uIcc ht
    simp only [Real.norm_eq_abs, sub_self, mul_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) hη0)
  have hd0 (u : ℝ) (hu : u ∈ uIcc x y) :
      HasDerivAt (fun s ↦ f s - f x - f' x * (s - x) - 1 / 2 * f'' x * (s - x) ^ 2)
      (f' u - f' x - f'' x * (u - x)) u := by
    have h := (((hf u hu).sub_const (f x)).sub
        (((hasDerivAt_id u).sub_const x).const_mul (f' x))).sub
        ((((hasDerivAt_id u).sub_const x).pow 2).const_mul (1 / 2 * f'' x))
    simp only [id_eq] at h
    convert h using 1; ring
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hd0 u hu).hasDerivWithinAt) (fun u hu ↦ (Real.norm_eq_abs _).trans_le (hL1 u hu))
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs] at h
  rw [show f y - f x - f' x * (y - x) - 1 / 2 * f'' x * (y - x) ^ 2
        - (f x - f x - f' x * (x - x) - 1 / 2 * f'' x * (x - x) ^ 2)
      = discreteTaylorRemainder f f' f'' x y from by unfold discreteTaylorRemainder; ring] at h
  exact h.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

open Set in
/-- **The Taylor remainder in time and space under oscillation bounds.** If `f_t` stays within `η`
of `f_t(t₀, x)` on `[t₀, t₁] × {y}`, and `f_xx(t₀, ·)` within `η` of `f_xx(t₀, x)` between `x` and `y`,
the remainder is at most `η |t₁ − t₀| + η (y − x)²`. The time derivative is used at the space point
`y` only, and the space derivatives at the time `t₀` only. -/
theorem abs_discreteTaylorRemainder2D_le_of_osc {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    {t₀ t₁ x y η : ℝ} (hf_t : ∀ s ∈ uIcc t₀ t₁, HasDerivAt (fun r ↦ f r y) (f_t s y) s)
    (hf_x : ∀ u ∈ uIcc x y, HasDerivAt (f t₀) (f_x t₀ u) u)
    (hf_xx : ∀ u ∈ uIcc x y, HasDerivAt (f_x t₀) (f_xx t₀ u) u)
    (hηt : ∀ s ∈ uIcc t₀ t₁, |f_t s y - f_t t₀ x| ≤ η)
    (hηx : ∀ u ∈ uIcc x y, |f_xx t₀ u - f_xx t₀ x| ≤ η) :
    |discreteTaylorRemainder2D f f_t f_x f_xx t₀ t₁ x y|
      ≤ η * |t₁ - t₀| + η * (y - x) ^ 2 := by
  have hsplit : discreteTaylorRemainder2D f f_t f_x f_xx t₀ t₁ x y
      = (f t₁ y - f_t t₀ x * t₁ - (f t₀ y - f_t t₀ x * t₀))
        + discreteTaylorRemainder (f t₀) (f_x t₀) (f_xx t₀) x y := by
    unfold discreteTaylorRemainder2D discreteTaylorRemainder
    ring
  have hd (s : ℝ) (hs : s ∈ uIcc t₀ t₁) :
      HasDerivAt (fun r ↦ f r y - f_t t₀ x * r) (f_t s y - f_t t₀ x) s :=
    ((hf_t s hs).sub ((hasDerivAt_id s).const_mul (f_t t₀ x))).congr_deriv (by simp)
  have h1 := (convex_uIcc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hd s hs).hasDerivWithinAt) (fun s hs ↦ (Real.norm_eq_abs _).trans_le (hηt s hs))
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add h1
    (abs_discreteTaylorRemainder_le_of_abs_sub_le hf_x hf_xx hηx))

end MathFinLib
