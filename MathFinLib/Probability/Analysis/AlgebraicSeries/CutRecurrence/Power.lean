/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Triangular support in powers of a normalized formal series

For a complex power series `a` with constant term zero and linear term one, the coefficients of
the powers `a ^ m` are triangular: `coeff n (a ^ n) = 1`, `coeff (n + 1) (a ^ n) = n * coeff 2 a`,
and `coeff n (a ^ m)` for `1 ≤ m ≤ n` depends only on the coefficients of `a` through degree
`n + 1 - m`. Removing one factor of `X` in each copy keeps these statements explicit.

## Main results

* `coeff_diag`: the leading coefficient of `a ^ n` is one.
* `coeff_next`: the next coefficient is `n * coeff 2 a`.
* `coeff_pow_mem`: membership of `coeff n (a ^ m)` in a subring containing the coefficients of
  `a` through degree `n + 1 - m`.
* `coeff_sq_sub_mem`: `coeff (p + 1) (a ^ 2) - 2 * coeff p a` lies in a subring containing the
  coefficients of `a` below degree `p`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

formal power series, coefficients, powers, subring, MSC 12H05, MSC 13A99
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open PowerSeries

variable {a : PowerSeries ℂ} {n m p : ℕ}

private noncomputable def tailSeries (a : PowerSeries ℂ) : PowerSeries ℂ :=
  mk fun j => coeff (j + 1) a

private theorem tail_coeff (a : PowerSeries ℂ) (j : ℕ) :
    coeff j (tailSeries a) = coeff (j + 1) a :=
  coeff_mk _ _

private theorem tail_const (h1 : coeff 1 a = 1) :
    constantCoeff (tailSeries a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, tail_coeff, zero_add, h1]

private theorem strip_X (h0 : coeff 0 a = 0) (d m : ℕ) :
    coeff (d + m) (a ^ m) = coeff d ((tailSeries a) ^ m) := by
  have ha : a = tailSeries a * X := by
    have he := eq_shift_mul_X_add_const a
    rw [← coeff_zero_eq_constantCoeff_apply, h0, map_zero, add_zero] at he
    exact he
  calc
    _ = coeff (d + m) ((tailSeries a * X) ^ m) :=
      congrArg (fun b => coeff (d + m) (b ^ m)) ha
    _ = _ := by rw [mul_pow, coeff_mul_X_pow]

/-- If `coeff 0 a = 0` and `coeff 1 a = 1`, then `coeff n (a ^ n) = 1`. -/
theorem coeff_diag (h0 : coeff 0 a = 0) (h1 : coeff 1 a = 1) (n : ℕ) :
    coeff n (a ^ n) = 1 := by
  have he := strip_X h0 0 n
  rw [zero_add, coeff_zero_eq_constantCoeff_apply, map_pow constantCoeff,
      tail_const h1, one_pow] at he
  exact he

/-- If `coeff 0 a = 0` and `coeff 1 a = 1`, then `coeff (n + 1) (a ^ n) = n * coeff 2 a`: the next
term selects the quadratic coefficient in one of the factors. -/
theorem coeff_next (h0 : coeff 0 a = 0) (h1 : coeff 1 a = 1) (n : ℕ) :
    coeff (n + 1) (a ^ n) = (n : ℂ) * coeff 2 a := by
  rw [Nat.add_comm, strip_X h0, coeff_one_pow, tail_const h1, one_pow, mul_one, tail_coeff]

/-- Membership of coefficients through degree `d` in a subring is preserved by taking powers. -/
theorem coeff_pow_mem_of_bounded_coeff_mem (S : Subring ℂ) (a : PowerSeries ℂ) (m d : ℕ)
    (hs : ∀ j, j ≤ d → coeff j a ∈ S) :
    coeff d (a ^ m) ∈ S := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · exact S.one_mem
    · exact S.zero_mem
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    apply S.sum_mem
    intro ij hij
    have ht := Finset.mem_antidiagonal.mp hij
    exact S.mul_mem (ih _ (fun j hj => hs _ (by omega))) (hs _ (by omega))

/-- For a series with vanishing constant term and `m ≤ n`, if the coefficients of `a`
through degree `n + 1 - m` lie in a subring `S`, then so does `coeff n (a ^ m)`. -/
theorem coeff_pow_mem (S : Subring ℂ) (h0 : coeff 0 a = 0)
    (hmn : m ≤ n)
    (hs : ∀ j, j ≤ n + 1 - m → coeff j a ∈ S) :
    coeff n (a ^ m) ∈ S := by
  have hd : n = n - m + m := by omega
  rw [hd, strip_X h0]
  apply coeff_pow_mem_of_bounded_coeff_mem
  intro j hj
  rw [tail_coeff]
  exact hs _ (by omega)

/-- If `coeff 0 a = 0`, `coeff 1 a = 1`, `p ≥ 3` and the coefficients of `a` below degree `p` lie
in a subring `S`, then `coeff (p + 1) (a ^ 2) - 2 * coeff p a ∈ S`. -/
theorem coeff_sq_sub_mem (S : Subring ℂ) (h0 : coeff 0 a = 0) (h1 : coeff 1 a = 1)
    (hp : 3 ≤ p) (hs : ∀ j, j < p → coeff j a ∈ S) :
    coeff (p + 1) (a ^ 2) - 2 * coeff p a ∈ S := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  rw [show k + 3 + 1 = k + 2 + 2 by omega, strip_X h0, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [tail_coeff, Nat.zero_add, h1, one_mul, mul_one]
  rw [← add_assoc, ← two_mul, add_sub_cancel_left]
  apply S.sum_mem
  intro ij hij
  have ht := Finset.mem_antidiagonal.mp hij
  exact S.mul_mem (hs _ (by omega)) (hs _ (by omega))

end MathFinLib.BlackScholes.AmericanPut.Hyper
