/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Coefficients of the formal logarithm of a stock series

Let `b' = b a'` for power series with `coeff 0 a = 0` and `coeff 0 b ≠ 0`, so that `b` is a
multiple of the exponential of `a`. The coefficient of degree `n` of `a'` uses only coefficients
of `b` of degree at most `n + 1` and division by `coeff 0 b`; recovering `a` adds division by a
positive integer. Hence every intermediate field containing the coefficients of `b` contains
those of `a`. The formal exponential `stockSeries a` is a solution with `coeff 0 = 1`.

## Main definitions

* `stockSeries a`: the formal exponential `exp a`, for `a` with zero constant term.

## Main results

* `coeff_mem_of_stock`: if all coefficients of `b` lie in `K`, so do all coefficients of `a`.
* `stock_coeff_field`: finitely many generators over `ℚ` for the coefficients of `b` also
  generate those of `a`.
* `stockSeries_coeff_zero`, `stockSeries_derivative`: `exp a` has constant term `1` and
  derivative `exp a · a'`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

power series, formal exponential, logarithmic derivative, coefficient field,
MSC 12H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open PowerSeries

variable {a b : PowerSeries ℂ}

/-- If `b' = b a'`, `coeff 0 a = 0`, `coeff 0 b ≠ 0` and every coefficient of `b` lies in the
intermediate field `K`, then every coefficient of `a` lies in `K`. -/
theorem coeff_mem_of_stock (ha : coeff 0 a = 0) (hb : coeff 0 b ≠ 0)
    (h : derivative (R := ℂ) b = b * derivative (R := ℂ) a) (K : IntermediateField ℚ ℂ)
    (hf : ∀ n, coeff n b ∈ K) : ∀ n, coeff n a ∈ K := by
  have hmem : ∀ n, coeff n (derivative (R := ℂ) a) ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hf' : coeff n (derivative (R := ℂ) b) ∈ K := by
        rw [coeff_derivative]
        exact K.mul_mem (hf _) (K.add_mem (K.natCast_mem _) K.one_mem)
      -- Isolate the only term involving the unknown coefficient of degree n.
      let f := fun ij : ℕ × ℕ => coeff ij.1 b * coeff ij.2 (derivative (R := ℂ) a)
      let s := Finset.antidiagonal n
      have h0 : (0, n) ∈ s := by simp [s]
      have hsub : (∑ ij ∈ s.erase (0, n), f ij) ∈ K := by
        refine K.sum_mem ?_
        rintro ⟨i, j⟩ hij
        obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hij
        have he : i + j = n := Finset.mem_antidiagonal.mp hsum
        simp only [ne_eq, Prod.mk.injEq] at hne
        exact K.mul_mem (hf i) (ih j (by omega))
      have hc := congrArg (coeff n) h
      rw [coeff_mul, ← Finset.add_sum_erase s f h0] at hc
      have hd := K.sub_mem hf' hsub
      rw [hc, add_sub_cancel_right] at hd
      change coeff 0 b * coeff n (derivative (R := ℂ) a) ∈ K at hd
      simpa only [mul_div_cancel_left₀ _ hb] using K.div_mem hd (hf 0)
  intro n
  cases n with
  | zero =>
    rw [ha]
    exact K.zero_mem
  | succ m =>
    have ht := hmem m
    rw [coeff_derivative] at ht
    have hn : (m : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr m.succ_ne_zero
    simpa only [mul_div_cancel_right₀ _ hn] using
      K.div_mem ht (K.add_mem (K.natCast_mem m) K.one_mem)

/-- Finitely many field generators for the stock coefficients also suffice for the log. -/
theorem stock_coeff_field (ha : coeff 0 a = 0) (hb : coeff 0 b ≠ 0)
    (h : derivative (R := ℂ) b = b * derivative (R := ℂ) a)
    (hf : ∃ S : Finset ℂ, ∀ n, coeff n b ∈ IntermediateField.adjoin ℚ (S : Set ℂ)) :
    ∃ S : Finset ℂ, ∀ n, coeff n a ∈ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨S, coeff_mem_of_stock ha hb h _ hS⟩

/-- The normalized stock series obtained by taking the formal exponential. -/
noncomputable def stockSeries (a : PowerSeries ℂ) : PowerSeries ℂ :=
  subst a (exp ℂ)

theorem stockSeries_coeff_zero (ha : coeff 0 a = 0) :
    coeff 0 (stockSeries a) = 1 := by
  rw [coeff_zero_eq_constantCoeff] at ha ⊢
  have hh := HasSubst.of_constantCoeff_zero' ha
  have h := constantCoeff_subst_eq_zero (a := a) ha (exp ℂ - 1)
    (by rw [map_sub, constantCoeff_exp, map_one, sub_self])
  rw [← coe_substAlgHom hh, map_sub, map_one, map_sub, map_one, sub_eq_zero,
    coe_substAlgHom hh] at h
  exact h

theorem stockSeries_derivative (ha : coeff 0 a = 0) :
    derivative (R := ℂ) (stockSeries a) = stockSeries a * derivative (R := ℂ) a := by
  rw [coeff_zero_eq_constantCoeff] at ha
  unfold stockSeries
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' ha), derivative_exp]

end MathFinLib.BlackScholes.AmericanPut.Hyper
