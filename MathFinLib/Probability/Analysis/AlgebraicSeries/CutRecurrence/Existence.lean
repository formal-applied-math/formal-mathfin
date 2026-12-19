/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.Definitions
public import Mathlib.Analysis.Real.Sqrt

/-!
# Existence of the formal jump series

For `n ≥ 2`, all nonlinear terms of the recurrence `CutRecurrence` at degree `n` use
coefficients of strictly smaller degree. The recurrence therefore defines the series
coefficient by coefficient, with no existence assumption about a price transform. For `v ≠ 0`,
real `v` and `γ`, and `u j ^ 2 = 1 - j`, the series `cutSeries v γ u` is the unique solution.

## Main definitions

* `canonicalRoot`: the branch `j + 1 ↦ i √j` of the square root of `1 - n`, with `1` at `0`.
* `cutCoeff v γ u n`: the coefficients defined by the triangular recursion.
* `cutSeries v γ u`: the power series with these coefficients.

## Main results

* `canonicalRoot_sq`: `canonicalRoot j ^ 2 = 1 - j`.
* `coeff_nonlinear_agree`: for `m ≥ 2` and series with zero constant term, `coeff n (a ^ m)`
  depends only on the coefficients of `a` below `n`.
* `cutSeries_recurrence`: `cutSeries v γ u` satisfies `CutRecurrence v γ u`.
* `CutRecurrence.unique`, `cutRecurrence_existsUnique`: the solution is unique, hence exists
  uniquely.
* `canonicalCutRecurrence`: for real `v > 0` and real `γ`, a unique solution exists with
  `u = canonicalRoot`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, exercise boundary, power series, recurrence, existence and uniqueness, MSC 12H05,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open PowerSeries

/-- The upper lateral branch `j + 1 ↦ i √j` of the square root of `1 - n`, with the unused
initial entry `1` at `0`. -/
noncomputable def canonicalRoot : ℕ → ℂ
  | 0 => 1
  | j + 1 => Complex.I * (Real.sqrt j : ℂ)

theorem canonicalRoot_sq (j : ℕ) : canonicalRoot j ^ 2 = 1 - (j : ℂ) := by
  cases j with
  | zero => simp [canonicalRoot]
  | succ n =>
    rw [canonicalRoot, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast, Nat.cast_succ,
      neg_one_mul, add_comm (n : ℂ), sub_add_cancel_left]

/-- Strict causality of nonlinear terms: for `m ≥ 2` and series with zero constant term that agree
below degree `n`, `coeff n (a ^ m) = coeff n (b ^ m)`. -/
theorem coeff_nonlinear_agree {n m : ℕ} {a b : PowerSeries ℂ}
    (ha : coeff 0 a = 0) (hb : coeff 0 b = 0)
    (h : ∀ i < n, coeff i a = coeff i b) (hm : 2 ≤ m) :
    coeff n (a ^ m) = coeff n (b ^ m) := by
  have coeff_pow_agree {n : ℕ} {a b : PowerSeries ℂ} (m : ℕ)
      (h : ∀ i ≤ n, coeff i a = coeff i b) :
      coeff n (a ^ m) = coeff n (b ^ m) := by
    induction m generalizing n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl ?_
      intro ij hij
      have he := Finset.mem_antidiagonal.mp hij
      rw [ih (n := ij.1) (fun i hi => h i (by omega)), h ij.2 (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [pow_succ, pow_succ b, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  by_cases h₁ : ij.1 = 0
  · rw [h₁, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      map_pow constantCoeff, map_pow constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply b, ha, hb, zero_pow (Nat.succ_ne_zero k),
      zero_mul, zero_mul]
  by_cases h₂ : ij.2 = 0
  · rw [h₂, ha, hb, mul_zero, mul_zero]
  rw [coeff_pow_agree (a := a) (b := b) (n := ij.1) (k+1) (fun i hi => h i (by omega)),
    h ij.2 (by omega)]

/-- Explicit triangular recursion: `0` at degree `0`, `1` at degree `1`, and at `n ≥ 2` minus the
sum of `recurrenceCoeff γ (-v + v u n) m coeff n (a ^ m)` over `2 ≤ m ≤ n`. Only coefficients
  below `n` are
supplied to the nonlinear terms at degree `n`. -/
noncomputable def cutCoeff (v γ : ℂ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then 1 else
    -∑ m ∈ Finset.Icc 2 n,
      recurrenceCoeff γ (-v + v * u n) m *
        coeff n ((PowerSeries.mk fun j => if _h : j < n then cutCoeff v γ u j else 0) ^ m)
termination_by n

/-- The normalized formal series with coefficients `cutCoeff v γ u`. -/
noncomputable def cutSeries (v γ : ℂ) (u : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (cutCoeff v γ u)

theorem cutSeries_recurrence (v γ : ℂ) (u : ℕ → ℂ)
    (hv : v ≠ 0) (hsv : star v = v) (hsg : star γ = γ)
    (hu : ∀ j, u j ^ 2 = 1 - (j : ℂ)) :
    CutRecurrence v γ u (cutSeries v γ u) := by
  have h0 : coeff 0 (cutSeries v γ u) = 0 := by
    rw [cutSeries, coeff_mk, cutCoeff, ite_eq_left rfl]
  have h1 : coeff 1 (cutSeries v γ u) = 1 := by
    rw [cutSeries, coeff_mk, cutCoeff, ite_eq_right one_ne_zero, ite_eq_left rfl]
  refine ⟨h0, h1, hu, hv, hsv, hsg, ?_⟩
  intro n hn
  have hs : coeff n (cutSeries v γ u) =
      -∑ m ∈ Finset.Icc 2 n, recurrenceCoeff γ (-v + v * u n) m *
        coeff n ((PowerSeries.mk fun j => if j < n then cutCoeff v γ u j else 0) ^ m) := by
    rw [cutSeries, coeff_mk, cutCoeff, ite_eq_right (show n ≠ 0 by omega),
      ite_eq_right (show n ≠ 1 by omega)]
    simp only [dite_eq_ite]
  rw [hs, neg_add_eq_zero]
  refine Finset.sum_congr rfl ?_
  intro m hm
  congr 1
  apply coeff_nonlinear_agree _ h0 _ (Finset.mem_Icc.mp hm).1
  · rw [coeff_mk, ite_eq_left (show 0 < n by omega), cutCoeff, ite_eq_left rfl]
  · intro i hi
    rw [coeff_mk, ite_eq_left hi, cutSeries, coeff_mk]

theorem CutRecurrence.unique {v γ : ℂ} {u : ℕ → ℂ} {a b : PowerSeries ℂ}
    (ha : CutRecurrence v γ u a) (hb : CutRecurrence v γ u b) : a = b := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · rw [h0, ha.zero, hb.zero]
    by_cases h1 : n = 1
    · rw [h1, ha.one, hb.one]
    have hn : 2 ≤ n := by omega
    rw [eq_neg_of_add_eq_zero_left (ha.step n hn), eq_neg_of_add_eq_zero_left (hb.step n hn)]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [coeff_nonlinear_agree ha.zero hb.zero ih (Finset.mem_Icc.mp hm).1]

theorem cutRecurrence_existsUnique (v γ : ℂ) (u : ℕ → ℂ)
    (hv : v ≠ 0) (hsv : star v = v) (hsg : star γ = γ)
    (hu : ∀ j, u j ^ 2 = 1 - (j : ℂ)) :
    ∃! a, CutRecurrence v γ u a :=
  let h := cutSeries_recurrence v γ u hv hsv hsg hu
  ⟨cutSeries v γ u, h, fun _ h' => h'.unique h⟩

/-- For real `v > 0` and real `γ`, the recurrence (H1) with the branch `canonicalRoot` has a
unique solution. -/
theorem canonicalCutRecurrence (v γ : ℝ) (hv : 0 < v) :
    ∃! a, CutRecurrence v γ canonicalRoot a :=
  cutRecurrence_existsUnique v γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq

end MathFinLib.BlackScholes.AmericanPut.Hyper
