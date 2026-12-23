/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler, Raphael Coelho
-/
module

public import MathFinLib.Init

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Deterministic discount denominators

Finite products of one-period gross returns.

## Main definitions

* `discountDenom`

## Main results

* `discountDenom_self`, `discountDenom_succ`, `discountDenom_mul_consecutive`,
  `discountDenom_ne_zero`,
  `discountDenom_pos`, `discountDenom_le_discountDenom`, `discountDenom_zero_eq_pow`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §§1.4.2–1.4.3

## Tags

discounted cash flow, firm valuation, cost of capital, MSC 91G50, JEL G32
-/

@[expose] public section

namespace MathFinLib.DCF

/-- The gross returns for periods starting at dates `t, …, s-1`. -/
noncomputable def discountDenom (k : ℕ → ℝ) (t s : ℕ) : ℝ :=
  ∏ v ∈ Finset.Ico t s, (1 + k v)

@[simp] theorem discountDenom_self (k : ℕ → ℝ) (t : ℕ) :
    discountDenom k t t = 1 := by
  simp [discountDenom]

/-- Extending the interval one period appends its gross return. -/
theorem discountDenom_succ (k : ℕ → ℝ) {t s : ℕ} (hts : t ≤ s) :
    discountDenom k t (s + 1) = discountDenom k t s * (1 + k s) :=
  Finset.prod_Ico_succ_top hts _

/-- The returns from `t` to `s` are those from `t` to `u` times those from `u` to `s`. -/
theorem discountDenom_mul_consecutive (k : ℕ → ℝ) {t u s : ℕ} (htu : t ≤ u) (hus : u ≤ s) :
    discountDenom k t u * discountDenom k u s = discountDenom k t s :=
  Finset.prod_Ico_consecutive _ htu hus

/-- Every denominator ending by the horizon is nonzero. The empty product is allowed. -/
theorem discountDenom_ne_zero {k : ℕ → ℝ} {T t s : ℕ}
    (hgross : ∀ i < T, 1 + k i ≠ 0) (hs : s ≤ T) :
    discountDenom k t s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => hgross i ((Finset.mem_Ico.mp hi).2.trans_le hs)

/-- Positive gross returns over the accrual periods give a positive denominator. -/
theorem discountDenom_pos {r : ℕ → ℝ} {t s : ℕ}
    (hr : ∀ i ∈ Finset.Ico t s, 0 < 1 + r i) : 0 < discountDenom r t s :=
  Finset.prod_pos hr

/-- Ordered rates with nonnegative lower gross returns give ordered denominators. -/
theorem discountDenom_le_discountDenom {r k : ℕ → ℝ} {t s : ℕ}
    (hr : ∀ i ∈ Finset.Ico t s, 0 ≤ 1 + r i)
    (hk : ∀ i ∈ Finset.Ico t s, r i ≤ k i) : discountDenom r t s ≤ discountDenom k t s :=
  Finset.prod_le_prod₀ hr fun i hi ↦ add_le_add le_rfl (hk i hi)

/-- A rate that is constant over the required periods yields the usual power. -/
theorem discountDenom_zero_eq_pow {k : ℕ → ℝ} {r : ℝ} {s : ℕ}
    (hconst : ∀ i < s, k i = r) : discountDenom k 0 s = (1 + r) ^ s := by
  unfold discountDenom
  rw [Nat.Ico_zero_eq_range]
  calc
    ∏ i ∈ Finset.range s, (1 + k i) = ∏ _i ∈ Finset.range s, (1 + r) :=
      Finset.prod_congr rfl fun i hi => by rw [hconst i (Finset.mem_range.mp hi)]
    _ = _ := by simp

end MathFinLib.DCF
