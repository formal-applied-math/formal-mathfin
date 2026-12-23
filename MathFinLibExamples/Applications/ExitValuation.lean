/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Pricing the exit tree with a subjective discounted sum

The tree is A. Löffler's example. A firm starts in one regime and leaves it at a random date,
with one of two outcomes. While it stays, it pays a cash flow of one, and at date `t` its value
exceeds that cash flow by `4 ^ t`. Once it has left, it pays `2 + 2 * 4 ^ m` or `1/2` each year,
according to the outcome, where `m` is the last date it was in the first regime, and nothing is
left over in its value. There are two laws of the exit date and outcome: a subjective one, under
which the firm stays for another year with probability one half, and a risk-neutral one, under
which it does so with probability one quarter.

The value today is two, at a net rate of one, that is 100 per cent a year. The figures are chosen
for the arithmetic. An analyst who forecasts payments under the subjective law and discounts them
at that rate obtains one. The expected payments under the two laws are `1` and `1 + s / 2` at
date `s`, so the discounted sums over the first three years are `1/2, 3/4, 7/8` subjectively and
`3/4, 5/4, 25/16` risk-neutrally. In the limit the fundamental value is one under the subjective
law, leaving a residual of one, and two under the risk-neutral law, leaving none.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §1.4.4.
-/

@[expose] public section

namespace MathFinLib.Examples.ExitValuation

open MathFinLib MathFinLib.DCF MathFinLib.DCF.PositiveDCFExample MeasureTheory Filter
open scoped Topology

/-- Today's cash flow is one, the excess of the value over it is one, and the value is two. -/
theorem today (w : Path) : C 0 w = 1 ∧ H 0 w = 1 ∧ V 0 w = 2 := by
  norm_num [V, C, H]

/-- With nothing yet observed, the expected deflated payment at date `s` is a number. -/
theorem condExp_payment (q : Bool) (s : ℕ) :
    (law q)[deflated C s | information 0] =
      fun _ ↦ (if q then 1 + (s : ℝ) / 2 else 1) / 2 ^ s := by
  funext w
  refine forall_of_ae_law (q := q) (p := fun v ↦
    (law q)[deflated C s | information 0] v = (if q then 1 + (s : ℝ) / 2 else 1) / 2 ^ s) ?_ w
  have hC : payoff 1 0 (0 + s) = C s := by funext v; simp [payoff]
  rw [deflated_eq_smul]
  filter_upwards [condExp_smul (μ := law q) ((2 : ℝ) ^ s)⁻¹ (C s) (information 0),
    condExp_law q 0 (integrable_C q s)] with v hs he
  rw [hs, Pi.smul_apply, he, ← hC, expectation, smul_eq_mul, div_eq_inv_mul]
  cases q <;> simp [coeff, C, H]

/-- The expected payment stays at one subjectively and grows linearly under the risk-neutral
law. -/
theorem expected_payment (q : Bool) (s : ℕ) :
    ∫ w, C s w ∂law q = if q then 1 + (s : ℝ) / 2 else 1 := by
  have h := integral_condExp (μ := law q) (f := deflated C s) (information.le 0)
  rw [condExp_payment, integral_const, probReal_univ, one_smul] at h
  simp only [deflated, integral_div] at h
  exact ((div_left_inj₀ (pow_ne_zero s two_ne_zero)).1 h).symm

/-- The sum of the first `n` discounted expected payments under each law. -/
theorem partial_value (q : Bool) (n : ℕ) (w : Path) :
    partialDeflatedValue (law q) information (deflated C) 0 n w =
      if q then 2 - ((n : ℝ) + 4) / 2 ^ (n + 1) else 1 - (1 / 2) ^ n := by
  simp only [partialDeflatedValue, zero_add, Finset.sum_apply, condExp_payment]
  induction n with
  | zero => cases q <;> norm_num
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih]
    cases q
    · simp only [Bool.false_eq_true, ite_false, one_div, inv_pow, pow_succ]
      ring
    · simp only [ite_true, pow_succ]
      push_cast
      ring

/-- The first three years. -/
theorem first_three_years (w : Path) :
    (partialDeflatedValue (law false) information (deflated C) 0 1 w = 1 / 2 ∧
      partialDeflatedValue (law false) information (deflated C) 0 2 w = 3 / 4 ∧
      partialDeflatedValue (law false) information (deflated C) 0 3 w = 7 / 8) ∧
    (partialDeflatedValue (law true) information (deflated C) 0 1 w = 3 / 4 ∧
      partialDeflatedValue (law true) information (deflated C) 0 2 w = 5 / 4 ∧
      partialDeflatedValue (law true) information (deflated C) 0 3 w = 25 / 16) := by
  simp only [partial_value]
  norm_num

/-- The value of two splits into a subjective fundamental value of one and a residual of one,
while the risk-neutral fundamental value is the whole price. -/
theorem fundamental_and_residual (w : Path) :
    fundamentalDeflatedValue (law false) information (deflated C) 0 w = 1 ∧
    deflated V 0 w - fundamentalDeflatedValue (law false) information (deflated C) 0 w = 1 ∧
    fundamentalDeflatedValue (law true) information (deflated C) 0 w = 2 := by
  rw [fundamentalDeflatedValue_subjective, fundamentalDeflatedValue_riskNeutral]
  norm_num [deflated, V, C, H]

/-- The subjective discounted sum of expected payments converges to one, which misses the price
of two by one. -/
theorem subjective_sum_misprices (w : Path) :
    Tendsto (fun n ↦ partialDeflatedValue (law false) information (deflated C) 0 n w) atTop
      (𝓝 1) ∧ V 0 w - 1 = 1 := by
  refine ⟨?_, by rw [(today w).2.2]; norm_num⟩
  have h : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [partial_value, Bool.false_eq_true, ite_false, sub_zero] using! h.const_sub 1

end MathFinLib.Examples.ExitValuation
