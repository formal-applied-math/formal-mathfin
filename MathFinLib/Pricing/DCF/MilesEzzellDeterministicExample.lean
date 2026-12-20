/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.GordonGrowth
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-!
# Deterministic market-value financing and transversality

An elementary scalar example of the adjusted pricing recursion. The
risk-free rate is 1/5, the tax rate and debt ratio are 1/2, and the
unlevered cash flow is 3/20. The adjusted gross factor is 23/20.
The family of values has ordinary risk-free transversality, but only
the member with zero continuation residual has adjusted transversality.
The adjusted recursion holds for every real coefficient. For c ≥ 0 the
value stays positive, so one may also divide by the value to recover a rate.
For a negative coefficient the value may vanish at a valuation date.

## Main definitions

* `value`: the levered market value with continuation coefficient c.
* `debt`: one-period debt equal to half the levered market value.

## Main results

* `pricing_step`: ordinary and adjusted pricing recursion.
* `ordinary_transversality`: ordinary risk-free transversality.
* `adjusted_continuation`: the adjusted continuation limit.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorem 2.13 (finite-horizon background for this example).

## Tags

discounted cash flow, market-value financing, transversality, MSC 91G50, JEL G32
-/

@[expose] public section

open Filter
open scoped Topology

namespace MathFinLib.DCF.MilesEzzellDeterministicExample

/-- A family of deterministic levered market values. -/
noncomputable def value (c : ℝ) (t : ℕ) : ℝ := 1+c*(23/20:ℝ)^t

/-- One-period debt at market value. -/
noncomputable def debt (c : ℝ) (t : ℕ) : ℝ := value c t / 2

/-- The actual next cash flow includes the interest tax shield. -/
theorem pricing_step (c : ℝ) (t : ℕ) :
    (6/5:ℝ)*value c t = 3/20+(1/2)*(1/5)*debt c t+value c (t+1) ∧
    (23/20:ℝ)*value c t = 3/20+value c (t+1) := by
  unfold debt value
  rw [pow_succ]
  constructor <;> ring

/-- All members of the family satisfy ordinary risk-free transversality. -/
theorem ordinary_transversality (c : ℝ) (t : ℕ) :
    Tendsto (fun n : ℕ => value c (t+n)/(6/5:ℝ)^n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1/(6/5:ℝ))^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => ((23/20:ℝ)/(6/5))^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h : Tendsto (fun n : ℕ =>
      (1/(6/5:ℝ))^n+(c*(23/20:ℝ)^t)*((23/20:ℝ)/(6/5))^n) atTop (𝓝 0) := by
    simpa using h1.add (tendsto_const_nhds (x := c*(23/20:ℝ)^t) |>.mul h2)
  convert h using 1
  funext n
  simp only [value, pow_add, add_div, div_pow, one_pow, mul_assoc]
  ring

/-- Discount at the rate in the financing-specific pricing recursion. -/
theorem adjusted_continuation_dcf (c : ℝ) (t : ℕ) :
    Tendsto (fun n : ℕ => value c (t+n) / discountDenom (fun _ => 3/20) t (t+n)) atTop
      (𝓝 (c*(23/20:ℝ)^t)) := by
  simp only [discountDenom_const_add, show (1 : ℝ) + 3/20 = 23/20 by norm_num]
  have h1 : Tendsto (fun n : ℕ => (1/(23/20:ℝ))^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h : Tendsto (fun n : ℕ => (1/(23/20:ℝ))^n+c*(23/20:ℝ)^t)
      atTop (𝓝 (c*(23/20:ℝ)^t)) := by
    simpa using h1.add (tendsto_const_nhds (x := c*(23/20:ℝ)^t))
  convert h using 1
  funext n
  have hp : (23/20:ℝ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  simp only [value, pow_add, add_div, div_pow, one_pow]
  field_simp [hp]

/-- At the adjusted gross factor 23/20, the limit vanishes exactly for c = 0. -/
theorem adjusted_continuation (c : ℝ) (t : ℕ) :
    Tendsto (fun n : ℕ => value c (t+n)/(23/20:ℝ)^n) atTop
      (𝓝 (c*(23/20:ℝ)^t)) := by
  simpa only [discountDenom_const_add, show (1 : ℝ) + 3/20 = 23/20 by norm_num]
    using adjusted_continuation_dcf c t

/-- Debt also satisfies ordinary transversality at every valuation date. -/
theorem debt_ordinary_transversality (c : ℝ) (t : ℕ) :
    Tendsto (fun n : ℕ => debt c (t+n)/(6/5:ℝ)^n) atTop (𝓝 0) := by
  simp only [debt, div_right_comm (value c _) 2]
  simpa using (ordinary_transversality c t).div_const (2 : ℝ)

end MathFinLib.DCF.MilesEzzellDeterministicExample
