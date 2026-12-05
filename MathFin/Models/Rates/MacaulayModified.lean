/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Pricing.Value
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Macaulay vs modified duration under discrete compounding

For a bond with discrete-compounded yield `y` and cashflows `c_i` at times
`t_i ∈ ℕ`, define the duration numerators

  `MacNum(y) = Σ t_i · c_i / (1 + y)^{t_i}`,
  `ModNum(y) = Σ t_i · c_i / (1 + y)^{t_i + 1}`.

Modified duration is `ModNum / Price`, Macaulay duration is `MacNum / Price`.
The discrete-compounding identity is

`ModNum(y) = MacNum(y) / (1 + y)`,

i.e. modified duration differs from Macaulay duration by exactly one factor of
the discount step. (Under continuous compounding the two coincide.)

The price itself is a contract value: each cash flow times the value of the zero-coupon bond
maturing at its date, on the discount curve `(1 + y)^{−⌊u⌋}` of the yield, so the price reaches
the pricing functional (`Contract.value`) and its closed form `Σ c_i / (1 + y)^{t_i}` is a theorem
(`bondPriceDisc_eq_sum`).

## Main definitions

* `bondPriceDisc`: the bond price under discrete annual compounding with integer cashflow times,
  the value of its cash flows on the yield's discount curve.
* `macaulayNumerator`: the Macaulay duration numerator `MacNum(y) = Σ t_i · c_i / (1 + y)^{t_i}`.
* `modifiedNumerator`: the modified duration numerator
  `ModNum(y) = Σ t_i · c_i / (1 + y)^{t_i + 1}`.

## Main results

* `bondPriceDisc_eq_sum`: the closed form `Σ c_i / (1 + y)^{t_i}` of the bond price.
* `modifiedNumerator_eq_macaulayNumerator_div`: the algebraic identity.

## References

* [Fabozzi, *Fixed Income Mathematics*][FabozziFIM], 4.3

## Tags

Macaulay duration, modified duration, discrete compounding, bond duration, interest rate risk,
MSC 91G30, JEL G12
-/

@[expose] public section

namespace MathFin

open Finset MeasureTheory Contracts
open scoped NNReal

variable {ι : Type*}

/-- The **price of a bond under discrete annual compounding** at the yield `y`, with the cash
flow `c i` at the integer date `t i` for each `i ∈ s`: each cash flow times the value
(`Contract.value`) of the zero-coupon bond maturing at its date, on the deterministic discount
curve `u ↦ (1 + y)^{−⌊u⌋}` of the yield. Its closed form is `∑ cᵢ / (1 + y)^{tᵢ}`
(`bondPriceDisc_eq_sum`). -/
noncomputable def bondPriceDisc (s : Finset ι) (t : ι → ℕ) (c : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ s, c i * (zeroCouponBond (t i : ℝ≥0) : Contract Unit).value (.dirac ())
    (fun u _ ↦ ((1 + y) ^ ⌊u⌋₊)⁻¹) fun _ _ _ ↦ 0

/-- **The bond price's closed form**: under annual compounding at the yield `y`, the cash flows
`c i` at the integer dates `t i` are worth `∑ cᵢ / (1 + y)^{tᵢ}`. -/
theorem bondPriceDisc_eq_sum (s : Finset ι) (t : ι → ℕ) (c : ι → ℝ) (y : ℝ) :
    bondPriceDisc s t c y = ∑ i ∈ s, c i / (1 + y) ^ t i :=
  sum_congr rfl fun i _ ↦ by simp [Contract.value_pay, Payoff.eval, div_eq_mul_inv]

/-- Macaulay duration numerator. -/
noncomputable def macaulayNumerator (s : Finset ι) (t : ι → ℕ) (c : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ s, (t i : ℝ) * c i / (1 + y) ^ t i

/-- Modified duration numerator. -/
noncomputable def modifiedNumerator (s : Finset ι) (t : ι → ℕ) (c : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ s, (t i : ℝ) * c i / (1 + y) ^ (t i + 1)

/-- **Modified = Macaulay / (1 + y)** at the level of numerators, hence at the
level of durations themselves. -/
lemma modifiedNumerator_eq_macaulayNumerator_div
    (s : Finset ι) (t : ι → ℕ) (c : ι → ℝ) (y : ℝ) (hy : 1 + y ≠ 0) :
    modifiedNumerator s t c y =
      macaulayNumerator s t c y / (1 + y) := by
  unfold modifiedNumerator macaulayNumerator
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [pow_succ]
  field_simp

end MathFin
