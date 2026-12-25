/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.MarketValue
public import MathFinLib.Models.Binomial.PathMeasure
public import Mathlib.Tactic.NormNum

/-!
# A two-period DCF example

The subjective up and down probabilities are each one half. Cash flows at date one
are 120 and 80; at date two they are 150, 110, 110 and 70. The costs of capital are
10% and 12%. The example applies the finite-horizon DCF theorem without assuming
proportional cash flows or a growth-adjusted cash-flow martingale.

## Main definitions

* `law` is the fair coin-flip law, `cashFlow` the two-period payments, and `rate`
  the deterministic costs of capital.

## Main results

* `value_one`, `value_zero`: the conditional and initial values, respectively,
  for any value process satisfying the hypotheses of the DCF theorem.
## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal

namespace MathFinLib.DCF.TwoPeriodExample

/-- The fair coin-flip probability law on infinite Boolean paths. -/
noncomputable def law : Measure (ℕ → Bool) :=
  coinFlipMeasure (1 / 2 : ℝ≥0) (by norm_num)

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- Cash flows at the nodes; only dates one and two have payments. -/
def cashFlow : ℕ → (ℕ → Bool) → ℝ
  | 1, ω => if ω 0 then 120 else 80
  | 2, ω => (70 : ℝ) + (if ω 0 then 40 else 0) + (if ω 1 then 40 else 0)
  | _, _ => 0

/-- Cost of capital: 10% at date zero and 12% at every later date. -/
noncomputable def rate (t : ℕ) : ℝ := if t = 0 then 1 / 10 else 3 / 25

private theorem adapted_one : PathAdaptedAt 1 (cashFlow 1) := by
  intro ω ω' h
  simp only [cashFlow, h 0 (by decide)]

private theorem adapted_two : PathAdaptedAt 2 (cashFlow 2) := by
  intro ω ω' h
  simp only [cashFlow, h 0 (by decide), h 1 (by decide)]

private theorem cond_one_zero :
    law[cashFlow 1 | flipFiltration 0] =ᵐ[law] fun _ => 100 := by
  have hn := condExp_flipFiltration_succ (q := (1 / 2 : ℝ≥0)) (by norm_num) adapted_one
  change law[cashFlow 1 | flipFiltration 0] =ᵐ[law] _ at hn
  filter_upwards [hn] with ω hω
  rw [hω]
  norm_num [cashFlow]

private theorem cond_two_one :
    law[cashFlow 2 | flipFiltration 1] =ᵐ[law] fun ω => if ω 0 then 130 else 90 := by
  have hn := condExp_flipFiltration_succ (q := (1 / 2 : ℝ≥0)) (by norm_num) adapted_two
  change law[cashFlow 2 | flipFiltration 1] =ᵐ[law] _ at hn
  filter_upwards [hn] with ω hω
  rw [hω]
  cases hb : ω 0 <;> norm_num [cashFlow, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), hb]

private theorem cond_two_zero :
    law[cashFlow 2 | flipFiltration 0] =ᵐ[law] fun _ => 110 := by
  let f : (ℕ → Bool) → ℝ := fun ω => if ω 0 then 130 else 90
  have hf : PathAdaptedAt 1 f := by
    intro ω ω' h
    simp only [f, h 0 (by decide)]
  have hn := condExp_flipFiltration_succ (q := (1 / 2 : ℝ≥0)) (by norm_num) hf
  have hnode : law[f | flipFiltration 0] =ᵐ[law] fun _ => 110 := by
    change law[f | flipFiltration 0] =ᵐ[law] _ at hn
    filter_upwards [hn] with ω hω
    rw [hω]
    norm_num [f]
  exact ((condExp_condExp_of_le (μ := law) (flipFiltration.mono (by decide : 0 ≤ 1))
    (flipFiltration.le 1)).symm.trans (condExp_congr_ae (m := flipFiltration 0)
      cond_two_one)).trans hnode

/-- The date-one firm value is a random variable, with two distinct node values. -/
theorem value_one {V : ℕ → (ℕ → Bool) → ℝ}
    (h : ValuationInputs law flipFiltration cashFlow V rate 2)
    (ht : V 2 =ᵐ[law] 0) :
    V 1 =ᵐ[law] fun ω => if ω 0 then (1625 : ℝ) / 14 else 1125 / 14 := by
  have hv := valuation_under_subjective_measure h ht (t := 1) (by decide)
  have hs : Finset.Ioc (1 : ℕ) 2 = {2} := by decide
  have hd : discountDenom rate 1 2 = 28 / 25 := by
    rw [discountDenom_succ rate (by decide : 1 ≤ 1), discountDenom_self]
    norm_num [rate]
  filter_upwards [hv, cond_two_one] with ω hω hc
  rw [hω, hs, Finset.sum_singleton, hd, hc]
  cases hb : ω 0 <;> norm_num [hb]

/-- At date zero both future payments are discounted at the applicable costs of capital. -/
theorem value_zero {V : ℕ → (ℕ → Bool) → ℝ}
    (h : ValuationInputs law flipFiltration cashFlow V rate 2)
    (ht : V 2 =ᵐ[law] 0) :
    V 0 =ᵐ[law] fun _ => (13875 : ℝ) / 77 := by
  have hv := valuation_under_subjective_measure h ht (t := 0) (by decide)
  have hs : Finset.Ioc (0 : ℕ) 2 = {1, 2} := by decide
  have hd1 : discountDenom rate 0 1 = 11 / 10 := by
    rw [discountDenom_succ rate (by decide : 0 ≤ 0), discountDenom_self]
    norm_num [rate]
  have hd2 : discountDenom rate 0 2 = 154 / 125 := by
    rw [discountDenom_succ rate (by decide : 0 ≤ 1), hd1]
    norm_num [rate]
  filter_upwards [hv, cond_one_zero, cond_two_zero] with ω hω h1 h2
  rw [hω, hs, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, hd1, hd2, h1, h2]
  norm_num

end MathFinLib.DCF.TwoPeriodExample
