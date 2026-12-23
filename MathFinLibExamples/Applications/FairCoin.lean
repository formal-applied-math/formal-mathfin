/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The two-state law and stock market of the worked examples

Two states, `true` and `false`, of probability one half each. Both carry mass, so an almost sure
statement holds in each state. In the market a stock is quoted at 5 until date 1, when it takes
the value 8 or 2 and stays there. The interest rate is zero.

## Main definitions

* `law`, `stockValue`, `market`

## Main results

* `real_singleton`, `integral_eq`, `eq_of_ae`
* `isPricingMeasure_law`: the fair coin prices the market through date 2.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], §1.1.

## Tags

fair coin, two-state model, worked example, MSC 60A99
-/

@[expose] public section

namespace MathFinLib.Examples.FairCoin

open MathFinLib MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Probability one half on each of the two states. -/
noncomputable def law : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- Each state has probability one half. -/
theorem real_singleton (b : Bool) : law.real {b} = 1 / 2 := by
  unfold law
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]

/-- The mean is the average of the two values. -/
theorem integral_eq (f : Bool → ℝ) : (∫ ω, f ω ∂law) = f true / 2 + f false / 2 := by
  rw [law, integral_bernoulliMeasure]
  simp [smul_eq_mul]
  ring

/-- An almost sure equality holds in each state. -/
theorem eq_of_ae {β : Type*} {f g : Bool → β} (h : f =ᵐ[law] g) : f = g :=
  funext ((ae_iff_forall_of_singleton_ne_zero fun b h0 ↦ by
    have hb := real_singleton b
    rw [measureReal_def, h0] at hb
    norm_num at hb).mp h)

/-- The stock value observed on date 1 in each state. -/
def stockValue (b : Bool) : ℝ := if b then 8 else 2

/-- The stock is quoted at 5 until its value is revealed on date 1. -/
noncomputable def market : Market Unit Bool :=
  Market.revealed law (D := stockValue) (θ := fun _ ↦ 1) Measurable.of_discrete
    measurable_const 5 0

/-- The fair coin prices the stock through date 2. -/
theorem isPricingMeasure_law : market.IsPricingMeasure 2 law := by
  refine Market.isPricingMeasure_revealed .rfl .rfl Integrable.of_finite (fun t ↦ ?_) 2
  by_cases ht : (t : ℝ) < 1
  · rw [show {ω : Bool | (t : ℝ) < (1 : ℝ)} = univ from by simp [ht],
      setIntegral_univ, integral_eq, probReal_univ]
    norm_num [stockValue]
  · simp [ht]

/-- The deflator of the market is one. -/
theorem deflator_eq (t : ℝ≥0) (ω : Bool) : market.deflator t ω = 1 := by
  simp [market, Market.deflator, Market.revealed]

/-- The numéraire of the market is constant. -/
theorem numeraire_eq (t : ℝ≥0) (ω : Bool) : market.numeraire t ω = 1 := by
  simp [market, Market.revealed]

/-- The stock is quoted at 5 at issue. -/
theorem asset_zero (ω : Bool) : market.asset () 0 ω = 5 := by
  simp [market, Market.revealed]

/-- From date 1 on the stock is at its revealed value. -/
theorem asset_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) (ω : Bool) :
    market.asset () t ω = stockValue ω := by
  have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold market
  rw [Market.asset_revealed_of_le (θ := fun _ ↦ (1 : ℝ)) h, zero_mul, Real.exp_zero, one_mul]

/-- The stock is positive, so it can serve as numéraire. -/
theorem asset_pos (t : ℝ≥0) (ω : Bool) : 0 < market.asset () t ω := by
  change 0 < Real.exp (0 * t) * (if (1 : ℝ) ≤ t then stockValue ω else 5)
  unfold stockValue
  split_ifs <;> positivity

end MathFinLib.Examples.FairCoin
