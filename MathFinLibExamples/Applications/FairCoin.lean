/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The two-state law of the worked examples

Two states, `true` and `false`, of probability one half each. Both carry mass, so an almost sure
statement holds in each state.

## Main definitions

* `law`

## Main results

* `real_singleton`, `integral_eq`, `eq_of_ae`

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], §1.1.

## Tags

fair coin, two-state model, worked example, MSC 60A99
-/

@[expose] public section

namespace MathFinLib.Examples.FairCoin

open MathFinLib MeasureTheory ProbabilityTheory Set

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

end MathFinLib.Examples.FairCoin
