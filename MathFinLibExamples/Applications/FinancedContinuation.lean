/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How much of a debt-financed firm's value its cash flows explain

A firm has an unlevered after-tax cash flow of `3/20` each year and keeps its debt at half of its
market value. The risk-free rate is `1/5` and the tax rate `1/2`, so interest saves tax and the
rate that accounts for the saving is `1/5 - 1/2 × 1/5 × 1/2 = 3/20`. A value `1 + c * (23/20) ^ t`
with `c ≥ 0` solves the pricing recursion at that rate for every such `c`. Its discounted
continuation is `c * (23/20) ^ t`, so the discounted payments are worth one at every date,
whatever `c` is. The figures are chosen for the arithmetic. The data are those of
`MilesEzzellDeterministicExample`, read on a one-point state space.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorem 2.13.
-/

@[expose] public section

namespace MathFinLib.Examples.FinancedContinuation

open MathFinLib MathFinLib.DCF MathFinLib.DCF.MilesEzzellDeterministicExample MeasureTheory Filter
open scoped Topology

/-- There is one state. -/
noncomputable def law : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- Nothing is learnt over time. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  Filtration.const ℕ _ le_rfl

/-- The annual payment. -/
noncomputable def payment (_ : ℕ) (_ : Unit) : ℝ := 3 / 20

/-- The levered value of the family member `c`. -/
noncomputable def levered (c : ℝ) (t : ℕ) (_ : Unit) : ℝ := value c t

private theorem admitted {c : ℝ} (hc : 0 ≤ c) :
    NonnegativeDeflatedValuation law information
      (fun i ↦ (discountDenom (fun _ ↦ 3 / 20) 0 i)⁻¹ • payment i)
      (fun i ↦ (discountDenom (fun _ ↦ 3 / 20) 0 i)⁻¹ • levered c i) := by
  refine nonnegativeDeflatedValuation_of_discountDenom (fun _ ↦ by norm_num)
    (fun _ ↦ integrable_const _) (fun _ ↦ ae_of_all _ fun _ ↦ by norm_num [payment])
    (fun _ ↦ integrable_const _) (fun t ↦ ae_of_all _ fun _ ↦ ?_)
    (fun _ ↦ stronglyMeasurable_const) fun t ↦ ?_
  · change 0 ≤ value c t
    unfold value
    positivity
  · rw [show payment (t + 1) + levered c (t + 1) = fun _ ↦ 3 / 20 + value c (t + 1) from rfl,
      condExp_const (information.le t)]
    refine ae_of_all _ fun _ ↦ ?_
    change (1 + 3 / 20) * value c t = 3 / 20 + value c (t + 1)
    rw [← (pricing_step c t).2]
    norm_num

/-- The continuation at the adjusted rate is the growing term, and the discounted payments are
worth one. -/
theorem continuation_and_payments {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    (∀ᵐ ω ∂law, continuationValue law information payment (levered c) (fun _ ↦ 3 / 20) t ω =
      c * (23 / 20) ^ t) ∧
    ∀ᵐ ω ∂law, Tendsto (fun n ↦ ∑ s ∈ Finset.Ioc t (t + n),
      law[payment s | information t] ω / discountDenom (fun _ ↦ 3 / 20) t s) atTop (𝓝 1) := by
  have hρ : ∀ _ : ℕ, (0 : ℝ) < 1 + 3 / 20 := fun _ ↦ by norm_num
  have h : ∀ᵐ ω ∂law, continuationValue law information payment (levered c)
      (fun _ ↦ 3 / 20) t ω = c * (23 / 20) ^ t := by
    filter_upwards [tendsto_continuationValue (admitted hc) hρ t] with ω hω
    refine tendsto_nhds_unique (hω.congr fun n ↦ ?_) (adjusted_continuation_dcf c t)
    rw [show levered c (t + n) = fun _ ↦ value c (t + n) from rfl,
      condExp_const (information.le t)]
  refine ⟨h, ?_⟩
  filter_upwards [h, tendsto_sum_discounted_cashFlow (admitted hc) hρ t] with ω he hs
  rwa [he, show levered c t ω - c * (23 / 20) ^ t = 1 by simp [levered, value]] at hs

end MathFinLib.Examples.FinancedContinuation
