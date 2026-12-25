/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The market-value financing assumptions hold together

`MarketValueFinancingInputs` is the list of assumptions of the Miles–Ezzell theorems. Here it is
proved for a one-year firm with a certain cash flow, on any probability space: a tax rate of one
half, a risk-free rate of `1/5`, debt of one half of the levered value, a pre-tax cash flow of
`230`, an unlevered value of `575/6` and a levered value of `100`.
-/

@[expose] public section

open MathFinLib MathFinLib.DCF MeasureTheory

namespace MathFinLibTest.ValuationModels

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) :
    MarketValueFinancingInputs μ μ F (fun _ ↦ 1 / 2) (1 / 2)
      (fun _ _ ↦ 230) (fun t ω ↦ 230 - debtInterest (fun _ _ ↦ 50) (fun _ ↦ 1 / 5) t ω)
      (fun _ _ ↦ 230) (fun _ _ ↦ 230) (fun _ _ ↦ 50)
      (fun t _ ↦ if t = 0 then 575 / 6 else 0) (fun t _ ↦ if t = 0 then 100 else 0)
      (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 2) (fun _ ↦ 0) 1 := by
  have hcu (t : ℕ) : firmCashFlowAfterTax (fun _ ↦ 1 / 2) (fun _ _ ↦ (230 : ℝ))
      (fun _ _ ↦ (230 : ℝ)) t = fun _ : Ω ↦ (115 : ℝ) := by
    funext ω
    norm_num [firmCashFlowAfterTax, firmIncomeTax]
  have hcl : firmCashFlowAfterTax (fun _ ↦ 1 / 2)
      (fun t ω ↦ 230 - debtInterest (fun _ _ ↦ (50 : ℝ)) (fun _ ↦ 1 / 5) t ω)
      (fun _ _ ↦ (230 : ℝ)) 1 = fun _ : Ω ↦ (120 : ℝ) := by
    funext ω
    change (230 : ℝ) - 1 / 2 * (230 - 1 / 5 * 50) = 120
    norm_num
  have hval (CF V : ℕ → Ω → ℝ) (c v : ℝ) (hc : CF 1 = fun _ ↦ c) (h0 : V 0 = fun _ ↦ v)
      (h1 : V 1 = fun _ ↦ 0) (hv : v ≠ 0) (hcv : c / v - 1 = 1 / 5)
      (hVi : ∀ t, Integrable (V t) μ) (hVm : ∀ t, Measurable[F t] (V t)) :
      ValuationInputs μ F CF V (fun _ ↦ 1 / 5) 1 := by
    refine ⟨fun i hi ↦ ?_, fun t _ ↦ hVi t, fun t _ ↦ hVm t, fun t ht ↦ ?_,
      fun _ _ ↦ by norm_num, fun t ht ↦ ?_⟩
    · obtain rfl : i = 0 := by omega
      rw [zero_add, hc]
      exact integrable_const _
    · obtain rfl : t = 0 := by omega
      refine .of_forall fun ω ↦ ?_
      rw [h0]
      exact hv
    · obtain rfl : t = 0 := by omega
      have h : CF (0 + 1) + V (0 + 1) = fun _ ↦ c := by
        funext ω
        simp [hc, h1]
      refine .of_forall fun ω ↦ ?_
      change (μ[CF (0 + 1) + V (0 + 1) | F 0]) ω / V 0 ω - 1 = 1 / 5
      rw [h, condExp_const (F.le 0), h0]
      exact hcv
  exact
    { equiv := ⟨inferInstance, .rfl, .rfl⟩
      tariff := fun _ ↦ rfl
      tax_base := fun _ _ _ ↦ rfl
      pre_tax := fun _ _ _ ↦ rfl
      unlevered := hval _ _ 115 (575 / 6) (hcu 1) rfl rfl (by norm_num) (by norm_num)
        (fun _ ↦ integrable_const _) (fun _ ↦ measurable_const)
      levered := hval _ _ 120 100 hcl rfl rfl (by norm_num) (by norm_num)
        (fun _ ↦ integrable_const _) (fun _ ↦ measurable_const)
      debt_integrable := fun _ _ ↦ integrable_const _
      debt_measurable := fun _ _ ↦ measurable_const
      debt_ratio := fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        exact .of_forall fun ω ↦ by norm_num [debtRatio]
      adjusted_nonzero := fun _ _ ↦ by norm_num
      cash_integrable_P := fun i _ ↦ by
        rw [hcu]
        exact integrable_const _
      cash_integrable_Q := fun i _ ↦ by
        rw [hcu]
        exact integrable_const _
      cash_measurable := fun i _ ↦ by
        rw [hcu]
        exact measurable_const
      growth := fun i _ ↦ by
        rw [hcu, hcu, condExp_const (F.le i)]
        exact .of_forall fun _ ↦ by simp
      terminal_unlevered := .of_forall fun _ ↦ rfl
      terminal_levered := .of_forall fun _ ↦ rfl }

end MathFinLibTest.ValuationModels
