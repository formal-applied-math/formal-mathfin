/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The rate models hold together

`BondModel` and `SwapModel` are the assumptions of the caplet, swaption and CMS theorems on the
bonds and the rates. Here both are proved for the prices of any positive discount curve, on any
probability space and for any information: the model in which rates are not random. The lognormal
laws that Black's formulas ask for as well are not shown here; rates that are not random do not have
them.
-/

@[expose] public section

open MathFinLib MathFinLib.Contracts MeasureTheory
open scoped NNReal

namespace MathFinLibTest.RateModels

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
  (𝓕 : Filtration ℝ≥0 mΩ) {P : ℝ≥0 → ℝ}

/-- The bond price and the forward rate of a positive discount curve `P` form a `BondModel`. -/
example (hP : ∀ t, 0 < P t) (T₀ T₁ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    BondModel Q 𝓕 (fun t _ ↦ P t)
      (fun (i : Fin 2) _ _ ↦ ![P T₁ / P T₀, fraForwardRate 1 (P T₁ / P T₀) δ] i)
      0 1 T₀ T₁ δ where
  D_pos _ := hP T₀
  integrable_D := integrable_const _
  bond_eq := by
    rw [bondPrice_deterministic Q 𝓕 P]
    exact .of_forall fun _ ↦ rfl
  δ_pos := hδ
  bond_pos := .of_forall fun _ ↦ div_pos (hP T₁) (hP T₀)
  libor_eq := .of_forall fun _ ↦ rfl
  libor_meas := stronglyMeasurable_const

/-- The bond prices and the par swap rate of a positive discount curve `P`, on any dates, form a
`SwapModel`. The underlying `none` is the swap rate and `some k` the bond paying at `T k`. -/
example (hP : ∀ t, 0 < P t) (T : ℕ → ℝ≥0) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    SwapModel Q 𝓕 (fun t _ ↦ P t)
      (fun (i : Option ℕ) _ _ ↦ i.elim
        (parSwapRate 1 (P (T n) / P (T 0))
          (annuity δ (fun k ↦ P (T k) / P (T 0)) (Finset.Icc 1 n)))
        (fun k ↦ P (T k) / P (T 0)))
      none some T n δ where
  δ_pos := hδ
  n_pos := hn
  hasBondPrice _ _ :=
    { D_pos := fun _ ↦ hP _
      integrable_D := integrable_const _
      bond_eq := by
        rw [bondPrice_deterministic Q 𝓕 P]
        exact .of_forall fun _ ↦ rfl }
  D_meas := measurable_const
  integrable_D0 := integrable_const _
  bond_pos _ _ _ := div_pos (hP _) (hP _)
  bond_meas _ _ := measurable_const
  rate_eq := .of_forall fun _ ↦ rfl

end MathFinLibTest.RateModels
