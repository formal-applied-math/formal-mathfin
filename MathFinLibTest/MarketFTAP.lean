/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathFinLib

/-! # Joint pricing on a trading grid -/

open MeasureTheory MathFinLib
open scoped NNReal

-- Each asset alone has a strictly positive fair probability in the two-state example.
example : ∃ p q : ℝ, p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧
    4 * p + (1 - p) = 3 ∧ q + 4 * (1 - q) = 3 :=
  ⟨2 / 3, 1 / 3, by norm_num [Set.mem_Ioo]⟩

-- With two assets starting at 3 and terminal prices (4, 1) or (1, 4), the terminal
-- basket value is always 5. The FTAP requires one pricing measure for the basket.
example (M : Market (Fin 2) (Fin 2)) [IsProbabilityMeasure M.P]
    {t : ℕ → ℝ≥0} (ht : Monotone t) (hstart : ∀ i ω, M.deflated i (t 0) ω = 3)
    (hend : ∀ ω, M.deflated 0 (t 1) ω + M.deflated 1 (t 1) ω = 5) :
    ¬ M.NoArbitrage ht 1 := by
  intro hNA
  obtain ⟨Q, hQ⟩ := (Market.noArbitrage_iff_exists_isPricingMeasure ht).1 hNA
  have := hQ.isProb
  have hN : ∀ ω, (M.onGrid ht 1).numeraire 0 ω = 1 := fun _ ↦ rfl
  have hprice (i : Fin 2) : ∫ ω, M.deflated i (t 1) ω ∂Q = 3 := by
    have hS : (M.onGrid ht 1).asset i 0 =ᵐ[Q] fun _ ↦ (3 : ℝ) :=
      .of_forall fun ω ↦ by
        have h := Market.onGrid_asset_natCast M ht 1 i 0 ω
        rw [Nat.cast_zero] at h
        exact h.trans (hstart i ω)
    have hlast (ω : Fin 2) : (M.onGrid ht 1).asset i 1 ω = M.deflated i (t 1) ω := by
      simpa only [Nat.cast_one, min_self] using Market.onGrid_asset_natCast M ht 1 i 1 ω
    simpa only [Nat.cast_one, Market.deflator, Market.onGrid_numeraire, div_one, one_mul, hlast] using
      hQ.integral_deflator_mul_asset_of_ae_eq hN i hS le_rfl
  have hsum : (fun ω ↦ M.deflated 0 (t 1) ω + M.deflated 1 (t 1) ω) = fun _ ↦ (5 : ℝ) :=
    funext hend
  have htoteq : ∫ ω, (M.deflated 0 (t 1) ω + M.deflated 1 (t 1) ω) ∂Q = 6 := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, hprice, hprice]
    norm_num
  rw [hsum, integral_const, probReal_univ, one_smul] at htoteq
  norm_num at htoteq
