/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A one-state check of Delbaen's representation

On a one-state space the value of the loss is a coherent risk measure with the Fatou property, so
every hypothesis of `delbaen_representation` can be met. The representation then gives a
probability whose expected loss is above any strictly smaller capital level.
-/

@[expose] public section

namespace MathFinLibTest

open MathFinLib MeasureTheory Filter
open scoped ENNReal

private theorem evaluate {p : Unit → Prop} (h : ∀ᵐ u ∂(Measure.dirac ()), p u) : p () := by
  simpa only [ae_dirac_eq, eventually_pure] using h

/-- The certain loss on a one-state space is a coherent risk measure of bounded losses. -/
theorem certainLoss_isCoherent :
    IsCoherentOnBoundedLosses fun Y : Lp ℝ ∞ (Measure.dirac ()) ↦ Y () where
  mono _ _ h := evaluate ((Lp.coeFn_le _ _).mpr h)
  add_const Y m := (evaluate (Lp.coeFn_add Y (Lp.const ∞ _ m))).trans
    (congrArg (Y () + ·) (evaluate (Lp.coeFn_const ∞ (Measure.dirac ()) m)))
  const_mul Y c _ := evaluate (Lp.coeFn_smul c Y)
  add_le Y Z := (evaluate (Lp.coeFn_add Y Z)).le

/-- The representation supplies a law that beats every strictly smaller capital level. -/
theorem certainLoss_stress_exceeds (X : Lp ℝ ∞ (Measure.dirac ())) {b : ℝ} (hb : b < X ()) :
    ∃ Q : Measure Unit, IsProbabilityMeasure Q ∧ Q ≪ Measure.dirac () ∧
      b < ∫ u, X u ∂Q := by
  obtain ⟨S, hS, hrep⟩ := delbaen_representation certainLoss_isCoherent
    fun _ _ _ ht ↦ (evaluate ht).liminf_eq.ge
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hgt, _⟩ := (hrep X).exists_between hb
  exact ⟨Q, (hS Q hQ).1, (hS Q hQ).2, hgt⟩

end MathFinLibTest
