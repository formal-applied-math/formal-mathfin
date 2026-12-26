/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib

/-!
# CDS grid bound compatibility

The annuity bound accepts the former product-rule hypothesis through an exact rewrite.
Rate-hazard cancellation and the empty zero-horizon grid retain their original domains.
-/

@[expose] public section

open MathFinLib MathFinLib.Contracts
open scoped NNReal

namespace MathFinLibTest.CreditGrid

private lemma abs_annuity_derivative (h : ℝ → ℝ) (r z : ℝ) :
    |(Real.exp (-(r * z)) * -(r * 1)) * survivalFromIntensity h z
      + Real.exp (-(r * z)) * (-DefaultDensity.defaultDensity h z)| =
        |r + h z| * Real.exp (-(r * z)) * survivalFromIntensity h z := by
  rw [show (Real.exp (-(r * z)) * -(r * 1)) * survivalFromIntensity h z
      + Real.exp (-(r * z)) * (-DefaultDensity.defaultDensity h z) =
        -(r + h z) * Real.exp (-(r * z)) * survivalFromIntensity h z by
          dsimp [DefaultDensity.defaultDensity]; ring]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
    abs_of_pos (survivalFromIntensity_pos h z)]

/-- Every caller satisfying the old hypothesis still obtains the same error bound. -/
theorem accepts_raw_annuity_derivative_bound {h : ℝ → ℝ} (hh : Continuous h)
    (r T δ K : ℝ) (hT : 0 ≤ T)
    {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T, |(Real.exp (-(r * z)) * -(r * 1)) * survivalFromIntensity h z
      + Real.exp (-(r * z)) * (-DefaultDensity.defaultDensity h z)| ≤ K) :
    |cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity h) t n
      - Cox.cdsAnnuity r h T| ≤ K * δ * T := by
  apply abs_cdsAnnuityGrid_sub_le hh r T δ K hT hgrid
  intro z hz
  simpa only [abs_annuity_derivative] using hb z hz

/-- Opposite rate and hazard give an exact grid annuity, including negative hazards. -/
example (r T δ : ℝ) (hT : 0 ≤ T) {t : ℕ → ℝ≥0} {n : ℕ}
    (hgrid : IsGridOfMesh t n T δ) :
    cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (survivalFromIntensity fun _ ↦ -r) t n
      = Cox.cdsAnnuity r (fun _ ↦ -r) T := by
  have hb := abs_cdsAnnuityGrid_sub_le (h := fun _ ↦ -r) continuous_const r T δ 0 hT hgrid
    (fun z _ ↦ by simp)
  simpa only [zero_mul, abs_nonpos_iff, sub_eq_zero] using hb

/-- An empty zero-horizon grid permits a negative mesh bound; no premise excludes it. -/
example (δ : ℝ) :
    |cdsAnnuityGrid (fun _ : ℝ≥0 ↦ (1 : ℝ)) (survivalFromIntensity fun _ ↦ 0) (fun _ ↦ 0) 0
      - Cox.cdsAnnuity 0 (fun _ ↦ 0) 0| ≤ 0 := by
  have hgrid : IsGridOfMesh (fun _ ↦ 0) 0 0 δ := by simp [IsGridOfMesh, monotone_const]
  simpa using abs_cdsAnnuityGrid_sub_le (h := fun _ ↦ 0) continuous_const 0 0 δ 0
    le_rfl hgrid (fun z _ ↦ by simp)

end MathFinLibTest.CreditGrid
