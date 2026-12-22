/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.EquivMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Affine changes of probability

A bounded mean-zero test `z` generates equivalent laws with density `1 + c z` when
`|c| ‖z‖∞ < 1`. The same change of law tests scalar claims and vector price increments.

## Main definitions

* `affineTilt` weights a measure by the nonnegative part of `1 + c z`.

## Main results

* `isEquivProbMeasure_affineTilt` proves equivalence and normalisation under the smallness
  and mean-zero hypotheses.
* `integrable_and_integral_affineTilt` computes the new expectation of a Banach-valued test.
* `affineTilt_add_neg` exhibits the starting measure as a midpoint.

## References

* [R. G. Douglas, *On extremal measures and subspace density*][Douglas1964]

## Tags

change of measure, density, equivalent probability, extremal measure, MSC 46E30
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathFinLib

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {z : Ω → ℝ} {C c : ℝ}

/-- The measure with density `max (1 + c * z) 0` relative to `Q`. -/
noncomputable def affineTilt (Q : Measure Ω) (z : Ω → ℝ) (c : ℝ) : Measure Ω :=
  Q.withDensity fun ω ↦ ENNReal.ofReal (1 + c * z ω)

/-- Every bound `C` on the direction admits a step small enough for the affine density to be
positive. -/
theorem exists_pos_abs_mul_lt_one (C : ℝ) : ∃ c : ℝ, 0 < c ∧ |c| * C < 1 := by
  have h : 0 < |C| + 1 := by positivity
  refine ⟨(|C| + 1)⁻¹, inv_pos.2 h, ?_⟩
  rw [abs_of_pos (inv_pos.2 h), inv_mul_lt_iff₀ h, mul_one]
  exact (le_abs_self C).trans_lt (lt_add_one _)

/-- A small affine change has positive density almost everywhere. -/
theorem ae_pos_affineDensity (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (hc : |c| * C < 1) :
    ∀ᵐ ω ∂Q, 0 < 1 + c * z ω := by
  filter_upwards [hb] with ω hω
  have h : |c * z ω| < 1 := by
    rw [abs_mul, ← Real.norm_eq_abs (z ω)]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans_lt hc
  linarith [(abs_lt.mp h).1]

/-- A centred, essentially bounded direction preserves equivalence and total mass. -/
theorem isEquivProbMeasure_affineTilt [IsProbabilityMeasure Q] (hm : Measurable z)
    (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (hc : |c| * C < 1) (hz : (∫ ω, z ω ∂Q) = 0) :
    IsEquivProbMeasure Q (affineTilt Q z c) := by
  have hp := ae_pos_affineDensity hb hc
  have hi : Integrable z Q := Integrable.of_bound hm.aestronglyMeasurable C hb
  have hw : Integrable (fun ω ↦ 1 + c * z ω) Q :=
    (integrable_const (μ := Q) (1 : ℝ)).add (hi.const_mul c)
  refine isEquivProbMeasure_withDensity_of_isProbabilityMeasure Q hw.aemeasurable hp ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw (hp.mono fun _ h ↦ h.le)]
  simp [integral_add (integrable_const (1 : ℝ)) (hi.const_mul c), integral_const_mul, hz]

/-- The expectation changes by the cross-moment of the test and the perturbation. -/
theorem integrable_and_integral_affineTilt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hm : Measurable z)
    (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (hc : |c| * C < 1) (f : Ω → E) (hf : Integrable f Q) :
    Integrable f (affineTilt Q z c) ∧
      (∫ ω, f ω ∂affineTilt Q z c) = (∫ ω, f ω ∂Q) + c • ∫ ω, z ω • f ω ∂Q := by
  have hw : Measurable (fun ω ↦ 1 + c * z ω) := measurable_const.add (measurable_const.mul hm)
  have hzi : Integrable (fun ω ↦ z ω • f ω) Q := hf.bdd_smul C hm.aestronglyMeasurable hb
  have h : (fun ω ↦ (ENNReal.ofReal (1 + c * z ω)).toReal • f ω) =ᵐ[Q]
      fun ω ↦ f ω + c • (z ω • f ω) := by
    filter_upwards [ae_pos_affineDensity hb hc] with ω hω
    rw [ENNReal.toReal_ofReal hω.le, add_smul, one_smul, mul_smul]
  unfold affineTilt
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun ω ↦ c • (z ω • f ω)) Q := hzi.smul c
  refine ⟨(hf.add hi).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_add hf hi, integral_smul]

/-- Opposite perturbations average to the starting measure. -/
theorem affineTilt_add_neg (hm : Measurable z)
    (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (hc : |c| * C < 1) :
    affineTilt Q z c + affineTilt Q z (-c) = (2 : ℝ≥0∞) • Q := by
  have hw : Measurable (fun ω ↦ ENNReal.ofReal (1 + c * z ω)) :=
    (measurable_const.add (measurable_const.mul hm)).ennreal_ofReal
  unfold affineTilt
  rw [← withDensity_add_left hw, ← withDensity_const]
  refine withDensity_congr_ae ?_
  filter_upwards [hb] with ω hω
  have he : |c * z ω| < 1 := by
    rw [abs_mul, ← Real.norm_eq_abs (z ω)]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans_lt hc
  obtain ⟨h₁, h₂⟩ := abs_lt.mp he
  simp only [Pi.add_apply, neg_mul]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    show 1 + c * z ω + (1 + -(c * z ω)) = 2 by ring]
  norm_num

end MathFinLib
