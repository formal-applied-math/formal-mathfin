/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.DelbaenFatou
public import MathFinLib.Risk.ExpectedShortfall

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Expected shortfall in the Delbaen representation

The canonical densities of expected shortfall at level `α ∈ (0, 1)` are exactly the
nonnegative mean-one densities bounded by `(1 - α)⁻¹`. Domination against the indicator
of each measurable event forces this cap, via the Rockafellar–Uryasev bound at threshold
zero. In the other direction the existing dual bound applies directly. The optimizer
for an integrable loss gives an `L¹` density attaining the upper expectation for
each bounded loss. The converse of the Delbaen representation then yields the Fatou property.

## Main results

* `riskRepresentingDensities_expectedShortfall` identifies the density family.
* `isGreatest_expectedShortfall_riskRepresentingDensities` gives attainment of the
  upper expectation on bounded losses.
* `expectedShortfall_hasFatouProperty` proves the Fatou property.
* `tendsto_expectedShortfall_of_monotone` and
  `expectedShortfall_le_liminf_of_tendstoInMeasure` give continuity along increasing losses and
  lower semicontinuity under convergence in probability.

## References

* [F. Delbaen, *Coherent Risk Measures on General Probability Spaces*][Delbaen2002], Theorem 3.2.
* [*QRM Exercise Book*][QRMExerciseBook], Exercise 8.2(a), for the dual formula.
  The maximality of the capped density family is derived here.

## Tags

expected shortfall, coherent risk measure, density cap, Fatou property, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- In the Delbaen representation of expected shortfall, canonical stress densities
are precisely the unit-mass densities in the interval `[0, (1 - α)⁻¹]` almost everywhere. -/
theorem riskRepresentingDensities_expectedShortfall {α : ℝ} (hα : α ∈ Ioo 0 1) :
    riskRepresentingDensities (fun X : Lp ℝ ∞ P ↦ expectedShortfall X P α) =
      {z | 0 ≤ z ∧ (∫ ω, z ω ∂P) = 1 ∧ ∀ᵐ ω ∂P, z ω ≤ (1 - α)⁻¹} := by
  ext z
  constructor
  · rintro ⟨hz0, hz1, hz⟩
    refine ⟨hz0, hz1, ae_le_of_forall_setIntegral_le (L1.integrable_coeFn z)
      (integrable_const _) fun A hA _ ↦ ?_⟩
    let X := indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ)
    have hX : Integrable X P := (Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl
    have hXexp : (∫ ω, X ω ∂P) = P.real A :=
      (integral_congr_ae indicatorConstLp_coeFn).trans (integral_indicator_one hA)
    have hmax : (∫ ω, max (X ω - 0) 0 ∂P) = ∫ ω, X ω ∂P :=
      integral_congr_ae (((Lp.coeFn_nonneg X).mpr (KrepsYan.indicator_nonneg A hA)).mono
        fun ω hω ↦ by
          change 0 ≤ X ω at hω
          change max (X ω - 0) 0 = X ω
          rw [sub_zero, max_eq_left hω])
    calc
      (∫ ω in A, z ω ∂P) = Lp.integralPairing P X z := (KrepsYan.pair_indicator A hA z).symm
      _ ≤ expectedShortfall X P α := hz X
      _ ≤ rockafellarUryasev X P α 0 := expectedShortfall_le_rockafellarUryasev hX hα 0
      _ = ∫ ω in A, (1 - α)⁻¹ ∂P := by
        rw [rockafellarUryasev, hmax, hXexp, zero_add, setIntegral_const, smul_eq_mul, mul_comm]
  · rintro ⟨hz0, hz1, hzcap⟩
    refine ⟨hz0, hz1, fun X ↦ ?_⟩
    have hX : Integrable X P := (Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl
    simp_rw [Lp.integralPairing_apply, mul_comm (X _)]
    exact integral_mul_le_expectedShortfall hX hα (Lp.aestronglyMeasurable z)
      ((Lp.coeFn_nonneg z).mpr hz0) hzcap hz1

/-- The canonical density representation of expected shortfall attains its supremum. -/
theorem isGreatest_expectedShortfall_riskRepresentingDensities
    (X : Lp ℝ ∞ P) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IsGreatest ((fun z ↦ Lp.integralPairing P X z) ''
      riskRepresentingDensities (fun Y : Lp ℝ ∞ P ↦ expectedShortfall Y P α))
      (expectedShortfall X P α) := by
  have hX : Integrable X P := (Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl
  obtain ⟨D, hD, hD0, hDcap, hD1, heq⟩ := (isGreatest_integral_mul_expectedShortfall hX hα).1
  have hDi : Integrable D P :=
    (integrable_const ((1 - α)⁻¹)).mono' hD ((hD0.and hDcap).mono fun ω h ↦
      (Real.norm_of_nonneg h.1).trans_le h.2)
  let z := hDi.toL1 D
  have hz : z =ᵐ[P] D := hDi.coeFn_toL1
  refine ⟨⟨z, ?_, ?_⟩, ?_⟩
  · rw [riskRepresentingDensities_expectedShortfall hα]
    refine ⟨(Lp.coeFn_nonneg z).mp ?_, (integral_congr_ae hz).trans hD1, ?_⟩
    · filter_upwards [hz, hD0] with ω hω h0
      rw [hω]
      exact h0
    · filter_upwards [hz, hDcap] with ω hω hcap
      rw [hω]
      exact hcap
  · change Lp.integralPairing P X z = _
    rw [Lp.integralPairing_apply, heq]
    exact integral_congr_ae (hz.mono fun ω hω ↦ by
      change X ω * z ω = D ω * X ω
      rw [hω, mul_comm])
  · rintro _ ⟨z', hz', rfl⟩
    exact hz'.2.2 X

/-- Expected shortfall has the Fatou property on essentially bounded losses. -/
theorem expectedShortfall_hasFatouProperty {α : ℝ} (hα : α ∈ Ioo 0 1) :
    HasFatouProperty (fun X : Lp ℝ ∞ P ↦ expectedShortfall X P α) :=
  hasFatouProperty_of_isLUB_riskRepresentingDensities
    (fun X ↦ (isGreatest_expectedShortfall_riskRepresentingDensities X hα).isLUB)

private theorem expectedShortfall_monotone_bounded {α : ℝ} (hα : α ∈ Ioo 0 1) :
    Monotone (fun X : Lp ℝ ∞ P ↦ expectedShortfall X P α) :=
  (expectedShortfall_isCoherentRiskMeasure (P := P) hα).on_bounded_losses.mono

/-- Expected shortfall is continuous along bounded losses increasing to their limit, so the
capital of a loss is the limit of the capital of its truncations from below. -/
theorem tendsto_expectedShortfall_of_monotone {α : ℝ} (hα : α ∈ Ioo 0 1)
    {X : ℕ → Lp ℝ ∞ P} {Y : Lp ℝ ∞ P} (hX : Monotone X)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n ↦ expectedShortfall (X n) P α) atTop (𝓝 (expectedShortfall Y P α)) :=
  (expectedShortfall_hasFatouProperty hα).tendsto_of_monotone
    (expectedShortfall_monotone_bounded hα) hX ht

/-- Expected shortfall is lower semicontinuous along bounded losses converging in
probability. -/
theorem expectedShortfall_le_liminf_of_tendstoInMeasure {α : ℝ} (hα : α ∈ Ioo 0 1)
    {X : ℕ → Lp ℝ ∞ P} {Y : Lp ℝ ∞ P} (hb : ∃ C, ∀ n, ‖X n‖ ≤ C)
    (ht : TendstoInMeasure P (fun n ↦ (X n : Ω → ℝ)) atTop Y) :
    expectedShortfall Y P α ≤ liminf (fun n ↦ expectedShortfall (X n) P α) atTop :=
  (expectedShortfall_hasFatouProperty hα).le_liminf_of_tendstoInMeasure
    (expectedShortfall_monotone_bounded hα) hb ht

end MathFinLib
