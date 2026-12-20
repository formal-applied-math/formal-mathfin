/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.AcceptanceSet
public import MathFinLib.Risk.Delbaen

/-!
# Delbaen's representation on a finite state space

The density family in the Delbaen representation corresponds to the
Artzner–Delbaen–Eber–Heath probability vectors through `qᵢ = P{i} zᵢ`. A vector assigning
nonpositive expected loss to every acceptable position has zero weight on null states
because their indicators have risk zero. The correspondence therefore needs no full-support
hypothesis.
Coherent risk measures on finite states also satisfy the Fatou premise of the general theorem.

## Main results

* `finite_coherentRisk_hasFatouProperty` verifies the Fatou property by continuity on the
  finite coordinate space, using only the coordinates on the support of the reference law.
* `image_riskRepresentingDensities_eq_representingSet` identifies precisely the finite
  scenario weights.
* `finite_riskDensity_expectations_eq` identifies the set of expected losses in the two
  formulations.

## References

* [P. Artzner et al., *Coherent measures of risk*][ArtznerDelbaenEberHeath1999]
* [F. Delbaen, *Coherent Risk Measures on General Probability Spaces*][Delbaen2002], Theorem 3.2.

## Tags

finite state, coherent risk measure, Fatou property, probability vectors, dual representation,
MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {P : Measure ι} [IsProbabilityMeasure P] {ρ : (ι → ℝ) → ℝ}

omit [Fintype ι] in
/-- A finite-state coherent risk measure satisfies the Fatou property on bounded losses.
Outside the support of the reference law the coordinates can be set to zero. -/
theorem finite_coherentRisk_hasFatouProperty [Finite ι] (hρ : IsCoherentRiskMeasure P ρ) :
    HasFatouProperty (fun X : Lp ℝ ∞ P ↦ ρ X) := by
  classical
  intro X Y _ hlim
  let onSupport (f : ι → ℝ) (i : ι) : ℝ := if P {i} = 0 then 0 else f i
  have hr (f : ι → ℝ) : ρ (onSupport f) = ρ f :=
    hρ.toIsConvexRiskMeasure.congr_ae .of_finite .of_finite
      (ae_iff_of_countable.mpr fun i hi ↦ ite_eq_right hi)
  have hcon : Tendsto (fun n ↦ onSupport (X n)) atTop (𝓝 (onSupport Y)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    by_cases hi : P {i} = 0
    · simp [onSupport, hi]
    · simpa [onSupport, hi] using (ae_iff_of_countable.mp hlim) i hi
  have ht := (hρ.continuous.tendsto (onSupport Y)).comp hcon
  have h : Tendsto (fun n ↦ ρ (X n)) atTop (𝓝 (ρ Y)) := by
    simpa [Function.comp_def, hr] using ht
  exact h.liminf_eq.ge

omit [Fintype ι] in
private theorem finite_memLp_top [Finite ι] (X : ι → ℝ) : MemLp X ∞ P := by
  let := Fintype.ofFinite ι
  exact MemLp.of_bound Integrable.of_finite.aestronglyMeasurable (∑ i, ‖X i‖)
    (.of_forall fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j)) (Finset.mem_univ i))

private theorem finite_pairing (X : Lp ℝ ∞ P) (z : Lp ℝ 1 P) :
    Lp.integralPairing P X z = ∑ i, (P.real {i} * z i) * X i := by
  rw [Lp.integralPairing_apply, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm (X i), mul_assoc]

/-- The Delbaen densities and the ADEH probability vectors correspond through their
masses at the individual states. Null states automatically receive zero mass. -/
theorem image_riskRepresentingDensities_eq_representingSet (hρ : IsCoherentRiskMeasure P ρ) :
    (fun z : Lp ℝ 1 P ↦ fun i ↦ P.real {i} * z i) ''
      riskRepresentingDensities (fun X : Lp ℝ ∞ P ↦ ρ X) = representingSet ρ := by
  classical
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i ↦ ?_, ?_, fun Y hY ↦ ?_⟩
    · by_cases hi : P {i} = 0
      · simp [measureReal_def, hi]
      · exact mul_nonneg measureReal_nonneg
          ((ae_iff_of_countable.mp ((Lp.coeFn_nonneg z).mpr hz.1)) i hi)
    · simpa only [integral_fintype (L1.integrable_coeFn z), smul_eq_mul] using hz.2.1
    · let X := (finite_memLp_top (P := P) Y).toLp Y
      have hXY : X =ᵐ[P] Y := (finite_memLp_top Y).coeFn_toLp
      have hvalue : Lp.integralPairing P X z = ∑ i, (P.real {i} * z i) * Y i := by
        rw [finite_pairing]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : P {i} = 0
        · simp [measureReal_def, hi]
        · rw [(ae_iff_of_countable.mp hXY) i hi]
      rw [← hvalue]
      exact (hz.2.2 X).trans
        ((hρ.toIsConvexRiskMeasure.congr_ae .of_finite .of_finite hXY).trans_le hY)
  · rintro hq
    have hnull (i : ι) (hi : P {i} = 0) : q i = 0 := by
      let Y : ι → ℝ := Pi.single i 1
      have hY : Y =ᵐ[P] 0 := ae_iff_of_countable.mpr fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
        simp [Y, hji]
      have h0 : ρ Y = 0 :=
        (hρ.toIsConvexRiskMeasure.congr_ae .of_finite .of_finite hY).trans hρ.rho_zero
      have hq0 := hq.2.2 Y h0.le
      exact (by simpa [Y, Pi.single_apply] using hq0 : q i ≤ 0).antisymm (hq.1 i)
    let D (i : ι) := q i / P.real {i}
    have hD : Integrable D P := .of_finite
    let z := hD.toL1 D
    have hz : z =ᵐ[P] D := hD.coeFn_toL1
    have hmass (i : ι) : P.real {i} * z i = q i := by
      by_cases hi : P {i} = 0
      · simp [measureReal_def, hi, hnull i hi]
      · rw [(ae_iff_of_countable.mp hz) i hi]
        change P.real {i} * (q i / P.real {i}) = q i
        rw [mul_comm, div_mul_cancel₀ _
          (fun h ↦ hi ((measureReal_eq_zero_iff (measure_ne_top P {i})).mp h))]
    refine ⟨z, ⟨?_, ?_, fun X ↦ ?_⟩, funext hmass⟩
    · exact (Lp.coeFn_nonneg z).mp <| hz.mono fun i hi ↦
        hi.symm ▸ div_nonneg (hq.1 i) measureReal_nonneg
    · simpa only [integral_fintype (L1.integrable_coeFn z), smul_eq_mul, hmass] using hq.2.1
    · have hX : ρ (fun i ↦ X i - ρ X) ≤ 0 := by
        rw [show (fun i ↦ X i - ρ X) = (fun i ↦ X i + -ρ X) by simp [sub_eq_add_neg],
          hρ.add_const .of_finite, add_neg_cancel]
      have ht := hq.2.2 _ hX
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2.1, one_mul] at ht
      rw [finite_pairing]
      simpa only [hmass] using sub_nonpos.mp ht

/-- The values in the Delbaen upper expectation are exactly the finite scenario
expectations of `coherentRisk_isLUB`. -/
theorem finite_riskDensity_expectations_eq (hρ : IsCoherentRiskMeasure P ρ) (X : Lp ℝ ∞ P) :
    (fun z ↦ Lp.integralPairing P X z) '' riskRepresentingDensities (fun Z : Lp ℝ ∞ P ↦ ρ Z) =
      (fun q ↦ ∑ i, q i * X i) '' representingSet ρ := by
  rw [← image_riskRepresentingDensities_eq_representingSet hρ, Set.image_image]
  exact Set.image_congr fun z _ ↦ finite_pairing X z

end MathFinLib
