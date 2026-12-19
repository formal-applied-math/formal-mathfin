/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Probability.Martingales.ChangeOfMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional expectation under a density change

## Main results

* `condExp_mul_density_ae_eq`: Bayes' product identity for conditional expectations under a
  measure given by a real density.
* `condExp_pos_of_ae_pos`: an integrable almost surely positive function has almost surely
  positive conditional expectation on a sub-sigma-algebra.

## Tags

conditional expectation, density, change of measure, MSC 28A25
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Bayes' formula in product form. The density is represented by a real
nonnegative function Z with P = Q.withDensity (ofReal Z). -/
theorem condExp_mul_density_ae_eq (hm : m ≤ m₀) {Z Y : Ω → ℝ}
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z Q)
    (hP : P = Q.withDensity (fun ω => ENNReal.ofReal (Z ω)))
    (hY : Integrable Y P) :
    Q[(fun ω => Z ω * Y ω) | m] =ᵐ[Q]
      fun ω => (Q[Z | m]) ω * (P[Y | m]) ω := by
  have transport (f : Ω → ℝ) (hf : Integrable f P) :
      Integrable (fun ω => f ω * Z ω) Q := by
    rw [hP] at hf
    have hh := (integrable_withDensity_iff_integrable_smul₀'
      hZ.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
    have he : (fun ω => (ENNReal.ofReal (Z ω)).toReal • f ω) = (fun ω => f ω * Z ω) := by
      funext ω
      rw [ENNReal.toReal_ofReal (hZ0 ω), smul_eq_mul, mul_comm]
    exact he ▸ hh
  have hYi := transport Y hY
  have hCi := transport (P[Y | m]) integrable_condExp
  have heq : Q[(fun ω => (P[Y | m]) ω * Z ω) | m] =ᵐ[Q]
      Q[(fun ω => Y ω * Z ω) | m] := by
    have hset : ∀ A : Set Ω, MeasurableSet[m] A →
        ∫ ω in A, (P[Y | m]) ω * Z ω ∂Q =
          ∫ ω in A, Y ω * Z ω ∂Q := by
      intro A hA
      rw [← setIntegral_withDensity_ofReal hZ.aestronglyMeasurable hZ0 _ (hm A hA),
        ← setIntegral_withDensity_ofReal hZ.aestronglyMeasurable hZ0 _ (hm A hA),
        ← hP, setIntegral_condExp hm hY hA]
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hYi
    · intro A _ _
      exact integrable_condExp.integrableOn
    · intro A hA _
      rw [setIntegral_condExp hm hCi hA, hset A hA]
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  have hp := condExp_mul_of_stronglyMeasurable_left
    (m := m) (μ := Q) (f := P[Y | m]) (g := Z)
    stronglyMeasurable_condExp hCi hZi
  have hh := heq.symm.trans hp
  have he : (fun ω => Y ω * Z ω) = (fun ω => Z ω * Y ω) :=
    funext fun ω => mul_comm _ _
  rw [he] at hh
  filter_upwards [hh] with ω hω
  exact hω.trans (mul_comm _ _)

/-- A strictly positive density has strictly positive conditional expectation. -/
theorem condExp_pos_of_ae_pos (hm : m ≤ m₀)
    {Z : Ω → ℝ} (hZi : Integrable Z Q) (hZpos : ∀ᵐ ω ∂Q, 0 < Z ω) :
    ∀ᵐ ω ∂Q, 0 < (Q[Z | m]) ω := by
  let A : Set Ω := {ω | (Q[Z | m]) ω = 0}
  have hA : MeasurableSet[m] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hAm : MeasurableSet A := hm A hA
  have hzero : ∫ ω in A, Z ω ∂Q = 0 := by
    rw [← setIntegral_condExp hm hZi hA]
    calc
      _ = ∫ _ω in A, (0 : ℝ) ∂Q := by
        apply integral_congr_ae
        exact (ae_restrict_mem hAm).mono fun ω hω => hω
      _ = 0 := by simp
  have hz : Z =ᵐ[Q.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_of_ae hZpos).mono fun _ hz => hz.le) hZi.integrableOn).mp hzero
  have hnot : ∀ᵐ ω ∂Q.restrict A, False :=
    (hz.and (ae_restrict_of_ae hZpos)).mono fun ω ⟨he, hp⟩ => (ne_of_gt hp he).elim
  have hnot' := (ae_restrict_iff' hAm).mp hnot
  filter_upwards [hnot', condExp_nonneg (hZpos.mono fun _ hz => hz.le)] with ω hn hp
  exact lt_of_le_of_ne hp (Ne.symm (fun he => hn he))

end MathFinLib
