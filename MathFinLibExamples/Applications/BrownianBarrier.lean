/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Brownian barrier and digital probabilities from martingale inputs

A continuous risk process may be specified by two local martingale conditions. Lévy's
characterization identifies its filtered Brownian law, and reflection gives its first-crossing
probability as a Gaussian tail. The result uses unit variance rate and a zero initial value.

For a predictable drift adjustment that satisfies Novikov's condition, Girsanov supplies the
filtered Brownian law under the tilted measure. A digital on a future increment, activated by an
event in the current filtration, then has a joint probability equal to the activation probability
times a Gaussian tail. The model supplies the physical Brownian motion and the drift adjustment. The
calculation concerns the drift-corrected process under the tilted measure.
-/

@[expose] public section

namespace MathFinLibExamples.BrownianBarrier

open MeasureTheory ProbabilityTheory Set
open MathFinLib
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure)
open MathFinLib.ItoIntegralCLM (itoIntegralCLM)
open MathFinLib.ItoIntegralProcessContinuousModification (driftContinuousMod)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- The probability of crossing `a` by time `t` given a unit variance rate specified through
the local martingales `M` and `M² - t`. -/
theorem barrierProbability_of_localMartingales [IsProbabilityMeasure P]
    (hMact : StronglyAdapted ℱ M) (hMcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hM0 : ∀ ω, M 0 ω = 0) (hM : IsLocalMartingale M ℱ P)
    (hM2 : IsLocalMartingale (fun t ω ↦ M t ω ^ 2 - (t : ℝ)) ℱ P)
    {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ r ≤ t, a ≤ M r ω} = 2 * ENNReal.ofReal (Phi (-a / Real.sqrt t)) := by
  have hFiltered := LevyCharacterization.isFilteredPreBrownian_of_localMartingale
    hMact hMcont hM0 hM hM2
  have hB : IsBrownianReal M P := ⟨hFiltered.toIsPreBrownianReal, ae_of_all _ hMcont⟩
  rw [hB.reflection_principle ha,
    (hB.hasLaw_eval t).measure_eq (p := fun x ↦ a ≤ x) measurableSet_Ici,
    show {x : ℝ | a ≤ x} = Ici a from rfl, gaussianReal_Ici_eq_ofReal_Phi ht.ne', zero_sub]

/-- Under the Girsanov measure, a digital on the drift-corrected increment from `s` to `t`
activated by an event in `ℱ_s` has a factorized Gaussian probability. -/
theorem digitalInPriorEvent_underGirsanov [IsProbabilityMeasure P]
    (hM : IsPreBrownianReal M P) (hMm : ∀ t, Measurable (M t))
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hMm) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := P) T (natFiltration hMm)))
    (hφ : φ =ᵐ[trimMeasureT (μ := P) T (natFiltration hMm)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤)
    {s t : ℝ≥0} (hst : s < t) {A : Set Ω} (hA : MeasurableSet[natFiltration hMm s] A)
    (a : ℝ) :
    let Q := P.withDensity fun ω ↦
      ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hM T hMm φ)) θ T ω)
    let W := fun u ω ↦ M u ω + driftContinuousMod T hMm φ u ω
    Q (A ∩ {ω | a ≤ W t ω - W s ω}) =
      Q A * ENNReal.ofReal (Phi (-a / Real.sqrt (t - s : ℝ≥0))) := by
  intro Q W
  have hW : IsFilteredPreBrownian W (natFiltration hMm) Q :=
    isFilteredPreBrownian_of_novikov hM hMm T hpred φ hφ hNov
  have hprod := (Indep_iff _ _ Q).mp (hW.indep s t hst.le).symm A
    {ω | a ≤ W t ω - W s ω} hA ⟨Ici a, measurableSet_Ici, rfl⟩
  have hNormal := (hasLaw_increment hW.toIsPreBrownianReal hst.le).measure_eq
    (p := fun x ↦ a ≤ x) measurableSet_Ici
  change Q (A ∩ _) = _
  rw [hprod, hNormal, show {x : ℝ | a ≤ x} = Ici a from rfl,
    gaussianReal_Ici_eq_ofReal_Phi (tsub_pos_of_lt hst).ne', zero_sub]

end MathFinLibExamples.BrownianBarrier
