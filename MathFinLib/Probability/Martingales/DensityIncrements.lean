/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Martingale increments under a change of probability

Freezing a process at the terminal date avoids assumptions about later
dates. For two common martingale probabilities, each square-integrable
increment up to maturity has zero pairing with the centered conditional
density of the second probability under the first.

## Main results

* `MeasureTheory.Martingale.setIntegral_mul_increment_of_density` gives the
  pairing on every event known at the earlier date.

## Tags

martingale, change of measure, conditional density, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} [LinearOrder ι] {m : MeasurableSpace Ω} {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} {T : ι}

/-- Two martingale laws with a square-integrable density ratio give the
same mean on any elementary increment. Equivalently, the centered conditional
density is orthogonal to that increment. The initial value can be unbounded.
Only the increment needs to be square-integrable. -/
theorem Martingale.setIntegral_mul_increment_of_density
    (hX : Martingale X 𝓕 μ)
    (D : Lp ℝ 2 μ) (hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω)
    (hQD : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω))
    (hQ : Martingale (fun t ↦ X (min t T)) 𝓕 Q)
    {Z : Ω → ℝ} (hφ : Z =ᵐ[μ] fun ω ↦ (μ[D | 𝓕 T]) ω - 1)
    {s u : ι} (hsu : s ≤ u) (huT : u ≤ T) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A)
    (hg2 : MemLp (fun ω ↦ X u ω - X s ω) 2 μ) :
    ∫ ω in A, Z ω * (X u ω - X s ω) ∂μ = 0 := by
  set F : Ω → ℝ := μ[D | 𝓕 T]
  have hD1 : Integrable D μ := (Lp.memLp D).integrable one_le_two
  have hsT : s ≤ T := hsu.trans huT
  have hAm : MeasurableSet A := 𝓕.le s A hA
  have hAT : MeasurableSet[𝓕 T] A := 𝓕.mono hsT _ hA
  have hgint : Integrable (fun ω ↦ X u ω - X s ω) μ := hg2.integrable one_le_two
  -- `∫_A g dμ = 0`
  have hμg : ∫ ω in A, (X u ω - X s ω) ∂μ = 0 := by
    rw [integral_sub (hX.integrable u).integrableOn (hX.integrable s).integrableOn,
      hX.setIntegral_eq hsu hA, sub_self]
  -- `∫_A g dQ = 0`
  have hQg : ∫ ω in A, (X u ω - X s ω) ∂Q = 0 := by
    have h := hQ.setIntegral_eq hsu hA
    simp only [min_eq_left hsT, min_eq_left huT] at h
    have hiu : Integrable (X u) Q := by simpa [min_eq_left huT] using hQ.integrable u
    have his : Integrable (X s) Q := by simpa [min_eq_left hsT] using hQ.integrable s
    rw [integral_sub hiu.integrableOn his.integrableOn, h, sub_self]
  -- `∫_A g dQ = ∫_A g D dμ`
  have hQg' : ∫ ω in A, (X u ω - X s ω) ∂Q = ∫ ω in A, (X u ω - X s ω) * D ω ∂μ := by
    rw [hQD, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (Lp.memLp D).aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hAm]
    exact setIntegral_congr_ae hAm (hD0.mono fun ω h _ ↦ by
      rw [ENNReal.toReal_ofReal h, smul_eq_mul, mul_comm])
  -- `∫_A D g dμ = ∫_A F g dμ`: pull the `𝓕_T`-measurable `1_A g` out of `μ[· | 𝓕_T]`
  have hFg : ∫ ω in A, (X u ω - X s ω) * D ω ∂μ = ∫ ω in A, F ω * (X u ω - X s ω) ∂μ := by
    set h : Ω → ℝ := A.indicator fun ω ↦ X u ω - X s ω with hh
    have hhsm : StronglyMeasurable[𝓕 T] h :=
      (((hX.stronglyAdapted u).mono (𝓕.mono huT)).sub
        ((hX.stronglyAdapted s).mono (𝓕.mono hsT))).indicator hAT
    have hhD : Integrable (h * ⇑D) μ :=
      (hg2.indicator hAm.nullMeasurableSet).integrable_mul (Lp.memLp D)
    calc ∫ ω in A, (X u ω - X s ω) * D ω ∂μ = ∫ ω, (h * ⇑D) ω ∂μ := by
          rw [← integral_indicator hAm]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          by_cases hω : ω ∈ A <;> simp [hh, Set.indicator, hω]
      _ = ∫ ω, (μ[h * ⇑D | 𝓕 T]) ω ∂μ :=
          (integral_condExp (𝓕.le T)).symm
      _ = ∫ ω, (h * F) ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hhsm hhD hD1)
      _ = ∫ ω in A, F ω * (X u ω - X s ω) ∂μ := by
          rw [← integral_indicator hAm]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          by_cases hω : ω ∈ A <;> simp [hh, Set.indicator, hω, mul_comm]
  have hFgint : Integrable (fun ω ↦ F ω * (X u ω - X s ω)) μ :=
    ((Lp.memLp D).condExp one_le_two).integrable_mul hg2
  calc ∫ ω in A, Z ω * (X u ω - X s ω) ∂μ
      = ∫ ω in A, (F ω * (X u ω - X s ω) - (X u ω - X s ω)) ∂μ :=
        setIntegral_congr_ae hAm (hφ.mono fun ω h _ ↦ by rw [h]; ring)
    _ = 0 := by
        rw [integral_sub hFgint.integrableOn hgint.integrableOn, ← hFg, ← hQg', hQg, hμg, sub_zero]

end MeasureTheory
