/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoTime

/-!
# The clock and the zero kernel in the filtered Itô stack

Elementary processes that a state of the filtered Itô stack carries besides its random
coordinates: the clock `t ↦ t` (a continuous, adapted, predictable process), the zero process,
and a predictable process with almost surely continuous paths seen as a `ContProcess`; with them
the continuous Itô integral of the zero kernel is zero. They were proved for the Heston state
(`CommonHestonIto`, `CommonYamada`) and are the same facts for every state with a clock, such as
the SDE solution of `FeynmanKacSDE`.

## Main results

* `measurable_time_predictable`: the clock is predictable.
* `contProcess_time`, `contProcess_zero`: the clock and the zero process are `ContProcess`es.
* `contProcess_comp`: a continuous function of a `ContProcess` is one.
* `contProcess_of_predictable`: a predictable process with continuous paths is a `ContProcess`.
* `itoContinuousMod_zero_kernel`: the continuous integral of the zero kernel is almost surely zero.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, predictable process, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto
namespace CommonClock

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonProcessGeneral MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonCovariation
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

lemma measurable_time_predictable :
    Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) := by
  have hfst : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ p.1) := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    refine measurable_of_Ioi fun x => ?_
    have h : (fun p : ℝ≥0 × Ω ↦ p.1) ⁻¹' Set.Ioi x = Set.Ioi x ×ˢ Set.univ := by
      ext p; simp
    rw [h]
    exact measurableSet_predictable_Ioi_prod (@MeasurableSet.univ Ω (ℱ x))
  exact measurable_coe_nnreal_real.comp hfst

lemma contProcess_time (T : ℝ≥0) : ContProcess ℱ μ T (fun t _ ↦ (t : ℝ)) :=
  ⟨fun _ => measurable_const, measurable_time_predictable,
    Eventually.of_forall fun _ => NNReal.continuous_coe.continuousOn⟩

lemma contProcess_zero (T : ℝ≥0) : ContProcess ℱ μ T (fun _ _ ↦ (0 : ℝ)) :=
  ⟨fun _ => measurable_const, measurable_const, Eventually.of_forall fun _ => continuousOn_const⟩


/-- A predictable process with a.s. continuous paths on `[0, T]` is a `ContProcess`. -/
lemma contProcess_of_predictable {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) : ContProcess ℱ μ T X :=
  ⟨fun t => (hX.stronglyAdapted t).measurable, hX.measurable, hc⟩

lemma itoContinuousMod_zero_kernel [IsProbabilityMeasure μ] (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun u : ℝ≥0 ↦ W u ω) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      itoContinuousMod T hW.measurable_eval (0 : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) t ω = 0 := by
  refine MathFinLib.FilteredIto.ae_forall_eq_of_continuousOn _ (Y := fun _ _ ↦ (0 : ℝ))
    (itoContinuousMod_continuousOn hW T hW.measurable_eval hWc _)
    (Eventually.of_forall fun _ => continuousOn_const) fun t ht => ?_
  filter_upwards [itoContinuousMod_modification hW T hW.measurable_eval hWc 0 ht,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω e1 e2
  rw [e1, map_zero, e2, Pi.zero_apply]

/-- A continuous function of a `ContProcess` is a `ContProcess`. -/
lemma contProcess_comp {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} (hX : ContProcess ℱ μ T X) {g : ℝ → ℝ}
    (hg : Continuous g) : ContProcess ℱ μ T (fun s ω ↦ g (X s ω)) where
  adapted t := hg.measurable.comp (hX.adapted t)
  pred := hg.measurable.comp hX.pred
  cont := by
    filter_upwards [hX.cont] with ω h
    exact hg.comp_continuousOn h

end CommonClock
end MathFinLib.FilteredIto
