/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.StochasticIntegralVersion
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiltrationChange
public import MathFinLib.Probability.Brownian.Ito.Filtered.ContinuousModification
public import MathFinLib.Probability.Brownian.Ito.StochasticIntegralCharacterisation

/-!
# Stochastic Integral Identification

## Main results

* `lifted_modification_ae_eq_integrator`
* `lifted_modification_isStochasticIntegral`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
namespace MathFinLib.FilteredIto.CommonLift

open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise MathFinLib.StochasticIntegralCharacterisation
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- Lifting a natural-filtration kernel to the common filtration gives a continuous
version of the integrator used by the library's stochastic integral. -/
theorem lifted_modification_ae_eq_integrator (hB : IsFilteredPreBrownian B ℱ μ)
    (hpath : ∀ ω, Continuous (fun t ↦ B t ω)) (T t : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hB.measurable_eval))) :
    CommonContinuous.itoContinuousMod T B (lpLift (natural_le hB) T φ) (min t T)
      =ᵐ[μ] integrator T φ
        (hB.toIsPreBrownianReal.isFilteredPreBrownian hB.measurable_eval) t := by
  have h := CommonContinuous.itoContinuousMod_modification hB T hpath
    (lpLift (natural_le hB) T φ) (min_le_right t T)
  have e := process_commutes (natural_le hB) (hB.toIsPreBrownianReal.isFilteredPreBrownian
        hB.measurable_eval) hB T (min t T) φ
  exact h.trans (Filter.Eventually.of_forall fun ω ↦ congrArg (fun z : Lp ℝ 2 μ ↦ z ω) e)

/-- BrownianMotion's stochastic-integral predicate for the continuous common-filtration
version of a lifted kernel, on the library's natural-filtration domain. -/
theorem lifted_modification_isStochasticIntegral (hB : IsFilteredPreBrownian B ℱ μ)
    (hpath : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hB.measurable_eval))) :
    IsStochasticIntegral μ
      (fun t ↦ CommonContinuous.itoContinuousMod T B
        (lpLift (natural_le hB) T φ) (min t T))
      (natFiltration hB.measurable_eval)
      (sIntegral T φ (hB.toIsPreBrownianReal.isFilteredPreBrownian hB.measurable_eval))
      (domain T φ) :=
  isStochasticIntegral_of_modification
    (hB.toIsPreBrownianReal.isFilteredPreBrownian hB.measurable_eval)
    (fun t ↦ lifted_modification_ae_eq_integrator hB hpath T t φ)

end MathFinLib.FilteredIto.CommonLift
