/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.JointStochasticIntegral

/-!
# Joint Ito Formula

Itô's formula for a finite state driven by a Brownian family on a **general filtration** `ℱ`: the
drivers are an `IsBrownianFamily B ℱ μ` of `ℱ`-Brownian motions (`IsFilteredPreBrownian`), and the
stochastic integrals are the filtered ones, `CommonIntegral.sIntegral`. Nothing here is specific
to the natural filtration of any driver. The two-driver formula is the case `J = Fin 2`.

## Main results

* `ito_formula_stochasticIntegral`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

namespace MathFinLib.FilteredIto.CommonIto
open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
      MathFinLib.FilteredIto.CommonRiemann MathFinLib.FilteredIto.CommonCovariation
open scoped NNReal ENNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
local notation "leb" => MathFinLib.ItoIntegralL2.timeMeasure

/-- Itô's formula for a finite state driven by a Brownian family, written using the stochastic
integrals on the common filtration. Taking the coordinate type to be `Fin 2` gives the
two-dimensional state formula. -/
theorem ito_formula_stochasticIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {T : ℝ≥0} {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂) :
    ∀ᵐ ω ∂μ, f (fun i ↦ Y i T ω) = f (fun i ↦ y i ω)
      + ∫ s in Set.Ioc 0 T, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂leb
      + ∑ i, ∑ m, CommonIntegral.sIntegral T ℱ (hB.filtered m)
          (Function.curry ⇑(mulKernel T (goodProcess_pd hY.proc hf i).pred
            (goodProcess_pd hY.proc hf i).bdd (φ i m))) ω := by
  simpa only [CommonIntegral.sIntegral_curry] using ito_formula hB hBc hY hf

end MathFinLib.FilteredIto.CommonIto
