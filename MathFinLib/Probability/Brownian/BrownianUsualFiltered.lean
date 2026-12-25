/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import BrownianMotion.Gaussian.BrownianMotion
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral

/-!
# A Brownian motion for the usual augmentation of its filtration

A filtered pre-Brownian motion with continuous paths stays one when its filtration is replaced by
the usual augmentation: add the null sets (`nullAugmentation`), then make the result right
continuous (`Filtration.rightCont`). The increment after a later time `u > s` is independent of
the augmented past at `u`, because adding null sets changes no probability
(`indep_sup_nullsAlg`). The past at `s` made right continuous is contained in each of these, and as
`u ↓ s` the increments `B t − B u` converge to `B t − B s` by path continuity, so independence
passes to the limit along `𝓝[>] s` (`indep_comap_of_tendsto`).

The probability space can be completed first: the motion and its filtration are the same, read on
the completed space.

## Main results

* `ProbabilityTheory.IsFilteredPreBrownian.completion`: a filtered pre-Brownian motion is one for
  the same filtration on the completed probability space.
* `ProbabilityTheory.IsFilteredPreBrownian.nullAugmentation_rightCont`: if `B` is a filtered
  pre-Brownian motion for `𝓕` under a probability `P` and every path is continuous, then `B` is a
  filtered pre-Brownian motion for `(nullAugmentation 𝓕 P).rightCont`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.7 (augmentation of the filtration)

## Tags

usual conditions, augmented filtration, right-continuous filtration, Brownian motion,
MSC 60G51, MSC 60J65
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- A filtered pre-Brownian motion is one for the same filtration on the completed probability
space. -/
theorem IsFilteredPreBrownian.completion (h : IsFilteredPreBrownian B 𝓕 P) :
    @IsFilteredPreBrownian Ω (MathFinLib.completedMeasurableSpace P) B
      (MathFinLib.completedAmbientFiltration P 𝓕) (MathFinLib.completedMeasure P) :=
  @IsFilteredPreBrownian.mk _ _ _ _ _ ⟨fun I ↦ MathFinLib.hasLaw_completion P (h.hasLaw I)⟩
    h.stronglyAdapted fun s t hst ↦ MathFinLib.indep_completion P (h.indep s t hst)

/-- **A continuous filtered pre-Brownian motion is one for the usual augmentation.** If `B` is a
filtered pre-Brownian motion for `𝓕` under a probability `P`, with every path continuous, then it is
one for the null-augmented, right-continuous filtration `(nullAugmentation 𝓕 P).rightCont`.

Each increment `B t − B u` after `u > s` is independent of the null-augmented past at `u`
(`MathFinLib.indep_sup_nullsAlg`), which contains the right-continuous past at `s`; the increments
converge to `B t − B s` as `u ↓ s` by path continuity, and independence passes to the limit
(`MathFinLib.indep_comap_of_tendsto`). -/
theorem IsFilteredPreBrownian.nullAugmentation_rightCont [IsProbabilityMeasure P]
    (h : IsFilteredPreBrownian B 𝓕 P) (hcont : ∀ ω, Continuous fun t ↦ B t ω) :
    IsFilteredPreBrownian B (MathFinLib.ItoLocalMartingale.nullAugmentation 𝓕 P).rightCont P := by
  have hm (t : ℝ≥0) : Measurable (B t) := ((h.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hle : 𝓕 ≤ (MathFinLib.ItoLocalMartingale.nullAugmentation 𝓕 P).rightCont :=
    le_trans le_sup_left (MathFinLib.ItoLocalMartingale.nullAugmentation 𝓕 P).le_rightCont
  refine { toIsPreBrownianReal := h.toIsPreBrownianReal
           stronglyAdapted := fun t ↦ (h.stronglyAdapted t).mono (hle t)
           indep := fun s t hst ↦ ?_ }
  rcases hst.eq_or_lt with rfl | hlt
  · rw [sub_self]
    exact indep_of_indep_of_le_left (indep_bot_left _)
      ((measurable_const : Measurable[⊥] (0 : Ω → ℝ)).comap_le)
  · refine MathFinLib.indep_comap_of_tendsto (m0 := mΩ) (l := 𝓝[>] s)
      (Y := fun u ω ↦ B t ω - B u ω)
      ((MathFinLib.ItoLocalMartingale.nullAugmentation 𝓕 P).rightCont.le s)
      (fun u ↦ (hm t).sub (hm u)) ((hm t).sub (hm s))
      (fun ω ↦ tendsto_const_nhds.sub (((hcont ω).tendsto s).mono_left nhdsWithin_le_nhds)) ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
    refine indep_of_indep_of_le_right
      (MathFinLib.indep_sup_nullsAlg (m0 := mΩ) (h.indep u t hu.2.le)) ?_
    rw [Filtration.rightCont_eq]
    exact iInf₂_le u hu.1

end ProbabilityTheory
