/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessGeneral

/-!
# Continuous modification of the general-integrand Itô process (the gate)

The first pathwise-regularity result for the **general** integrand: a continuous
modification of the `L²`-valued process `t ↦ itoProcessCLM T t φ` on a finite
horizon `[0,T]`. The pathwise limit `itoContinuousMod`, its continuity, and the maximal
estimate behind them live in `Filtered/CommonContinuous.lean`, for an arbitrary filtration; this
file identifies that limit with the natural-filtration Itô process `itoProcessCLM`, the CLM built
through the unbounded-horizon route (`ItoIntegralProcessGeneral`), and bundles the two as the gate.

## Main results

* `itoContinuousMod_modification`: for every `t ≤ T`, `itoContinuousMod φ t` agrees almost
  everywhere with `itoProcessCLM T t φ`.
* `exists_continuous_modification_itoProcess`: there is a process agreeing almost everywhere with
  `itoProcessCLM T t φ` at every `t ≤ T`, with almost surely continuous paths on `[0,T]`.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7

## Tags

continuous modification, Itô integral, stochastic integral, sample paths, MSC 60H05, MSC 60G44,
MSC 60G07
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT simpleAssemblyT)
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MathFinLib
open MathFinLib.FilteredIto.CommonContinuous (approxSeq itoContinuousMod
    itoContinuousMod_continuousOn
    itoContinuousMod_tendsto)
open MathFinLib.FilteredIto.CommonProcess (itoSimpleProcess itoSimpleProcessLp
    memLp_itoSimpleProcess)
namespace ItoIntegralProcessContinuousModification

open ItoIntegralL2 ItoIntegralCLM ItoIntegralProcessGeneral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

include hB

/-- **The modification (Task 7).** For every `t ≤ T`, the pathwise limit `itoContinuousMod φ t`
agrees almost everywhere with the `L²` process value `itoProcessCLM T t φ`. Two convergences to
compare: `Fₙ → itoContinuousMod` a.e. (pointwise, above) and `Fₙ → itoProcessCLM T t φ` in measure
(from the `L²` convergence
`itoSimpleProcessLp Vₙ t = itoProcessCLM T t (simpleAssemblyT Vₙ) → itoProcessCLM T t φ`, via
the bridge + CLM continuity). In-measure limits are a.e.-unique. -/
theorem itoContinuousMod_modification (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ itoContinuousMod T hBmeas φ t ω) =ᵐ[μ] itoProcessCLM hB T t hBmeas φ := by
  set V := (approxSeq T hBmeas φ).choose with hVdef
  have hV := (approxSeq T hBmeas φ).choose_spec
  set F : ℕ → Ω → ℝ := fun n ω ↦ itoSimpleProcess hBmeas (V n).val t ω
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) μ :=
    fun n ↦ (memLp_itoSimpleProcess (hB.isFilteredPreBrownian hBmeas) hBmeas (V n).val
        t).aestronglyMeasurable
  -- (a) F → itoContinuousMod a.e. ⟹ in measure
  have hmeasG : TendstoInMeasure μ F atTop (fun ω ↦ itoContinuousMod T hBmeas φ t ω) := by
    refine tendstoInMeasure_of_tendsto_ae hFmeas ?_
    filter_upwards [itoContinuousMod_tendsto (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont φ]
        with ω hω using hω t ht
  -- (b) F → ⇑(itoProcessCLM T t φ) in measure, from L² convergence
  have hsa : Tendsto (fun n ↦ simpleAssemblyT (μ := μ) T (natFiltration hBmeas) (V n)) atTop (𝓝 φ)
      := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) hV
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hLp : Tendsto
      (fun n ↦ itoSimpleProcessLp (hB.isFilteredPreBrownian hBmeas) hBmeas (V n).val t) atTop
      (𝓝 (itoProcessCLM hB T t hBmeas φ)) := by
    have hrw : (fun n ↦ itoSimpleProcessLp (hB.isFilteredPreBrownian hBmeas) hBmeas (V n).val t)
        = fun n ↦ itoProcessCLM hB T t hBmeas (simpleAssemblyT (μ := μ) T (natFiltration hBmeas)
            (V n)) :=
      funext fun n ↦ (itoProcessCLM_simpleAssemblyHorizon hB T t hBmeas (V n)).symm
    rw [hrw]
    exact ((itoProcessCLM hB T t hBmeas).continuous.tendsto φ).comp hsa
  have heLp : Tendsto (fun n ↦ eLpNorm (F n - ⇑(itoProcessCLM hB T t hBmeas φ)) 2 μ)
      atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F
      (fun n ↦ memLp_itoSimpleProcess (hB.isFilteredPreBrownian hBmeas) hBmeas (V n).val t)
      (⇑(itoProcessCLM hB T t hBmeas φ)) (Lp.memLp _)).mp ?_
    simp only [Lp.toLp_coeFn]
    exact hLp
  have hmeasH : TendstoInMeasure μ F atTop (⇑(itoProcessCLM hB T t hBmeas φ)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  exact tendstoInMeasure_ae_unique hmeasG hmeasH

/-- **The continuous modification of the general-integrand Itô process on `[0,T]`
exists (the gate).** There is a process `X : ℝ≥0 → Ω → ℝ` that (i) agrees almost
everywhere with the `L²` process value `itoProcessCLM T t φ` at every `t ≤ T` — a
**modification** — and (ii) has almost-surely continuous paths on `[0,T]`. This is
the first pathwise-regularity result for the general integrand, and the
localization gateway for the unbounded-coefficient Itô calculus. -/
theorem exists_continuous_modification_itoProcess (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ t, t ≤ T → X t =ᵐ[μ] itoProcessCLM hB T t hBmeas φ) ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :=
  ⟨itoContinuousMod T hBmeas φ,
    fun _ ht ↦ itoContinuousMod_modification hB T hBmeas hBcont φ ht,
    itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont φ⟩

end ItoIntegralProcessContinuousModification
end MathFinLib
