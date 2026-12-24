/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto

/-!
# Deterministic Itô integrands up to an observation time

The Itô integral at time `t` of a predictable process on a longer horizon `H` agrees with
the Wiener integral on `(0,t]` whenever the process agrees there with a deterministic kernel.
The integrand after `t` can be random.

## Main results

* `itoProcessCLM_eq_wiener_of_det` identifies the two random variables in `L²`.

## References

* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], §3.1-3.2

## Tags

Wiener integral, Itô process, deterministic kernel, MSC 60H05, MSC 60J65
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT ae_fst_mem_Ioc_trimMeasureT)
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open MathFinLib.FilteredIto.CommonHorizon (restrictKernel coeFn_restrictKernel trimMeasureT_mono
  itoIntegralCLMT_restrictKernel)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.WienerIntegralIto

open WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- If the integrand agrees with a deterministic kernel up to `t`, its Itô integral at `t`
is the Wiener integral of that kernel on the shorter horizon. -/
theorem itoProcessCLM_eq_wiener_of_det (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    {t H : ℝ≥0} (ht : t ≤ H) (g : Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hBm)))
    (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) (F : ℝ → ℝ)
    (hf : ⇑f =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] F)
    (hg : ∀ᵐ p ∂(trimMeasureT (μ := μ) H (natFiltration hBm)), p.1 ≤ t → g p = F p.1) :
    itoProcessCLM (hB.isFilteredPreBrownian hBm) H t g = wienerIntegralLp B hB t f := by
  have e : detEmbed (μ := μ) t hBm f = restrictKernel ht g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_detEmbed (μ := μ) t hBm hf, coeFn_restrictKernel ht g,
      hg.filter_mono (ae_mono (trimMeasureT_mono ht)),
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) t (natFiltration hBm)] with p h1 h2 h3 hp
    rw [h1, h2, h3 hp.2]
  rw [wienerIntegralLp_eq_itoIntegralCLMT hB t hBm]
  change _ = itoIntegralCLMT (hB.isFilteredPreBrownian hBm) t (detEmbed (μ := μ) t hBm f)
  rw [e]
  exact (itoIntegralCLMT_restrictKernel _ ht hBm g).symm

end MathFinLib.WienerIntegralIto
