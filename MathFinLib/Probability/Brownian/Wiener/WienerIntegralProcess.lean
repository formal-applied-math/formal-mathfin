/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralCrossHorizon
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
open MathFinLib.FilteredIto.CommonLocality (restrictAfterCLM coeFn_restrictAfterCLM)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.WienerIntegralIto

open ItoIntegralCLM ItoIntegralProcessGeneral WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- If the integrand agrees with a deterministic kernel up to `t`, its Itô integral at `t`
is the Wiener integral of that kernel on the shorter horizon. -/
theorem itoProcessCLM_eq_wiener_of_det (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    {t H : ℝ≥0} (ht : t ≤ H) (g : Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hBm)))
    (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) (F : ℝ → ℝ)
    (hf : ⇑f =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] F)
    (hg : ∀ᵐ p ∂(trimMeasureT (μ := μ) H (natFiltration hBm)), p.1 ≤ t → g p = F p.1) :
    itoProcessCLM hB H t hBm g = wienerIntegralLp B hB t f := by
  let u := fun p : ℝ≥0 × Ω ↦ if t < p.1 then (0 : ℝ) else F p.1
  have he : ⇑(detEmbed (μ := μ) t hBm f) =ᵐ[trimMeasureT (μ := μ) t (natFiltration hBm)] u := by
    filter_upwards [coeFn_detEmbed (μ := μ) t hBm hf,
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) t (natFiltration hBm)] with p hp hm
    exact hp.trans (ite_eq_right (not_lt.mpr hm.2)).symm
  have hd : ⇑(g - restrictAfterCLM H t hBm g)
      =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBm)] u := by
    filter_upwards [Lp.coeFn_sub g (restrictAfterCLM H t hBm g),
      coeFn_restrictAfterCLM H t hBm g, hg] with p hp hr h
    rw [hp, Pi.sub_apply, hr]
    by_cases hpt : t < p.1
    · simp [u, hpt]
    · simp [u, hpt, h (not_lt.mp hpt)]
  have h₁ := (Lp.memLp _).ae_eq he
  have h₂ := (Lp.memLp _).ae_eq hd
  have h := itoIntegralCLM_cross_horizon hB hBm ht (g := u)
    (fun p hp ↦ ite_eq_left hp) h₁ h₂
  have e₁ : h₁.toLp u = detEmbed (μ := μ) t hBm f := Lp.ext (h₁.coeFn_toLp.trans he.symm)
  have e₂ : h₂.toLp u = g - restrictAfterCLM H t hBm g := Lp.ext (h₂.coeFn_toLp.trans hd.symm)
  rw [e₁, e₂, map_sub, itoIntegralCLM_restrictAfterCLM hB H t ht hBm, sub_sub_cancel] at h
  rw [wienerIntegralLp_eq_itoIntegralCLM hB t hBm]
  exact h.symm

end MathFinLib.WienerIntegralIto
