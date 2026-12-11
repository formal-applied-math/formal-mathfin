/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.ItoIntegralCLM
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessL2Inf
public import MathFin.Probability.Brownian.Ito.Filtered.CommonL2
public import MathFin.Probability.Brownian.Ito.Filtered.CommonProcess
public import MathFin.Probability.Brownian.Ito.Filtered.CommonProcessMartingale
public import MathFin.Probability.Brownian.Ito.Filtered.CommonProcessGeneral

/-! # The general-integrand Itô integral as an L² martingale on `[0,T]` (B1b)

B1a built the simple-integrand Itô integral `t ↦ (V●B)_t` as a continuous L²
martingale. This file extends it to a **general** predictable integrand
`φ ∈ Lp ℝ 2 (trimMeasureT T)` (= Degenne's `L2Predictable` on `[0,T]`): the process
`t ↦ (φ●B)_t := ∫₀ᵗ φ dB` is an L² martingale (a.e.-adapted; no path continuity is claimed
here), with the Itô contraction `‖(φ●B)_t‖ ≤ ‖φ‖` and the terminal Itô isometry
`‖(φ●B)_T‖ = ‖φ‖`. The explicit time-indexed isometry
`E[(φ●B)_t²] = ∫₀ᵗ E[φ_s²] ds` is proved in the companion module
`ItoIntegralProcessIsometry` (`itoProcessCLM_norm_sq`), by density-transferring the
band-restricted simple-process isometry against a band-truncation CLM.

The process is the filtered `CommonProcessGeneral.itoProcessCLM` at the natural filtration (an
abbreviation), i.e. the `𝓕_t`-conditional-expectation projection (`condExpL2`) of the terminal
integral `itoIntegralCLM`; its martingale property, adaptedness and the contraction
`‖(φ●B)_t‖ ≤ ‖φ‖` are the filtered ones, restated here for the natural filtration. It is also the
infinite-horizon process `itoProcessL2Inf` (`ItoIntegralProcessL2Inf`) composed with `bandExtend`
(`itoProcessCLM_apply`).

## Main definitions

* `itoProcessCLM`: the Itô integral process `(φ●B)_t = ∫₀ᵗ φ dB` on `[0,T]`, the filtered
  process at `natFiltration`; the `𝓕_t` conditional-expectation projection (`condExpL2`) of the
  terminal integral `itoIntegralCLM`.

## Main results

* `itoProcessCLM_simpleAssemblyHorizon` — the bridge back to B1a.
* `itoProcessCLM_zero_time` — the process starts at `0`.
* `itoProcessCLM_eq_condExpL2` — **the key identity**: `(φ●B)_t` is the
  `𝓕_t`-projection of the terminal integral.
* `itoProcessCLM_apply` — it is the infinite-horizon process of the integrand extended by zero.
* `itoProcessCLM_aeStronglyMeasurable`, `itoIntegralProcessGen_isMartingale` — its two
  corollaries: a.e.-adaptedness and the martingale property.
* `itoProcess`, `itoProcess_isMartingale` — an adapted representative at each time, and the
  bundled `Martingale` (Mathlib's sense) it forms.
* `itoProcessCLM_norm_le` — the contraction `‖(φ●B)_t‖ ≤ ‖φ‖`.
* `itoProcessCLM_terminal_eq`, `itoProcessCLM_norm_terminal` — at the horizon the process is
  the terminal integral, so the contraction is the Itô isometry.
* `integral_itoIntegralCLM` — the terminal integral is centered.
* `itoIntegralProcessGen_l2_continuous` — `t ↦ (φ●B)_t` is `L²`-continuous.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7

## Tags

Itô integral process, L² martingale, Itô isometry, stochastic integral, predictable integrand,
conditional expectation, MSC 60H05, MSC 60G44
-/

@[expose] public section

open MathFin.ItoIntegralL2 (natFiltration)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT TBoundedSP simpleAssemblyT)
namespace MathFin
namespace ItoIntegralProcessGeneral

open MeasureTheory ProbabilityTheory
open ItoIntegralL2 ItoIntegralCLM ItoIntegralProcessL2Infinite
open MathFin.FilteredIto.CommonProcess (itoSimpleProcessLp)
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

include hB

/-- **The Itô integral process on `[0,T]` for the natural filtration**: the filtered
`CommonProcessGeneral.itoProcessCLM` at `natFiltration hBmeas` (an abbreviation). It is the
`𝓕_t`-conditional-expectation projection (`condExpL2`) of the terminal integral `itoIntegralCLM`
(`itoProcessCLM_eq_condExpL2`) and the band restriction `itoProcessL2Inf t ∘ bandExtend T` of the
infinite-horizon process (`itoProcessCLM_apply`). -/
noncomputable abbrev itoProcessCLM (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u)) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) →L[ℝ] Lp ℝ 2 μ :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM (hB.isFilteredPreBrownian hBmeas) T t hBmeas

/-- **The key identity.** The general Itô integral at time `t` is the
conditional-expectation projection of its terminal value `∫₀ᵀ φ dB` onto `𝓕_t`:
`(φ●B)_t = condExpL2 𝓕_t (itoIntegralCLM T φ)`. Adaptedness and the martingale
property are corollaries. -/
theorem itoProcessCLM_eq_condExpL2 (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    itoProcessCLM hB T t hBmeas φ
      = (condExpL2 ℝ ℝ ((natFiltration hBmeas).le t)
          (itoIntegralCLM hB T hBmeas φ) : Lp ℝ 2 μ) :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM_eq_condExpL2 (hB.isFilteredPreBrownian hBmeas)
    T t hBmeas φ

/-- The `[0,T]` process is the infinite-horizon process of the integrand extended by zero. -/
theorem itoProcessCLM_apply (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    itoProcessCLM hB T t hBmeas φ = itoProcessL2Inf hB t hBmeas (bandExtend T hBmeas φ) := by
  rw [itoProcessCLM_eq_condExpL2, itoIntegralCLM_apply]
  rfl

/-- **The bridge to B1a.** On the embedding of a `T`-bounded simple process, the general CLM
reproduces B1a's t-process `(V●B)_t`. -/
theorem itoProcessCLM_simpleAssemblyHorizon (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (V : TBoundedSP T (natFiltration hBmeas)) :
    itoProcessCLM hB T t hBmeas (simpleAssemblyT (μ := μ) T (natFiltration hBmeas) V)
      = itoSimpleProcessLp (hB.isFilteredPreBrownian hBmeas) hBmeas V.val t :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM_simpleAssemblyT (hB.isFilteredPreBrownian hBmeas)
    T t hBmeas V

/-- **The Itô integral process starts at zero.** -/
@[simp] theorem itoProcessCLM_zero_time (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    itoProcessCLM hB T 0 hBmeas φ = 0 :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM_zero_time (hB.isFilteredPreBrownian hBmeas)
    T hBmeas φ

/-- **a.e.-adaptedness.** `(φ●B)_t` is a.e. `𝓕_t`-measurable: it is the `condExpL2`
projection onto the `𝓕_t`-measurable subspace. -/
theorem itoProcessCLM_aeStronglyMeasurable (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    AEStronglyMeasurable[natFiltration hBmeas t]
      (itoProcessCLM hB T t hBmeas φ : Ω → ℝ) μ :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM_aeStronglyMeasurable
    (hB.isFilteredPreBrownian hBmeas) T t hBmeas φ

/-- **The general Itô integral is an L² martingale (B1b).** For `i ≤ j`,
`μ[(φ●B)_j | 𝓕_i] =ᵐ (φ●B)_i`: the conditional-expectation tower for `∫₀ᵀ φ dB`. -/
theorem itoIntegralProcessGen_isMartingale (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {i j : ℝ≥0} (hij : i ≤ j) :
    μ[(itoProcessCLM hB T j hBmeas φ : Ω → ℝ) | natFiltration hBmeas i]
      =ᵐ[μ] (itoProcessCLM hB T i hBmeas φ : Ω → ℝ) :=
  FilteredIto.CommonProcessGeneral.itoIntegralProcessGen_isMartingale
    (hB.isFilteredPreBrownian hBmeas) T hBmeas φ hij

/-- **The Itô integral process as an adapted process** (natural filtration): at each time an
`𝓕ᴮ_t`-strongly measurable representative of `itoProcessCLM t φ`, the object that
`itoProcess_isMartingale` bundles as a `Martingale`. -/
noncomputable abbrev itoProcess (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (t : ℝ≥0) : Ω → ℝ :=
  FilteredIto.CommonProcessGeneral.itoProcess (hB.isFilteredPreBrownian hBmeas) T hBmeas φ t

/-- `itoProcess` represents the `L²` class `itoProcessCLM` at every time. -/
theorem itoProcess_ae_eq (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) (t : ℝ≥0) :
    itoProcess hB T hBmeas φ t =ᵐ[μ] (itoProcessCLM hB T t hBmeas φ : Ω → ℝ) :=
  FilteredIto.CommonProcessGeneral.itoProcess_ae_eq (hB.isFilteredPreBrownian hBmeas) T hBmeas φ t

/-- **The general Itô integral is a `Martingale`** for the natural Brownian filtration, in
Mathlib's bundled sense (strongly adapted, `μ[M_j | 𝓕_i] = M_i`), for every predictable `L²`
integrand `φ` on `[0,T]`, at all times `t ∈ ℝ≥0`. It is the object a "the gains process is a
martingale" statement is made on: `Pricing.MarketCompleteness` feeds it to
`pricesGainsAtZero_of_gains_martingale`. -/
theorem itoProcess_isMartingale (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    Martingale (itoProcess hB T hBmeas φ) (natFiltration hBmeas) μ :=
  FilteredIto.CommonProcessGeneral.itoProcess_martingale (hB.isFilteredPreBrownian hBmeas)
    T hBmeas φ

/-- **The Itô-isometry contraction.** `‖(φ●B)_t‖ ≤ ‖φ‖`. -/
theorem itoProcessCLM_norm_le (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ‖itoProcessCLM hB T t hBmeas φ‖ ≤ ‖φ‖ :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM_norm_le (hB.isFilteredPreBrownian hBmeas)
    T t hBmeas φ

/-- **At the terminal time the process is the terminal integral.** `(φ●B)_T = itoIntegralCLM φ`
as `Lp` elements. -/
theorem itoProcessCLM_terminal_eq (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    itoProcessCLM hB T T hBmeas φ = itoIntegralCLM hB T hBmeas φ :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM_terminal_eq (hB.isFilteredPreBrownian hBmeas)
    T hBmeas φ

/-- **Terminal Itô isometry.** At the horizon `‖(φ●B)_T‖ = ‖φ‖` exactly. -/
theorem itoProcessCLM_norm_terminal (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ‖itoProcessCLM hB T T hBmeas φ‖ = ‖φ‖ :=
  FilteredIto.CommonProcessGeneral.itoProcessCLM_norm_terminal (hB.isFilteredPreBrownian hBmeas)
    T hBmeas φ

/-- **The Itô integral is centered**, `𝔼[∫₀ᵀ φ dB] = 0`. -/
theorem integral_itoIntegralCLM (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ∫ ω, itoIntegralCLM hB T hBmeas φ ω ∂μ = 0 :=
  FilteredIto.CommonProcessGeneral.integral_itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas)
    T hBmeas φ

/-- **L²-continuity.** `t ↦ (φ●B)_t` is continuous into `Lp ℝ 2 μ`. -/
theorem itoIntegralProcessGen_l2_continuous (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    Continuous (fun t ↦ itoProcessCLM hB T t hBmeas φ) :=
  FilteredIto.CommonProcessGeneral.itoIntegralProcessGen_l2_continuous
    (hB.isFilteredPreBrownian hBmeas) T hBmeas φ

omit hB [IsProbabilityMeasure μ] in
/-- **A `timeMeasure` integral over `(0, T]` is an interval integral over `[0, T]`.** For every
`g : ℝ≥0 → ℝ`, `∫ s in Ioc 0 T, g s ∂timeMeasure = ∫ x in 0..T, g x.toNNReal`. Since
`timeMeasure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume`, this is a change of variables along the
coercion (`MeasurableEmbedding.restrict_comap`, `.map_comap`, `.integral_map`) followed by
`intervalIntegral.integral_of_le`, so it needs no measurability or integrability hypothesis. -/
theorem timeMeasure_Ioc_eq_interval {g : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, g s ∂timeMeasure = ∫ x in (0)..(T : ℝ), g (Real.toNNReal x) := by
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 T = Set.Ioc 0 (T : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨mod_cast hy1, mod_cast hy2⟩
    · rintro ⟨hx1, hx2⟩
      have hy : (Real.toNNReal x : ℝ) = x := Real.coe_toNNReal x hx1.le
      exact ⟨Real.toNNReal x, ⟨Real.toNNReal_pos.2 hx1, NNReal.coe_le_coe.1 (hy.trans_le hx2)⟩, hy⟩
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure.restrict (Set.Ioc 0 T))
      = volume.restrict (((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 T) := by
    rw [timeMeasure, MeasurableEmbedding.restrict_comap measurableEmbedding_nnrealCoe,
      MeasurableEmbedding.map_comap measurableEmbedding_nnrealCoe,
      Measure.restrict_restrict measurableEmbedding_nnrealCoe.measurableSet_range,
      Set.inter_eq_right.2 (Set.image_subset_range _ _)]
  calc ∫ s in Set.Ioc 0 T, g s ∂timeMeasure
      = ∫ x, g (Real.toNNReal x) ∂(timeMeasure.restrict (Set.Ioc 0 T)) :=
        integral_congr_ae (.of_forall fun x ↦ by simp only [Real.toNNReal_coe])
    _ = ∫ y, g (Real.toNNReal y) ∂(Measure.map ((↑) : ℝ≥0 → ℝ)
          (timeMeasure.restrict (Set.Ioc 0 T))) :=
        (measurableEmbedding_nnrealCoe.integral_map fun y : ℝ ↦ g (Real.toNNReal y)).symm
    _ = ∫ x in Set.Ioc 0 (T : ℝ), g (Real.toNNReal x) := by rw [hmap, himg]
    _ = ∫ x in (0)..(T : ℝ), g (Real.toNNReal x) :=
        (intervalIntegral.integral_of_le (NNReal.coe_nonneg T)).symm

end ItoIntegralProcessGeneral
end MathFin
