/-
Copyright (c) 2026 Raphael Coelho, Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralL2Dense

/-!
# Common Integral

The terminal predictable `L²` Itô integral on a supplied filtration is the
full-horizon integral applied to the kernel extended by zero off `(0,T]`. This
identification supplies the finite-horizon isometry and the integral of each
simple process.

## Provenance

Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
Common-filtration extension for Heston, 2026-10-18.

## Main definitions

* `bandExtend`
* `itoAssemblyT`
* `itoIntegralCLMT`

## Main results

* `itoIntegralCLMT_apply`
* `norm_itoAssemblyT`
* `itoIntegralCLMT_simpleAssembly`
* `itoIntegralCLMT_norm`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIntegral
open MeasureTheory ProbabilityTheory Filter
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_singleton)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.FilteredIto.CommonL2 (memLp_uncurry_trim simpleAssembly)
open scoped NNReal ENNReal InnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- The predictable trim gives no mass to the time origin `{0} × Ω`. -/
lemma ae_fst_ne_zero_trim (ℱ : Filtration ℝ≥0 mΩ) :
    ∀ᵐ z ∂((timeMeasure.prod μ).trim ℱ.predictable_le_prod), z.1 ≠ 0 := by
  rw [Filter.eventually_iff, mem_ae_iff,
    show {z : ℝ≥0 × Ω | z.1 ≠ 0}ᶜ = {(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω) from by ext z; simp]
  exact trim_singleton_zero_prod_eq_zero (timeMeasure_singleton 0) ℱ
      MeasurableSet.univ

/-- Restricting to the band `(0,T] × Ω` commutes with taking indicators: a.e.-equality in
the `[0,T]` trim lifts to a.e.-equality of the band indicators in the `[0,∞)` trim. -/
lemma indicator_band_ae_eq (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    {f g : ℝ≥0 × Ω → ℝ} (h : f =ᵐ[trimMeasureT (μ := μ) T ℱ] g) :
    (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)).indicator f
      =ᵐ[(timeMeasure.prod μ).trim ℱ.predictable_le_prod]
        (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)).indicator g := by
  rw [trimMeasureT_eq_restrict] at h
  filter_upwards [(ae_restrict_iff'
    (MeasureTheory.measurableSet_predictable_Ioc_prod
      (𝓕 := ℱ) 0 T MeasurableSet.univ)).1 h] with z hz
  by_cases hzs : z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)
  · rw [Set.indicator_of_mem hzs, Set.indicator_of_mem hzs, hz hzs]
  · rw [Set.indicator_of_notMem hzs, Set.indicator_of_notMem hzs]

lemma memLp_indicator_band (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    MemLp ((Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)).indicator φ) 2
      ((timeMeasure.prod μ).trim ℱ.predictable_le_prod) :=
  (memLp_indicator_iff_restrict (MeasureTheory.measurableSet_predictable_Ioc_prod
      (𝓕 := ℱ) 0 T MeasurableSet.univ).nullMeasurableSet).2
    (by rw [← trimMeasureT_eq_restrict]; exact Lp.memLp φ)

/-- Extension by zero of a `[0,T]` integrand to the `[0,∞)` predictable `L²` as a
linear isometry. -/
noncomputable def bandExtend (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →ₗᵢ[ℝ]
      Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ.predictable_le_prod) where
  toFun φ := (memLp_indicator_band T ℱ φ).toLp
    ((Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)).indicator φ)
  map_add' φ ψ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_indicator_band T ℱ (φ + ψ)),
      Lp.coeFn_add ((memLp_indicator_band T ℱ φ).toLp _)
        ((memLp_indicator_band T ℱ ψ).toLp _),
      MemLp.coeFn_toLp (memLp_indicator_band T ℱ φ),
      MemLp.coeFn_toLp (memLp_indicator_band T ℱ ψ),
      indicator_band_ae_eq T ℱ (Lp.coeFn_add φ ψ)] with z h1 h2 h3 h4 h5
    simp only [h1, h2, h3, h4, h5, Pi.add_apply, Set.indicator_add']
  map_smul' c φ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_indicator_band T ℱ (c • φ)),
      Lp.coeFn_smul c ((memLp_indicator_band T ℱ φ).toLp _),
      MemLp.coeFn_toLp (memLp_indicator_band T ℱ φ),
      indicator_band_ae_eq T ℱ (Lp.coeFn_smul c φ)] with z h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply, RingHom.id_apply]
    by_cases hz : z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Pi.smul_apply]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, smul_zero]
  norm_map' φ := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict
      (MeasureTheory.measurableSet_predictable_Ioc_prod
        (𝓕 := ℱ) 0 T MeasurableSet.univ).nullMeasurableSet,
      ← trimMeasureT_eq_restrict]

lemma bandExtend_coeFn (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ⇑(bandExtend T ℱ φ) =ᵐ[(timeMeasure.prod μ).trim
        ℱ.predictable_le_prod]
      (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)).indicator ⇑φ :=
  MemLp.coeFn_toLp (memLp_indicator_band T ℱ φ)

/-- A class carried by `(0,T] × Ω`, extended by zero, is the same function read in the
`[0,∞)` trim. -/
lemma bandExtend_toLp_ae_eq (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {g : ℝ≥0 × Ω → ℝ}
    (hg0 : ∀ z : ℝ≥0 × Ω, T < z.1 → g z = 0)
    (hgm : MemLp g 2 (trimMeasureT (μ := μ) T ℱ)) :
    ⇑(bandExtend T ℱ (hgm.toLp g)) =ᵐ[(timeMeasure.prod μ).trim
        ℱ.predictable_le_prod] g := by
  filter_upwards [bandExtend_coeFn T ℱ (hgm.toLp g),
    indicator_band_ae_eq T ℱ hgm.coeFn_toLp, ae_fst_ne_zero_trim ℱ] with z h1 h2 h0
  rw [h1, h2]
  by_cases hz : z.1 ≤ T
  · exact Set.indicator_of_mem (show z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) from
    ⟨⟨pos_iff_ne_zero.2 h0, hz⟩, Set.mem_univ _⟩) _
  · rw [Set.indicator_of_notMem (show z ∉ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) from fun h ↦ hz h.1.2),
      hg0 z (not_le.1 hz)]

/-- On a `T`-bounded simple process, extension by zero turns the `[0,T]` embedding into the
`[0,∞)` one. -/
lemma bandExtend_simpleAssembly (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (V : TBoundedSP T ℱ) :
    bandExtend T ℱ (simpleAssemblyT (μ := μ) T ℱ V) =
      simpleAssembly hBmeas V.val := by
  refine Lp.ext ((bandExtend_toLp_ae_eq T ℱ (fun z hz ↦ uncurry_eq_zero_of_lt V hz z.2)
    (memLp_uncurry_trimMeasureT (μ := μ) T ℱ V.val)).trans
    (memLp_uncurry_trim hBmeas V.val).coeFn_toLp.symm)

/-- Linear map taking a horizon-bounded simple integrand to its terminal integral. -/
def itoAssemblyT (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) :
    TBoundedSP T ℱ →ₗ[ℝ] Lp ℝ 2 μ :=
  (CommonL2.itoAssembly hB hB.measurable_eval).comp (TBoundedSP T ℱ).subtype

theorem norm_itoAssemblyT (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) (V : TBoundedSP T ℱ) :
    ‖itoAssemblyT hB T V‖ = ‖simpleAssemblyT (μ := μ) T ℱ V‖ := by
  change ‖CommonL2.itoAssembly hB hB.measurable_eval V.val‖ = _
  rw [CommonL2.assembly_isometry, ← bandExtend_simpleAssembly T hB.measurable_eval V,
    LinearIsometry.norm_map]

/-- The terminal Itô integral on `(0,T]`, evaluated after extension by zero. -/
def itoIntegralCLMT (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →L[ℝ] Lp ℝ 2 μ :=
  (itoIntegralL2 hB).comp (bandExtend T ℱ).toContinuousLinearMap

/-- The `[0,T]` terminal integral is the full-horizon integral of the zero-extended kernel. -/
theorem itoIntegralCLMT_apply (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoIntegralCLMT hB T f = itoIntegralL2 hB (bandExtend T ℱ f) := rfl

theorem itoIntegralCLMT_simpleAssembly (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    (V : TBoundedSP T ℱ) :
    itoIntegralCLMT hB T (simpleAssemblyT (μ := μ) T ℱ V) =
      CommonL2.itoSimpleLp hB hB.measurable_eval V.val := by
  rw [itoIntegralCLMT_apply, bandExtend_simpleAssembly T hB.measurable_eval,
    itoIntegralL2_simpleAssembly]

theorem itoIntegralCLMT_norm (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ‖itoIntegralCLMT hB T f‖ = ‖f‖ := by
  rw [itoIntegralCLMT_apply, itoIntegralL2_norm, LinearIsometry.norm_map]

end MathFinLib.FilteredIto.CommonIntegral
