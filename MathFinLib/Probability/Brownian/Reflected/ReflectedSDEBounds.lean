/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPathCLM
public import MathFinLib.Probability.Brownian.Ito.Filtered.SDEGlobal

/-!
# Running-maximum bounds for the drift and the Itô integral

A reflected equation is a Skorokhod map applied to `x₀ + ∫ G ds + ∫ H dB`, and the Skorokhod map is
Lipschitz only in the *running supremum*. A Picard estimate for it therefore needs the `L²` size of
the running supremum of each term over `[0, u]`, in terms of the band energy
`bandEnergy T u φ = ∫_{(0,u]×Ω} φ²` of the integrand:

* the drift, `E[sup_{t ≤ u} |∫₀ᵗ G ds|²] ≤ u · bandEnergy u G`, by Cauchy–Schwarz on the time
  integral (the supremum is dominated by the integral of `|G|` over `(0, u]`);
* the Itô integral, `E[sup_{t ≤ u} |(H ● B)_t|²] ≤ 4 · bandEnergy u H`, by Doob's inequality up to
  `u` (`CommonPathCLM.lintegral_iSup_itoContinuousMod_le`) and the Itô isometry on bands.

The two continuous modifications are also linear in the integrand up to indistinguishability, which
lets the estimates apply to differences of Picard iterates.

## Main results

* `MathFinLib.ReflectedSDE.lintegral_iSup_drift_sq_le`: the drift bound.
* `MathFinLib.ReflectedSDE.lintegral_iSup_ito_sq_le`: the Itô bound.
* `MathFinLib.ReflectedSDE.driftContinuousMod_sub_ae`,
  `MathFinLib.ReflectedSDE.itoContinuousMod_sub_ae`:
  linearity of the continuous modifications, for all times at once.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2 and §5.2

## Tags

Itô integral, drift, Doob maximal inequality, running supremum, Cauchy–Schwarz, MSC 60H05,
MSC 60H10
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT memLp_prod_of_lp)
noncomputable section
namespace MathFinLib.ReflectedSDE
open MathFinLib.ItoIntegralL2 (timeMeasure_Ioc timeMeasure natFiltration)
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFinLib.SDEExistence MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM
open MathFinLib.ItoIntegralProcessGeneral
open MathFinLib.ItoIntegralProcessContinuousModification
open MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonContinuous (itoContinuousMod itoContinuousMod_continuousOn)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

section Drift

variable (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))

/-- The band energy is the `ω`-integral of the time integrals of the squares of a representative:
`bandEnergy u φ = 𝔼 ∫_{(0,u]} φ(s, ·)² ds`. -/
theorem bandEnergy_eq_integral_slices {u : ℝ≥0} (hu : u ≤ T) :
    bandEnergy T u hBmeas φ = ∫ ω, ∫ s in Set.Ioc 0 u, (φ (s, ω)) ^ 2 ∂timeMeasure ∂μ := by
  have hφm : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable] (⇑φ) :=
    Lp.stronglyMeasurable φ
  have hprod := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp φ)
  have hint : Integrable (fun z => (φ z) ^ 2) ((timeMeasureT T).prod μ) := hprod.integrable_sq
  rw [bandEnergy_eq_slices T hBmeas hφm (Filter.EventuallyEq.refl _ _) hu]
  have hint' : Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) => (φ (s, ω)) ^ 2)
      ((timeMeasure.restrict (Set.Ioc 0 u)).prod μ) := by
    rw [← prod_restrict_band (μ := μ) T hu]
    exact hint.restrict
  exact integral_integral_swap hint'

/-- The `ω`-slice integrals `ω ↦ ∫_{(0,u]} φ(s, ω)² ds` are integrable. -/
theorem integrable_integral_sq_slice {u : ℝ≥0} (hu : u ≤ T) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 u, (φ (s, ω)) ^ 2 ∂timeMeasure) μ := by
  have hprod := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp φ)
  have hint : Integrable (fun z => (φ z) ^ 2) ((timeMeasureT T).prod μ) := hprod.integrable_sq
  have hint'' : Integrable (fun z : ℝ≥0 × Ω => (φ z) ^ 2)
      ((timeMeasure.restrict (Set.Ioc 0 u)).prod μ) := by
    rw [← prod_restrict_band (μ := μ) T hu]
    exact hint.restrict
  exact Integrable.integral_prod_right hint''

/-- **Pathwise Cauchy–Schwarz for the drift.** Almost surely, for every `t ≤ u`, the continuous
modification of the drift of `φ` satisfies `(∫₀ᵗ φ ds)² ≤ u ∫₀ᵘ φ² ds`. -/
theorem driftContinuousMod_sq_le_ae {u : ℝ≥0} (hu : u ≤ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ u, (driftContinuousMod T hBmeas φ t ω) ^ 2
      ≤ (u : ℝ) * ∫ s in Set.Ioc 0 u, (φ (s, ω)) ^ 2 ∂timeMeasure := by
  have hφm : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable] (⇑φ) :=
    Lp.stronglyMeasurable φ
  have hprod := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp φ)
  have hint : Integrable (fun z => (φ z) ^ 2) ((timeMeasureT T).prod μ) := hprod.integrable_sq
  have hslice : ∀ᵐ ω ∂μ, Integrable (fun s => (φ (s, ω)) ^ 2) (timeMeasureT T) :=
    hint.prod_left_ae
  have hmeas_slice : ∀ ω, StronglyMeasurable (fun s => φ (s, ω)) := fun ω =>
    (hφm.mono (natFiltration hBmeas).predictable_le_prod).comp_measurable
      measurable_prodMk_right
  filter_upwards [driftContinuousMod_eq_setIntegral_all T hBmeas φ, hslice] with ω hω hsl t ht
  rw [hω t (ht.trans hu)]
  have hmem : ∀ v : ℝ≥0, v ≤ T → MemLp (fun s => φ (s, ω)) 2
      (timeMeasure.restrict (Set.Ioc 0 v)) := by
    intro v hv
    rw [memLp_two_iff_integrable_sq (hmeas_slice ω).aestronglyMeasurable,
      ← timeMeasureT_restrict_Ioc T hv]
    exact hsl.restrict
  letI : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hCS := MathFinLib.sq_integral_le_measureReal_mul (hmem t (ht.trans hu))
  rw [Measure.restrict_apply_univ, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact t.coe_nonneg),
    NNReal.coe_zero, sub_zero] at hCS
  refine hCS.trans ?_
  have hsq : ∫ s in Set.Ioc 0 t, (φ (s, ω)) ^ 2 ∂timeMeasure
      ≤ ∫ s in Set.Ioc 0 u, (φ (s, ω)) ^ 2 ∂timeMeasure := by
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun x hx ↦ Set.Ioc_subset_Ioc_right ht hx)
    have := hsl.restrict (s := Set.Ioc 0 u)
    rwa [timeMeasureT_restrict_Ioc T hu] at this
  have hu0 : (0 : ℝ) ≤ u := u.coe_nonneg
  have hI0 : 0 ≤ ∫ s in Set.Ioc 0 t, (φ (s, ω)) ^ 2 ∂timeMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  calc (t : ℝ) * ∫ s in Set.Ioc 0 t, (φ (s, ω)) ^ 2 ∂timeMeasure
      ≤ (u : ℝ) * ∫ s in Set.Ioc 0 t, (φ (s, ω)) ^ 2 ∂timeMeasure :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hI0
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hu0

/-- **The running maximum of the drift in `L²`.** For `u ≤ T`,
`E[sup_{t ≤ u} |∫₀ᵗ φ ds|²] ≤ u · bandEnergy u φ`. -/
theorem lintegral_iSup_drift_sq_le {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, (⨆ t ≤ u, ‖driftContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ) ∂μ
      ≤ ENNReal.ofReal ((u : ℝ) * bandEnergy T u hBmeas φ) := by
  set I : Ω → ℝ := fun ω ↦ ∫ s in Set.Ioc 0 u, (φ (s, ω)) ^ 2 ∂timeMeasure with hI
  have hI0 : ∀ ω, 0 ≤ I ω := fun ω ↦ integral_nonneg fun _ => sq_nonneg _
  have hIint : Integrable I μ := integrable_integral_sq_slice T hBmeas φ hu
  calc ∫⁻ ω, (⨆ t ≤ u, ‖driftContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal ((u : ℝ) * I ω) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [driftContinuousMod_sq_le_ae T hBmeas φ hu] with ω hω
        have hsup : (⨆ t ≤ u, ‖driftContinuousMod T hBmeas φ t ω‖ₑ)
            ≤ ENNReal.ofReal (Real.sqrt ((u : ℝ) * I ω)) := by
          refine iSup₂_le fun t ht ↦ ?_
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt (hω t ht))
        calc (⨆ t ≤ u, ‖driftContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ)
            ≤ (ENNReal.ofReal (Real.sqrt ((u : ℝ) * I ω))) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow hsup (by norm_num)
          _ = ENNReal.ofReal ((Real.sqrt ((u : ℝ) * I ω)) ^ (2 : ℝ)) :=
              ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)
          _ = ENNReal.ofReal ((u : ℝ) * I ω) := by
              rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg u.coe_nonneg (hI0 ω))]
    _ = ENNReal.ofReal (∫ ω, (u : ℝ) * I ω ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hIint.const_mul _)
          (ae_of_all _ fun ω ↦ mul_nonneg u.coe_nonneg (hI0 ω))]
    _ = ENNReal.ofReal ((u : ℝ) * bandEnergy T u hBmeas φ) := by
        rw [integral_const_mul, bandEnergy_eq_integral_slices T hBmeas φ hu]

/-- The continuous modification of the drift is linear in the integrand, at all times at once
almost surely: both sides are the time integral of the integrand. -/
theorem driftContinuousMod_sub_ae (ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, driftContinuousMod T hBmeas (φ - ψ) t ω
      = driftContinuousMod T hBmeas φ t ω - driftContinuousMod T hBmeas ψ t ω := by
  have slice : ∀ g : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      ∀ᵐ ω ∂μ, ∀ t ≤ T, IntegrableOn (fun s ↦ g (s, ω)) (Set.Ioc 0 t) timeMeasure := by
    intro g
    have hg_prod : MemLp (⇑g) 2 ((timeMeasureT T).prod μ) :=
      memLp_prod_of_lp T (natFiltration hBmeas) g
    filter_upwards [hg_prod.aestronglyMeasurable.prodMk_right,
      hg_prod.integrable_sq.prod_left_ae] with ω h1 h2 t ht
    have hm : MemLp (fun s ↦ g (s, ω)) 2 (timeMeasureT T) :=
      (memLp_two_iff_integrable_sq h1).mpr h2
    have := (hm.integrable one_le_two).restrict (s := Set.Ioc 0 t)
    rwa [timeMeasureT_restrict_Ioc T ht] at this
  have hsub : ⇑(φ - ψ) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry fun s ω ↦ φ (s, ω) - ψ (s, ω) := by
    filter_upwards [Lp.coeFn_sub φ ψ] with z hz
    exact hz
  filter_upwards [driftContinuousMod_ae_eq_integral T hBmeas hsub,
    driftContinuousMod_eq_setIntegral_all T hBmeas φ,
    driftContinuousMod_eq_setIntegral_all T hBmeas ψ,
    slice φ, slice ψ] with ω h1 h2 h3 i1 i2 t ht
  rw [h1 t ht, h2 t ht, h3 t ht]
  exact integral_sub (i1 t ht) (i2 t ht)

end Drift

section Ito

variable (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)

include hB hBcont

/-- **The running maximum of the Itô integral in `L²`.** For `u ≤ T`,
`E[sup_{t ≤ u} |(φ ● B)_t|²] ≤ 4 · bandEnergy u φ`: Doob's inequality up to `u` and the Itô isometry
on the band `(0, u]`. -/
theorem lintegral_iSup_ito_sq_le (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, (⨆ t ≤ u, ‖itoContinuousMod T hBmeas φ t ω‖ₑ) ^ (2 : ℝ) ∂μ
      ≤ 4 * ENNReal.ofReal (bandEnergy T u hBmeas φ) := by
  refine (CommonPathCLM.lintegral_iSup_itoContinuousMod_le (hB.isFilteredPreBrownian hBmeas) hBmeas
    hBcont T φ hu).trans (le_of_eq ?_)
  congr 1
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  exact congrArg ENNReal.ofReal
    (CommonProcessGeneral.itoProcessCLM_norm_sq (hB.isFilteredPreBrownian hBmeas) hu hBmeas φ)

/-- The continuous modification of the Itô integral is linear in the integrand, at all times at
once almost surely. -/
theorem itoContinuousMod_sub_ae (φ ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, itoContinuousMod T hBmeas (φ - ψ) t ω
      = itoContinuousMod T hBmeas φ t ω - itoContinuousMod T hBmeas ψ t ω := by
  refine ae_forall_eq_of_continuousOn T (itoContinuousMod_continuousOn
    (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont (φ - ψ))
    ((itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont φ).and
      (itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont ψ)
      |>.mono fun ω ⟨h1, h2⟩ ↦ h1.sub h2)
    fun t ht ↦ ?_
  have hf := hB.isFilteredPreBrownian hBmeas
  filter_upwards [CommonContinuous.itoContinuousMod_modification hf T hBmeas hBcont (φ - ψ) ht,
    CommonContinuous.itoContinuousMod_modification hf T hBmeas hBcont φ ht,
    CommonContinuous.itoContinuousMod_modification hf T hBmeas hBcont ψ ht,
    Lp.coeFn_sub (CommonProcessGeneral.itoProcessCLM hf T t hBmeas φ)
      (CommonProcessGeneral.itoProcessCLM hf T t hBmeas ψ)] with ω h1 h2 h3 h4
  have h5 := congrArg (fun f : Lp ℝ 2 μ ↦ f ω)
    (map_sub (CommonProcessGeneral.itoProcessCLM hf T t hBmeas) φ ψ)
  exact h1.trans (h5.trans ((h4.trans (congrArg₂ (· - ·) h2 h3).symm)))

end Ito

end MathFinLib.ReflectedSDE
