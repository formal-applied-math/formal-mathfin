/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.Filtered.LipschitzSDE
public import MathFin.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFin.Probability.Brownian.Ito.Filtered.CommonPredictableProcess

/-!
# Arbitrary-horizon Lipschitz SDE solutions

The library's arbitrary-horizon Picard theorem supplies a fixed point in predictable
L². This file realizes that equivalence class as a predictable process with almost surely
continuous paths satisfying the stochastic integral equation simultaneously for all times
up to the horizon. The construction uses the band energy of MathFin.SDEExistence.

Like `LipschitzSDE`, this file works on the **natural filtration** `natFiltration hBmeas` of the
Brownian motion `B` (`IsPreBrownianReal`), not on an arbitrary filtration for which `B` is a
filtered Brownian motion.

## Main results

* `fixedPoint_pathwise_decomposition`
* `exists_lipschitz_sde_solution`
* `exists_continuous_lipschitz_sde`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
set_option linter.unusedSectionVars false

noncomputable section
namespace MathFin.FilteredIto
open MathFin.ItoIntegralL2 (timeMeasure_Ioc timeMeasure)
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.SDEExistence MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.FilteredIto.CommonContinuous (itoContinuousMod itoContinuousMod_continuousOn
    itoContinuousMod_isStronglyPredictable)

/-! ### Time integrals over `(0,t]` -/

/-- Integrals against `timeMeasure` over `(0,t]` are ordinary interval integrals on `ℝ`. -/
theorem setIntegral_timeMeasure_Ioc_eq (g : ℝ → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, g (s : ℝ) ∂timeMeasure = ∫ x in (0 : ℝ)..(t : ℝ), g x := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have he := measurableEmbedding_nnrealCoe
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
  rw [← hpre, ← he.setIntegral_map, timeMeasure, he.map_comap,
    Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := by
    rintro x ⟨hx, -⟩
    exact ⟨⟨x, hx.le⟩, rfl⟩
  rw [Set.inter_eq_left.mpr hsub]

/-! ### Band energy on the predictable `L²` space -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- `(0,t] × Ω` is predictable. -/
theorem measurableSet_band_pred (hBmeas : ∀ u, Measurable (B u)) (t : ℝ≥0) :
    MeasurableSet[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (Set.Ioc 0 t ×ˢ (Set.univ : Set Ω)) :=
  MeasureTheory.measurableSet_predictable_Ioc_prod (𝓕 := natFiltration hBmeas) 0 t
    MeasurableSet.univ

section BandEnergyOperators
variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)

/-- Restricting the horizon measure to a sub-band. -/
theorem timeMeasureT_restrict_Ioc {t : ℝ≥0} (htT : t ≤ T) :
    (timeMeasureT T).restrict (Set.Ioc 0 t) = timeMeasure.restrict (Set.Ioc 0 t) := by
  rw [timeMeasureT, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right htT)]

/-- Band energy of a predictable representative, computed slice by slice. -/
theorem bandEnergy_eq_slices {Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable] f)
    (hZf : ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] f) {t : ℝ≥0} (htT : t ≤ T) :
    bandEnergy T t hBmeas Z = ∫ s in Set.Ioc 0 t, ∫ ω, (f (s, ω)) ^ 2 ∂μ ∂timeMeasure := by
  have hmem : MemLp f 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) := (Lp.memLp Z).ae_eq hZf
  have hrep : Z = hmem.toLp f := Lp.ext (hZf.trans hmem.coeFn_toLp.symm)
  rw [hrep]
  exact bandEnergy_toLp T hBmeas (g := fun t ω ↦ f (t, ω)) hf hmem htT

/-- Slice Cauchy–Schwarz for the drift. -/
theorem integral_driftSlice_sq_le
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) {s : ℝ≥0} (hsT : s ≤ T) :
    ∫ ω, (driftContinuousMod T hBmeas φ s ω) ^ 2 ∂μ ≤ (T : ℝ) * bandEnergy T s hBmeas φ := by
  have hφm : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable] (⇑φ) :=
    Lp.stronglyMeasurable φ
  have hprod := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp φ)
  have hint : Integrable (fun z => (φ z) ^ 2) ((timeMeasureT T).prod μ) := hprod.integrable_sq
  -- slices are square integrable for a.e. ω
  have hslice : ∀ᵐ ω ∂μ, Integrable (fun u => (φ (u, ω)) ^ 2) (timeMeasureT T) :=
    hint.prod_left_ae
  have hmeas_slice : ∀ ω, StronglyMeasurable (fun u => φ (u, ω)) := fun ω =>
    (hφm.mono (natFiltration hBmeas).predictable_le_prod).comp_measurable
      measurable_prodMk_right
  -- the pathwise bound
  have hpt : ∀ᵐ ω ∂μ, (driftContinuousMod T hBmeas φ s ω) ^ 2
      ≤ (T : ℝ) * ∫ u in Set.Ioc 0 s, (φ (u, ω)) ^ 2 ∂timeMeasure := by
    filter_upwards [driftContinuousMod_eq_setIntegral T hBmeas φ hsT, hslice] with ω hω hsl
    rw [hω]
    have hmemω : MemLp (fun u => φ (u, ω)) 2 (timeMeasure.restrict (Set.Ioc 0 s)) := by
      rw [memLp_two_iff_integrable_sq (hmeas_slice ω).aestronglyMeasurable]
      rw [← timeMeasureT_restrict_Ioc T hsT]
      exact hsl.restrict
    letI : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc 0 s)) :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hCS := MathFin.sq_integral_le_measureReal_mul hmemω
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact s.coe_nonneg),
      NNReal.coe_zero, sub_zero] at hCS
    refine hCS.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT)
      (integral_nonneg fun _ => sq_nonneg _))
  -- integrate the bound in ω
  have hswap : bandEnergy T s hBmeas φ = ∫ ω, ∫ u in Set.Ioc 0 s, (φ (u, ω)) ^ 2 ∂timeMeasure ∂μ
        := by
    rw [bandEnergy_eq_slices T hBmeas hφm (Filter.EventuallyEq.refl _ _) hsT]
    have hint' : Integrable (Function.uncurry fun (u : ℝ≥0) (ω : Ω) => (φ (u, ω)) ^ 2)
        ((timeMeasure.restrict (Set.Ioc 0 s)).prod μ) := by
      rw [← prod_restrict_band (μ := μ) T hsT]
      exact hint.restrict
    exact integral_integral_swap hint'
  rw [hswap, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ?_ hpt
  refine Integrable.const_mul ?_ _
  have hint'' : Integrable (fun z : ℝ≥0 × Ω => (φ z) ^ 2)
      ((timeMeasure.restrict (Set.Ioc 0 s)).prod μ) := by
    rw [← prod_restrict_band (μ := μ) T hsT]
    exact hint.restrict
  exact Integrable.integral_prod_right hint''

end BandEnergyOperators

section GlobalPicard
variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (η_E : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))

/-- Pathwise decomposition of an arbitrary Picard fixed point. -/
theorem fixedPoint_pathwise_decomposition {Z : Lp ℝ 2 (trimMeasureT (μ := μ) T
    (natFiltration hBmeas))}
    (hfix : picardMap hB T hBmeas hBcont hb hσ η_E Z = Z) :
    ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      fun z => ⇑η_E z
        + Function.uncurry (driftContinuousMod T hBmeas (lipComp T hBmeas b Lb hb Z)) z
        + Function.uncurry (itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ Z)) z := by
  have hX : Z = η_E + driftProcessAssembled (μ := μ) T hBmeas (lipComp T hBmeas b Lb hb Z)
      + itoProcessAssembled hB T hBmeas hBcont (lipComp T hBmeas σ Lσ hσ Z) := hfix.symm
  have hdrift := driftProcessAssembled_coeFn (μ := μ) T hBmeas (lipComp T hBmeas b Lb hb Z)
  have hito : ⇑(itoProcessAssembled hB T hBmeas hBcont (lipComp T hBmeas σ Lσ hσ Z))
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
        Function.uncurry (itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ Z)) :=
    (memLp_itoContinuousMod hB T hBmeas hBcont (lipComp T hBmeas σ Lσ hσ Z)).coeFn_toLp
  filter_upwards [Lp.coeFn_add
      (η_E + driftProcessAssembled (μ := μ) T hBmeas (lipComp T hBmeas b Lb hb Z))
      (itoProcessAssembled hB T hBmeas hBcont (lipComp T hBmeas σ Lσ hσ Z)),
    Lp.coeFn_add η_E (driftProcessAssembled (μ := μ) T hBmeas (lipComp T hBmeas b Lb hb Z)),
    hdrift, hito] with z h1 h2 hd hi
  conv_lhs => rw [hX]
  simp only [h1, h2, hd, hi, Pi.add_apply]

end GlobalPicard

/-! ### The arbitrary-horizon Lipschitz SDE theorem -/

/-- **Strong solution of a Lipschitz SDE on an arbitrary finite horizon.**  The process is
`X = x₀ + ∫ G + ∫ H dB` with `G = b∘X`, `H = σ∘X` in the predictable `L²` space, a.s. continuous
on `[0,T]`, and the integral equation holds on one full-measure set for all `t ≤ T`. -/
theorem exists_lipschitz_sde_solution
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (G H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      (∀ t ω, X t ω = x₀ + driftContinuousMod T hBmeas G t ω + itoContinuousMod T hBmeas H t ω) ∧
      IsStronglyPredictable (natFiltration hBmeas) X ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)) ∧
      MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) ∧
      (⇑G =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z => b (X z.1 z.2)) ∧
      (⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z => σ (X z.1 z.2)) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
        X t ω = x₀ + (∫ s in Set.Ioc 0 t, b (X s ω) ∂timeMeasure)
          + itoContinuousMod T hBmeas H t ω) := by
  let η := Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀
  obtain ⟨Z, hZfix, -⟩ := picardMap_exists_unique_fixedPoint_any_horizon hB T hBmeas hBcont hb hσ η
  let G := lipComp T hBmeas b Lb hb Z
  let H := lipComp T hBmeas σ Lσ hσ Z
  let X : ℝ≥0 → Ω → ℝ := fun t ω =>
    x₀ + driftContinuousMod T hBmeas G t ω + itoContinuousMod T hBmeas H t ω
  have hZ : ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X := by
    filter_upwards [fixedPoint_pathwise_decomposition hB T hBmeas hBcont hb hσ η hZfix,
      Lp.coeFn_const (p := 2) (μ := trimMeasureT (μ := μ) T (natFiltration hBmeas)) (c := x₀)]
      with z hz hη
    have hη' : η z = x₀ := hη
    rw [hη'] at hz
    exact hz
  have hG : ⇑G =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z => b (X z.1 z.2) := by
    filter_upwards [lipComp_coeFn T hBmeas hb Z, hZ] with z hg hz
    exact hg.trans (congrArg b hz)
  have hH : ⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z => σ (X z.1 z.2) := by
    filter_upwards [lipComp_coeFn T hBmeas hσ Z, hZ] with z hh hz
    exact hh.trans (congrArg σ hz)
  refine ⟨X, G, H, fun t ω => rfl, ?_, ?_, (Lp.memLp Z).ae_eq hZ, hG, hH, ?_⟩
  · exact (stronglyMeasurable_const.add (driftContinuousMod_isStronglyPredictable T hBmeas G)).add
      (itoContinuousMod_isStronglyPredictable (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont H)
  · filter_upwards [driftContinuousMod_continuousOn T hBmeas G,
      itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont H] with ω hd
          hi
    exact (continuousOn_const.add hd).add hi
  · have hGprod : ⇑G =ᵐ[(timeMeasureT T).prod μ] fun z => b (X z.1 z.2) :=
      ae_eq_of_ae_eq_trim hG
    have hGswap : ∀ᵐ z ∂μ.prod (timeMeasureT T), G (z.2, z.1) = b (X z.2 z.1) :=
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGprod)
    filter_upwards [Measure.ae_ae_of_ae_prod hGswap,
      driftContinuousMod_eq_setIntegral_all T hBmeas G] with ω hcoeff hdrift
    intro t ht
    have hi : (∫ s in Set.Ioc 0 t, G (s, ω) ∂timeMeasure) =
        ∫ s in Set.Ioc 0 t, b (X s ω) ∂timeMeasure := by
      apply integral_congr_ae
      exact hcoeff.filter_mono (ae_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl))
    change x₀ + driftContinuousMod T hBmeas G t ω + itoContinuousMod T hBmeas H t ω = _
    rw [hdrift t ht, hi]

/-- The small-horizon theorem of `LipschitzSDE` with the smallness hypothesis removed. -/
theorem exists_continuous_lipschitz_sde
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      IsStronglyPredictable (natFiltration hBmeas) X ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)) ∧
      MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) ∧
      (⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z => σ (X z.1 z.2)) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
        X t ω = x₀ + (∫ s in Set.Ioc 0 t, b (X s ω) ∂timeMeasure)
          + itoContinuousMod T hBmeas H t ω) := by
  obtain ⟨X, -, H, -, h1, h2, h3, -, h5, h6⟩ :=
    exists_lipschitz_sde_solution hB T hBmeas hBcont hb hσ x₀
  exact ⟨X, H, h1, h2, h3, h5, h6⟩

end MathFin.FilteredIto
