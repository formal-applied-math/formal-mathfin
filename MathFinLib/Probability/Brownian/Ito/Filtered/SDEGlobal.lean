/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LipschitzSDE
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictableProcess
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonRiemann
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonClock
public import MathFinLib.Probability.Martingales.DriftPath
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Arbitrary-horizon Lipschitz SDE solutions

The library's arbitrary-horizon Picard theorem supplies a fixed point in predictable
L². This file realizes that equivalence class as a predictable process with almost surely
continuous paths satisfying the stochastic integral equation simultaneously for all times
up to the horizon. The construction uses the band energy of MathFinLib.SDEExistence. The class of
any
predictable solution of the integral equation is a Picard fixed point, which is unique, so
solutions are indistinguishable (pathwise uniqueness, with no continuity assumed of the
competitor).

Like `LipschitzSDE`, this file works on the **natural filtration** `natFiltration hBmeas` of the
Brownian motion `B` (`IsPreBrownianReal`), not on an arbitrary filtration for which `B` is a
filtered Brownian motion. `Probability/Brownian/SDE/LipschitzSolution.lean` has the equation for a
vector state on a filtration that contains the null sets, and shows that the solutions of this file
are a case of it.

## Main definitions

* `IsLipschitzSDESolution`: a strong solution on `[0,T]` of `dX = b(X)dt + σ(X)dB`: predictable,
  square integrable, with the integral equation at all times up to the horizon at once

## Main results

* `fixedPoint_pathwise_decomposition`
* `exists_lipschitz_sde_solution`
* `IsLipschitzSDESolution`, `IsLipschitzSDESolution.picardMap_eq`,
  `IsLipschitzSDESolution.indistinguishable`: strong solutions are Picard fixed points, hence unique
  up to indistinguishability
* `exists_continuous_lipschitz_sde`: a continuous strong solution on every horizon, unique
* `IsLipschitzSDESolution.integrable_driftPath`, `IsLipschitzSDESolution.condExp_driftPath`: the
  time integral of a solution is integrable, and known at its date
* `IsLipschitzSDESolution.restrict`, `exists_solution_all_horizons`: a solution restricts to a
  shorter horizon, and if every integer horizon has a solution and solutions are pathwise unique,
  one process solves the equation on all horizons at once

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Thm 8.2.5

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
set_option linter.unusedSectionVars false

noncomputable section
namespace MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 (timeMeasure_Ioc timeMeasure)
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFinLib.SDEExistence MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralCLM
open MathFinLib.ItoIntegralProcessGeneral
open MathFinLib.ItoIntegralProcessContinuousModification
open MathFinLib.FilteredIto.CommonContinuous (itoContinuousMod itoContinuousMod_continuousOn
    itoContinuousMod_isStronglyPredictable)

/-! ### Time integrals over `(0,t]` -/

/-- Integrals against `timeMeasure` over `(0,t]` are ordinary interval integrals on `ℝ`. -/
theorem setIntegral_timeMeasure_Ioc_eq (g : ℝ → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, g (s : ℝ) ∂timeMeasure = ∫ x in (0 : ℝ)..(t : ℝ), g x := by
  simpa only [NNReal.coe_zero] using
    ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral (a := 0) zero_le g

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
    let : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc 0 s)) :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hCS := MathFinLib.sq_integral_le_measureReal_mul hmemω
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

/-- The Picard map's output, read on representatives: the initial value plus the continuous
modifications of the drift and of the Itô integral of `b ∘ Z` and `σ ∘ Z`. -/
theorem picardMap_coeFn_ae (Z : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    ⇑(picardMap hB T hBmeas hBcont hb hσ η_E Z) =ᵐ[trimMeasureT (μ := μ) T
      (natFiltration hBmeas)]
      fun z => ⇑η_E z
        + Function.uncurry (driftContinuousMod T hBmeas (lipComp T hBmeas b Lb hb Z)) z
        + Function.uncurry (itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ Z)) z := by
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
  simp only [picardMap, h1, h2, hd, hi, Pi.add_apply]

/-- Pathwise decomposition of an arbitrary Picard fixed point. -/
theorem fixedPoint_pathwise_decomposition {Z : Lp ℝ 2 (trimMeasureT (μ := μ)
    T (natFiltration hBmeas))}
    (hfix : picardMap hB T hBmeas hBcont hb hσ η_E Z = Z) :
    ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      fun z => ⇑η_E z
        + Function.uncurry (driftContinuousMod T hBmeas (lipComp T hBmeas b Lb hb Z)) z
        + Function.uncurry (itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ Z)) z := by
  have h := picardMap_coeFn_ae hB T hBmeas hBcont hb hσ η_E Z
  rwa [hfix] at h

end GlobalPicard

/-! ### Solutions and their uniqueness -/

/-- The drift's continuous modification is, almost surely and for all times up to the horizon at
once, the time integral of any representative of its class. -/
theorem driftContinuousMod_ae_eq_integral (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {G : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))} {f : ℝ≥0 → Ω → ℝ}
    (hG : ⇑G =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry f) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      driftContinuousMod T hBmeas G t ω = ∫ s in Set.Ioc 0 t, f s ω ∂timeMeasure := by
  have hGprod : ⇑G =ᵐ[(timeMeasureT T).prod μ] Function.uncurry f := ae_eq_of_ae_eq_trim hG
  have hGswap : ∀ᵐ z ∂μ.prod (timeMeasureT T), G (z.2, z.1) = f z.2 z.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGprod
  filter_upwards [Measure.ae_ae_of_ae_prod hGswap,
    driftContinuousMod_eq_setIntegral_all T hBmeas G] with ω hcoeff hdrift t ht
  rw [hdrift t ht]
  exact integral_congr_ae (hcoeff.filter_mono (ae_mono
    (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)))

/-- **A strong solution of `dX = b(X)dt + σ(X)dB`, `X₀ = x₀`, on `[0,T]`** for the natural
filtration of the Brownian motion: a predictable process of the square-integrable class whose
diffusion coefficient `σ(X)` is (a representative of) the integrand `H`, and which satisfies the
integral equation `X_t = x₀ + ∫₀ᵗ b(X_s) ds + ∫₀ᵗ H dB` almost surely at all times `t ≤ T` at once,
the stochastic integral being the continuous modification `itoContinuousMod`. Path continuity of
`X` is a consequence (`exists_continuous_lipschitz_sde`), not a field. -/
structure IsLipschitzSDESolution (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (b σ : ℝ → ℝ)
    (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) : Prop where
  /-- `X` is predictable. -/
  predictable : IsStronglyPredictable (natFiltration hBmeas) X
  /-- `X` is square integrable on `[0,T] × Ω` for the predictable measure. -/
  memLp : MemLp (Function.uncurry X) 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))
  /-- The integrand of the stochastic integral is `σ(X)`. -/
  diffusion : ⇑H =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z => σ (X z.1 z.2)
  /-- The integral equation holds at all times `t ≤ T` on a single full-measure set. -/
  equation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    X t ω = x₀ + (∫ s in Set.Ioc 0 t, b (X s ω) ∂timeMeasure)
      + itoContinuousMod T hBmeas H t ω

/-- **A strong solution is a Picard fixed point.** The class of `X` in the predictable `L²` space
is fixed by the Picard map started at the constant `x₀`: on representatives the map returns
`x₀` plus the continuous modifications of the drift and of the Itô integral, which are `X` by the
integral equation. -/
theorem IsLipschitzSDESolution.picardMap_eq
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) {x₀ : ℝ}
    {X : ℝ≥0 → Ω → ℝ} {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (h : IsLipschitzSDESolution T hBmeas b σ x₀ X H) :
    picardMap hB T hBmeas hBcont hb hσ
        (Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀) (h.memLp.toLp _)
      = h.memLp.toLp _ := by
  set Z := h.memLp.toLp (Function.uncurry X)
  have hZ : ⇑Z =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry X :=
    h.memLp.coeFn_toLp
  have hG : ⇑(lipComp T hBmeas b Lb hb Z)
      =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry fun s ω ↦ b (X s ω) := by
    filter_upwards [lipComp_coeFn T hBmeas hb Z, hZ] with z hg hz
    exact hg.trans (congrArg b hz)
  have hHeq : lipComp T hBmeas σ Lσ hσ Z = H := by
    refine Lp.ext ?_
    filter_upwards [lipComp_coeFn T hBmeas hσ Z, hZ, h.diffusion] with z hg hz hd
    exact hg.trans ((congrArg σ hz).trans hd.symm)
  have hmain := picardMap_coeFn_ae hB T hBmeas hBcont hb hσ
    (Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀) Z
  rw [hHeq] at hmain
  have hRs : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (fun z : ℝ≥0 × Ω ↦ x₀ + Function.uncurry (driftContinuousMod T hBmeas
        (lipComp T hBmeas b Lb hb Z)) z + Function.uncurry (itoContinuousMod T hBmeas H) z) :=
    (stronglyMeasurable_const.add (driftContinuousMod_isStronglyPredictable T hBmeas _)).add
      (itoContinuousMod_isStronglyPredictable (hB.isFilteredPreBrownian hBmeas) T hBmeas hBcont H)
  have hXs : StronglyMeasurable[(natFiltration (mΩ := mΩ) hBmeas).predictable]
      (Function.uncurry X) := h.predictable
  have hX : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      Function.uncurry X z = x₀ + Function.uncurry (driftContinuousMod T hBmeas
        (lipComp T hBmeas b Lb hb Z)) z + Function.uncurry (itoContinuousMod T hBmeas H) z := by
    refine CommonRiemann.ae_trim_of_forall_ae (measurableSet_eq_fun hXs.measurable hRs.measurable)
      fun s hs ↦ ?_
    filter_upwards [h.equation, driftContinuousMod_ae_eq_integral T hBmeas hG] with ω he hd
    simp only [Function.uncurry_apply_pair, hd s hs.2]
    exact he s hs.2
  refine Lp.ext ?_
  filter_upwards [hmain, Lp.coeFn_const (p := 2)
    (μ := trimMeasureT (μ := μ) T (natFiltration hBmeas)) (c := x₀), hX, hZ] with z h1 hη hx hz
  have hη' : (Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀) z = x₀ := hη
  rw [h1, hη', ← hx, hz]

/-- **Pathwise uniqueness of strong solutions on every horizon.** Two strong solutions of the same
Lipschitz SDE with the same initial value are indistinguishable on `[0,T]`: almost surely their
paths agree at all times `t ≤ T`. Both classes are fixed points of the Picard map, which has only
one (`picardMap_exists_unique_fixedPoint_any_horizon`), so the integrands `σ(X)`, `σ(Y)` and the
drifts agree, and the equation then makes the paths equal. -/
theorem IsLipschitzSDESolution.indistinguishable
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) {x₀ : ℝ}
    {X Y : ℝ≥0 → Ω → ℝ} {H K : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (hX : IsLipschitzSDESolution T hBmeas b σ x₀ X H)
    (hY : IsLipschitzSDESolution T hBmeas b σ x₀ Y K) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = Y t ω := by
  obtain ⟨Z₀, -, huniq⟩ := picardMap_exists_unique_fixedPoint_any_horizon hB T hBmeas hBcont hb hσ
    (Lp.const 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) x₀)
  have hZ : hX.memLp.toLp _ = hY.memLp.toLp _ :=
    (huniq _ (hX.picardMap_eq hB T hBmeas hBcont hb hσ)).trans
      (huniq _ (hY.picardMap_eq hB T hBmeas hBcont hb hσ)).symm
  have hXY : Function.uncurry X =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry Y := by
    filter_upwards [hX.memLp.coeFn_toLp, hY.memLp.coeFn_toLp] with z h1 h2
    rw [← h1, hZ, h2]
  have hHK : H = K := by
    refine Lp.ext ?_
    filter_upwards [hX.diffusion, hY.diffusion, hXY] with z h1 h2 h3
    have h3' : X z.1 z.2 = Y z.1 z.2 := h3
    rw [h1, h2, h3']
  subst hHK
  let G := lipComp T hBmeas b Lb hb (hX.memLp.toLp _)
  have hGX : ⇑G =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry fun s ω ↦ b (X s ω) := by
    filter_upwards [lipComp_coeFn T hBmeas hb (hX.memLp.toLp _), hX.memLp.coeFn_toLp] with z hg hz
    exact hg.trans (congrArg b hz)
  have hGY : ⇑G =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry fun s ω ↦ b (Y s ω) := by
    filter_upwards [hGX, hXY] with z hg hz
    exact hg.trans (congrArg b hz)
  filter_upwards [hX.equation, hY.equation, driftContinuousMod_ae_eq_integral T hBmeas hGX,
    driftContinuousMod_ae_eq_integral T hBmeas hGY] with ω hx hy hdx hdy t ht
  rw [hx t ht, hy t ht, ← hdx t ht, ← hdy t ht]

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
  · filter_upwards [driftContinuousMod_ae_eq_integral T hBmeas
      (f := fun s ω ↦ b (X s ω)) hG] with ω hdrift t ht
    change x₀ + driftContinuousMod T hBmeas G t ω + itoContinuousMod T hBmeas H t ω = _
    rw [hdrift t ht]

/-- **Continuous strong solutions of Lipschitz SDEs on every horizon, unique up to
indistinguishability.** For Lipschitz `b`, `σ`, any horizon `T` and any initial value `x₀`, the
equation `dX = b(X)dt + σ(X)dB` has a strong solution (`IsLipschitzSDESolution`) with continuous
paths on `[0,T]`, and every strong solution is indistinguishable from it on `[0,T]`. This is
`exists_lipschitz_sde_solution` for the Picard fixed point together with the pathwise uniqueness
`IsLipschitzSDESolution.indistinguishable`; it removes the smallness condition of
`exists_continuous_lipschitz_sde_on_small_horizon`. -/
theorem exists_continuous_lipschitz_sde
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      IsLipschitzSDESolution T hBmeas b σ x₀ X H ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)) ∧
      ∀ (Y : ℝ≥0 → Ω → ℝ) (K : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
        IsLipschitzSDESolution T hBmeas b σ x₀ Y K → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → Y t ω = X t ω := by
  obtain ⟨X, -, H, -, h1, h2, h3, -, h5, h6⟩ :=
    exists_lipschitz_sde_solution hB T hBmeas hBcont hb hσ x₀
  exact ⟨X, H, ⟨h1, h3, h5, h6⟩, h2, fun _ _ hY ↦
    hY.indistinguishable hB T hBmeas hBcont hb hσ ⟨h1, h3, h5, h6⟩⟩

/-- **The integrated state is integrable**: `𝔼 |∫₀ᵀ X_s ds| < ∞`, since a solution is square
integrable on `[0, T] × Ω`. -/
theorem IsLipschitzSDESolution.integrable_driftPath {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)}
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (h : IsLipschitzSDESolution T hBmeas b σ x₀ X H) :
    Integrable (AdaptedDrift.driftPath X T) μ :=
  ((memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod h.memLp).integrable
    one_le_two).integral_prod_right

/-- The integrated state is known at its date, so it is its own conditional expectation. For a short
rate: the numéraire of the short-rate market is the bank account. -/
theorem IsLipschitzSDESolution.condExp_driftPath {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)}
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (h : IsLipschitzSDESolution T hBmeas b σ x₀ X H) :
    μ[AdaptedDrift.driftPath X T | natFiltration hBmeas T] = AdaptedDrift.driftPath X T :=
  condExp_of_stronglyMeasurable ((natFiltration hBmeas).le T)
    (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive
      h.predictable.isStronglyProgressive T) h.integrable_driftPath

/-! ### One solution for all horizons

`IsLipschitzSDESolution` names a horizon, and asks nothing Lipschitz of the coefficients. The two
results below use only its integral equation, so they apply to every equation whose solutions are
pathwise unique, the square-root diffusion among them. -/

/-- A strong solution on `[0, T]` is a strong solution on every shorter horizon. -/
theorem IsLipschitzSDESolution.restrict (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} {S T : ℝ≥0} (hST : S ≤ T)
    {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (h : IsLipschitzSDESolution T hBmeas b σ x₀ X H) :
    IsLipschitzSDESolution S hBmeas b σ x₀ X (CommonHorizon.restrictKernel hST H) where
  predictable := h.predictable
  memLp := h.memLp.mono_measure (CommonHorizon.trimMeasureT_mono hST)
  diffusion := (CommonHorizon.coeFn_restrictKernel hST H).trans
    (ae_mono (CommonHorizon.trimMeasureT_mono hST) h.diffusion)
  equation := by
    filter_upwards [h.equation, CommonHorizon.itoContinuousMod_restrictKernel
      (hB.isFilteredPreBrownian hBmeas) hBcont hST H] with ω h1 h2 t ht
    exact (h1 t (ht.trans hST)).trans (congrArg _ (h2 t ht).symm)

/-- A predictable process indistinguishable on `[0, T]` from a strong solution is one. -/
theorem IsLipschitzSDESolution.congr {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))}
    (h : IsLipschitzSDESolution T hBmeas b σ x₀ X H)
    (hY : IsStronglyPredictable (natFiltration hBmeas) Y)
    (hXY : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω) : IsLipschitzSDESolution T hBmeas b σ x₀ Y H := by
  have hae : Function.uncurry X =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry Y :=
    CommonRiemann.ae_trim_of_forall_ae
      (measurableSet_eq_fun h.predictable.measurable hY.measurable)
      fun s hs ↦ hXY.mono fun ω hω ↦ hω s hs.2
  refine ⟨hY, h.memLp.ae_eq hae, h.diffusion.trans (hae.mono fun z hz ↦ congrArg σ hz), ?_⟩
  filter_upwards [h.equation, hXY] with ω h1 h2 t ht
  rw [← h2 t ht, h1 t ht]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg b (h2 s (hs.2.trans ht))

/-- **One solution for all horizons.** If the equation `dX = b(X) dt + σ(X) dB`, `X₀ = x₀`, has a
strong solution on each integer horizon and any two strong solutions on a common horizon are
indistinguishable, then one process is a strong solution on every horizon `[0, T]`. The solutions
of the integer horizons agree where they overlap, and the process reads at `t` the one of
horizon `⌈t⌉`. -/
theorem exists_solution_all_horizons (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {b σ : ℝ → ℝ} {x₀ : ℝ}
    (hex : ∀ n : ℕ, ∃ (X : ℝ≥0 → Ω → ℝ)
      (H : Lp ℝ 2 (trimMeasureT (μ := μ) (n : ℝ≥0) (natFiltration hBmeas))),
      IsLipschitzSDESolution n hBmeas b σ x₀ X H)
    (huniq : ∀ (T : ℝ≥0) (X Y : ℝ≥0 → Ω → ℝ)
      (H K : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))),
      IsLipschitzSDESolution T hBmeas b σ x₀ X H → IsLipschitzSDESolution T hBmeas b σ x₀ Y K →
        ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω) :
    ∃ X : ℝ≥0 → Ω → ℝ, ∀ T : ℝ≥0,
      ∃ H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
        IsLipschitzSDESolution T hBmeas b σ x₀ X H := by
  choose X H hX using hex
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ X ⌈(t : ℝ)⌉₊ t ω
  have hZ : IsStronglyPredictable (natFiltration hBmeas) Z := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration (mΩ := mΩ) hBmeas).predictable
    have h1 : Measurable fun q : ℕ × (ℝ≥0 × Ω) ↦ Function.uncurry (X q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦ (hX n).predictable.measurable
    have h2 : Measurable fun p : ℝ≥0 × Ω ↦ (⌈(p.1 : ℝ)⌉₊, p) :=
      CommonClock.measurable_time_predictable.nat_ceil.prodMk measurable_id
    exact (h1.comp h2).stronglyMeasurable
  refine ⟨Z, fun T ↦ ?_⟩
  have hTn : T ≤ (⌈(T : ℝ)⌉₊ : ℝ≥0) := by exact_mod_cast Nat.le_ceil (T : ℝ)
  have hglue : ∀ᵐ ω ∂μ, ∀ m : ℕ, m ≤ ⌈(T : ℝ)⌉₊ → ∀ t : ℝ≥0, t ≤ m →
      X ⌈(T : ℝ)⌉₊ t ω = X m t ω := by
    refine ae_all_iff.2 fun m ↦ ?_
    by_cases hm : m ≤ ⌈(T : ℝ)⌉₊
    · exact (huniq m _ _ _ _ ((hX _).restrict hB hBmeas hBcont (Nat.cast_le.2 hm)) (hX m)).mono
        fun ω h _ ↦ h
    · exact ae_of_all _ fun ω h ↦ absurd h hm
  exact ⟨_, ((hX _).restrict hB hBmeas hBcont hTn).congr hZ (hglue.mono fun ω h t ht ↦
    h ⌈(t : ℝ)⌉₊ (Nat.ceil_mono (NNReal.coe_le_coe.2 ht)) t
      (by exact_mod_cast Nat.le_ceil (t : ℝ)))⟩

end MathFinLib.FilteredIto
