/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessGeneral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
# Common Lift

The norm-preserving inclusion of predictable `L²` kernels under enlargement of
the filtration. When the driver is Brownian in each filtration, lifting a kernel
preserves its full-horizon and finite-horizon integrals, including the continuous
process on a finite horizon.

## Main definitions

* `lpLiftOfMeasureLI`
* `lpLiftLI`
* `simpleLift`
* `boundedSimpleLift`

## Main results

* `integralL2_commutes`
* `integral_commutes`
* `process_commutes`
* `continuousMod_commutes`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure)
noncomputable section
namespace MathFinLib.FilteredIto.CommonLift
open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
      MathFinLib.FilteredIto.CommonIntegral
open scoped NNReal ENNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ}

theorem predictable_le (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) : ℱ₁.predictable ≤ ℱ₂.predictable := by
  apply MeasurableSpace.generateFrom_mono
  rintro s (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact Or.inl ⟨A, hle 0 A hA, rfl⟩
  · exact Or.inr ⟨t, A, hle t A hA, rfl⟩

theorem natural_le {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B ℱ₂ μ) :
    ∀ t, MathFinLib.ItoIntegralL2.natFiltration hB.measurable_eval t ≤ ℱ₂ t := by
  intro t
  apply iSup₂_le
  intro s hst
  exact (measurable_iff_comap_le.mp (hB.stronglyAdapted s).measurable).trans (ℱ₂.mono hst)

theorem predictable_mono (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable ℱ₁ X) : IsStronglyPredictable ℱ₂ X :=
  (show StronglyMeasurable[ℱ₁.predictable] (Function.uncurry X) from hX).mono
    (predictable_le hle)

private theorem memLp_liftOfMeasure (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0)
    (f : Lp ℝ 2 ((ν.prod μ).trim ℱ₁.predictable_le_prod)) :
    MemLp (f : ℝ≥0 × Ω → ℝ) 2 ((ν.prod μ).trim ℱ₂.predictable_le_prod) := by
  have hf := (Lp.stronglyMeasurable f).mono (predictable_le hle)
  refine memLp_iff.mpr ?_
  rw [eLpNorm_trim ℱ₂.predictable_le_prod hf,
    ← eLpNorm_trim ℱ₁.predictable_le_prod (Lp.stronglyMeasurable f)]
  exact memLp_iff.mp (Lp.memLp f)

/-- Inclusion of a predictable L² kernel under enlargement of the filtration. -/
def liftOfMeasure (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0)
    (f : Lp ℝ 2 ((ν.prod μ).trim ℱ₁.predictable_le_prod)) :
    Lp ℝ 2 ((ν.prod μ).trim ℱ₂.predictable_le_prod) := (show MemLp (f : ℝ≥0 × Ω → ℝ) 2 _ from by
      exact memLp_liftOfMeasure hle ν f).toLp f

private theorem coeFn_liftOfMeasure (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0)
    (f : Lp ℝ 2 ((ν.prod μ).trim ℱ₁.predictable_le_prod)) :
    (liftOfMeasure hle ν f : ℝ≥0 × Ω → ℝ) =ᵐ[(ν.prod μ).trim ℱ₂.predictable_le_prod] f :=
  (memLp_liftOfMeasure hle ν f).coeFn_toLp

private theorem ae_liftOfMeasure (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0) {f g : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[ℱ₁.predictable] f) (hg : StronglyMeasurable[ℱ₁.predictable] g)
    (he : f =ᵐ[(ν.prod μ).trim ℱ₁.predictable_le_prod] g) :
    f =ᵐ[(ν.prod μ).trim ℱ₂.predictable_le_prod] g := by
  have he' : f =ᵐ[ν.prod μ] g := ae_eq_of_ae_eq_trim he
  exact (hf.mono (predictable_le hle)).ae_eq_trim_of_stronglyMeasurable
    ℱ₂.predictable_le_prod (hg.mono (predictable_le hle)) he'

private theorem liftOfMeasure_add (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0)
    (f g : Lp ℝ 2 ((ν.prod μ).trim ℱ₁.predictable_le_prod)) :
    liftOfMeasure hle ν (f + g) = liftOfMeasure hle ν f + liftOfMeasure hle ν g := by
  apply Lp.ext
  filter_upwards [coeFn_liftOfMeasure hle ν (f + g), coeFn_liftOfMeasure hle ν f,
    coeFn_liftOfMeasure hle ν g, Lp.coeFn_add (liftOfMeasure hle ν f) (liftOfMeasure hle ν g),
    ae_liftOfMeasure hle ν (Lp.stronglyMeasurable (f + g))
      ((Lp.stronglyMeasurable f).add (Lp.stronglyMeasurable g)) (Lp.coeFn_add f g)]
    with z hfg hf hg ha he
  rw [hfg, ha, Pi.add_apply, hf, hg]
  exact he

private theorem liftOfMeasure_smul (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0) (a : ℝ)
    (f : Lp ℝ 2 ((ν.prod μ).trim ℱ₁.predictable_le_prod)) :
    liftOfMeasure hle ν (a • f) = a • liftOfMeasure hle ν f := by
  apply Lp.ext
  filter_upwards [coeFn_liftOfMeasure hle ν (a • f), coeFn_liftOfMeasure hle ν f,
    Lp.coeFn_smul a (liftOfMeasure hle ν f),
    ae_liftOfMeasure hle ν (Lp.stronglyMeasurable (a • f))
      ((Lp.stronglyMeasurable f).const_smul a) (Lp.coeFn_smul a f)] with z hsa hf hs he
  rw [hsa, hs, Pi.smul_apply, hf]
  exact he

private theorem norm_liftOfMeasure (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0)
    (f : Lp ℝ 2 ((ν.prod μ).trim ℱ₁.predictable_le_prod)) : ‖liftOfMeasure hle ν f‖ = ‖f‖ := by
  rw [liftOfMeasure, Lp.norm_toLp, Lp.norm_def]
  congr 1
  change eLpNorm (f : ℝ≥0 × Ω → ℝ) 2 ((ν.prod μ).trim ℱ₂.predictable_le_prod) = _
  rw [eLpNorm_trim ℱ₂.predictable_le_prod ((Lp.stronglyMeasurable f).mono (predictable_le hle)),
    ← eLpNorm_trim ℱ₁.predictable_le_prod (Lp.stronglyMeasurable f)]

/-- Linear isometry implementing enlargement of the predictable `L²` space for a time measure. -/
def lpLiftOfMeasureLI (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (ν : Measure ℝ≥0) :
    Lp ℝ 2 ((ν.prod μ).trim ℱ₁.predictable_le_prod) →ₗᵢ[ℝ]
      Lp ℝ 2 ((ν.prod μ).trim ℱ₂.predictable_le_prod) where
  toFun := liftOfMeasure hle ν
  map_add' := by exact liftOfMeasure_add hle ν
  map_smul' := by exact liftOfMeasure_smul hle ν
  norm_map' := by exact norm_liftOfMeasure hle ν

theorem memLp_lift (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    MemLp (f : ℝ≥0 × Ω → ℝ) 2 (trimMeasureT (μ := μ) T ℱ₂) :=
  memLp_liftOfMeasure hle (timeMeasureT T) f

/-- Linear isometry implementing enlargement on the finite horizon. -/
def lpLiftLI (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁) →ₗᵢ[ℝ] Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₂) :=
  lpLiftOfMeasureLI hle (timeMeasureT T)

/-- Inclusion of a predictable L² kernel under enlargement of the filtration. -/
def lpLift (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₂) := lpLiftLI hle T f

theorem coeFn_lpLift (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    (lpLift hle T f : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ₂] f :=
  coeFn_liftOfMeasure hle (timeMeasureT T) f

theorem ae_lift (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0) {f g : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[ℱ₁.predictable] f) (hg : StronglyMeasurable[ℱ₁.predictable] g)
    (he : f =ᵐ[trimMeasureT (μ := μ) T ℱ₁] g) :
    f =ᵐ[trimMeasureT (μ := μ) T ℱ₂] g :=
  ae_liftOfMeasure hle (timeMeasureT T) hf hg he

theorem lpLift_add (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0)
    (f g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    lpLift hle T (f + g) = lpLift hle T f + lpLift hle T g :=
  map_add (lpLiftLI hle T) f g

theorem lpLift_smul (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0) (a : ℝ)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    lpLift hle T (a • f) = a • lpLift hle T f :=
  map_smul (lpLiftLI hle T) a f

theorem norm_lpLift (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) : ‖lpLift hle T f‖ = ‖f‖ :=
  (lpLiftLI hle T).norm_map f

/-- The same elementary process viewed on the larger filtration. -/
def simpleLift (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (V : SimpleProcess ℝ ℱ₁) : SimpleProcess ℝ ℱ₂ where
  valueBot := V.valueBot
  value := V.value
  le_of_mem_support_value := V.le_of_mem_support_value
  measurable_valueBot := V.measurable_valueBot.mono (hle 0) le_rfl
  measurable_value' p _ := (V.measurable_value p).mono (hle p.1) le_rfl
  bounded_valueBot := V.bounded_valueBot
  bounded_value := V.bounded_value

theorem simpleLift_coe (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (V : SimpleProcess ℝ ℱ₁) :
    (simpleLift hle V : ℝ≥0 → Ω → ℝ) = V := rfl

variable [IsProbabilityMeasure μ]

/-- Lift a horizon-bounded elementary process without changing its bands. -/
def boundedSimpleLift (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) {T : ℝ≥0}
    (V : TBoundedSP T ℱ₁) : TBoundedSP T ℱ₂ :=
  ⟨simpleLift hle V.val, V.property⟩

theorem lpLift_simpleAssembly (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) (T : ℝ≥0)
    (V : TBoundedSP T ℱ₁) :
    lpLift hle T (simpleAssemblyT (μ := μ) T ℱ₁ V) =
      simpleAssemblyT (μ := μ) T ℱ₂ (boundedSimpleLift hle V) := by
  have he := ae_lift hle T (Lp.stronglyMeasurable (simpleAssemblyT (μ := μ) T ℱ₁ V))
    V.val.isStronglyPredictable (memLp_uncurry_trimMeasureT (μ := μ) T ℱ₁ V.val).coeFn_toLp
  apply Lp.ext
  filter_upwards [coeFn_lpLift hle T (simpleAssemblyT (μ := μ) T ℱ₁ V), he,
    (memLp_uncurry_trimMeasureT (μ := μ) T ℱ₂ (boundedSimpleLift hle V).val).coeFn_toLp]
    with z hl he hr
  exact hl.trans (he.trans hr.symm)

private theorem lpLiftOfMeasureLI_simpleAssembly (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t)
    {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t)) (V : SimpleProcess ℝ ℱ₁) :
    lpLiftOfMeasureLI hle timeMeasure (CommonL2.simpleAssembly (μ := μ) hBmeas V) =
      CommonL2.simpleAssembly hBmeas (simpleLift hle V) := by
  have he := ae_liftOfMeasure hle timeMeasure
    (Lp.stronglyMeasurable (CommonL2.simpleAssembly (μ := μ) hBmeas V))
    V.isStronglyPredictable (CommonL2.memLp_uncurry_trim (μ := μ) hBmeas V).coeFn_toLp
  apply Lp.ext
  exact (coeFn_liftOfMeasure hle timeMeasure (CommonL2.simpleAssembly (μ := μ) hBmeas V)).trans
    (he.trans (CommonL2.memLp_uncurry_trim hBmeas (simpleLift hle V)).coeFn_toLp.symm)

/-- A kernel predictable on the smaller filtration has the same full-horizon integral
on either filtration when the driver is Brownian in both. -/
theorem integralL2_commutes (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) {B : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsFilteredPreBrownian B ℱ₁ μ) (hB₂ : IsFilteredPreBrownian B ℱ₂ μ)
    (f : Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ₁.predictable_le_prod)) :
    itoIntegralL2 hB₂ (lpLiftOfMeasureLI hle timeMeasure f) = itoIntegralL2 hB₁ f := by
  refine congrFun ((simpleAssembly_denseRange (μ := μ) (ℱ := ℱ₁)
    hB₁.measurable_eval).equalizer
    ((itoIntegralL2 hB₂).continuous.comp (lpLiftOfMeasureLI hle timeMeasure).continuous)
    (itoIntegralL2 hB₁).continuous (funext fun V ↦ ?_)) f
  change itoIntegralL2 hB₂ (lpLiftOfMeasureLI hle timeMeasure
    (CommonL2.simpleAssembly hB₁.measurable_eval V)) =
      itoIntegralL2 hB₁ (CommonL2.simpleAssembly hB₁.measurable_eval V)
  rw [lpLiftOfMeasureLI_simpleAssembly, itoIntegralL2_simpleAssembly, itoIntegralL2_simpleAssembly]
  rfl

theorem integral_commutes (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) {B : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsFilteredPreBrownian B ℱ₁ μ) (hB₂ : IsFilteredPreBrownian B ℱ₂ μ) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    itoIntegralCLMT hB₂ T (lpLift hle T f) = itoIntegralCLMT hB₁ T f := by
  have he : (fun g => itoIntegralCLMT hB₂ T (lpLift hle T g)) =
      (fun g => itoIntegralCLMT hB₁ T g) := by
    apply (simpleAssemblyT_denseRange (μ := μ) T ℱ₁).equalizer
      ((itoIntegralCLMT hB₂ T).continuous.comp (lpLiftLI hle T).continuous)
      (itoIntegralCLMT hB₁ T).continuous
    funext V
    change itoIntegralCLMT hB₂ T (lpLift hle T (simpleAssemblyT T ℱ₁ V)) =
      itoIntegralCLMT hB₁ T (simpleAssemblyT T ℱ₁ V)
    rw [lpLift_simpleAssembly, itoIntegralCLMT_simpleAssembly, itoIntegralCLMT_simpleAssembly]
    rfl
  exact congrFun he f

theorem process_commutes (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) {B : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsFilteredPreBrownian B ℱ₁ μ) (hB₂ : IsFilteredPreBrownian B ℱ₂ μ) (T t : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    CommonProcessGeneral.itoProcessCLM hB₂ T t hB₂.measurable_eval (lpLift hle T f) =
      CommonProcessGeneral.itoProcessCLM hB₁ T t hB₁.measurable_eval f := by
  have he : (fun g => CommonProcessGeneral.itoProcessCLM hB₂ T t hB₂.measurable_eval (lpLift hle
        T g)) =
      (fun g => CommonProcessGeneral.itoProcessCLM hB₁ T t hB₁.measurable_eval g) := by
    apply (simpleAssemblyT_denseRange (μ := μ) T ℱ₁).equalizer
      ((CommonProcessGeneral.itoProcessCLM hB₂ T t hB₂.measurable_eval).continuous.comp
            (lpLiftLI hle
            T).continuous)
      (CommonProcessGeneral.itoProcessCLM hB₁ T t hB₁.measurable_eval).continuous
    funext V
    change CommonProcessGeneral.itoProcessCLM hB₂ T t hB₂.measurable_eval
      (lpLift hle T (simpleAssemblyT T ℱ₁ V)) =
        CommonProcessGeneral.itoProcessCLM hB₁ T t hB₁.measurable_eval (simpleAssemblyT T ℱ₁ V)
    rw [lpLift_simpleAssembly, CommonProcessGeneral.itoProcessCLM_simpleAssemblyT,
      CommonProcessGeneral.itoProcessCLM_simpleAssemblyT]
    rfl
  exact congrFun he f

/-- The continuous integral on `[0,T]` is unchanged almost surely at all times together
when its integrand is lifted to a larger filtration in which the driver is still Brownian. -/
theorem continuousMod_commutes (hle : ∀ t, ℱ₁ t ≤ ℱ₂ t) {B : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsFilteredPreBrownian B ℱ₁ μ) (hB₂ : IsFilteredPreBrownian B ℱ₂ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ₁)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      CommonContinuous.itoContinuousMod T hB₂.measurable_eval (lpLift hle T f) t ω =
        CommonContinuous.itoContinuousMod T hB₁.measurable_eval f t ω := by
  refine MathFinLib.FilteredIto.ae_forall_eq_of_continuousOn T
    (CommonContinuous.itoContinuousMod_continuousOn hB₂ T hB₂.measurable_eval hBc _)
    (CommonContinuous.itoContinuousMod_continuousOn hB₁ T hB₁.measurable_eval hBc _) ?_
  intro t ht
  filter_upwards [CommonContinuous.itoContinuousMod_modification hB₂ T hB₂.measurable_eval hBc
    (lpLift hle T f) ht, CommonContinuous.itoContinuousMod_modification hB₁ T
    hB₁.measurable_eval hBc f ht] with ω h₂ h₁
  rw [h₂, h₁, process_commutes hle hB₁ hB₂]

end MathFinLib.FilteredIto.CommonLift
