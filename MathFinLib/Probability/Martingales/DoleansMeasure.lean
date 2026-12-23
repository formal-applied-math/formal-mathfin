/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.ContinuousBracket
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictable
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The Doléans measure of a bracket

A bracket `A` of a process is a nondecreasing continuous adapted process. Stopped at a horizon
`T`, each of its paths is the distribution function of a finite measure `dA_t(ω)` on `(0, T]`.
The Doléans measure is the measure on the predictable σ-algebra obtained by integrating those
path measures over `ω`,
`ν(S) = E[∫ 1_S(t, ω) dA_t(ω)]`,
so that `ν((a, b] × F) = E[1_F (A_{b∧T} − A_{a∧T})]`. It is finite when `A_T` is integrable.
For Brownian motion, with `A_t = t`, it is the product of Lebesgue measure on `(0, T]` with `P`,
read on the predictable σ-algebra.

## Main definitions

* `IsIncreasingProcess.pathStieltjes`: the path `t ↦ A_{t∧T}` as a Stieltjes function.
* `IsIncreasingProcess.pathMeasure`: the measure `dA_t(ω)` on `(0, T]`.
* `IsBracket.doleans`: the Doléans measure on the predictable σ-algebra.

## Main results

* `IsBracket.integral_doleans`: integration against the Doléans measure is integration in `t`
  against `dA_t(ω)`, then in `ω`.
* `IsBracket.integral_doleans_band`: the value on a rectangle `(a, b] × Ω` with a weight.
* `IsBracket.doleans_eq_trimMeasureT`: for `A_t = t` it is the time-probability product measure.
* `continuous_setIntegral_Iic`: a primitive against a measure without atoms is continuous.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.2

## Tags

Doléans measure, predictable σ-algebra, quadratic variation, Stieltjes measure, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A : ℝ≥0 → Ω → ℝ}

/-- A weight known at `a`, on the time band `(a, b]`, is predictable. -/
theorem stronglyMeasurable_predictable_band (a b : ℝ≥0) {W : Ω → ℝ}
    (hW : StronglyMeasurable[𝓕 a] W) :
    StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦
      (Ioc a b).indicator (fun _ ↦ W z.2) z.1 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine Measurable.stronglyMeasurable fun U hU ↦ ?_
  have hR := measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) a b (hW.measurable hU)
  by_cases h0 : (0 : ℝ) ∈ U
  · have e : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ W z.2) z.1) ⁻¹' U
        = (Ioc a b ×ˢ (W ⁻¹' U)) ∪ (Ioc a b ×ˢ univ)ᶜ := by
      ext ⟨t, ω⟩
      by_cases ht : t ∈ Ioc a b <;> simp [-mem_Ioc, ht, h0]
    rw [e]
    exact hR.union (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ).compl
  · have e : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ W z.2) z.1) ⁻¹' U
        = Ioc a b ×ˢ (W ⁻¹' U) := by
      ext ⟨t, ω⟩
      by_cases ht : t ∈ Ioc a b <;> simp [-mem_Ioc, ht, h0]
    rw [e]
    exact hR

/-- For a measure on time without atoms, `t ↦ ∫_{[0,t]} g` is continuous. -/
theorem continuous_setIntegral_Iic {ν : Measure ℝ≥0} (hν : ∀ x, ν {x} = 0) {g : ℝ≥0 → ℝ}
    (hg : Integrable g ν) : Continuous fun t ↦ ∫ s in Iic t, g s ∂ν := by
  simp only [← integral_indicator measurableSet_Iic]
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  refine continuousAt_of_dominated (bound := fun s ↦ ‖g s‖) (.of_forall fun x ↦
    hg.aestronglyMeasurable.indicator measurableSet_Iic)
    (.of_forall fun x ↦ .of_forall fun s ↦ norm_indicator_le_norm_self g s) hg.norm ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hν t)] with s hs
  rcases lt_or_gt_of_ne (show s ≠ t from hs) with h | h
  · refine (continuousAt_const (y := g s)).congr ?_
    filter_upwards [eventually_gt_nhds h] with x hx
    exact (indicator_of_mem (show s ∈ Iic x from hx.le) g).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    exact (indicator_of_notMem (show s ∉ Iic x from hx.not_ge) g).symm

namespace IsIncreasingProcess

variable (hA : IsIncreasingProcess 𝓕 A) (T : ℝ≥0)

include hA in
theorem measurable (t : ℝ≥0) : Measurable (A t) :=
  ((hA.adapted t).mono (𝓕.le t)).measurable

/-- The path `t ↦ A_{t∧T}(ω)` as a Stieltjes function. -/
def pathStieltjes (ω : Ω) : StieltjesFunction ℝ≥0 where
  toFun t := A (min t T) ω
  mono' _ _ h := hA.mono ω (min_le_min h le_rfl)
  right_continuous' _ :=
    ((hA.continuous ω).comp (continuous_id.min continuous_const)).continuousWithinAt

/-- The measure `dA_t(ω)` on `(0, T]`. -/
noncomputable def pathMeasure (ω : Ω) : Measure ℝ≥0 := (hA.pathStieltjes T ω).measure

theorem pathMeasure_Ioc (ω : Ω) (a b : ℝ≥0) :
    hA.pathMeasure T ω (Ioc a b) = ENNReal.ofReal (A (min b T) ω - A (min a T) ω) :=
  StieltjesFunction.measure_Ioc _ _ _

theorem pathMeasure_Iic (ω : Ω) (x : ℝ≥0) :
    hA.pathMeasure T ω (Iic x) = ENNReal.ofReal (A (min x T) ω) := by
  have h : Iic x = Icc 0 x := by
    ext y
    simp
  rw [pathMeasure, h, StieltjesFunction.measure_Icc,
    leftLim_eq_of_isBot (fun y ↦ (zero_le : (0 : ℝ≥0) ≤ y))]
  change ENNReal.ofReal (A (min x T) ω - A (min 0 T) ω) = _
  rw [zero_min, hA.zero, sub_zero]

theorem pathMeasure_univ (ω : Ω) : hA.pathMeasure T ω univ = ENNReal.ofReal (A T ω) := by
  have hmono : Monotone fun x : ℝ≥0 ↦ Iic x := fun _ _ h ↦ Iic_subset_Iic.2 h
  have h := tendsto_measure_iUnion_atTop (μ := hA.pathMeasure T ω) hmono
  rw [iUnion_Iic] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop T] with x hx
  rw [Function.comp_apply, pathMeasure_Iic, min_eq_right hx]

instance (ω : Ω) : IsFiniteMeasure (hA.pathMeasure T ω) :=
  ⟨by rw [pathMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The total mass density `1 + A_T`. -/
noncomputable def mass (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (A T ω)

theorem mass_ne_zero (ω : Ω) : mass A T ω ≠ 0 := by simp [mass]

theorem mass_ne_top (ω : Ω) : mass A T ω ≠ ∞ := by simp [mass]

include hA in
theorem measurable_mass : Measurable (mass A T) :=
  measurable_const.add (hA.measurable T).ennreal_ofReal

theorem measurable_pathMeasure : Measurable (hA.pathMeasure T) := by
  refine Measurable.measure_of_isPiSystem (S := range Iic)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨x, rfl⟩
    simp_rw [pathMeasure_Iic]
    exact (hA.measurable _).ennreal_ofReal
  · simp_rw [pathMeasure_univ]
    exact (hA.measurable _).ennreal_ofReal

/-- The path measures normalised to total mass at most one, as a finite kernel. -/
noncomputable def unitKernel : Kernel Ω ℝ≥0 where
  toFun ω := (mass A T ω)⁻¹ • hA.pathMeasure T ω
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact (hA.measurable_mass T).inv.mul
      ((Measure.measurable_coe hs).comp (hA.measurable_pathMeasure T))

instance : IsFiniteKernel (hA.unitKernel T) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun ω ↦ ?_⟩⟩
  change (mass A T ω)⁻¹ * hA.pathMeasure T ω univ ≤ 1
  rw [pathMeasure_univ, mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)

end IsIncreasingProcess

namespace IsBracket

open IsIncreasingProcess

variable (hA : IsBracket 𝓕 P M A) (T : ℝ≥0)

/-- **The Doléans measure** of the bracket `A` on `(0, T] × Ω`, on the predictable σ-algebra. -/
noncomputable def doleans : @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
  (((P ⊗ₘ hA.unitKernel T).withDensity fun z ↦ mass A T z.1).map Prod.swap).trim
    𝓕.predictable_le_prod

/-- The Doléans measure of a predictable set is the mean of the path measure of its section. -/
theorem doleans_apply [SFinite P] {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    hA.doleans T S = ∫⁻ ω, hA.pathMeasure T ω ((fun t ↦ (t, ω)) ⁻¹' S) ∂P := by
  have hS' : MeasurableSet S := 𝓕.predictable_le_prod S hS
  have hSw : MeasurableSet (Prod.swap ⁻¹' S : Set (Ω × ℝ≥0)) := measurable_swap hS'
  rw [doleans, trim_measurableSet_eq _ hS, Measure.map_apply measurable_swap hS',
    withDensity_apply _ hSw, ← lintegral_indicator hSw,
    Measure.lintegral_compProd (by
      exact (((hA.measurable_mass T).comp measurable_fst).indicator hSw))]
  refine lintegral_congr fun ω ↦ ?_
  have hsec : MeasurableSet ((fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' S) := measurable_prodMk_right hS'
  have h : (fun t : ℝ≥0 ↦ (Prod.swap ⁻¹' S : Set (Ω × ℝ≥0)).indicator
      (fun z ↦ mass A T z.1) (ω, t))
      = ((fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' S).indicator fun _ ↦ mass A T ω := rfl
  change ∫⁻ t, _ ∂((mass A T ω)⁻¹ • hA.pathMeasure T ω) = _
  rw [h, lintegral_indicator_const hsec, smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (mass_ne_zero T ω) (mass_ne_top T ω), one_mul]

theorem isFiniteMeasure_doleans [SFinite P] (hint : Integrable (A T) P) :
    IsFiniteMeasure (hA.doleans T) := by
  refine ⟨?_⟩
  rw [hA.doleans_apply T MeasurableSet.univ]
  simp only [preimage_univ, pathMeasure_univ]
  exact hint.lintegral_lt_top

/-- The Doléans measure is carried by `(0, T] × Ω`. -/
theorem ae_fst_mem_Ioc_doleans [SFinite P] : ∀ᵐ z ∂hA.doleans T, z.1 ∈ Ioc 0 T := by
  have hS : MeasurableSet[𝓕.predictable] (Ioc 0 T ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have h : hA.doleans T (Ioc 0 T ×ˢ univ)ᶜ = 0 := by
    rw [hA.doleans_apply T hS.compl]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
    have e : (fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' (Ioc 0 T ×ˢ univ)ᶜ = Iic 0 ∪ Ioi T := by
      ext t
      simp only [preimage_compl, mem_compl_iff, mem_preimage, mem_prod, mem_Ioc, mem_univ,
        and_true, mem_union, mem_Iic, mem_Ioi, not_and_or, not_lt, not_le]
    change hA.pathMeasure T ω ((fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' (Ioc 0 T ×ˢ univ)ᶜ) = 0
    rw [e]
    refine measure_union_null ?_ ?_
    · rw [pathMeasure_Iic, zero_min, hA.zero, ENNReal.ofReal_zero]
    · have hcover : Ioi T = ⋃ n : ℕ, Ioc T (T + n) := by
        ext t
        simp only [mem_Ioi, mem_iUnion, mem_Ioc, exists_and_left, iff_self_and]
        intro _
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact ⟨n, hn.trans le_add_self⟩
      rw [hcover]
      refine measure_iUnion_null fun n ↦ ?_
      rw [pathMeasure_Ioc, min_self, min_eq_right le_self_add, sub_self, ENNReal.ofReal_zero]
  have hsub : {z : ℝ≥0 × Ω | ¬z.1 ∈ Ioc 0 T} ⊆ (Ioc 0 T ×ˢ univ)ᶜ :=
    fun z hz h' ↦ hz h'.1
  exact ae_iff.2 (measure_mono_null hsub h)

/-- **Integration against the Doléans measure** is integration in time against `dA_t(ω)`, then
in `ω`. -/
theorem integral_doleans [SFinite P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ≥0 × Ω → E}
    (hg : StronglyMeasurable[𝓕.predictable] g) (hgi : Integrable g (hA.doleans T)) :
    ∫ z, g z ∂hA.doleans T = ∫ ω, ∫ t, g (t, ω) ∂hA.pathMeasure T ω ∂P := by
  have hg' : StronglyMeasurable g := hg.mono 𝓕.predictable_le_prod
  have hi := integrable_of_integrable_trim 𝓕.predictable_le_prod hgi
  rw [doleans, ← integral_trim _ hg, integral_map measurable_swap.aemeasurable
    hg'.aestronglyMeasurable]
  have hi' : Integrable (fun z : Ω × ℝ≥0 ↦ g z.swap)
      ((P ⊗ₘ hA.unitKernel T).withDensity fun z ↦ mass A T z.1) :=
    (integrable_map_measure hg'.aestronglyMeasurable measurable_swap.aemeasurable).1 hi
  have hd : Measurable fun z : Ω × ℝ≥0 ↦ mass A T z.1 :=
    (hA.measurable_mass T).comp measurable_fst
  have hdt : ∀ᵐ z ∂(P ⊗ₘ hA.unitKernel T), mass A T z.1 < ∞ :=
    .of_forall fun z ↦ (mass_ne_top T _).lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hd hdt]
  rw [integrable_withDensity_iff_integrable_smul' hd hdt] at hi'
  rw [Measure.integral_compProd hi']
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change ∫ t, (mass A T ω).toReal • g (t, ω) ∂((mass A T ω)⁻¹ • hA.pathMeasure T ω) = _
  rw [integral_smul, integral_smul_measure, smul_smul, ENNReal.toReal_inv,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨mass_ne_zero T ω, mass_ne_top T ω⟩), one_smul]

/-- A bounded weight `W` known at `a`, on the time band `(a, b]`: its integral against the
Doléans measure is `E[W (A_b − A_a)]`. -/
theorem integral_doleans_band [SFinite P] (hint : Integrable (A T) P) {a b : ℝ≥0} (hab : a ≤ b)
    (hbT : b ≤ T) {W : Ω → ℝ} (hW : StronglyMeasurable[𝓕 a] W) {C : ℝ} (hC : ∀ ω, ‖W ω‖ ≤ C) :
    ∫ z, (Ioc a b).indicator (fun _ ↦ W z.2) z.1 ∂hA.doleans T
      = ∫ ω, W ω * (A b ω - A a ω) ∂P := by
  have := hA.isFiniteMeasure_doleans T hint
  set g : ℝ≥0 × Ω → ℝ := fun z ↦ (Ioc a b).indicator (fun _ ↦ W z.2) z.1 with hg
  have hgm : StronglyMeasurable[𝓕.predictable] g :=
    stronglyMeasurable_predictable_band a b hW
  have hgb (z : ℝ≥0 × Ω) : ‖g z‖ ≤ ‖C‖ := by
    refine (norm_indicator_le_norm_self (fun _ ↦ W z.2) z.1).trans ?_
    exact (hC z.2).trans (le_abs_self C)
  have hgi : Integrable g (hA.doleans T) :=
    Integrable.of_bound hgm.aestronglyMeasurable ‖C‖ (.of_forall hgb)
  rw [hA.integral_doleans T hgm hgi]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change ∫ t, (Ioc a b).indicator (fun _ ↦ W ω) t ∂hA.pathMeasure T ω = _
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, pathMeasure_Ioc,
    min_eq_left hbT, min_eq_left (hab.trans hbT),
    ENNReal.toReal_ofReal (sub_nonneg.2 (hA.mono ω hab)), smul_eq_mul, mul_comm]

/-- **For the clock `A_t = t` the Doléans measure is the time-probability product measure.** -/
theorem doleans_eq_trimMeasureT [IsProbabilityMeasure P] (hclock : ∀ t ω, A t ω = t) :
    hA.doleans T = trimMeasureT (μ := P) T 𝓕 := by
  have hpath (ω : Ω) : hA.pathMeasure T ω = timeMeasureT T := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    have h : Iic x ∩ Ioc 0 T = Ioc 0 (min x T) := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
      tauto
    rw [pathMeasure_Iic, hclock, timeMeasureT, Measure.restrict_apply measurableSet_Iic, h,
      ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero]
  refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
  rw [hA.doleans_apply T hS, trimMeasureT, trim_measurableSet_eq _ hS,
    Measure.prod_apply_symm (𝓕.predictable_le_prod S hS)]
  simp only [hpath]

end IsBracket

end MathFinLib
