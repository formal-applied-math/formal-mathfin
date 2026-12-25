/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Martingales.Semimartingale.ElementaryIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictable
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Increasing processes and their Doléans measure

An increasing process `A` is adapted, starts at `0` and has right-continuous nondecreasing paths,
which may jump. Stopped at a horizon `T`, each path is the distribution function of a finite measure
`dA_t(ω)` on `(0, T]`. The Doléans measure is the measure on the predictable σ-algebra obtained by
integrating those path measures over `ω`, `ν(S) = E[∫ 1_S(t, ω) dA_t(ω)]`, so that
`ν((a, b] × F) = E[1_F (A_{b∧T} − A_{a∧T})]` for `F` known at `a`. It is finite when `A_T` is
integrable. For the clock `A_t = t` of Brownian motion it is the product of Lebesgue measure on
`(0, T]` with `P`, read on the predictable σ-algebra. The integral `∫ H dA` over `(0, t]` is taken
path by path; for a predictable `H` which is bounded on bounded time intervals along the path it is
càdlàg in `t`, and its jump at `t` is `H t` times the jump of `A`.

BrownianMotion has a Stieltjes function and a kernel for adapted right-continuous monotone paths
(`StieltjesFunction.rightContMono`, `StieltjesFunction.kernelOfRightContAdaptedMono`). The path
measures here are the library's own older ones, which are cut at the horizon.

The increasing processes with continuous paths, `IsIncreasingProcess`, are a special case. A bracket
of a continuous martingale is one of them, and its Doléans measure is the one of this module.

## Main definitions

* `IsCadlagIncreasing`: increasing processes, jumps allowed.
* `IsCadlagIncreasing.pathStieltjes`: the path `t ↦ A_{t∧T}` as a Stieltjes function.
* `IsCadlagIncreasing.pathMeasure`: the measure `dA_t(ω)` on `(0, T]`.
* `IsCadlagIncreasing.doleans`: the Doléans measure on the predictable σ-algebra.
* `IsCadlagIncreasing.pathIntegral`: `∫ H(s, ω) dA_s(ω)` over `(0, t]`.

## Main results

* `IsCadlagIncreasing.lintegral_doleans`, `IsCadlagIncreasing.integral_doleans`: integration against
  the Doléans measure is integration in `t` against `dA_t(ω)`, then in `ω`.
* `IsCadlagIncreasing.pathMeasure_eq_timeMeasureT`, `IsCadlagIncreasing.doleans_eq_trimMeasureT`:
  for `A_t = t` the path measure is Lebesgue measure, and the Doléans measure is the
  time-probability product measure.
* `IsCadlagIncreasing.stronglyAdapted_pathIntegral`, `IsCadlagIncreasing.isCadlag_pathIntegral`: the
  integral is adapted and càdlàg.
* `IsCadlagIncreasing.pathIntegral_sub_leftLim`: the jumps of the integral.
* `IsCadlagIncreasing.pathIntegral_simple`: on simple integrands it is the elementary sum.
* `isCadlag_setIntegral_Iic`, `continuous_setIntegral_Iic`: a primitive is càdlàg, and continuous if
  the measure has no atoms.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.2
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], chapter 0, §4

## Tags

Doléans measure, increasing process, càdlàg, predictable σ-algebra, quadratic variation, Stieltjes
measure, Lebesgue–Stieltjes integral, MSC 60H05, MSC 60G07, MSC 28A25
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B C : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ}

/-- The left limit of the primitive `t ↦ ∫_{[0,t]} g dν` at `x` is the integral over `[0, x)`. -/
theorem tendsto_setIntegral_Iic_left {ν : Measure ℝ≥0} {g : ℝ≥0 → ℝ} (hg : Integrable g ν)
    (x : ℝ≥0) : Tendsto (fun t ↦ ∫ s in Iic t, g s ∂ν) (𝓝[<] x) (𝓝 (∫ s in Iio x, g s ∂ν)) := by
  refine tendsto_setIntegral_of_eventually_mem_iff hg (fun _ ↦ measurableSet_Iic) measurableSet_Iio
    fun s ↦ ?_
  rcases lt_or_ge s x with hs | hs
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)] with t ht
    exact iff_of_true (le_of_lt ht) hs
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_false (not_le.2 (lt_of_lt_of_le ht hs)) (not_lt.2 hs)

/-- The primitive `t ↦ ∫_{[0,t]} g dν` of an integrable function on `ℝ≥0` is càdlàg. -/
theorem isCadlag_setIntegral_Iic {ν : Measure ℝ≥0} {g : ℝ≥0 → ℝ} (hg : Integrable g ν) :
    IsCadlag fun t ↦ ∫ s in Iic t, g s ∂ν := by
  refine ⟨fun x ↦ tendsto_setIntegral_of_eventually_mem_iff hg (fun _ ↦ measurableSet_Iic)
      measurableSet_Iic fun s ↦ ?_,
    fun x ↦ ⟨_, tendsto_setIntegral_Iic_left hg x⟩⟩
  rcases le_or_gt s x with hs | hs
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_true (hs.trans (le_of_lt ht)) hs
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with t ht
    exact iff_of_false (not_le.2 ht) (not_le.2 hs)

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

/-- `A` is an **increasing process**, jumps allowed: adapted, started at `0`, with right-continuous
nondecreasing paths. -/
structure IsCadlagIncreasing (𝓕 : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 A
  rightContinuous : ∀ ω, IsRightContinuous (A · ω)
  zero : ∀ ω, A 0 ω = 0
  mono : ∀ ω, Monotone (A · ω)

/-- The time is an increasing process. -/
theorem isCadlagIncreasing_time : IsCadlagIncreasing 𝓕 fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) :=
  ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ NNReal.continuous_coe.isRightContinuous, fun _ ↦ rfl,
    fun _ ↦ NNReal.coe_mono⟩

/-- An increasing process frozen at the date `T` is increasing, over every filtration `𝓖` which
knows the frozen values. For `𝓖 = 𝓕` the values are known because `min t T ≤ t`; the constant
filtration `𝓖 t = 𝓕 T` turns `A` up to `T` into a process over a single σ-algebra. -/
theorem IsCadlagIncreasing.min_const (hA : IsCadlagIncreasing 𝓕 A) (T : ℝ≥0)
    {m : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 m}
    (h : StronglyAdapted 𝓖 fun t ↦ A (min t T)) : IsCadlagIncreasing 𝓖 fun t ↦ A (min t T) where
  adapted := h
  rightContinuous ω := (hA.rightContinuous ω).comp_of_monotone_of_continuous
    (fun _ _ h ↦ min_le_min_right T h) (continuous_id.min continuous_const)
  zero ω := by simp only [zero_min, hA.zero]
  mono ω _ _ h := hA.mono ω (min_le_min_right T h)

namespace IsCadlagIncreasing

variable (hA : IsCadlagIncreasing 𝓕 A) (T : ℝ≥0)

section Basic

include hA

theorem cadlag (ω : Ω) : IsCadlag (A · ω) :=
  ⟨hA.rightContinuous ω, fun x ↦ ⟨_, (hA.mono ω).tendsto_nhdsLT x⟩⟩

theorem nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ A t ω := (hA.zero ω).symm.trans_le (hA.mono ω zero_le)

theorem measurable (t : ℝ≥0) : Measurable (A t) := ((hA.adapted t).mono (𝓕.le t)).measurable

theorem add (hB : IsCadlagIncreasing 𝓕 B) : IsCadlagIncreasing 𝓕 (A + B) where
  adapted := hA.adapted.add hB.adapted
  rightContinuous ω := (hA.rightContinuous ω).add (hB.rightContinuous ω)
  zero ω := by simp [hA.zero, hB.zero]
  mono ω := (hA.mono ω).add (hB.mono ω)

theorem const_smul {c : ℝ} (hc : 0 ≤ c) : IsCadlagIncreasing 𝓕 (c • A) where
  adapted t := (hA.adapted t).const_smul c
  rightContinuous ω := (hA.rightContinuous ω).const_smul c
  zero ω := by simp [hA.zero]
  mono ω _ _ h := mul_le_mul_of_nonneg_left (hA.mono ω h) hc

omit hA in
/-- A finite sum of increasing processes is increasing. -/
theorem sum {κ : Type*} {C : κ → ℝ≥0 → Ω → ℝ} (s : Finset κ)
    (h : ∀ k, IsCadlagIncreasing 𝓕 (C k)) : IsCadlagIncreasing 𝓕 (∑ k ∈ s, C k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ ↦ stronglyMeasurable_zero, fun _ _ ↦ continuousWithinAt_const, fun _ ↦ rfl,
      fun _ _ _ _ ↦ le_rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k).add ih

end Basic

/-! ### The path measures -/

/-- The path `t ↦ A_{t∧T}(ω)` as a Stieltjes function. -/
def pathStieltjes (ω : Ω) : StieltjesFunction ℝ≥0 where
  toFun t := A (min t T) ω
  mono' _ _ h := hA.mono ω (min_le_min h le_rfl)
  right_continuous' t := continuousWithinAt_Ioi_iff_Ici.1
    ((hA.rightContinuous ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min h le_rfl)
      (continuous_id.min continuous_const) t)

/-- The measure `dA_t(ω)` on `(0, T]`. -/
noncomputable def pathMeasure (ω : Ω) : Measure ℝ≥0 := (hA.pathStieltjes T ω).measure

/-- The mass of a time band `(a, b]` is the increment of `A` over its part up to `T`. -/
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

/-- The path measure depends only on the path up to `T`. -/
theorem pathMeasure_congr {𝓖 : Filtration ℝ≥0 mΩ} (hB : IsCadlagIncreasing 𝓖 B) {ω : Ω}
    (h : ∀ s ≤ T, A s ω = B s ω) : hA.pathMeasure T ω = hB.pathMeasure T ω :=
  Measure.ext_of_Iic _ _ fun x ↦ by
    rw [hA.pathMeasure_Iic, hB.pathMeasure_Iic, h _ (min_le_right x T)]

/-- The path measure is additive in the process. -/
theorem pathMeasure_add (hB : IsCadlagIncreasing 𝓕 B) (T : ℝ≥0) (ω : Ω) :
    (hA.add hB).pathMeasure T ω = hA.pathMeasure T ω + hB.pathMeasure T ω := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [add_apply, pathMeasure_Iic, hA.pathMeasure_Iic, hB.pathMeasure_Iic]
  exact ENNReal.ofReal_add (hA.nonneg _ ω) (hB.nonneg _ ω)

/-- The measure `dA` on `(0, t]` is the restriction of the one on `(0, T]`. -/
theorem pathMeasure_eq_restrict {t T : ℝ≥0} (htT : t ≤ T) (ω : Ω) :
    hA.pathMeasure t ω = (hA.pathMeasure T ω).restrict (Iic t) := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, hA.pathMeasure_Iic,
    hA.pathMeasure_Iic, min_eq_left ((min_le_right x t).trans htT)]

/-- The path measure is carried by `(0, T]`. -/
theorem ae_mem_Ioc_pathMeasure (ω : Ω) : ∀ᵐ s ∂hA.pathMeasure T ω, s ∈ Ioc 0 T := by
  have h0 : ∀ᵐ s ∂hA.pathMeasure T ω, s ∉ Iic 0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hA.pathMeasure_Iic, zero_min, hA.zero, ENNReal.ofReal_zero]
  have ht : ∀ᵐ s ∂hA.pathMeasure T ω, s ∈ Iic T := by
    rw [hA.pathMeasure_eq_restrict le_rfl]
    exact ae_restrict_mem measurableSet_Iic
  filter_upwards [h0, ht] with s h1 h2 using ⟨not_le.1 h1, h2⟩

/-- The path measure depends measurably on `ω`. -/
theorem measurable_pathMeasure : Measurable (hA.pathMeasure T) := by
  refine Measurable.measure_of_isPiSystem (S := range Iic)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨x, rfl⟩
    simp_rw [pathMeasure_Iic]
    exact (hA.measurable _).ennreal_ofReal
  · simp_rw [pathMeasure_univ]
    exact (hA.measurable _).ennreal_ofReal

/-- The total mass density `1 + A_T`. -/
noncomputable def mass (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (A T ω)

theorem mass_ne_zero (ω : Ω) : mass A T ω ≠ 0 := by simp [mass]

theorem mass_ne_top (ω : Ω) : mass A T ω ≠ ∞ := by simp [mass]

include hA in
theorem measurable_mass : Measurable (mass A T) :=
  measurable_const.add (hA.measurable T).ennreal_ofReal

/-- The path measures normalised to total mass at most one, as a finite kernel. -/
noncomputable def unitKernel : Kernel Ω ℝ≥0 where
  toFun ω := (mass A T ω)⁻¹ • hA.pathMeasure T ω
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact (hA.measurable_mass T).inv.mul
      ((Measure.measurable_coe hs).comp (hA.measurable_pathMeasure T))

theorem unitKernel_univ_le_one (ω : Ω) : hA.unitKernel T ω univ ≤ 1 := by
  change (mass A T ω)⁻¹ * hA.pathMeasure T ω univ ≤ 1
  rw [pathMeasure_univ, mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)

instance : IsFiniteKernel (hA.unitKernel T) :=
  ⟨⟨1, ENNReal.one_lt_top, hA.unitKernel_univ_le_one T⟩⟩

theorem mass_mul_lintegral_unitKernel (f : ℝ≥0 → ℝ≥0∞) (ω : Ω) :
    mass A T ω * ∫⁻ t, f t ∂hA.unitKernel T ω = ∫⁻ t, f t ∂hA.pathMeasure T ω := by
  change mass A T ω * ∫⁻ t, f t ∂((mass A T ω)⁻¹ • hA.pathMeasure T ω) = _
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (mass_ne_zero T ω) (mass_ne_top T ω), one_mul]

theorem measurable_lintegral_pathMeasure {f : ℝ≥0 × Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω ↦ ∫⁻ t, f (t, ω) ∂hA.pathMeasure T ω := by
  simp only [← hA.mass_mul_lintegral_unitKernel]
  exact (hA.measurable_mass T).mul
    (Measurable.lintegral_kernel_prod_right' (hf.comp measurable_swap))

/-! ### The Doléans measure -/

/-- **The Doléans measure** `S ↦ E[∫_{(0,T]} 1_S(t, ω) dA_t(ω)]` of an increasing process, on the
predictable σ-algebra. -/
noncomputable def doleans (P : Measure Ω) : @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
  (((P ⊗ₘ hA.unitKernel T).withDensity fun z ↦ mass A T z.1).map Prod.swap).trim
    𝓕.predictable_le_prod

/-- Integration against the Doléans measure is integration in time against `dA_t(ω)`, then in
`ω`. -/
theorem lintegral_doleans [SFinite P] {f : ℝ≥0 × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f) :
    ∫⁻ z, f z ∂hA.doleans T P = ∫⁻ ω, ∫⁻ t, f (t, ω) ∂hA.pathMeasure T ω ∂P := by
  have hf' : Measurable f := hf.mono 𝓕.predictable_le_prod le_rfl
  have hm : Measurable fun z : Ω × ℝ≥0 ↦ mass A T z.1 := (hA.measurable_mass T).comp measurable_fst
  have hs : Measurable fun z : Ω × ℝ≥0 ↦ f z.swap := hf'.comp measurable_swap
  rw [doleans, lintegral_trim _ hf, lintegral_map hf' measurable_swap,
    lintegral_withDensity_eq_lintegral_mul _ hm hs, Measure.lintegral_compProd (hm.mul hs)]
  refine lintegral_congr fun ω ↦ ?_
  change ∫⁻ t, mass A T ω * f (t, ω) ∂hA.unitKernel T ω = _
  rw [lintegral_const_mul' _ _ (mass_ne_top T ω), hA.mass_mul_lintegral_unitKernel]

/-- The Doléans measure of a predictable set is the mean of the path measure of its section. -/
theorem doleans_apply [SFinite P] {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    hA.doleans T P S = ∫⁻ ω, hA.pathMeasure T ω ((fun t ↦ (t, ω)) ⁻¹' S) ∂P := by
  have h := hA.lintegral_doleans T (P := P)
    ((@measurable_const _ _ _ 𝓕.predictable (1 : ℝ≥0∞)).indicator hS)
  rw [@lintegral_indicator_const _ 𝓕.predictable _ _ hS, one_mul] at h
  rw [h]
  refine lintegral_congr fun ω ↦ ?_
  exact (lintegral_indicator_const (measurable_prodMk_right (𝓕.predictable_le_prod S hS)) 1).trans
    (one_mul _)

/-- The Doléans measure on `(0, T]` is finite when `A T` is integrable. -/
theorem isFiniteMeasure_doleans [SFinite P] (hint : Integrable (A T) P) :
    IsFiniteMeasure (hA.doleans T P) := by
  refine ⟨?_⟩
  rw [hA.doleans_apply T MeasurableSet.univ]
  simp only [preimage_univ, pathMeasure_univ]
  exact hint.lintegral_lt_top

/-- The Doléans measure is carried by `(0, T] × Ω`. -/
theorem ae_fst_mem_Ioc_doleans [SFinite P] : ∀ᵐ z ∂hA.doleans T P, z.1 ∈ Ioc 0 T := by
  have hS : MeasurableSet[𝓕.predictable] (Ioc 0 T ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have h : hA.doleans T P (Ioc 0 T ×ˢ univ)ᶜ = 0 := by
    rw [hA.doleans_apply T hS.compl]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
    have hsub : (fun t ↦ (t, ω)) ⁻¹' (Ioc 0 T ×ˢ (univ : Set Ω))ᶜ ⊆ {t | t ∉ Ioc 0 T} := by
      intro t ht h
      exact ht ⟨h, mem_univ ω⟩
    exact measure_mono_null hsub (ae_iff.1 (hA.ae_mem_Ioc_pathMeasure T ω))
  have hsub : {z : ℝ≥0 × Ω | z.1 ∉ Ioc 0 T} ⊆ (Ioc 0 T ×ˢ univ)ᶜ := by
    intro z hz h'
    exact hz h'.1
  exact ae_iff.2 (measure_mono_null hsub h)

/-- **Integration against the Doléans measure**, for an integrable function with values in a normed
space: first in time against `dA_t(ω)`, then in `ω`. -/
theorem integral_doleans [SFinite P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 × Ω → E} (hg : StronglyMeasurable[𝓕.predictable] g)
    (hgi : Integrable g (hA.doleans T P)) :
    ∫ z, g z ∂hA.doleans T P = ∫ ω, ∫ t, g (t, ω) ∂hA.pathMeasure T ω ∂P := by
  have hg' : StronglyMeasurable g := hg.mono 𝓕.predictable_le_prod
  have hi := integrable_of_integrable_trim 𝓕.predictable_le_prod hgi
  rw [doleans, ← integral_trim _ hg, integral_map measurable_swap.aemeasurable
    hg'.aestronglyMeasurable]
  have hi' : Integrable (fun z : Ω × ℝ≥0 ↦ g z.swap)
      ((P ⊗ₘ hA.unitKernel T).withDensity fun z ↦ mass A T z.1) :=
    (integrable_map_measure hg'.aestronglyMeasurable measurable_swap.aemeasurable).1 hi
  have hd : Measurable fun z : Ω × ℝ≥0 ↦ mass A T z.1 := (hA.measurable_mass T).comp measurable_fst
  have hdt : ∀ᵐ z ∂(P ⊗ₘ hA.unitKernel T), mass A T z.1 < ∞ :=
    .of_forall fun z ↦ (mass_ne_top T _).lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hd hdt]
  rw [integrable_withDensity_iff_integrable_smul' hd hdt] at hi'
  rw [Measure.integral_compProd hi']
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change ∫ t, (mass A T ω).toReal • g (t, ω) ∂((mass A T ω)⁻¹ • hA.pathMeasure T ω) = _
  rw [integral_smul, integral_smul_measure, smul_smul, ENNReal.toReal_inv,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨mass_ne_zero T ω, mass_ne_top T ω⟩), one_smul]

/-- For the clock `A_t = t` the path measure is Lebesgue measure on `(0, T]`. -/
theorem pathMeasure_eq_timeMeasureT {ω : Ω} (hclock : ∀ t, A t ω = t) :
    hA.pathMeasure T ω = timeMeasureT T := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have h : Iic x ∩ Ioc 0 T = Ioc 0 (min x T) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [pathMeasure_Iic, hclock, timeMeasureT, Measure.restrict_apply measurableSet_Iic, h,
    ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero]

/-- **For the clock `A_t = t` the Doléans measure is the time-probability product measure.** -/
theorem doleans_eq_trimMeasureT [IsProbabilityMeasure P] (hclock : ∀ t ω, A t ω = t) :
    hA.doleans T P = trimMeasureT (μ := P) T 𝓕 := by
  have hpath (ω : Ω) := hA.pathMeasure_eq_timeMeasureT T fun t ↦ hclock t ω
  refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
  rw [hA.doleans_apply T hS, trimMeasureT, trim_measurableSet_eq _ hS,
    Measure.prod_apply_symm (𝓕.predictable_le_prod S hS)]
  simp only [hpath]

/-! ### The integral along a path -/

/-- `∫ H(s, ω) dA_s(ω)` over `(0, t]`. The value of `H` at time `0` does not matter, see
`pathIntegral_congr`. As for every Bochner integral the value is `0` if `H` is not integrable along
the path; it is integrable when `H` is predictable and bounded on bounded time intervals along the
path, see `integrable_pathMeasure`. -/
noncomputable def pathIntegral (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s, H (s, ω) ∂hA.pathMeasure t ω

/-- A predictable process which is bounded on bounded time intervals along a path is integrable
along it. -/
theorem integrable_pathMeasure (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) (t : ℝ≥0) :
    Integrable (fun s ↦ H (s, ω)) (hA.pathMeasure t ω) := by
  obtain ⟨c, hc⟩ := hb t
  have hm : StronglyMeasurable fun s ↦ H (s, ω) :=
    (hH.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  exact Integrable.of_bound hm.aestronglyMeasurable c
    ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ hc s hs)

/-- Only the values of `H` on `(0, t]` matter. -/
theorem pathIntegral_congr {t : ℝ≥0} {ω : Ω} (h : ∀ s ∈ Ioc 0 t, H (s, ω) = G (s, ω)) :
    hA.pathIntegral H t ω = hA.pathIntegral G t ω :=
  integral_congr_ae ((hA.ae_mem_Ioc_pathMeasure t ω).mono h)

theorem pathIntegral_zero (H : ℝ≥0 × Ω → ℝ) (ω : Ω) : hA.pathIntegral H 0 ω = 0 := by
  have h : hA.pathMeasure 0 ω = 0 := by
    rw [← Measure.measure_univ_eq_zero, hA.pathMeasure_univ, hA.zero, ENNReal.ofReal_zero]
  rw [pathIntegral, h, integral_zero_measure]

/-- The integral of a predictable process is adapted. -/
theorem stronglyAdapted_pathIntegral (hH : StronglyMeasurable[𝓕.predictable] H) :
    StronglyAdapted 𝓕 (hA.pathIntegral H) := fun t ↦ by
  -- the process frozen at `t`, as an increasing process over the single σ-algebra `𝓕 t`
  have hB : @IsCadlagIncreasing Ω (𝓕 t) (Filtration.const ℝ≥0 (𝓕 t) le_rfl)
      fun s ω ↦ A (min s t) ω :=
    @IsCadlagIncreasing.mk Ω (𝓕 t) (Filtration.const ℝ≥0 (𝓕 t) le_rfl) _
      (fun s ↦ (hA.adapted (min s t)).mono (𝓕.mono (min_le_right s t)))
      (fun ω ↦ (hA.rightContinuous ω).comp_of_monotone_of_continuous
        (fun _ _ h ↦ min_le_min h le_rfl) (continuous_id.min continuous_const))
      (fun ω ↦ by simp only [zero_min, hA.zero])
      (fun ω _ _ h ↦ hA.mono ω (min_le_min h le_rfl))
  set K := @unitKernel Ω (𝓕 t) _ _ hB t with hK
  have hKf : @IsFiniteKernel Ω ℝ≥0 (𝓕 t) _ K := by
    rw [hK]
    infer_instance
  have hprog : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
      fun p : Iic t × Ω ↦ H (p.1, p.2) :=
    (show IsStronglyPredictable 𝓕 (Function.curry H) from hH).isStronglyProgressive t
  have hH' : StronglyMeasurable[(𝓕 t).prod inferInstance]
      fun q : Ω × ℝ≥0 ↦ H (min q.2 t, q.1) := by
    let : MeasurableSpace Ω := 𝓕 t
    exact hprog.comp_measurable (g := fun q : Ω × ℝ≥0 ↦
        ((⟨min q.2 t, min_le_right _ _⟩ : Iic t), q.1))
      (((measurable_snd.min measurable_const).subtype_mk).prodMk measurable_fst)
  have hint : StronglyMeasurable[𝓕 t] fun ω ↦ ∫ s, H (min s t, ω) ∂K ω := by
    let : MeasurableSpace Ω := 𝓕 t
    exact hH'.integral_kernel_prod_right'
  have hmass : Measurable[𝓕 t] (mass (fun s ω ↦ A (min s t) ω) t) := by
    refine measurable_const.add (Measurable.ennreal_ofReal ?_)
    exact ((hA.adapted (min t t)).mono (𝓕.mono (min_le_right t t))).measurable
  have e : hA.pathIntegral H t = fun ω ↦ (mass (fun s ω ↦ A (min s t) ω) t ω).toReal
      * ∫ s, H (min s t, ω) ∂K ω := by
    funext ω
    have hμ : @pathMeasure Ω (𝓕 t) _ _ hB t ω = hA.pathMeasure t ω := by
      refine Measure.ext_of_Iic _ _ fun x ↦ ?_
      rw [@pathMeasure_Iic Ω (𝓕 t) _ _ hB, hA.pathMeasure_Iic, min_assoc, min_self]
    have hKω : K ω = (mass (fun s ω ↦ A (min s t) ω) t ω)⁻¹ • hA.pathMeasure t ω := by
      rw [← hμ]
      rfl
    rw [hKω, integral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.toReal_inv,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨mass_ne_zero t ω, mass_ne_top t ω⟩), one_mul]
    refine integral_congr_ae ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ ?_)
    change H (s, ω) = H (min s t, ω)
    rw [min_eq_left hs.2]
  rw [e]
  exact hmass.ennreal_toReal.stronglyMeasurable.mul hint

/-- Let `H` be predictable. Along a path on which `H` is bounded on bounded time intervals the
integral is càdlàg. -/
theorem isCadlag_pathIntegral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : IsCadlag fun t ↦ hA.pathIntegral H t ω := by
  have h (x : ℝ≥0) := isCadlag_setIntegral_Iic (hA.integrable_pathMeasure hH hb (x + 1))
  have e (x : ℝ≥0) : ∀ᶠ t in 𝓝 x, ∫ s in Iic t, H (s, ω) ∂hA.pathMeasure (x + 1) ω
      = hA.pathIntegral H t ω := by
    filter_upwards [Iio_mem_nhds (lt_add_one x)] with t ht
    rw [pathIntegral, hA.pathMeasure_eq_restrict (le_of_lt ht)]
  refine ⟨fun x ↦ ?_, fun x ↦ ((h x).tendsto_nhdsLT x).imp fun l hl ↦
    hl.congr' ((e x).filter_mono nhdsWithin_le_nhds)⟩
  have h1 := (h x).isRightContinuous x
  rw [ContinuousWithinAt, (e x).self_of_nhds] at h1
  exact h1.congr' ((e x).filter_mono nhdsWithin_le_nhds)

/-- **The jump of the integral** at `t` is `H t` times the jump of `A`, for a predictable `H` which
is bounded on bounded time intervals along the path. -/
theorem pathIntegral_sub_leftLim (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) (t : ℝ≥0) :
    hA.pathIntegral H t ω - Function.leftLim (hA.pathIntegral H · ω) t
      = H (t, ω) * (A t ω - Function.leftLim (A · ω) t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [leftLim_eq_of_isBot (fun _ ↦ zero_le), leftLim_eq_of_isBot (fun _ ↦ zero_le), sub_self,
      sub_self, mul_zero]
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
  have hi := hA.integrable_pathMeasure hH hb t
  -- the atom of the path measure at `t`
  have hatom : (hA.pathMeasure t ω).real {t} = A t ω - Function.leftLim (A · ω) t := by
    have h : Function.leftLim (hA.pathStieltjes t ω) t = Function.leftLim (A · ω) t :=
      leftLim_eq_of_tendsto (((hA.cadlag ω).tendsto_nhdsLT_leftLim t).congr' (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        exact congrArg (A · ω) (min_eq_left hs.le).symm))
    rw [measureReal_def, pathMeasure, StieltjesFunction.measure_singleton, h]
    change (ENNReal.ofReal (A (min t t) ω - _)).toReal = _
    rw [min_self, ENNReal.toReal_ofReal (sub_nonneg.2 ((hA.mono ω).leftLim_le le_rfl))]
  have hleft : Function.leftLim (hA.pathIntegral H · ω) t
      = ∫ s in Iio t, H (s, ω) ∂hA.pathMeasure t ω :=
    leftLim_eq_of_tendsto (tendsto_setIntegral_Iic_left hi t |>.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [pathIntegral, hA.pathMeasure_eq_restrict (le_of_lt hs)]))
  have hsplit : hA.pathIntegral H t ω = (∫ s in Iio t, H (s, ω) ∂hA.pathMeasure t ω)
      + (hA.pathMeasure t ω).real {t} * H (t, ω) := by
    have h1 := setIntegral_union (s := Iio t) (t := {t}) (disjoint_singleton_right.2 (lt_irrefl t))
      (measurableSet_singleton t) hi.integrableOn hi.integrableOn
    rw [integral_singleton, Iio_union_right, smul_eq_mul] at h1
    rw [← h1]
    exact congrArg (fun μ ↦ ∫ s, H (s, ω) ∂μ) (hA.pathMeasure_eq_restrict le_rfl ω)
  rw [hsplit, hleft, hatom]
  ring

/-- The integral of a nonnegative predictable `H` is nondecreasing along a path on which `H` is
bounded on bounded time intervals. -/
theorem monotone_pathIntegral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) (h0 : ∀ z, 0 ≤ H z) : Monotone fun t ↦ hA.pathIntegral H t ω := by
  intro s t hst
  change ∫ u, H (u, ω) ∂hA.pathMeasure s ω ≤ ∫ u, H (u, ω) ∂hA.pathMeasure t ω
  rw [hA.pathMeasure_eq_restrict hst]
  exact setIntegral_le_integral (hA.integrable_pathMeasure hH hb t) (.of_forall fun _ ↦ h0 _)

theorem pathIntegral_add (hH : StronglyMeasurable[𝓕.predictable] H)
    (hG : StronglyMeasurable[𝓕.predictable] G) {ω : Ω} (hb : IsPathBounded H ω)
    (hb' : IsPathBounded G ω) (t : ℝ≥0) :
    hA.pathIntegral (H + G) t ω = hA.pathIntegral H t ω + hA.pathIntegral G t ω :=
  integral_add (hA.integrable_pathMeasure hH hb t) (hA.integrable_pathMeasure hG hb' t)

theorem pathIntegral_smul (a : ℝ) (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    hA.pathIntegral (a • H) t ω = a * hA.pathIntegral H t ω :=
  integral_const_mul a _

/-- On a band `(a, b]` the integral is the increment of `A`. -/
theorem pathIntegral_band (a b : ℝ≥0) (hab : a ≤ b) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    ∫ s, (Ioc a b).indicator (fun _ ↦ c) s ∂hA.pathMeasure t ω
      = c * (A (min b t) ω - A (min a t) ω) := by
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, hA.pathMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hA.mono ω (min_le_min hab le_rfl))), smul_eq_mul,
    mul_comm]

/-- On a simple integrand the integral is the elementary sum. -/
theorem pathIntegral_simple (V : SimpleProcess ℝ 𝓕) (t : ℝ≥0) (ω : Ω) :
    hA.pathIntegral (Function.uncurry ⇑V) t ω
      = SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V A t ω := by
  have e : (fun s ↦ Function.uncurry ⇑V (s, ω)) =ᵐ[hA.pathMeasure t ω]
      fun s ↦ ∑ p ∈ V.value.support, (Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) s := by
    filter_upwards [hA.ae_mem_Ioc_pathMeasure t ω] with s hs
    have h0 : s ∉ ({⊥} : Set ℝ≥0) := fun h ↦ hs.1.ne' h
    rw [Function.uncurry_apply_pair, SimpleProcess.apply_eq, indicator_of_notMem h0, zero_add]
    rfl
  have hi (p : ℝ≥0 × ℝ≥0) : Integrable
      ((Ioc p.1 p.2).indicator fun _ ↦ V.value p ω) (hA.pathMeasure t ω) :=
    (integrable_const _).indicator measurableSet_Ioc
  rw [pathIntegral, integral_congr_ae e, integral_finsetSum _ fun p _ ↦ hi p, simpleIntegral_apply]
  exact Finset.sum_congr rfl fun p hp ↦
    hA.pathIntegral_band p.1 p.2 (V.le_of_mem_support_value p hp) _ t ω

end IsCadlagIncreasing

end MathFinLib
