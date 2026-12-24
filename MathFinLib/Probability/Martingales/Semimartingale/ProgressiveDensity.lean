/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.Compensator
public import MathFinLib.Probability.Martingales.Semimartingale.JumpSeries
public import MathFinLib.Probability.Martingales.Semimartingale.OptionalIntegral

/-!
# Increasing processes with a progressive density

Let `A` be an adapted càdlàg process which increases from `0`. For a predictable `K` the library has
the process `∫ K dA` and the Doléans measure of `A` on the predictable σ-algebra. This module treats
densities `ψ` which are only progressive, such as functions of the jumps of a semimartingale.

* **The progressive σ-algebra** is written as a σ-algebra on `[0, ∞) × Ω`. It contains the
  predictable sets, and the jumps of an adapted càdlàg process are measurable for it.
* **The process `∫ ψ dA`** is adapted, càdlàg and of finite variation for a progressive `ψ` which is
  integrable along the paths, if the filtration is complete. Its jumps are `ψ ΔA`.
* **The Doléans measure on the product σ-algebra**, `S ↦ E ∫_{(0,T]} 1_S dA`, extends the one on the
  predictable sets.
* **Domination.** If the Doléans measure of `A` is below the one of a predictable increasing process
  `Λ`, then the compensator of `A` is `∫ K dΛ` with a predictable density `K` in `[0, 1]`.

## Main definitions

* `progressiveSigmaAlgebra`: the progressive σ-algebra on `[0, ∞) × Ω`.
* `IsCadlagIncreasing.doleansProd`: the Doléans measure on the product σ-algebra.

## Main results

* `isStronglyProgressive_iff`: progressive processes are measurable for the progressive σ-algebra.
* `measurableSet_progressiveSigmaAlgebra_iff`: its sets are the progressively measurable sets.
* `measurable_prodMk_predictable`: a predictable process at a fixed time is known strictly before.
* `IsCadlagIncreasing.exists_density`: the increasing process `∫ ψ dA` for a progressive `ψ ≥ 0`.
* `IsCadlagIncreasing.exists_isCadlagFiniteVariation_density`: the same for a signed `ψ`.
* `exists_antitone_lintegral_le_one`: a decreasing `w > 0` with `∫ w(A) dA ≤ 1` for all `A`.
* `IsCadlagIncreasing.abs_pathIntegral_le`: `|∫ K dA| ≤ c A` for `|K| ≤ c`.
* `IsCadlagIncreasing.exists_isCompensator_density`: a compensator with a predictable density from
  the domination of the Doléans measures.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  Chapter I
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], Chapter III

## Tags

progressive σ-algebra, increasing process, Doléans measure, compensator, predictable density,
MSC 60G07, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B D Λ : ℝ≥0 → Ω → ℝ} {ψ : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 × Ω → ℝ} {T : ℝ≥0}

/-! ### The progressive σ-algebra -/

/-- The **progressive σ-algebra** on `[0, ∞) × Ω`: the sets whose part in `[0, t] × Ω` is
measurable for the product of the Borel sets of `[0, t]` and `𝓕 t`, for each `t`. -/
@[instance_reducible]
def progressiveSigmaAlgebra (𝓕 : Filtration ℝ≥0 mΩ) : MeasurableSpace (ℝ≥0 × Ω) :=
  ⨅ t : ℝ≥0, (Subtype.instMeasurableSpace.prod (𝓕 t)).map
    fun p : Iic t × Ω ↦ ((p.1 : ℝ≥0), p.2)

theorem measurable_progressiveSigmaAlgebra_iff {β : Type*} [MeasurableSpace β]
    {f : ℝ≥0 × Ω → β} : Measurable[progressiveSigmaAlgebra 𝓕] f ↔
      ∀ t : ℝ≥0, Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
        fun p : Iic t × Ω ↦ f ((p.1 : ℝ≥0), p.2) := by
  constructor
  · intro h t s hs
    exact MeasurableSpace.measurableSet_iInf.1 (h hs) t
  · intro h s hs
    exact MeasurableSpace.measurableSet_iInf.2 fun t ↦ h t hs

/-- The progressive processes are the measurable functions of the progressive σ-algebra. -/
theorem isStronglyProgressive_iff : IsStronglyProgressive 𝓕 ψ ↔
    Measurable[progressiveSigmaAlgebra 𝓕] (uncurry ψ) := by
  rw [measurable_progressiveSigmaAlgebra_iff]
  refine forall_congr' fun t ↦ ?_
  let : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  exact stronglyMeasurable_iff_measurable

/-- The sets of the progressive σ-algebra are the progressively measurable sets. -/
theorem measurableSet_progressiveSigmaAlgebra_iff {E : Set (ℝ≥0 × Ω)} :
    MeasurableSet[progressiveSigmaAlgebra 𝓕] E ↔ ProgMeasurableSet E 𝓕 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ MeasurableSpace.measurableSet_iInf.2 fun t ↦
    h.measurableSet_prod t⟩
  have h1 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
      ((fun p : Iic t × Ω ↦ ((p.1 : ℝ≥0), p.2)) ⁻¹' E) := MeasurableSpace.measurableSet_iInf.1 h t
  let : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  exact stronglyMeasurable_const.indicator h1

/-- A progressive set is measurable for the product σ-algebra. -/
theorem progressiveSigmaAlgebra_le (𝓕 : Filtration ℝ≥0 mΩ) :
    progressiveSigmaAlgebra 𝓕 ≤ Prod.instMeasurableSpace := fun s hs ↦ by
  have h := MeasurableSpace.measurableSet_iInf.1 hs
  have e : s = ⋃ n : ℕ, (fun z : ℝ≥0 × Ω ↦ ((⟨min z.1 n, min_le_right _ _⟩ : Iic (n : ℝ≥0)), z.2))
      ⁻¹' ((fun p : Iic (n : ℝ≥0) × Ω ↦ ((p.1 : ℝ≥0), p.2)) ⁻¹' s) ∩ {z | z.1 ≤ n} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge z.1
      exact ⟨n, by rwa [min_eq_left hn], hn⟩
    · rintro ⟨n, hz, hn⟩
      rwa [min_eq_left hn] at hz
  rw [e]
  refine .iUnion fun n ↦ ((?_ : Measurable fun z : ℝ≥0 × Ω ↦
    ((⟨min z.1 n, min_le_right _ _⟩ : Iic (n : ℝ≥0)), z.2)) ?_).inter
      (measurableSet_le measurable_fst measurable_const)
  · exact ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
  · exact (MeasurableSpace.prod_mono le_rfl (𝓕.le n)) _ (h n)

/-- The time is progressive. -/
theorem measurable_fst_progressiveSigmaAlgebra :
    Measurable[progressiveSigmaAlgebra 𝓕] fun z : ℝ≥0 × Ω ↦ z.1 :=
  measurable_progressiveSigmaAlgebra_iff.2 fun t ↦
    letI := 𝓕 t
    measurable_subtype_coe.comp measurable_fst

/-- A predictable process at a fixed time `t > 0` is known strictly before `t`: `ω ↦ (t, ω)` is
measurable from the σ-algebra of the events before `t` to the predictable one. -/
theorem measurable_prodMk_predictable {t : ℝ≥0} (ht : 0 < t) :
    Measurable[⨆ s : Iio t, 𝓕 s, 𝓕.predictable] fun ω ↦ (t, ω) := by
  refine @measurable_generateFrom _ _ (_) _ _ ?_
  rintro _ (⟨A, -, rfl⟩ | ⟨s, A, hA, rfl⟩)
  · rw [mk_preimage_prod_right_eq_empty (show t ∉ ({⊥} : Set ℝ≥0) from ht.ne')]
    exact @MeasurableSet.empty _ (_)
  · by_cases hs : s < t
    · rw [mk_preimage_prod_right (mem_Ioi.2 hs)]
      exact le_iSup (fun s : Iio t ↦ 𝓕 s) ⟨s, hs⟩ _ hA
    · rw [mk_preimage_prod_right_eq_empty (mem_Ioi.not.2 hs)]
      exact @MeasurableSet.empty _ (_)

/-- Predictable sets are progressive. -/
theorem predictable_le_progressiveSigmaAlgebra (𝓕 : Filtration ℝ≥0 mΩ) :
    𝓕.predictable ≤ progressiveSigmaAlgebra 𝓕 := fun s hs ↦ by
  have h : StronglyMeasurable[𝓕.predictable] (s.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hs
  have h1 := isStronglyProgressive_iff.1
    (IsStronglyPredictable.isStronglyProgressive
      (show IsStronglyPredictable 𝓕 (curry (s.indicator fun _ ↦ (1 : ℝ))) from h))
  have h2 := h1 (measurableSet_singleton 1)
  convert h2 using 1
  ext z
  by_cases hz : z ∈ s <;> simp [hz, uncurry_curry]

/-- The left limits of a càdlàg path are bounded on bounded time intervals. -/
theorem isPathBounded_leftProcess {ω : Ω} (hA : IsCadlag (A · ω)) :
    IsPathBounded (leftProcess A) ω := fun T ↦ by
  obtain ⟨c, hc⟩ := isPathBounded_of_isCadlag hA T
  refine ⟨max c |A 0 ω|, fun s hs ↦ ?_⟩
  have := neBot_nhdsLT_of_pos hs.1
  refine le_of_tendsto (hA.tendsto_nhdsLT_leftLim s).abs ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rcases eq_or_ne u 0 with rfl | h
  · exact le_max_right _ _
  · exact (hc u ⟨pos_iff_ne_zero.2 h, (mem_Iio.1 hu).le.trans hs.2⟩).trans (le_max_left _ _)

/-- The jumps of an adapted càdlàg process are progressive. -/
theorem measurable_progressiveSigmaAlgebra_jump (ha : StronglyAdapted 𝓕 A)
    (hc : ∀ ω, IsCadlag (A · ω)) :
    Measurable[progressiveSigmaAlgebra 𝓕] fun z : ℝ≥0 × Ω ↦ A z.1 z.2 - leftProcess A z := by
  let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
  exact Measurable.sub (isStronglyProgressive_iff.1
      (ha.isStronglyProgressive_of_rightContinuous fun ω ↦ (hc ω).isRightContinuous))
    ((stronglyMeasurable_leftProcess ha hc).measurable.mono
      (predictable_le_progressiveSigmaAlgebra 𝓕) le_rfl)

namespace IsCadlagIncreasing

variable (hA : IsCadlagIncreasing 𝓕 A)

/-! ### The Doléans measure on the product σ-algebra -/

/-- The measure `S ↦ E[∫_{(0,T]} 1_S(t, ω) dA_t(ω)]` of an increasing process on the product
σ-algebra. Its restriction to the predictable sets is the Doléans measure
(`trim_doleansProd`). -/
noncomputable def doleansProd (T : ℝ≥0) (P : Measure Ω) : Measure (ℝ≥0 × Ω) :=
  ((P ⊗ₘ hA.unitKernel T).withDensity fun z ↦ mass A T z.1).map Prod.swap

theorem trim_doleansProd :
    (hA.doleansProd T P).trim 𝓕.predictable_le_prod = hA.doleans T P := rfl

theorem lintegral_doleansProd [SFinite P] {f : ℝ≥0 × Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂hA.doleansProd T P = ∫⁻ ω, ∫⁻ t, f (t, ω) ∂hA.pathMeasure T ω ∂P := by
  have hm : Measurable fun z : Ω × ℝ≥0 ↦ mass A T z.1 := (hA.measurable_mass T).comp measurable_fst
  have hs : Measurable fun z : Ω × ℝ≥0 ↦ f z.swap := hf.comp measurable_swap
  rw [doleansProd, lintegral_map hf measurable_swap,
    lintegral_withDensity_eq_lintegral_mul _ hm hs, Measure.lintegral_compProd (hm.mul hs)]
  refine lintegral_congr fun ω ↦ ?_
  change ∫⁻ t, mass A T ω * f (t, ω) ∂hA.unitKernel T ω = _
  rw [lintegral_const_mul' _ _ (mass_ne_top T ω), hA.mass_mul_lintegral_unitKernel]

/-- What holds almost everywhere for the product Doléans measure holds, for almost all `ω`, almost
everywhere for `dA(ω)`. -/
theorem ae_ae_of_ae_doleansProd [SFinite P] {p : ℝ≥0 × Ω → Prop}
    (h : ∀ᵐ z ∂hA.doleansProd T P, p z) : ∀ᵐ ω ∂P, ∀ᵐ s ∂hA.pathMeasure T ω, p (s, ω) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := hA.lintegral_doleansProd (T := T) (P := P)
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hNm)
  rw [lintegral_indicator_const hNm, one_mul, hN0] at h1
  have h2 := (lintegral_eq_zero_iff (hA.measurable_lintegral_pathMeasure T
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hNm))).1 h1.symm
  filter_upwards [h2] with ω hω
  have h3 : hA.pathMeasure T ω ((fun s ↦ (s, ω)) ⁻¹' N) = 0 := by
    rw [← one_mul (hA.pathMeasure T ω _),
      ← lintegral_indicator_const (measurable_prodMk_right hNm)]
    exact hω
  exact ae_iff.2 (measure_mono_null (fun s hs ↦ hN hs) h3)

/-- Integration against the product Doléans measure: first in time, then in `ω`. -/
theorem integral_doleansProd [SFinite P] {f : ℝ≥0 × Ω → ℝ}
    (hf : Integrable f (hA.doleansProd T P)) :
    ∫ z, f z ∂hA.doleansProd T P = ∫ ω, ∫ t, f (t, ω) ∂hA.pathMeasure T ω ∂P := by
  have hd : Measurable fun z : Ω × ℝ≥0 ↦ mass A T z.1 := (hA.measurable_mass T).comp measurable_fst
  have hdt : ∀ᵐ z ∂(P ⊗ₘ hA.unitKernel T), mass A T z.1 < ∞ :=
    .of_forall fun z ↦ (mass_ne_top T _).lt_top
  have e : doleansProd hA T P = ((P ⊗ₘ hA.unitKernel T).withDensity
      fun z ↦ mass A T z.1).map MeasurableEquiv.prodComm := rfl
  rw [e] at hf ⊢
  rw [integrable_map_equiv, integrable_withDensity_iff_integrable_smul' hd hdt] at hf
  rw [integral_map_equiv, integral_withDensity_eq_integral_toReal_smul hd hdt]
  refine (Measure.integral_compProd hf).trans ?_
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change ∫ t, (mass A T ω).toReal • f (t, ω) ∂((mass A T ω)⁻¹ • hA.pathMeasure T ω) = _
  rw [integral_smul, integral_smul_measure, smul_smul, ENNReal.toReal_inv,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨mass_ne_zero T ω, mass_ne_top T ω⟩), one_smul]

theorem isFiniteMeasure_doleansProd [SFinite P] (hint : Integrable (A T) P) :
    IsFiniteMeasure (hA.doleansProd T P) := by
  refine ⟨?_⟩
  have h := hA.lintegral_doleansProd (T := T) (P := P) (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [lintegral_one, pathMeasure_univ] at h
  rw [h]
  exact hint.lintegral_lt_top

/-! ### Atoms and restrictions of the path measure -/

theorem restrict_pathMeasure_Iic (t x : ℝ≥0) (ω : Ω) :
    (hA.pathMeasure t ω).restrict (Iic x) = hA.pathMeasure (min x t) ω := by
  rcases le_total x t with h | h
  · rw [min_eq_left h, hA.pathMeasure_eq_restrict h]
  · rw [min_eq_right h, hA.pathMeasure_eq_restrict le_rfl,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic, min_eq_right h]

/-- The mass of a single time is the jump there. -/
theorem pathMeasure_singleton {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    hA.pathMeasure t ω {s} = ENNReal.ofReal (A s ω - leftProcess A (s, ω)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [leftProcess_zero, sub_self, ENNReal.ofReal_zero]
    refine measure_mono_null (t := Iic 0) (by simp) ?_
    rw [hA.pathMeasure_Iic, zero_min, hA.zero, ENNReal.ofReal_zero]
  have h2 : leftLim (fun u ↦ A (min u t) ω) s = leftLim (A · ω) s := by
    have := neBot_nhdsLT_of_pos (pos_iff_ne_zero.2 hs)
    refine leftLim_eq_of_tendsto (((hA.cadlag ω).tendsto_nhdsLT_leftLim s).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [min_eq_left ((mem_Iio.1 hu).le.trans hst)]
  rw [IsCadlagIncreasing.pathMeasure, StieltjesFunction.measure_singleton]
  change ENNReal.ofReal (A (min s t) ω - leftLim (fun u ↦ A (min u t) ω) s) = _
  rw [h2, min_eq_left hst, leftProcess]

include hA in
theorem leftProcess_le (t : ℝ≥0) (ω : Ω) : leftProcess A (t, ω) ≤ A t ω :=
  (hA.mono ω).leftLim_le le_rfl

/-! ### Integrals of progressive densities along the paths -/

/-- The integral of a function against `dA` is càdlàg in the upper limit, along each path. -/
theorem isCadlag_integral_pathMeasure {g : ℝ≥0 → ℝ} {ω : Ω}
    (hg : ∀ t, Integrable g (hA.pathMeasure t ω)) :
    IsCadlag fun t ↦ ∫ s, g s ∂hA.pathMeasure t ω := by
  have h (x : ℝ≥0) := isCadlag_setIntegral_Iic (hg (x + 1))
  have e (x : ℝ≥0) : ∀ᶠ t in 𝓝 x, ∫ s in Iic t, g s ∂hA.pathMeasure (x + 1) ω
      = ∫ s, g s ∂hA.pathMeasure t ω := by
    filter_upwards [Iio_mem_nhds (lt_add_one x)] with t ht
    rw [hA.pathMeasure_eq_restrict (le_of_lt ht)]
  refine ⟨fun x ↦ ?_, fun x ↦ ((h x).tendsto_nhdsLT x).imp fun l hl ↦
    hl.congr' ((e x).filter_mono nhdsWithin_le_nhds)⟩
  have h1 := (h x).isRightContinuous x
  rw [ContinuousWithinAt, (e x).self_of_nhds] at h1
  exact h1.congr' ((e x).filter_mono nhdsWithin_le_nhds)

theorem pathMeasure_zero (ω : Ω) : hA.pathMeasure 0 ω = 0 := by
  rw [← Measure.measure_univ_eq_zero, hA.pathMeasure_univ, hA.zero, ENNReal.ofReal_zero]

theorem pathMeasure_mono {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    hA.pathMeasure s ω ≤ hA.pathMeasure t ω := by
  rw [hA.pathMeasure_eq_restrict hst]
  exact Measure.restrict_le_self

/-- After a time from which the path is constant the path measure does not change. -/
theorem pathMeasure_eq_of_const {ω : Ω} (h : ∀ t, T ≤ t → A t ω = A T ω) {t : ℝ≥0} (ht : T ≤ t) :
    hA.pathMeasure t ω = hA.pathMeasure T ω := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [hA.pathMeasure_Iic, hA.pathMeasure_Iic]
  rcases le_total x T with h1 | h1
  · rw [min_eq_left (h1.trans ht), min_eq_left h1]
  · rw [min_eq_right h1, h _ (le_min h1 ht)]

/-- **The process `∫ ψ dA` for a progressive density.** Let the filtration be complete, let `A` be
adapted, càdlàg and increasing from `0`, and let `ψ` be progressive with `∫_{(0,t]} ψ⁺ dA < ∞` for
all `t`, almost surely. There is an increasing process `D` with `dD = ψ⁺ dA`, almost surely. -/
theorem exists_density [𝓕.IsComplete P] {ψ : ℝ≥0 × Ω → ℝ}
    (hψ : Measurable[progressiveSigmaAlgebra 𝓕] ψ)
    (hf : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s, ENNReal.ofReal (ψ (s, ω)) ∂hA.pathMeasure t ω ≠ ∞) :
    ∃ D, ∃ hD : IsCadlagIncreasing 𝓕 D, ∀ᵐ ω ∂P, ∀ t, hD.pathMeasure t ω
      = (hA.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (ψ (s, ω)) := by
  have hψ' : Measurable ψ := hψ.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl
  have hY : IsStronglyProgressive 𝓕 (curry ψ) := isStronglyProgressive_iff.2 (by
    rwa [uncurry_curry])
  set D₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (∫⁻ s, ENNReal.ofReal (ψ (s, ω)) ∂hA.pathMeasure t ω).toReal
  have h0 : StronglyAdapted 𝓕 D₀ := fun t ↦
    (hA.measurable_lintegral_comp hY ENNReal.measurable_ofReal t).ennreal_toReal.stronglyMeasurable
  obtain ⟨D, hDa, hDp, hDe⟩ := exists_stronglyAdapted_forall_of_ae h0
    (p := fun x ↦ IsRightContinuous x ∧ x 0 = 0 ∧ Monotone x) (c := fun _ ↦ 0)
    ⟨fun _ ↦ continuousWithinAt_const, rfl, monotone_const⟩ (hf.mono fun ω hω ↦ by
      have hi (t : ℝ≥0) : Integrable (fun s ↦ (ENNReal.ofReal (ψ (s, ω))).toReal)
          (hA.pathMeasure t ω) :=
        integrable_toReal_of_lintegral_ne_top
          (hψ'.comp measurable_prodMk_right).ennreal_ofReal.aemeasurable (hω t)
      have e : (fun t ↦ D₀ t ω) = fun t ↦
          ∫ s, (ENNReal.ofReal (ψ (s, ω))).toReal ∂hA.pathMeasure t ω := by
        funext t
        exact (integral_toReal (hψ'.comp measurable_prodMk_right).ennreal_ofReal.aemeasurable
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).symm
      refine ⟨?_, ?_, fun s t hst ↦ ENNReal.toReal_mono (hω t)
        (lintegral_mono' (hA.pathMeasure_mono hst ω) le_rfl)⟩
      · rw [e]
        exact (hA.isCadlag_integral_pathMeasure hi).isRightContinuous
      · simp only [D₀, hA.pathMeasure_zero, lintegral_zero_measure, ENNReal.toReal_zero])
  refine ⟨D, ⟨hDa, fun ω ↦ (hDp ω).1, fun ω ↦ (hDp ω).2.1, fun ω ↦ (hDp ω).2.2⟩, ?_⟩
  filter_upwards [hf, hDe] with ω h1 h2 t
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [pathMeasure_Iic, ← h2, ENNReal.ofReal_toReal (h1 _), withDensity_apply _ measurableSet_Iic,
    hA.restrict_pathMeasure_Iic]

section Density

variable {ψ : ℝ≥0 × Ω → ℝ} (hD : IsCadlagIncreasing 𝓕 D)
  (h : ∀ᵐ ω ∂P, ∀ t, hD.pathMeasure t ω
    = (hA.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (ψ (s, ω)))

include h

/-- If `dD = ψ dA` with `ψ ≥ 0`, then `ΔD = ψ ΔA`. -/
theorem ae_jump_eq_of_density (h0 : ∀ z, 0 ≤ ψ z) : ∀ᵐ ω ∂P, ∀ t,
    D t ω - leftProcess D (t, ω) = ψ (t, ω) * (A t ω - leftProcess A (t, ω)) := by
  filter_upwards [h] with ω hω t
  have h1 := hD.pathMeasure_singleton le_rfl ω (s := t)
  rw [hω, withDensity_apply _ (measurableSet_singleton t), lintegral_singleton,
    hA.pathMeasure_singleton le_rfl, ← ENNReal.ofReal_mul (h0 _)] at h1
  exact ((ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (h0 _) (sub_nonneg.2 (hA.leftProcess_le t ω)))
    (sub_nonneg.2 (hD.leftProcess_le t ω))).1 h1).symm

/-- A process with a density which vanishes after `T` is constant after `T`. -/
theorem ae_const_of_density (hT : ∀ t ω, T < t → ψ (t, ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t, T ≤ t → D t ω = D T ω := by
  filter_upwards [h] with ω hω t ht
  rw [← ENNReal.toReal_ofReal (hD.nonneg t ω), ← ENNReal.toReal_ofReal (hD.nonneg T ω),
    ← hD.pathMeasure_univ, ← hD.pathMeasure_univ, hω, hω,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, setLIntegral_univ, ← min_eq_left ht, ← hA.restrict_pathMeasure_Iic,
    ← lintegral_indicator measurableSet_Iic]
  congr 2 with s
  by_cases hs : s ∈ Iic T
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, hT s ω (not_le.1 hs), ENNReal.ofReal_zero]

/-- Integrals against `μ_D` are integrals of `ψ f` against `μ_A`, if `dD = ψ dA`. -/
theorem lintegral_doleansProd_of_density [SFinite P] (hψ : Measurable ψ) {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ z, f z ∂hD.doleansProd T P
      = ∫⁻ z, ENNReal.ofReal (ψ z) * f z ∂hA.doleansProd T P := by
  rw [hD.lintegral_doleansProd hf, hA.lintegral_doleansProd
    (f := fun z ↦ ENNReal.ofReal (ψ z) * f z) (hψ.ennreal_ofReal.mul hf)]
  refine lintegral_congr_ae (h.mono fun ω hω ↦ ?_)
  beta_reduce
  rw [hω]
  exact lintegral_withDensity_eq_lintegral_mul _
    (hψ.comp measurable_prodMk_right).ennreal_ofReal (hf.comp measurable_prodMk_right)

end Density

end IsCadlagIncreasing

/-- **The process `∫ ψ dA` for a signed progressive density.** Let the filtration be complete, let
`A` be adapted, càdlàg and increasing from `0`, and let `ψ` be progressive and, almost surely,
integrable against `dA` on each `(0, t]`. There is a process `D` of finite variation with
`D_t = ∫_{(0,t]} ψ dA`, with the jumps `ψ ΔA`, and with `∫ K dD = ∫ K ψ dA` for each predictable `K`
along the paths on which `K` is bounded on bounded time intervals; all this almost surely. -/
theorem IsCadlagIncreasing.exists_isCadlagFiniteVariation_density [𝓕.IsComplete P]
    (hA : IsCadlagIncreasing 𝓕 A) {ψ : ℝ≥0 × Ω → ℝ}
    (hψ : Measurable[progressiveSigmaAlgebra 𝓕] ψ)
    (hi : ∀ᵐ ω ∂P, ∀ t, Integrable (fun s ↦ ψ (s, ω)) (hA.pathMeasure t ω)) :
    ∃ D, ∃ hD : IsCadlagFiniteVariation 𝓕 D,
      (∀ᵐ ω ∂P, ∀ t, D t ω - leftProcess D (t, ω)
        = ψ (t, ω) * (A t ω - leftProcess A (t, ω))) ∧
      (∀ᵐ ω ∂P, ∀ t, D t ω = ∫ s, ψ (s, ω) ∂hA.pathMeasure t ω) ∧
      ∀ᵐ ω ∂P, ∀ K : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] K → IsPathBounded K ω →
        ∀ t, hD.integral K t ω = ∫ s, K (s, ω) * ψ (s, ω) ∂hA.pathMeasure t ω := by
  have hψ' : Measurable ψ := hψ.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl
  have hlt {g : ℝ≥0 → ℝ} {μ : Measure ℝ≥0} (hg : Integrable g μ) :
      ∫⁻ s, ENNReal.ofReal (g s) ∂μ ≠ ∞ := hg.lintegral_lt_top.ne
  obtain ⟨D₁, h₁, e₁⟩ := hA.exists_density hψ (hi.mono fun ω h t ↦ hlt (h t))
  obtain ⟨D₂, h₂, e₂⟩ := hA.exists_density (P := P) (ψ := fun z ↦ -ψ z)
    (@Measurable.neg _ _ _ _ _ (progressiveSigmaAlgebra 𝓕) _ hψ) (hi.mono fun ω h t ↦ hlt (h t).neg)
  have key : ∀ᵐ ω ∂P, ∀ K : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] K → IsPathBounded K ω →
      ∀ t, h₁.pathIntegral K t ω - h₂.pathIntegral K t ω
        = ∫ s, K (s, ω) * ψ (s, ω) ∂hA.pathMeasure t ω := by
    filter_upwards [hi, e₁, e₂] with ω h h1 h2 K hK hb t
    obtain ⟨c, hc⟩ := hb t
    have hKm : Measurable fun s ↦ K (s, ω) :=
      ((hK.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
    have hm : Measurable fun s ↦ ψ (s, ω) := hψ'.comp measurable_prodMk_right
    have hm' : Measurable fun s ↦ ENNReal.ofReal (-ψ (s, ω)) := hm.neg.ennreal_ofReal
    have hint {g : ℝ≥0 → ℝ} (hg : Integrable g (hA.pathMeasure t ω)) :
        Integrable (fun s ↦ (ENNReal.ofReal (g s)).toReal * K (s, ω)) (hA.pathMeasure t ω) :=
      Integrable.mul_bdd (c := c) (by simpa only [ENNReal.toReal_ofReal'] using hg.pos_part)
        hKm.aestronglyMeasurable ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ hc s hs)
    rw [IsCadlagIncreasing.pathIntegral, IsCadlagIncreasing.pathIntegral, h1, h2,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hm'
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul]
    refine (integral_sub (hint (h t)) (hint (g := fun s ↦ -ψ (s, ω)) (h t).neg)).symm.trans ?_
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [ENNReal.toReal_ofReal', ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    exact mul_comm _ _
  have hj : ∀ᵐ ω ∂P, ∀ t, D₁ t ω - leftProcess D₁ (t, ω) - (D₂ t ω - leftProcess D₂ (t, ω))
      = ψ (t, ω) * (A t ω - leftProcess A (t, ω)) := by
    filter_upwards [hA.ae_jump_eq_of_density h₁ (ψ := fun z ↦ max (ψ z) 0)
        (by simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using e₁)
        fun _ ↦ le_max_right _ _,
      hA.ae_jump_eq_of_density h₂ (ψ := fun z ↦ max (-ψ z) 0)
        (by simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using e₂)
        fun _ ↦ le_max_right _ _] with ω h1 h2 t
    rw [h1, h2, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hD := h₁.isCadlagFiniteVariation.sub h₂.isCadlagFiniteVariation
  refine ⟨D₁ - D₂, hD, ?_, ?_, ?_⟩
  · filter_upwards [hj] with ω h t
    rw [← h t, Pi.sub_apply, Pi.sub_apply]
    rw [leftProcess_sub h₁.cadlag h₂.cadlag, Pi.sub_apply]
    ring
  · filter_upwards [key] with ω h t
    have h1 := h (fun _ ↦ 1) (@stronglyMeasurable_const _ _ 𝓕.predictable _ _)
      (fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩) t
    have e {B : ℝ≥0 → Ω → ℝ} (hB : IsCadlagIncreasing 𝓕 B) :
        hB.pathIntegral (fun _ ↦ 1) t ω = B t ω := by
      rw [IsCadlagIncreasing.pathIntegral, integral_const, smul_eq_mul, mul_one, measureReal_def,
        hB.pathMeasure_univ, ENNReal.toReal_ofReal (hB.nonneg t ω)]
    rw [e, e] at h1
    exact h1.trans (integral_congr_ae (.of_forall fun s ↦ one_mul _))
  · filter_upwards [key] with ω h K hK hb t
    rw [← h K hK hb t]
    exact hD.integral_eq_sub h₁ h₂ (fun _ ↦ rfl) hK hb t

/-! ### Paths which are sums of jumps -/

/-- An integral against a measure on `(0, t]` which is carried by a countable set is the sum over
the points. -/
theorem hasSum_integral_of_ae_mem_countable {μ : Measure ℝ≥0} {t : ℝ≥0} (ht : ∀ᵐ s ∂μ, s ∈ Ioc 0 t)
    {C : Set ℝ≥0} (hC : C.Countable) (hμ : ∀ᵐ s ∂μ, s ∈ C) {f : ℝ≥0 → ℝ} (hf : Integrable f μ) :
    HasSum (fun s : Ioc 0 t ↦ f s * μ.real {(s : ℝ≥0)}) (∫ s, f s ∂μ) := by
  set C' : Set ℝ≥0 := C ∩ Ioc 0 t
  have hC' : C'.Countable := hC.mono inter_subset_left
  have hμ' : ∀ᵐ s ∂μ, s ∈ C' := by filter_upwards [hμ, ht] with s h1 h2 using ⟨h1, h2⟩
  have : Countable C' := hC'.to_subtype
  have h := hasSum_integral_iUnion (μ := μ) (f := f) (s := fun s : C' ↦ {(s : ℝ≥0)})
    (fun s ↦ measurableSet_singleton _)
    (fun a b hab ↦ by simpa [Function.onFun, Subtype.coe_inj] using hab) hf.integrableOn
  have hU : ⋃ s : C', {(s : ℝ≥0)} = C' := by
    ext x
    simp
  rw [hU, setIntegral_eq_integral_of_ae_compl_eq_zero (hμ'.mono fun s hs h ↦ absurd hs h)] at h
  simp only [integral_singleton, smul_eq_mul] at h
  have hi : Function.Injective fun s : C' ↦ (⟨s, s.2.2⟩ : Ioc 0 t) := fun a b hab ↦
    Subtype.ext (congrArg (fun s : Ioc 0 t ↦ (s : ℝ≥0)) hab)
  refine (hi.hasSum_iff fun s hs ↦ ?_).1 (by simpa only [Function.comp_def, mul_comm] using h)
  have h0 : μ {(s : ℝ≥0)} = 0 := measure_mono_null (t := {x | x ∉ C'})
    (fun x hx h1 ↦ hs ⟨⟨x, h1⟩, Subtype.ext (mem_singleton_iff.1 hx)⟩) (ae_iff.1 hμ')
  rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero]

/-! ### A weight for the running value of an increasing process -/

/-- The `dA`-mass of the times at which `A ≤ c` is at most `c`. -/
theorem IsCadlagIncreasing.pathMeasure_setOf_le (hA : IsCadlagIncreasing 𝓕 A) (t : ℝ≥0) (ω : Ω)
    (c : ℝ) : hA.pathMeasure t ω {s | A s ω ≤ c} ≤ ENNReal.ofReal c := by
  have hm : MeasurableSet {s | A s ω ≤ c} :=
    measurableSet_le (hA.mono ω).measurable measurable_const
  rw [hm.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hK ↦ iSup_le fun hc ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨u, hu, hmax⟩ := hc.exists_isGreatest hne
  calc hA.pathMeasure t ω K ≤ hA.pathMeasure t ω (Iic u) := measure_mono fun s hs ↦ hmax hs
    _ ≤ ENNReal.ofReal c := by
      rw [hA.pathMeasure_Iic]
      exact ENNReal.ofReal_le_ofReal ((hA.mono ω (min_le_left u t)).trans (hK hu))

/-- **A weight.** There is a decreasing function `w` with values in `(0, 1]` such that
`∫_{(0,t]} w(A_s) dA_s ≤ 1` for each increasing process `A` from `0`, along each path. -/
theorem exists_antitone_lintegral_le_one (𝓕 : Filtration ℝ≥0 mΩ) : ∃ w : ℝ → ℝ, Antitone w ∧
    (∀ x, 0 < w x ∧ w x ≤ 1) ∧ ∀ {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) (t : ℝ≥0) (ω : Ω),
      ∫⁻ s, ENNReal.ofReal (w (A s ω)) ∂hA.pathMeasure t ω ≤ 1 := by
  -- the weights of the levels `1, 2, …`
  set c : ℕ → ℝ := fun j ↦ (1 / 2) ^ (j + 1) * ((j : ℝ) + 1)⁻¹
  have hc (j : ℕ) : 0 < c j := by positivity
  have hg : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 := by
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using hasSum_geometric_two' 1
  have hle (j : ℕ) : c j ≤ (1 / 2) ^ (j + 1) :=
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by simp))
  set u : ℝ → ℕ → ℝ := fun x j ↦ if x ≤ j + 1 then c j else 0
  have hu (x : ℝ) (j : ℕ) : 0 ≤ u x j ∧ u x j ≤ c j := by
    simp only [u]
    split_ifs
    · exact ⟨(hc j).le, le_rfl⟩
    · exact ⟨le_rfl, (hc j).le⟩
  have hs (x : ℝ) : Summable (u x) :=
    hg.summable.of_nonneg_of_le (fun j ↦ (hu x j).1) fun j ↦ (hu x j).2.trans (hle j)
  refine ⟨fun x ↦ ∑' j, u x j, fun x y hxy ↦ (hs y).tsum_le_tsum (fun j ↦ ?_) (hs x),
    fun x ↦ ⟨?_, ?_⟩, fun {A} hA t ω ↦ ?_⟩
  · simp only [u]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hxy.trans h1) h2
    · exact (hc j).le
    · exact le_rfl
  · obtain ⟨j, hj⟩ := exists_nat_ge x
    refine (hs x).tsum_pos (fun j ↦ (hu x j).1) j ?_
    simp only [u]
    rw [ite_eq_left (hj.trans (by simp))]
    exact hc j
  · exact ((hs x).tsum_le_tsum (fun j ↦ (hu x j).2.trans (hle j)) hg.summable).trans_eq hg.tsum_eq
  · have hm (j : ℕ) : MeasurableSet {s | A s ω ≤ (j : ℝ) + 1} :=
      measurableSet_le (hA.mono ω).measurable measurable_const
    have e (s : ℝ≥0) (j : ℕ) : ENNReal.ofReal (u (A s ω) j)
        = {s | A s ω ≤ (j : ℝ) + 1}.indicator (fun _ ↦ ENNReal.ofReal (c j)) s := by
      simp only [u, indicator_apply, mem_ofPred_eq]
      split_ifs <;> simp
    simp only [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hu _ j).1) (hs _), e]
    rw [lintegral_tsum fun j ↦ (measurable_const.indicator (hm j)).aemeasurable]
    calc ∑' j : ℕ, ∫⁻ s, {s | A s ω ≤ (j : ℝ) + 1}.indicator (fun _ ↦ ENNReal.ofReal (c j)) s
          ∂hA.pathMeasure t ω ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2) ^ (j + 1)) := by
          refine tsum_le_tsum fun j ↦ ?_
          rw [lintegral_indicator_const (hm j)]
          refine (mul_le_mul_right (hA.pathMeasure_setOf_le t ω _) _).trans ?_
          rw [← ENNReal.ofReal_mul (hc j).le]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp only [c]
          rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hg.summable, hg.tsum_eq,
            ENNReal.ofReal_one]

/-! ### Compensators given by a density -/

namespace IsCadlagIncreasing

variable (hA : IsCadlagIncreasing 𝓕 A)

include hA in
/-- `A t` is integrable if it is bounded above and the measure is finite. -/
theorem integrable_of_le [IsFiniteMeasure P] {c : ℝ} {t : ℝ≥0} (h : ∀ᵐ ω ∂P, A t ω ≤ c) :
    Integrable (A t) P :=
  .of_bound (hA.measurable t).aestronglyMeasurable c (h.mono fun ω h ↦ by
    rwa [Real.norm_eq_abs, abs_of_nonneg (hA.nonneg t ω)])

/-- `|∫ K dA| ≤ c A` if `|K| ≤ c`. -/
theorem abs_pathIntegral_le {ω : Ω} {c : ℝ} (hc : ∀ s, |K (s, ω)| ≤ c) (t : ℝ≥0) :
    |hA.pathIntegral K t ω| ≤ c * A t ω := by
  have h := norm_integral_le_of_norm_le_const (μ := hA.pathMeasure t ω) (f := fun s ↦ K (s, ω))
    (.of_forall hc)
  rwa [measureReal_def, hA.pathMeasure_univ, ENNReal.toReal_ofReal (hA.nonneg t ω)] at h

/-- The integral of `f` over the part of `(s, t] × Γ` up to time `T`, along a path. -/
theorem integral_indicator_mul_pathMeasure {f : ℝ≥0 × Ω → ℝ} {ω : Ω}
    (hf : Integrable (fun r ↦ f (r, ω)) (hA.pathMeasure T ω)) {s t : ℝ≥0} (hst : s ≤ t)
    (Γ : Set Ω) : ∫ r, (Ioc s t ×ˢ Γ).indicator 1 (r, ω) * f (r, ω) ∂hA.pathMeasure T ω
      = Γ.indicator (fun ω ↦ hA.pathIntegral f (min t T) ω - hA.pathIntegral f (min s T) ω) ω := by
  by_cases hω : ω ∈ Γ
  · rw [indicator_of_mem hω, pathIntegral, pathIntegral, ← hA.restrict_pathMeasure_Iic,
      ← hA.restrict_pathMeasure_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Iic,
      ← integral_sub (hf.indicator measurableSet_Iic) (hf.indicator measurableSet_Iic)]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases h1 : r ≤ s
    · simp [h1, h1.trans hst, hω]
    · by_cases h2 : r ≤ t <;> simp [h1, h2, hω, not_le.1 h1]
  · rw [indicator_of_notMem hω]
    refine integral_eq_zero_of_ae (.of_forall fun r ↦ ?_)
    simp [hω]

/-- The integral of a nonnegative predictable process against an increasing process is an increasing
process, if the integrand is bounded on bounded time intervals along each path. -/
theorem isCadlagIncreasing_pathIntegral (hK : StronglyMeasurable[𝓕.predictable] K)
    (h0 : ∀ z, 0 ≤ K z) (hb : ∀ ω, IsPathBounded K ω) :
    IsCadlagIncreasing 𝓕 (hA.pathIntegral K) where
  adapted := hA.stronglyAdapted_pathIntegral hK
  rightContinuous ω := (hA.isCadlag_pathIntegral hK (hb ω)).isRightContinuous
  zero ω := hA.pathIntegral_zero K ω
  mono ω := hA.monotone_pathIntegral hK (hb ω) h0

/-- `d(∫ K dA) = K dA` for a nonnegative predictable `K`. -/
theorem pathMeasure_pathIntegral (hB : IsCadlagIncreasing 𝓕 (hA.pathIntegral K))
    (hK : StronglyMeasurable[𝓕.predictable] K) (h0 : ∀ z, 0 ≤ K z) {ω : Ω} (hb : IsPathBounded K ω)
    (t : ℝ≥0) : hB.pathMeasure t ω
      = (hA.pathMeasure t ω).withDensity fun s ↦ ENNReal.ofReal (K (s, ω)) := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [hB.pathMeasure_Iic, withDensity_apply _ measurableSet_Iic, hA.restrict_pathMeasure_Iic,
    pathIntegral, ofReal_integral_eq_lintegral_ofReal (hA.integrable_pathMeasure hK hb _)
      (.of_forall fun s ↦ h0 _)]

/-- `∫ H d(∫ K dA) = ∫ H K dA` for a nonnegative predictable `K`. -/
theorem pathIntegral_pathIntegral (hB : IsCadlagIncreasing 𝓕 (hA.pathIntegral K))
    (hK : StronglyMeasurable[𝓕.predictable] K) (h0 : ∀ z, 0 ≤ K z) {ω : Ω} (hb : IsPathBounded K ω)
    (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) :
    hB.pathIntegral H t ω = hA.pathIntegral (H * K) t ω := by
  have hKm : Measurable fun s ↦ K (s, ω) :=
    (hK.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right
  rw [pathIntegral, hA.pathMeasure_pathIntegral hB hK h0 hb,
    integral_withDensity_eq_integral_toReal_smul hKm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul, Pi.mul_apply, mul_comm]

theorem doleans_pathIntegral [SFinite P] (hB : IsCadlagIncreasing 𝓕 (hA.pathIntegral K))
    (hK : StronglyMeasurable[𝓕.predictable] K) (h0 : ∀ z, 0 ≤ K z) (hb : ∀ ω, IsPathBounded K ω)
    (T : ℝ≥0) : hB.doleans T P
      = @Measure.withDensity _ 𝓕.predictable (hA.doleans T P) fun z ↦ ENNReal.ofReal (K z) := by
  have hK' : Measurable[𝓕.predictable] fun z ↦ ENNReal.ofReal (K z) :=
    ENNReal.measurable_ofReal.comp hK.measurable
  refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
  rw [hB.doleans_apply T hS, @withDensity_apply _ 𝓕.predictable _ _ _ hS,
    ← @lintegral_indicator _ 𝓕.predictable _ _ hS, hA.lintegral_doleans T (hK'.indicator hS)]
  refine lintegral_congr fun ω ↦ ?_
  have hSω : MeasurableSet ((fun t ↦ (t, ω)) ⁻¹' S) :=
    measurable_prodMk_right (𝓕.predictable_le_prod S hS)
  rw [hA.pathMeasure_pathIntegral hB hK h0 (hb ω), withDensity_apply _ hSω,
    ← lintegral_indicator hSω]
  rfl

/-- The integral of a nonnegative bounded predictable process against a predictable increasing
process is predictable, if the filtration is complete. -/
theorem isStronglyPredictable_pathIntegral [𝓕.IsComplete P]
    (hp : IsStronglyPredictable 𝓕 A) (hK : StronglyMeasurable[𝓕.predictable] K) {c : ℝ}
    (hc : ∀ z, |K z| ≤ c) : IsStronglyPredictable 𝓕 (hA.pathIntegral K) := by
  convert hA.isCadlagFiniteVariation.isStronglyPredictable_stieltjesOperator (P := P) hp hK
    (isLocallyBounded_of_bounded hc) using 1
  funext t ω
  rw [IsCadlagFiniteVariation.stieltjesOperator_of_isPathBounded _ fun _ ↦ ⟨c, fun _ _ ↦ hc _⟩,
    hA.integral_eq_pathIntegral]

/-- If the process is constant after `T`, the integrals against `μ_A` on `(0, t]` are integrals over
`(0, t]` against the measure on `(0, T]`. -/
theorem lintegral_doleansProd_of_const [SFinite P] (hT : ∀ᵐ ω ∂P, ∀ t, T ≤ t → A t ω = A T ω)
    (t : ℝ≥0) {f : ℝ≥0 × Ω → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂hA.doleansProd t P
      = ∫⁻ z, (Ioc 0 t ×ˢ univ).indicator f z ∂hA.doleansProd T P := by
  have hI : MeasurableSet (Ioc 0 t ×ˢ (univ : Set Ω)) := measurableSet_Ioc.prod .univ
  rw [hA.lintegral_doleansProd hf, hA.lintegral_doleansProd (hf.indicator hI)]
  refine lintegral_congr_ae (hT.mono fun ω hω ↦ ?_)
  have h1 : hA.pathMeasure t ω = (hA.pathMeasure T ω).restrict (Iic t) := by
    rcases le_total t T with h | h
    · exact hA.pathMeasure_eq_restrict h ω
    · rw [hA.pathMeasure_eq_of_const hω h, hA.restrict_pathMeasure_Iic, min_eq_right h]
  beta_reduce
  rw [h1, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr_ae ((hA.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦ ?_)
  by_cases h : s ≤ t
  · exact (indicator_of_mem (mem_Iic.2 h) _).trans
      (indicator_of_mem (s := Ioc 0 t ×ˢ univ) (a := (s, ω)) ⟨⟨hs.1, h⟩, mem_univ _⟩ f).symm
  · exact (indicator_of_notMem (fun h' ↦ h (mem_Iic.1 h')) _).trans
      (indicator_of_notMem (s := Ioc 0 t ×ˢ univ) (a := (s, ω)) (fun h' ↦ h h'.1.2) f).symm

/-- If the process is constant after `T`, all Doléans measures are restrictions of the one on
`(0, T]`. -/
theorem doleans_apply_of_const [SFinite P] (hT : ∀ᵐ ω ∂P, ∀ t, T ≤ t → A t ω = A T ω) (t : ℝ≥0)
    {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    hA.doleans t P S = hA.doleans T P (S ∩ Ioc 0 t ×ˢ univ) := by
  have hI : MeasurableSet[𝓕.predictable] (Ioc 0 t ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ
  have hle := 𝓕.predictable_le_prod
  rw [← hA.trim_doleansProd, ← hA.trim_doleansProd, trim_measurableSet_eq _ hS,
    trim_measurableSet_eq _ (hS.inter hI), ← lintegral_indicator_one (hle S hS),
    ← lintegral_indicator_one (hle _ (hS.inter hI)),
    hA.lintegral_doleansProd_of_const hT t (measurable_one.indicator (hle S hS)),
    indicator_indicator, inter_comm]

end IsCadlagIncreasing

/-- The integrals of a predictable `K ≥ 0` against an increasing process and against its compensator
have the same mean, for a finite measure and under the usual conditions. -/
theorem IsCompensator.lintegral_pathMeasure_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (h : IsCompensator 𝓕 P A B) (hA : IsCadlagIncreasing 𝓕 A)
    (hB : IsCadlagIncreasing 𝓕 B) {K : ℝ≥0 × Ω → ℝ≥0∞} (hK : Measurable[𝓕.predictable] K)
    (t : ℝ≥0) : ∫⁻ ω, ∫⁻ s, K (s, ω) ∂hA.pathMeasure t ω ∂P
      = ∫⁻ ω, ∫⁻ s, K (s, ω) ∂hB.pathMeasure t ω ∂P := by
  rw [← hA.lintegral_doleans t hK, ← hB.lintegral_doleans t hK,
    (isCompensator_iff_doleans_eq hA hB h.predictable).1 h t]

/-- **Domination of the compensator.** Let the measure be finite and let the filtration be complete
and right-continuous. Let `A` and `Λ` be adapted, càdlàg and increasing from `0`, `Λ` predictable
with `Λ T` integrable, and let `A` be constant after `T`, almost surely. If the Doléans measure of
`A` on `(0, T]` is at most the one of `Λ`, then `∫ K dΛ` is a compensator of `A` for a predictable
density `K` with values in `[0, 1]` which is `0` after `T`. -/
theorem IsCadlagIncreasing.exists_isCompensator_density [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hA : IsCadlagIncreasing 𝓕 A) (hΛ : IsCadlagIncreasing 𝓕 Λ)
    (hp : IsStronglyPredictable 𝓕 Λ) (hi : Integrable (Λ T) P)
    (hT : ∀ᵐ ω ∂P, ∀ t, T ≤ t → A t ω = A T ω) (h : hA.doleans T P ≤ hΛ.doleans T P) :
    ∃ K : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] K ∧ (∀ z, 0 ≤ K z ∧ K z ≤ 1) ∧
      (∀ t ω, T < t → K (t, ω) = 0) ∧ IsCompensator 𝓕 P A (hΛ.pathIntegral K) := by
  have hfin := hΛ.isFiniteMeasure_doleans T hi
  obtain ⟨r, hr, hr1, hrA⟩ := @exists_eq_withDensity_of_le_smul _ 𝓕.predictable
    (hA.doleans T P) (hΛ.doleans T P) hfin 1 (by rwa [one_smul])
  have hI : MeasurableSet[𝓕.predictable] (Ioc 0 T ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  -- the density, cut at `T`
  set K : ℝ≥0 × Ω → ℝ := (Ioc 0 T ×ˢ (univ : Set Ω)).indicator r
  have hrs : StronglyMeasurable[𝓕.predictable] r := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact hr.stronglyMeasurable
  have hK : StronglyMeasurable[𝓕.predictable] K := hrs.indicator hI
  have h0 (z : ℝ≥0 × Ω) : 0 ≤ K z := indicator_nonneg (fun z _ ↦ (hr1 z).1) z
  have h1 (z : ℝ≥0 × Ω) : K z ≤ 1 :=
    indicator_le' (fun z _ ↦ (hr1 z).2) (fun _ _ ↦ zero_le_one) z
  have hKT (t : ℝ≥0) (ω : Ω) (ht : T < t) : K (t, ω) = 0 :=
    indicator_of_notMem (fun h : (t, ω) ∈ Ioc 0 T ×ˢ univ ↦ ht.not_ge h.1.2) _
  have hK1 (z : ℝ≥0 × Ω) : |K z| ≤ 1 := by
    rw [abs_of_nonneg (h0 z)]
    exact h1 z
  have hb (ω : Ω) : IsPathBounded K ω := fun t ↦ ⟨1, fun s _ ↦ hK1 _⟩
  have hB := hΛ.isCadlagIncreasing_pathIntegral hK h0 hb
  have hconst (ω : Ω) (t : ℝ≥0) (ht : T ≤ t) :
      hΛ.pathIntegral K t ω = hΛ.pathIntegral K T ω := by
    have e : (fun s ↦ K (s, ω)) = (Iic T).indicator fun s ↦ K (s, ω) :=
      (indicator_eq_self.2 fun s hs ↦ not_lt.1 fun h ↦ hs (hKT s ω h)).symm
    rw [IsCadlagIncreasing.pathIntegral, e, integral_indicator measurableSet_Iic,
      hΛ.restrict_pathMeasure_Iic, min_eq_left ht]
    rfl
  refine ⟨K, hK, fun z ↦ ⟨h0 z, h1 z⟩, hKT, (isCompensator_iff_doleans_eq hA hB
    (hΛ.isStronglyPredictable_pathIntegral (P := P) hp hK hK1)).2 fun t ↦ ?_⟩
  refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
  rw [hA.doleans_apply_of_const hT t hS, hB.doleans_apply_of_const (.of_forall hconst) t hS,
    hrA, hΛ.doleans_pathIntegral hB hK h0 hb]
  congr 1
  refine @withDensity_congr_ae _ 𝓕.predictable _ _ _ ?_
  filter_upwards [hΛ.ae_fst_mem_Ioc_doleans T] with z hz
  rw [show K z = r z from
    indicator_of_mem (show z ∈ Ioc 0 T ×ˢ univ from ⟨hz, mem_univ _⟩) _]

end MathFinLib
