/-
Copyright (c) 2026 Raphael Coelho, Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu
-/
module

public import MathFinLib.Probability.Brownian.Ito.IntegralBase
public import MathFinLib.Probability.Analysis.LpMulIsometry

/-!
# Common Predictable

Predictable L2 density for an arbitrary common filtration. These are
measure-theoretic results: no Brownian or stochastic-calculus hypothesis occurs.

## Provenance

Derived from the pinned local ItoIntegralCLM by derive-common-predictable.py.

Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
Adapted to an arbitrary filtration for this Heston project, 2026-10-18.

## Main definitions

* `TBoundedSP`
* `simpleAssemblyT`
* `iocSPT`
* `rectangleIndicators`

## Main results

* `uncurry_iocSPT_eq`, `ae_simpleAssemblyT_iocSPT`
* `trim_singleton_zero_prod_eq_zero`, `ae_trimMeasureT_of_ae_prod`, `memLp_prod_of_lp`
* `ae_ae_of_ae_trimMeasureT`: from almost everywhere for the predictable trim to almost every path
  at almost every time
* `setIntegral_eq_setIntegral_inter_supp`
* `memLp_slice`: a path of a simple process is square-integrable on `(0, T]`
* `drift_slice_energy_eq`, `drift_slice_sq_integrable`: the mean squared distance on `(0, T]` of
  the paths of a simple process to those of a class is the squared `L²` distance
* `dense_span_rectangles`: the embedded rectangles span a dense subspace of `L²(ν)` for every
  finite predictable measure `ν` carried by `(0,T] × Ω`
* `dense_span_rectangleIndicators`: the same for the time-product measure
* `simpleAssemblyT_denseRange`
* `ext_rectangleIndicators`: two continuous linear maps that agree on the rectangles are equal

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonPredictable
open MeasureTheory ProbabilityTheory Filter
open MathFinLib LpMulIsometry
open scoped NNReal ENNReal InnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lebesgue time measure restricted to the positive part of the finite horizon. -/
def timeMeasureT (T : ℝ≥0) : Measure ℝ≥0 :=
  ItoIntegralL2.timeMeasure.restrict (Set.Ioc 0 T)

instance (T : ℝ≥0) : IsFiniteMeasure (timeMeasureT T) := by
  refine ⟨?_⟩
  rw [timeMeasureT, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ItoIntegralL2.timeMeasure_Ioc]
  exact ENNReal.ofReal_lt_top

/-- Almost every date of the time measure on `(0, T]` is strictly before `T`. -/
theorem ae_lt_timeMeasureT (T : ℝ≥0) : ∀ᵐ t ∂timeMeasureT T, t < T := by
  have hnull : timeMeasureT T {T} = 0 := le_antisymm
    ((Measure.restrict_le_self (s := Set.Ioc 0 T) ({T} : Set ℝ≥0)).trans_eq
      (ItoIntegralL2.timeMeasure_singleton T)) bot_le
  have hne : ∀ᵐ t ∂timeMeasureT T, t ≠ T := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [ae_restrict_mem (μ := ItoIntegralL2.timeMeasure)
    (measurableSet_Ioc (a := 0) (b := T)), hne] with t ht hne
  exact ht.2.lt_of_ne hne

/-- Time–probability product measure restricted to the predictable sigma algebra. -/
def trimMeasureT (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :=
  ((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod

instance (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    IsFiniteMeasure (trimMeasureT (μ := μ) T ℱ) := by
  unfold trimMeasureT
  infer_instance

/-- A simple process is bounded (`SimpleProcess.coe_bounded`), so it is square-integrable against
**any** finite measure on the predictable σ-algebra. -/
lemma memLp_uncurry_of_isFiniteMeasure (ℱ : Filtration ℝ≥0 mΩ)
    (ν : @Measure (ℝ≥0 × Ω) ℱ.predictable) [IsFiniteMeasure ν] (V : SimpleProcess ℝ ℱ) :
    MemLp (Function.uncurry ⇑V) 2 ν := by
  obtain ⟨C, hC⟩ := V.coe_bounded
  exact MemLp.of_bound V.isStronglyPredictable.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC z.1 z.2)

/-- A simple process is square-integrable for the trim measure of horizon `T`. -/
lemma memLp_uncurry_trimMeasureT (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (V : SimpleProcess ℝ ℱ) :
    MemLp (Function.uncurry ⇑V) 2 (trimMeasureT (μ := μ) T ℱ) :=
  memLp_uncurry_of_isFiniteMeasure ℱ _ V

lemma uncurry_coe_add (ℱ : Filtration ℝ≥0 mΩ) (V W : SimpleProcess ℝ ℱ) :
    Function.uncurry ⇑(V + W) = Function.uncurry ⇑V + Function.uncurry ⇑W := by
  rw [SimpleProcess.coe_add]; rfl

lemma uncurry_coe_smul (ℱ : Filtration ℝ≥0 mΩ) (c : ℝ) (V : SimpleProcess ℝ ℱ) :
    Function.uncurry ⇑(c • V) = c • Function.uncurry ⇑V := by
  rw [SimpleProcess.coe_smul]; rfl

/-- Rectangles generating the predictable sigma algebra of the given filtration. -/
def predictableRect (ℱ : Filtration ℝ≥0 mΩ) :
    Set (Set (ℝ≥0 × Ω)) :=
  ℱ.predictableRectangles

lemma isPiSystem_predictableRect (ℱ : Filtration ℝ≥0 mΩ) :
    IsPiSystem (predictableRect (mΩ := mΩ) ℱ) :=
  (MeasureTheory.Filtration.isSetSemiring_predictableRectangles _).isPiSystem

theorem generateFrom_predictableRect (ℱ : Filtration ℝ≥0 mΩ) :
    MeasurableSpace.generateFrom (predictableRect (mΩ := mΩ) ℱ) =
      ℱ.predictable := by
  let 𝓕 := ℱ
  apply le_antisymm
  ·
    apply MeasurableSpace.generateFrom_le
    rintro S (⟨F₀, hF₀, rfl⟩ | ⟨a, b, _hab, F, hF, rfl⟩)
    ·
      exact MeasureTheory.measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) hF₀
    · exact MeasureTheory.measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) a b hF
  ·
    apply MeasureTheory.measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        (MeasureTheory.Filtration.singletonBot_prod_mem_predictableRectangles _ hA)
    · intro i A hA
      obtain ⟨seq, _hmono, htends⟩ :=
        Filter.exists_seq_monotone_tendsto_atTop_atTop ℝ≥0
      have h_Ioi : (Set.Ioi i : Set ℝ≥0) = ⋃ n : ℕ, Set.Ioc i (seq n) := by
        ext s
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
        refine ⟨fun his ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
        rw [Filter.tendsto_atTop_atTop] at htends
        obtain ⟨n, hn⟩ := htends s
        exact ⟨n, his, hn n le_rfl⟩
      rw [h_Ioi, Set.iUnion_prod_const]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
        (MeasureTheory.Filtration.Ioc_prod_mem_predictableRectangles _ i (seq n) hA)

lemma trimMeasureT_eq_restrict (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    trimMeasureT (μ := μ) T ℱ =
      ((ItoIntegralL2.timeMeasure.prod μ).trim
        ℱ.predictable_le_prod).restrict
        (Set.Ioc 0 T ×ˢ Set.univ) := by
  let 𝓕 := ℱ
  show ((timeMeasureT T).prod μ).trim 𝓕.predictable_le_prod = _
  unfold timeMeasureT
  rw [Measure.restrict_prod_eq_prod_univ,
      ← MeasureTheory.restrict_trim 𝓕.predictable_le_prod _
        (MeasureTheory.measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) 0 T MeasurableSet.univ)]

lemma ae_fst_mem_Ioc_trimMeasureT (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ∈ Set.Ioc 0 T := by
  rw [trimMeasureT_eq_restrict]
  exact (ae_restrict_mem (MeasureTheory.measurableSet_predictable_Ioc_prod
    (𝓕 := ℱ) 0 T MeasurableSet.univ)).mono
    fun _ hz ↦ hz.1

omit [IsProbabilityMeasure μ] in
/-- **Product-conull predictable sets are trim-conull.** A set measurable for the predictable
σ-algebra that holds `timeMeasureT T ⊗ μ`-almost everywhere holds `trimMeasureT T ℱ`-almost
everywhere: the trim agrees with the product on predictable sets (`trim_measurableSet_eq`). -/
lemma ae_trimMeasureT_of_ae_prod (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) {C : Set (ℝ≥0 × Ω)}
    (hC : MeasurableSet[ℱ.predictable] C)
    (h : ∀ᵐ z ∂((timeMeasureT T).prod μ), z ∈ C) :
    ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z ∈ C := by
  rw [ae_iff, trimMeasureT]
  exact (trim_measurableSet_eq ℱ.predictable_le_prod hC.compl).trans (ae_iff.mp h)

omit [IsProbabilityMeasure μ] in
/-- What holds almost everywhere for the predictable trim of `dt ⊗ μ` holds for almost every path
at almost every time. -/
theorem ae_ae_of_ae_trimMeasureT [SFinite μ] {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    {p : ℝ≥0 × Ω → Prop} (h : ∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ, p z) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, p (s, ω) :=
  Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ae_of_ae_trim _ h))

omit [IsProbabilityMeasure μ] in
/-- **The time origin is trim-null.** For any time measure `ν` that charges no point at the
origin, the predictable trim of `ν ⊗ μ` gives no mass to a bottom rectangle `{0} × F` with `F`
in `ℱ ⊥`: the trim agrees with the product on predictable sets, and the product of the rectangle is
`ν {0} · μ F = 0`. The one computation behind every "off the time origin" almost-everywhere
statement of the Itô tower. -/
lemma trim_singleton_zero_prod_eq_zero {ν : Measure ℝ≥0} [SFinite μ]
    (hν : ν {(0 : ℝ≥0)} = 0) (ℱ : Filtration ℝ≥0 mΩ) {F : Set Ω}
    (hF : MeasurableSet[ℱ ⊥] F) :
    ((ν.prod μ).trim ℱ.predictable_le_prod) ({(0 : ℝ≥0)} ×ˢ F) = 0 := by
  have hpred : MeasurableSet[ℱ.predictable] ({(0 : ℝ≥0)} ×ˢ F) :=
    MeasureTheory.measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) hF
  rw [trim_measurableSet_eq _ hpred, Measure.prod_prod, hν, zero_mul]

omit [IsProbabilityMeasure μ] in
/-- An `L²` class of the predictable trim is `L²` of the product measure itself: the trim only
coarsens the σ-algebra, so `MemLp` lifts through `memLp_of_memLp_trim`. -/
lemma memLp_prod_of_lp (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    MemLp (⇑φ) 2 ((timeMeasureT T).prod μ) :=
  memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp φ)

/-- Simple process as a predictable square-integrable kernel on the finite horizon. -/
noncomputable def simpleProcessL2T (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (V : SimpleProcess ℝ ℱ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  (memLp_uncurry_trimMeasureT T ℱ V).toLp (Function.uncurry ⇑V)

/-- Submodule of simple processes whose time bands end by the given horizon. -/
def TBoundedSP (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    Submodule ℝ (SimpleProcess ℝ ℱ) where
  carrier := { V | ∀ p ∈ V.value.support, p.2 ≤ T }
  add_mem' {V W} hV hW p hp := by
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact hV p h
    · exact hW p h
  zero_mem' p hp := absurd hp (by simp)
  smul_mem' c V hV p hp := hV p (Finsupp.support_smul hp)

lemma uncurry_eq_zero_of_lt {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    (V : TBoundedSP T ℱ) {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    Function.uncurry ⇑V.val (t, ω) = 0 := by
  show ⇑V.val t ω = 0
  rw [SimpleProcess.apply_eq]
  have ht0 : t ≠ ⊥ := by
    intro h
    rw [h, NNReal.bot_eq_zero] at ht
    exact absurd ht (by simp)
  have hbot : ({(⊥ : ℝ≥0)} : Set ℝ≥0).indicator
      (fun _ ↦ V.val.valueBot ω) t = 0 :=
    Set.indicator_of_notMem (by simpa using ht0) _
  rw [hbot, zero_add, Finsupp.sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  refine Set.indicator_of_notMem ?_ _
  simp only [Set.mem_Ioc, not_and, not_le]
  intro _
  exact lt_of_le_of_lt (V.property p hp) ht

/-- **The weighted simple-process embedding**: the horizon-bounded simple processes into `L²(ν)`
for an arbitrary finite predictable measure `ν`. -/
noncomputable def simpleAssemblyOfMeasure (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (ν : @Measure (ℝ≥0 × Ω) ℱ.predictable) [IsFiniteMeasure ν] :
    TBoundedSP T ℱ →ₗ[ℝ] Lp ℝ 2 ν where
  toFun V := (memLp_uncurry_of_isFiniteMeasure ℱ ν V.val).toLp _
  map_add' V W := by
    change (memLp_uncurry_of_isFiniteMeasure ℱ ν (V + W : TBoundedSP T ℱ).val).toLp _ = _
    rw [Submodule.coe_add,
      ← MemLp.toLp_add (memLp_uncurry_of_isFiniteMeasure ℱ ν V.val)
        (memLp_uncurry_of_isFiniteMeasure ℱ ν W.val)]
    congr 1
    exact uncurry_coe_add ℱ V.val W.val
  map_smul' c V := by
    change (memLp_uncurry_of_isFiniteMeasure ℱ ν (c • V : TBoundedSP T ℱ).val).toLp _ = _
    rw [Submodule.coe_smul, RingHom.id_apply,
      ← MemLp.toLp_const_smul c (memLp_uncurry_of_isFiniteMeasure ℱ ν V.val)]
    congr 1
    exact uncurry_coe_smul ℱ c V.val

lemma coeFn_simpleAssemblyOfMeasure (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (ν : @Measure (ℝ≥0 × Ω) ℱ.predictable) [IsFiniteMeasure ν] (V : TBoundedSP T ℱ) :
    ⇑(simpleAssemblyOfMeasure T ℱ ν V) =ᵐ[ν] Function.uncurry ⇑V.val :=
  (memLp_uncurry_of_isFiniteMeasure ℱ ν V.val).coeFn_toLp

/-- Linear map from horizon-bounded simple processes into predictable L²: the weighted embedding
for the trim measure. -/
noncomputable def simpleAssemblyT (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    TBoundedSP T ℱ →ₗ[ℝ] Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  simpleAssemblyOfMeasure T ℱ _

/-- A function with vanishing integral over every predictable rectangle has vanishing integral
over every predictable set, for any finite predictable measure carried by `(0,T] × Ω`. -/
theorem setIntegral_eq_zero_of_forall_rect (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    {ν : @Measure (ℝ≥0 × Ω) ℱ.predictable}
    (hν : ∀ᵐ z ∂ν, z.1 ∈ Set.Ioc 0 T) {g : ℝ≥0 × Ω → ℝ} (hg_int : Integrable g ν)
    (h_orth : ∀ R ∈ predictableRect (mΩ := mΩ) ℱ, ∫ z in R, g z ∂ν = 0)
    (s : Set (ℝ≥0 × Ω)) (hs : MeasurableSet[ℱ.predictable] s) :
    ∫ z in s, g z ∂ν = 0 := by
  have h_total : ∫ z, g z ∂ν = 0 := by
    rcases eq_or_ne T 0 with hT | hT
    · have h_zero : ν = 0 := by
        subst hT
        simpa [Set.Ioc_self, ae_iff] using hν
      rw [h_zero]
      exact integral_zero_measure _
    have hR : Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) ∈ predictableRect (mΩ := mΩ) ℱ :=
      Or.inr ⟨0, T, pos_iff_ne_zero.2 hT, Set.univ, MeasurableSet.univ, rfl⟩
    rw [← h_orth _ hR, ← setIntegral_univ]
    exact setIntegral_congr_set (Filter.eventuallyEq_set.2 (hν.mono fun z hz ↦
      iff_of_true (Set.mem_univ z) ⟨hz, Set.mem_univ _⟩))
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∫ z in s, g z ∂ν = 0)
    (h_eq := (generateFrom_predictableRect ℱ).symm)
    (h_inter := isPiSystem_predictableRect ℱ)
    (empty := setIntegral_empty)
    (basic := fun R hR ↦ h_orth R hR)
    (compl := ?_) (iUnion := ?_) s hs
  · intro S hS hPS
    have h_split := integral_add_compl (μ := ν) (f := g) hS hg_int
    linarith
  · intro f hf hfm hf_zero
    rw [integral_iUnion hfm hf hg_int.integrableOn]
    simp [hf_zero]

lemma setIntegral_eq_zero_of_orthogonal_pred (T : ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ)
    {g : ℝ≥0 × Ω → ℝ}
    (hg_int : Integrable g (trimMeasureT (μ := μ) T ℱ))
    (h_orth : ∀ R ∈ predictableRect (mΩ := mΩ) ℱ,
      ∫ z in R, g z ∂(trimMeasureT (μ := μ) T ℱ) = 0)
    (s : Set (ℝ≥0 × Ω))
    (hs : MeasurableSet[ℱ.predictable] s) :
    ∫ z in s, g z ∂(trimMeasureT (μ := μ) T ℱ) = 0 :=
  setIntegral_eq_zero_of_forall_rect T ℱ (ae_fst_mem_Ioc_trimMeasureT T ℱ) hg_int h_orth s hs

/-- Horizon-bounded simple process associated with a predictable rectangle. -/
noncomputable def iocSPT {T : ℝ≥0} (ℱ : Filtration ℝ≥0 mΩ)
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) :
    TBoundedSP T ℱ :=
  ⟨(ElementaryPredictableSet.IocProd a b hF).indicator (1 : ℝ), fun p hp ↦ by

    have h_I_eq : (ElementaryPredictableSet.IocProd a b hF).I = {(a, b)} := by
      show (if a ≤ b then ({(a, b)} : Finset _) else ∅) = _
      rw [ite_eq_left hab]
    have h_in_I : p ∈ (ElementaryPredictableSet.IocProd a b hF).I := by
      by_contra hp_not
      apply Finsupp.mem_support_iff.mp hp
      show ((ElementaryPredictableSet.IocProd a b hF).indicator 1).value p = 0
      simp [ElementaryPredictableSet.indicator, Finsupp.onFinset_apply, hp_not]
    rw [h_I_eq, Finset.mem_singleton] at h_in_I
    rcases h_in_I with rfl
    exact hbT⟩

lemma uncurry_iocSPT_eq {T : ℝ≥0} (ℱ : Filtration ℝ≥0 mΩ)
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) :
    Function.uncurry ⇑(iocSPT ℱ hab hbT hF : TBoundedSP T ℱ).val
      = (Set.Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) := by
  funext ⟨t, ω⟩
  change ⇑((ElementaryPredictableSet.IocProd a b hF).indicator (1 : ℝ)) t ω
      = (Set.Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) (t, ω)
  rw [ElementaryPredictableSet.coe_indicator,
      ElementaryPredictableSet.coe_IocProd a b hF]
  rfl

/-- The embedded rectangle `iocSPT ℱ hab hbT hF` is the indicator of `Ioc a b ×ˢ F`,
`trimMeasureT`-a.e. -/
lemma ae_simpleAssemblyT_iocSPT {T : ℝ≥0} (ℱ : Filtration ℝ≥0 mΩ)
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) :
    (simpleAssemblyT (μ := μ) T ℱ (iocSPT ℱ hab hbT hF) : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] (Set.Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [MemLp.coeFn_toLp (memLp_uncurry_trimMeasureT (μ := μ) T ℱ
      (iocSPT ℱ hab hbT hF).val)] with z hz
  exact hz.trans (congrFun (uncurry_iocSPT_eq ℱ hab hbT hF) z)

lemma setIntegral_eq_setIntegral_inter_supp {T : ℝ≥0}
    (ℱ : Filtration ℝ≥0 mΩ)
    (g : ℝ≥0 × Ω → ℝ) (R : Set (ℝ≥0 × Ω))
    (hR : MeasurableSet[ℱ.predictable] R) :
    ∫ z in R, g z ∂(trimMeasureT (μ := μ) T ℱ) =
      ∫ z in R ∩ (Set.Ioc 0 T ×ˢ Set.univ), g z ∂(trimMeasureT (μ := μ) T ℱ) := by
  let 𝓕 := ℱ

  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hS_pred : MeasurableSet (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) :=
    MeasureTheory.measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) 0 T MeasurableSet.univ

  have h1 : (trimMeasureT (μ := μ) T ℱ).restrict R
      = (trimMeasureT (μ := μ) T ℱ).restrict (R ∩ Set.Ioc 0 T ×ˢ Set.univ) := by
    rw [trimMeasureT_eq_restrict,
        Measure.restrict_restrict hR,
        Measure.restrict_restrict (hR.inter hS_pred),
        Set.inter_assoc, Set.inter_self]
  show ∫ z, g z ∂((trimMeasureT (μ := μ) T ℱ).restrict R)
      = ∫ z, g z ∂((trimMeasureT (μ := μ) T ℱ).restrict (R ∩ Set.Ioc 0 T ×ˢ Set.univ))
  rw [h1]

/-- The embedded rectangles: the `L²` classes `simpleAssemblyT T ℱ (iocSPT ℱ hab hbT hF)` of the
indicators of `Ioc a b ×ˢ F`, for `a ≤ b ≤ T` and `F ∈ ℱ a` (`ae_simpleAssemblyT_iocSPT`). -/
def rectangleIndicators (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    Set (Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :=
  {f | ∃ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (F : Set Ω) (hF : MeasurableSet[ℱ a] F),
    f = simpleAssemblyT (μ := μ) T ℱ (iocSPT ℱ hab hbT hF)}

/-- **The rectangles span a dense subspace** of `L²(ν)` for every finite predictable measure `ν`
carried by `(0,T] × Ω`. A function orthogonal to every rectangle has vanishing integral over every
predictable set. -/
theorem dense_span_rectangles (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (ν : @Measure (ℝ≥0 × Ω) ℱ.predictable) [IsFiniteMeasure ν]
    (hν : ∀ᵐ z ∂ν, z.1 ∈ Set.Ioc 0 T) :
    Dense (Submodule.span ℝ {f : Lp ℝ 2 ν | ∃ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
      (F : Set Ω) (hF : MeasurableSet[ℱ a] F),
      f = simpleAssemblyOfMeasure T ℱ ν (iocSPT ℱ hab hbT hF)} : Set (Lp ℝ 2 ν)) := by
  set K := Submodule.span ℝ {f : Lp ℝ 2 ν | ∃ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (F : Set Ω) (hF : MeasurableSet[ℱ a] F),
    f = simpleAssemblyOfMeasure T ℱ ν (iocSPT ℱ hab hbT hF)} with hK
  suffices h_orth_bot : Kᗮ = ⊥ from
    Submodule.dense_iff_topologicalClosure_eq_top.2
      (Submodule.topologicalClosure_eq_top_iff.2 h_orth_bot)
  rw [Submodule.eq_bot_iff]
  intro g h_mem
  rw [Submodule.mem_orthogonal] at h_mem
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have h_orth : ∀ R ∈ predictableRect (mΩ := mΩ) ℱ, ∫ z in R, g z ∂ν = 0 := by
    have hclip : ∀ R : Set (ℝ≥0 × Ω),
        ∫ z in R, g z ∂ν = ∫ z in R ∩ Set.Ioc 0 T ×ˢ Set.univ, g z ∂ν := fun R ↦
      setIntegral_congr_set (Filter.eventuallyEq_set.2 (hν.mono fun z hz ↦
        ⟨fun h ↦ ⟨h, hz, Set.mem_univ _⟩, fun h ↦ h.1⟩))
    intro R hR
    rw [hclip]
    rcases hR with ⟨F₀, hF₀, rfl⟩ | ⟨a, b, _hab, F, hF, rfl⟩
    · have h_empty : ({(⊥ : ℝ≥0)} ×ˢ F₀) ∩ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) = ∅ := by
        rw [Set.prod_inter_prod,
          show ({(⊥ : ℝ≥0)} ∩ Set.Ioc 0 T : Set ℝ≥0) = ∅ by ext x; simp, Set.empty_prod]
      rw [h_empty, setIntegral_empty]
    have h_inter : (Set.Ioc a b ×ˢ F) ∩ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω))
        = Set.Ioc a (min b T) ×ˢ F := by
      rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc, Set.inter_univ,
        max_eq_left (show (0 : ℝ≥0) ≤ a from bot_le)]
    rw [h_inter]
    by_cases hab' : a ≤ min b T
    swap
    · rw [Set.Ioc_eq_empty (not_lt.mpr (not_le.1 hab').le), Set.empty_prod, setIntegral_empty]
    have h_inner := h_mem _ (Submodule.subset_span
      ⟨a, min b T, hab', min_le_right _ _, F, hF, rfl⟩)
    rw [L2.inner_def] at h_inner
    rw [← integral_indicator (MeasureTheory.measurableSet_predictable_Ioc_prod
      (𝓕 := ℱ) _ _ hF), ← h_inner]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_simpleAssemblyOfMeasure T ℱ ν
      (iocSPT ℱ hab' (min_le_right _ _) hF)] with z hz
    rw [hz, uncurry_iocSPT_eq]
    by_cases hz_in : z ∈ Set.Ioc a (min b T) ×ˢ F
    · simp [hz_in]
    · simp [hz_in]
  refine (Lp.eq_zero_iff_ae_eq_zero (f := g)).mpr ?_
  exact Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun _ _ _ ↦ ((Lp.memLp g).integrable one_le_two).integrableOn)
    (fun s hs _ ↦ setIntegral_eq_zero_of_forall_rect T ℱ hν
      ((Lp.memLp g).integrable one_le_two) h_orth s hs)

/-- **The rectangles span a dense subspace** of `Lp 2 (trimMeasureT T ℱ)`. -/
theorem dense_span_rectangleIndicators (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    Dense (Submodule.span ℝ (rectangleIndicators (μ := μ) T ℱ) :
      Set (Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))) :=
  dense_span_rectangles T ℱ _ (ae_fst_mem_Ioc_trimMeasureT T ℱ)

/-- **Density**: the image of `simpleAssemblyT` is dense in `Lp 2 (trimMeasureT T ℱ)`, since it
contains the rectangles, whose span is dense (`dense_span_rectangleIndicators`). -/
theorem simpleAssemblyT_denseRange (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) :
    DenseRange (simpleAssemblyT (μ := μ) T ℱ) :=
  (dense_span_rectangleIndicators T ℱ).mono fun _ hf ↦ LinearMap.mem_range.1 <|
    Submodule.span_le.2
      (by rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩; exact LinearMap.mem_range_self _ _) hf

/-- **A continuous linear map out of the predictable `L²` is fixed by its values on the
rectangles**: two that agree on every `rectangleIndicators` element are equal. -/
theorem ext_rectangleIndicators {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    {L₁ L₂ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →L[ℝ] E}
    (h : ∀ f ∈ rectangleIndicators (μ := μ) T ℱ, L₁ f = L₂ f) : L₁ = L₂ :=
  ContinuousLinearMap.ext_on (dense_span_rectangleIndicators T ℱ) fun _ hf ↦ h _ hf

/-! ### Paths of simple processes and their distance to a class -/

/-- **A path of a simple process is `L²` in time** on `(0, T]`: it is a bounded step function. -/
theorem memLp_slice (T : ℝ≥0) {ℱ : Filtration ℝ≥0 mΩ}
    (V : SimpleProcess ℝ ℱ) (ω : Ω) :
    MemLp (fun s ↦ ⇑V s ω) 2 (ItoIntegralL2.timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := by
  have : IsFiniteMeasure (ItoIntegralL2.timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
    inferInstanceAs (IsFiniteMeasure (timeMeasureT T))
  refine MemLp.of_bound
    (((V.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (V.valueBotBound + ∑ p ∈ V.value.support, V.valueBound) (ae_of_all _ fun s ↦ ?_)
  rw [SimpleProcess.apply_eq, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Set.indicator]
    split_ifs with h
    · exact V.valueBot_le_valueBotBound ω
    · rw [abs_zero]; exact V.valueBotBound_nonneg
  · rw [Finsupp.sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [Set.indicator]
    split_ifs with h
    · rw [← Real.norm_eq_abs]; exact V.value_le_valueBound p ω
    · rw [abs_zero]; exact V.valueBound_nonneg

/-- **The ω-slice energy of a simple embedding minus a target.** `∫_Ω ∫₀ᵀ (⇑W − ⇑g)² ds dμ` equals
the squared `E`-distance `‖simpleAssemblyT W − g‖²` so the energies of the paths vanish in
`L¹(μ)` when the processes converge to `g`. Tonelli through the trim↔product transfer
(`integral_trim_ae` + `ae_eq_of_ae_eq_trim`, both keyed off `AEStronglyMeasurable` w.r.t. the
trim). -/
theorem drift_slice_energy_eq (T : ℝ≥0) {ℱ : Filtration ℝ≥0 mΩ}
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
        (W : TBoundedSP T ℱ) :
    (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑W.val s ω - ⇑g (s, ω)) ^ 2 ∂ItoIntegralL2.timeMeasure ∂μ)
      = ‖simpleAssemblyT (μ := μ) T ℱ W - g‖ ^ 2 := by
  set h := simpleAssemblyT (μ := μ) T ℱ W - g with hh
  -- ⇑h agrees a.e. with the pointwise difference
  have hcoe : ⇑h =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ⇑W.val z.1 z.2 - ⇑g z :=
      by
    have h1 : ⇑h =ᵐ[trimMeasureT (μ := μ) T ℱ]
        ⇑(simpleAssemblyT (μ := μ) T ℱ W) - ⇑g := Lp.coeFn_sub _ _
    have h2 : ⇑(simpleAssemblyT (μ := μ) T ℱ W)
        =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry ⇑W.val :=
      (memLp_uncurry_trimMeasureT (μ := μ) T ℱ W.val).coeFn_toLp
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, Pi.sub_apply, hz2]; rfl
  have hcoe_prod : ⇑h =ᵐ[(timeMeasureT T).prod μ] fun z ↦ ⇑W.val z.1 z.2 - ⇑g z :=
    ae_eq_of_ae_eq_trim hcoe
  have hcoesq : (fun z ↦ (⇑h z) ^ 2)
      =ᵐ[(timeMeasureT T).prod μ] fun z ↦ (⇑W.val z.1 z.2 - ⇑g z) ^ 2 := by
    filter_upwards [hcoe_prod] with z hz; rw [hz]
  -- ⇑h is L² over the product, so (⇑h)² is integrable there
  have hmemh_prod : MemLp (⇑h) 2 ((timeMeasureT T).prod μ) := memLp_prod_of_lp T
      ℱ h
  have hinth : Integrable (fun z ↦ (⇑h z) ^ 2) ((timeMeasureT T).prod μ) :=
      hmemh_prod.integrable_sq
  have hintdiff : Integrable (fun z ↦ (⇑W.val z.1 z.2 - ⇑g z) ^ 2)
      ((timeMeasureT T).prod μ) :=
    hinth.congr hcoesq
  have hsm_hsq : AEStronglyMeasurable[ℱ.predictable] (fun z ↦ (⇑h z) ^ 2)
      (trimMeasureT (μ := μ) T ℱ) := (Lp.aestronglyMeasurable h).pow 2
  have htrim2 : (∫ z, (⇑h z) ^ 2 ∂trimMeasureT (μ := μ) T ℱ)
      = ∫ z, (⇑h z) ^ 2 ∂((timeMeasureT T).prod μ) :=
    (integral_trim_ae ℱ.predictable_le_prod hsm_hsq).symm
  rw [lp_two_norm_sq, htrim2, integral_congr_ae hcoesq, integral_prod _ hintdiff]
  exact integral_integral_swap hintdiff.swap

/-- **The prod-`L²` integrability of a simple embedding minus a target's pointwise difference
squared** — the Fubini feed for the ω-slice energy `Dₙ`. -/
theorem drift_slice_sq_integrable (T : ℝ≥0) {ℱ : Filtration ℝ≥0 mΩ}
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
        (W : TBoundedSP T ℱ) :
    Integrable (fun z ↦ (⇑W.val z.1 z.2 - ⇑g z) ^ 2) ((timeMeasureT T).prod μ) := by
  set h := simpleAssemblyT (μ := μ) T ℱ W - g with hh
  have h2 : ⇑(simpleAssemblyT (μ := μ) T ℱ W)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry ⇑W.val :=
    (memLp_uncurry_trimMeasureT (μ := μ) T ℱ W.val).coeFn_toLp
  have hcoe_trim : ⇑h =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ⇑W.val z.1 z.2 - ⇑g
      z := by
    filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ W) g, h2] with z
        hz1 hz2
    rw [hz1, Pi.sub_apply, hz2]; rfl
  have hcoe : ⇑h =ᵐ[(timeMeasureT T).prod μ] fun z ↦ ⇑W.val z.1 z.2 - ⇑g z :=
    ae_eq_of_ae_eq_trim hcoe_trim
  exact (memLp_prod_of_lp T ℱ h).integrable_sq.congr
    (by filter_upwards [hcoe] with z hz; rw [hz])

end MathFinLib.FilteredIto.CommonPredictable
