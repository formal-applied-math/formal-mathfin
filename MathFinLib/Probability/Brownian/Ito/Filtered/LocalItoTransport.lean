/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLift
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoMaximal
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral

/-!
# The Itô integral under a measure-preserving map and a new origin of time

Let `φ : Ω' → Ω` preserve the measures, let the preimage of every event of `ℱ (r + t)` be an event
of `ℱ' t`, and let the increments of `B'` be those of `B` after `r`, at `φ`. Then almost surely, for
all `t ≤ T`,

`∫₀ᵗ σ(r + s, φ) dB'_s = (∫₀^{r + t} σ dB - ∫₀^r σ dB) ∘ φ`.

With `r = 0` a solution of a stochastic differential equation can be moved between two probability
spaces, and for `φ = id` the integral is the same for a filtration and for a larger one on which `B`
is still a Brownian motion. With `φ = id` and any `r` the integral, and so a solution, can be
restarted at the time `r`.

The map `(s, ω) ↦ (r + s, φ ω)` sends the predictable measure on `(0, T]` to the one on
`(r, r + T]`. The two sides are continuous linear maps of an `L²` kernel, and they agree on the
indicators of predictable rectangles, which span a dense subspace. The local integral agrees with
the integrals of `L²` kernels up to the energy stops of `σ`.

## Main definitions

* `composeKernel`: composition of a predictable `L²` kernel with `(s, ω) ↦ (r + s, φ ω)`.

## Main results

* `measurePreserving_timeShift`: the map `(s, ω) ↦ (r + s, φ ω)` and the predictable measures.
* `itoContinuousMod_composeKernel`: the identity for the integral of an `L²` kernel.
* `localItoMod_transport`: the identity above.
* `localItoMod_comp`: the case `r = 0`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

Itô integral, change of probability space, change of filtration, restart, MSC 60H05
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure measurePreserving_add_left_timeMeasure)
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonProcess
  MathFinLib.FilteredIto.CommonProcessGeneral
open scoped NNReal ENNReal

namespace MathFinLib.FilteredIto.LocalIto

variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {B σ : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
  {φ : Ω' → Ω} {r T : ℝ≥0}

/-! ### Predictable kernels -/

/-- The map `(s, ω) ↦ (r + s, φ ω)`. -/
def timeShift (r : ℝ≥0) (φ : Ω' → Ω) (p : ℝ≥0 × Ω') : ℝ≥0 × Ω := (r + p.1, φ p.2)

/-- Predictable sets pull back to predictable sets. -/
theorem measurable_timeShift (hφ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ) :
    Measurable[ℱ'.predictable, ℱ.predictable] (timeShift r φ) := by
  refine @measurable_generateFrom _ _ ℱ'.predictable _ _ ?_
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · rcases eq_or_ne r 0 with rfl | hr
    · convert measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ')
        (hφ 0 (show MeasurableSet[ℱ (0 + 0)] A by rwa [add_zero])) using 1
      ext p
      simp [timeShift]
    · convert @MeasurableSet.empty _ ℱ'.predictable using 1
      ext p
      simp [timeShift, hr]
  · have hA' : MeasurableSet[ℱ' (i - r)] (φ ⁻¹' A) := hφ _ (ℱ.mono le_add_tsub _ hA)
    rcases le_or_gt r i with hri | hri
    · refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨i - r, _, hA', ?_⟩)
      ext p
      simp [timeShift, tsub_lt_iff_left hri]
    · have h0 : i - r = 0 := tsub_eq_zero_of_le hri.le
      rw [h0] at hA'
      have h1 := (measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ') hA').union
        (measurableSet_predictable_Ioi_prod (𝓕 := ℱ') hA')
      convert h1 using 1
      ext p
      have h2 : i < r + p.1 := hri.trans_le le_self_add
      have h3 : p.1 = 0 ∨ 0 < p.1 := (zero_le (a := p.1)).eq_or_lt.imp Eq.symm id
      simp only [timeShift, mem_preimage, mem_prod, mem_Ioi, h2, true_and, mem_union,
        mem_singleton_iff, bot_eq_zero]
      tauto

omit [IsProbabilityMeasure μ] in
/-- The map `(s, ω) ↦ (r + s, φ ω)` sends the predictable measure on `(0, T]` to the predictable
measure on `(r, r + T]`. -/
theorem measurePreserving_timeShift (hφ : MeasurePreserving φ μ' μ)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ) :
    @MeasurePreserving _ _ ℱ'.predictable ℱ.predictable (timeShift r φ)
      (trimMeasureT (μ := μ') T ℱ')
      (@Measure.restrict _ ℱ.predictable (trimMeasureT (μ := μ) (r + T) ℱ) (Ioi r ×ˢ univ)) := by
  have hΘ := measurable_timeShift hφℱ
  have : IsProbabilityMeasure μ := by rw [← hφ.map_eq]; infer_instance
  refine @MeasurePreserving.mk _ _ ℱ'.predictable ℱ.predictable _ _ _ hΘ ?_
  refine @Measure.ext _ ℱ.predictable _ _ fun S hS ↦ ?_
  have hr : MeasurableSet[ℱ.predictable] (Ioi r ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod (@MeasurableSet.univ _ (ℱ r))
  rw [@Measure.map_apply _ _ ℱ'.predictable ℱ.predictable _ _ hΘ _ hS,
    @Measure.restrict_apply _ ℱ.predictable _ _ _ hS, trimMeasureT, trimMeasureT,
    trim_measurableSet_eq _ (hΘ hS), trim_measurableSet_eq _ (hS.inter hr),
    ← Measure.restrict_apply (ℱ.predictable_le_prod _ hS), ← Measure.prod_restrict,
    Measure.restrict_univ, timeMeasureT, timeMeasureT, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, Ioc_inter_Ioi, max_eq_right zero_le]
  exact ((measurePreserving_add_left_timeMeasure r T).prod hφ).measure_preimage
    (ℱ.predictable_le_prod _ hS).nullMeasurableSet

/-- Composition of a predictable `L²` kernel with `(s, ω) ↦ (r + s, φ ω)`. -/
def composeKernel (T : ℝ≥0) (hφ : MeasurePreserving φ μ' μ)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) (r + T) ℱ) →L[ℝ] Lp ℝ 2 (trimMeasureT (μ := μ') T ℱ') :=
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let _ : MeasurableSpace (ℝ≥0 × Ω') := ℱ'.predictable
  (Lp.compMeasurePreservingₗᵢ ℝ (timeShift r φ)
    (measurePreserving_timeShift hφ hφℱ)).toContinuousLinearMap ∘L
      LpToLpRestrictCLM (ℝ≥0 × Ω) ℝ ℝ (trimMeasureT (μ := μ) (r + T) ℱ) 2 (Ioi r ×ˢ univ)

omit [IsProbabilityMeasure μ] in
/-- The kernel of a predictable function, composed with the map. -/
theorem coeFn_composeKernel (hφ : MeasurePreserving φ μ' μ)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ) {κ : Lp ℝ 2 (trimMeasureT (μ := μ) (r + T) ℱ)}
    {f : ℝ≥0 × Ω → ℝ} (hκ : ⇑κ =ᵐ[trimMeasureT (μ := μ) (r + T) ℱ] f) :
    ⇑(composeKernel T hφ hφℱ κ) =ᵐ[trimMeasureT (μ := μ') T ℱ'] f ∘ timeShift r φ :=
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let _ : MeasurableSpace (ℝ≥0 × Ω') := ℱ'.predictable
  have hθ := measurePreserving_timeShift (T := T) hφ hφℱ
  (Lp.coeFn_compMeasurePreserving _ hθ).trans (hθ.quasiMeasurePreserving.ae_eq_comp
    ((LpToLpRestrictCLM_coeFn ℝ _ κ).trans (ae_restrict_of_ae hκ)))

/-! ### The integral of an `L²` kernel -/

omit [IsProbabilityMeasure μ] in
/-- The elementary integral of a rectangle up to time `t`. -/
theorem itoSimpleProcess_iocSPT (hBm : ∀ t, Measurable (B t)) {a b : ℝ≥0} (hab : a ≤ b)
    (hbT : b ≤ T) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) (t : ℝ≥0) :
    itoSimpleProcess hBm (iocSPT ℱ hab hbT hF).val t
      = F.indicator fun ω ↦ B (min b t) ω - B (min a t) ω := by
  rw [← CommonL2.itoSimple_iocSPT (B := fun s ↦ B (min s t)) ℱ (fun s ↦ hBm _) hab hbT hF]
  funext ω
  rw [itoSimpleProcess_apply, CommonL2.itoSimple_apply]

/-- The integral of a composed kernel, at one time. -/
theorem itoProcessCLM_composeKernel (hB : IsFilteredPreBrownian B ℱ μ)
    (hB' : IsFilteredPreBrownian B' ℱ' μ') (hφ : MeasurePreserving φ μ' μ)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ)
    (hinc : ∀ s t ω, B' t ω - B' s ω = B (r + t) (φ ω) - B (r + s) (φ ω)) (T t : ℝ≥0)
    (κ : Lp ℝ 2 (trimMeasureT (μ := μ) (r + T) ℱ)) :
    itoProcessCLM hB' T t (composeKernel T hφ hφℱ κ) =ᵐ[μ']
      (itoProcessCLM hB (r + T) (r + t) κ - itoProcessCLM hB (r + T) r κ : Lp ℝ 2 μ) ∘ φ := by
  let D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ' :=
    (Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap
  have hD (f : Lp ℝ 2 μ) : ⇑(D f) =ᵐ[μ'] f ∘ φ := Lp.coeFn_compMeasurePreserving f hφ
  have key : (itoProcessCLM hB' T t).comp (composeKernel T hφ hφℱ)
      = D.comp (itoProcessCLM hB (r + T) (r + t) - itoProcessCLM hB (r + T) r) := by
    refine ext_rectangleIndicators ?_
    rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩
    have hF' : MeasurableSet[ℱ' (a - r)] (φ ⁻¹' F) := hφℱ _ (ℱ.mono le_add_tsub _ hF)
    have hab' : a - r ≤ b - r := tsub_le_tsub_right hab r
    have hbT' : b - r ≤ T := tsub_le_iff_left.2 hbT
    have hC : composeKernel T hφ hφℱ (simpleAssemblyT (r + T) ℱ (iocSPT ℱ hab hbT hF))
        = simpleAssemblyT T ℱ' (iocSPT ℱ' hab' hbT' hF') := by
      refine Lp.ext ?_
      filter_upwards [coeFn_composeKernel hφ hφℱ (ae_simpleAssemblyT_iocSPT (μ := μ) ℱ hab hbT hF),
        ae_simpleAssemblyT_iocSPT (μ := μ') ℱ' hab' hbT' hF',
        ae_fst_mem_Ioc_trimMeasureT (μ := μ') T ℱ'] with p h1 h2 h3
      rw [h1, h2]
      have h4 (c : ℝ≥0) : c - r < p.1 ↔ c < r + p.1 := by
        rcases le_total r c with h | h
        · exact tsub_lt_iff_left h
        · rw [tsub_eq_zero_of_le h]
          exact iff_of_true h3.1 (h.trans_lt (lt_add_of_pos_right r h3.1))
      have h5 : timeShift r φ p ∈ Ioc a b ×ˢ F ↔ p ∈ Ioc (a - r) (b - r) ×ˢ (φ ⁻¹' F) :=
        and_congr_left' (and_congr (h4 a).symm (by rw [← not_lt, ← not_lt, h4 b]; rfl))
      by_cases hp : timeShift r φ p ∈ Ioc a b ×ˢ F
      · rw [Function.comp_apply, indicator_of_mem hp, indicator_of_mem (h5.1 hp)]
      · rw [Function.comp_apply, indicator_of_notMem hp, indicator_of_notMem (h5.not.1 hp)]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hC,
      sub_apply, itoProcessCLM_simpleAssemblyT, itoProcessCLM_simpleAssemblyT,
      itoProcessCLM_simpleAssemblyT]
    refine Lp.ext ?_
    let U := (iocSPT ℱ hab hbT hF).val
    have hU (s : ℝ≥0) := hφ.quasiMeasurePreserving.ae_eq_comp
      (memLp_itoSimpleProcess hB hB.measurable_eval U s).coeFn_toLp
    filter_upwards [hD (itoSimpleProcessLp hB hB.measurable_eval U (r + t)
        - itoSimpleProcessLp hB hB.measurable_eval U r),
      hφ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub
        (itoSimpleProcessLp hB hB.measurable_eval U (r + t))
        (itoSimpleProcessLp hB hB.measurable_eval U r)), hU (r + t), hU r,
      (memLp_itoSimpleProcess hB' hB'.measurable_eval
        (iocSPT ℱ' hab' hbT' hF').val t).coeFn_toLp] with ω h1 h2 h3 h4 h5
    have hmin (c : ℝ≥0) : B (r + min (c - r) t) (φ ω) - B r (φ ω)
        = B (min c (r + t)) (φ ω) - B (min c r) (φ ω) := by
      rcases le_total r c with h | h
      · rw [min_eq_right h, ← min_add_add_left, add_tsub_cancel_of_le h]
      · rw [tsub_eq_zero_of_le h, min_eq_left zero_le, add_zero, min_eq_left h,
          min_eq_left (h.trans le_self_add), sub_self, sub_self]
    simp only [Function.comp_apply, Pi.sub_apply] at h2 h3 h4
    rw [h1, Function.comp_apply, h2, itoSimpleProcessLp, itoSimpleProcessLp, itoSimpleProcessLp,
      h3, h4, h5, itoSimpleProcess_iocSPT, itoSimpleProcess_iocSPT, itoSimpleProcess_iocSPT]
    by_cases hω : φ ω ∈ F
    · rw [indicator_of_mem (show ω ∈ φ ⁻¹' F from hω), indicator_of_mem hω, indicator_of_mem hω,
        hinc]
      linear_combination hmin b - hmin a
    · rw [indicator_of_notMem (show ω ∉ φ ⁻¹' F from hω), indicator_of_notMem hω,
        indicator_of_notMem hω, sub_zero]
  have h1 := congrArg (fun L ↦ L κ) key
  simp only [ContinuousLinearMap.comp_apply, sub_apply] at h1
  rw [h1]
  exact hD _

/-- The continuous integral of a composed kernel, at all times at once. -/
theorem itoContinuousMod_composeKernel (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hB' : IsFilteredPreBrownian B' ℱ' μ')
    (hBc' : ∀ ω, Continuous fun t ↦ B' t ω) (hφ : MeasurePreserving φ μ' μ)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ)
    (hinc : ∀ s t ω, B' t ω - B' s ω = B (r + t) (φ ω) - B (r + s) (φ ω)) (T : ℝ≥0)
    (κ : Lp ℝ 2 (trimMeasureT (μ := μ) (r + T) ℱ)) :
    ∀ᵐ ω ∂μ', ∀ t ≤ T, itoContinuousMod T hB'.measurable_eval (composeKernel T hφ hφℱ κ) t ω
      = itoContinuousMod (r + T) hB.measurable_eval κ (r + t) (φ ω)
        - itoContinuousMod (r + T) hB.measurable_eval κ r (φ ω) := by
  refine ae_forall_eq_of_continuousOn T (itoContinuousMod_continuousOn hB' T _ hBc' _) ?_
    fun t ht ↦ ?_
  · filter_upwards [hφ.quasiMeasurePreserving.ae
      (itoContinuousMod_continuousOn hB (r + T) hB.measurable_eval hBc κ)] with ω h
    have hr : MapsTo (r + ·) (Icc 0 T) (Icc 0 (r + T)) := fun t ht ↦
      ⟨zero_le, add_le_add_right ht.2 r⟩
    exact (h.comp (continuous_const_add r).continuousOn hr).sub continuousOn_const
  · have hmod {s : ℝ≥0} (hs : s ≤ r + T) := hφ.quasiMeasurePreserving.ae_eq_comp
      (itoContinuousMod_modification hB (r + T) hB.measurable_eval hBc κ hs)
    filter_upwards [itoContinuousMod_modification hB' T hB'.measurable_eval hBc'
        (composeKernel T hφ hφℱ κ) ht, itoProcessCLM_composeKernel hB hB' hφ hφℱ hinc T t κ,
      hφ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub (itoProcessCLM hB (r + T) (r + t) κ)
        (itoProcessCLM hB (r + T) r κ)), hmod (add_le_add_right ht r), hmod le_self_add]
      with ω h1 h2 h3 h4 h5
    simp only [Function.comp_apply, Pi.sub_apply] at h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]

/-! ### The local integral -/

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] in
/-- A pathwise square-integrable process, moved by `r` and composed with a map that pulls the events
of `ℱ (r + t)` back to events of `ℱ' t`. -/
theorem PathwiseSquareIntegrable.transport (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ)
    (hσ : PathwiseSquareIntegrable ℱ (r + T) σ) :
    PathwiseSquareIntegrable ℱ' T fun t ω ↦ σ (r + t) (φ ω) where
  predictable := StronglyMeasurable.comp_measurable hσ.predictable (measurable_timeShift hφℱ)
  integrable_sq ω := (measurePreserving_add_left_timeMeasure r T).integrable_comp_of_integrable
    (IntegrableOn.mono_set (hσ.integrable_sq (φ ω)) (Ioc_subset_Ioc_left zero_le))

/-- **The local Itô integral under a map and a new origin of time.** Let `B` and `B'` be Brownian
motions with continuous paths. Let `φ` preserve the measures, let the preimage of every event of
`ℱ (r + t)` be an event of `ℱ' t`, and let the increments of `B'` be those of `B` after `r`, at `φ`.
Let `σ` be pathwise square integrable up to `r + T`. Then almost surely, for all `t ≤ T`, the
integral of `σ (r + ·) ∘ φ` against `B'` up to `t` is the integral of `σ` against `B` from `r` to
`r + t`, at `φ`. For `φ = id` this restarts the integral at `r`. -/
theorem localItoMod_transport (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hB' : IsFilteredPreBrownian B' ℱ' μ')
    (hBc' : ∀ ω, Continuous fun t ↦ B' t ω) (hφ : MeasurePreserving φ μ' μ)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ (r + t)] φ)
    (hinc : ∀ s t ω, B' t ω - B' s ω = B (r + t) (φ ω) - B (r + s) (φ ω))
    (hσ : PathwiseSquareIntegrable ℱ (r + T) σ)
    (hσ' : PathwiseSquareIntegrable ℱ' T fun t ω ↦ σ (r + t) (φ ω)) :
    ∀ᵐ ω ∂μ', ∀ t ≤ T, localItoMod hB' hσ' t ω
      = localItoMod hB hσ (r + t) (φ ω) - localItoMod hB hσ r (φ ω) := by
  have hstop (n : ℕ) : IsStop ℱ' fun ω ↦ energyStop (r + T) σ n (φ ω) - r := fun s ↦ by
    simp only [tsub_le_iff_left]
    exact hφℱ s (isStop_energyStop hσ n (r + s))
  have hint (n : ℕ) : PathwiseSquareIntegrable ℱ' T
      fun t ω ↦ energyTrunc (r + T) σ n (r + t, φ ω) := by
    have h := (hσ.bdd_mul (w := fun t ω ↦ stopFactor (energyStop (r + T) σ n) (t, ω))
      (measurable_stopFactor (isStop_energyStop hσ n)).stronglyMeasurable
      fun t ω ↦ abs_stopFactor_le _ (t, ω)).transport hφℱ
    convert h using 3 with t ω
    simpa only [energyTrunc, stopFactor, one_mul, Function.uncurry_apply_pair] using
      indicator_mul_left (i := (r + t, φ ω))
        (stochIcc 0 fun ω ↦ (energyStop (r + T) σ n ω : WithTop ℝ≥0)) (fun _ ↦ 1)
        (Function.uncurry σ)
  have hker (n : ℕ) : ∀ᵐ ω ∂μ', ∀ t ≤ T, localItoMod hB' (hint n) t ω
      = itoContinuousMod (r + T) hB.measurable_eval (energyKernel (μ := μ) hσ n) (r + t) (φ ω)
        - itoContinuousMod (r + T) hB.measurable_eval (energyKernel (μ := μ) hσ n) r (φ ω) := by
    filter_upwards [localItoMod_eq_continuousMod hB' hBc' (hint n)
        (composeKernel T hφ hφℱ (energyKernel hσ n))
        (coeFn_composeKernel hφ hφℱ (coe_energyKernel (μ := μ) hσ n)),
      itoContinuousMod_composeKernel hB hBc hB' hBc' hφ hφℱ hinc T (energyKernel hσ n)]
      with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht]
  have huntil (n : ℕ) := localItoMod_eq_until hB' hBc' hσ' (hint n) (hstop n)
    (ae_of_all _ fun ω t ht hle ↦ by
      have h1 : r + t ≤ energyStop (r + T) σ n (φ ω) := by
        have h2 : r < energyStop (r + T) σ n (φ ω) := tsub_pos_iff_lt.1 (ht.1.trans_le hle)
        exact (le_tsub_iff_left h2.le).1 hle
      have h3 : (r + t, φ ω) ∈ stochIcc 0 fun ω ↦ (energyStop (r + T) σ n ω : WithTop ℝ≥0) :=
        mem_stochIcc_zero_coe.2 h1
      exact (indicator_of_mem h3 (Function.uncurry σ)).symm)
  filter_upwards [ae_all_iff.2 hker, ae_all_iff.2 huntil,
    hφ.quasiMeasurePreserving.ae (localItoMod_eq_energyMod hB hBc hσ)] with ω h1 h2 h3 t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (energy (r + T) σ (r + T) (φ ω))
  have hτ : r + T ≤ energyStop (r + T) σ n (φ ω) :=
    le_energyStop_of_lt hσ n le_rfl (hn.trans_lt (lt_add_one _))
  have hrt : r + t ≤ r + T := add_le_add_right ht r
  have hr : r ≤ r + T := le_self_add
  rw [h2 n t ht (le_tsub_of_add_le_left (hrt.trans hτ)), h1 n t ht, h3 n _ hrt (hrt.trans hτ),
    h3 n _ hr (hr.trans hτ)]

/-- **The local Itô integral under a map** that preserves the measures and the increments of the
driver and pulls the events of `ℱ t` back to events of `ℱ' t`: the integral of `σ ∘ φ` against `B'`
is the integral of `σ` against `B`, at `φ`. For `φ = id` the integral is the same for a filtration
and for a larger one on which `B` is still a Brownian motion. -/
theorem localItoMod_comp (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hB' : IsFilteredPreBrownian B' ℱ' μ')
    (hBc' : ∀ ω, Continuous fun t ↦ B' t ω) (hφ : MeasurePreserving φ μ' μ)
    (hφℱ : ∀ t, Measurable[ℱ' t, ℱ t] φ)
    (hinc : ∀ s t ω, B' t ω - B' s ω = B t (φ ω) - B s (φ ω))
    (hσ : PathwiseSquareIntegrable ℱ T σ)
    (hσ' : PathwiseSquareIntegrable ℱ' T fun t ω ↦ σ t (φ ω)) :
    ∀ᵐ ω ∂μ', ∀ t ≤ T, localItoMod hB' hσ' t ω = localItoMod hB hσ t (φ ω) := by
  have h := localItoMod_transport (r := 0) (T := T) hB hBc hB' hBc' hφ
    (fun t ↦ by rw [zero_add]; exact hφℱ t) (by simpa only [zero_add] using hinc)
    (by simpa only [zero_add] using hσ) (by simpa only [zero_add] using hσ')
  filter_upwards [h, hφ.quasiMeasurePreserving.ae (localItoMod_zero_ae hB hBc hσ)] with ω h1 h2 t ht
  simpa only [zero_add, h2, Pi.zero_apply, sub_zero] using h1 t ht

end MathFinLib.FilteredIto.LocalIto
