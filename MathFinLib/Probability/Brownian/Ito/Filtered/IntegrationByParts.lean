/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.Auxiliary.ConvergenceInMeasure
public import MathFinLib.Probability.Analysis.BoundedVariationPath
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonRiemann
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiniteMeanEnergy
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableModification
public import MathFinLib.Probability.Martingales.FiniteVariationIntegral
public import MathFinLib.Probability.Martingales.ItoBracket

/-!
# Integration by parts for an Itô process and a path of finite variation

Let `X = c + ∫ α ds + ∑ⱼ ∫ γⱼ dBʲ` be a continuous Itô process and `v` an adapted right-continuous
process with paths of finite variation, bounded by a constant. Then at each time `t`, almost surely

`v_t X_t - ∫_{(0,t]} X dv = v_0 c + ∫₀ᵗ v α ds + ∑ⱼ ∫₀ᵗ v_{s-} γⱼ dBʲ`.

The process `v` may jump at infinitely many times in a bounded interval, and the initial value `c`
may be random. No Itô formula is used. The Riemann sums `∑ₖ v(tₖ) (X(tₖ₊₁) - X(tₖ))` have two
limits.

* Path by path they converge to `v_t X_t - v_0 X_0 - ∫ X dv`
  (`tendsto_sum_mul_sub_of_boundedVariationOn`).
* Their drift part converges path by path to `∫ v_{s-} α ds` by dominated convergence. A path of
  finite variation has countably many discontinuities, so `v_{s-} = v_s` for almost every time.
* Their `dBʲ` part converges in measure to `∫ v_{s-} γⱼ dBʲ`. It is the integral of the frozen
  kernel `∑ₖ v(tₖ) 𝟙_{(tₖ, tₖ₊₁]} γⱼ`. At a time `s > 0` the frozen weight is `v` at the last node
  strictly before `s`, so the frozen weights tend to `v_{s-}`, and the integral is an isometry. This
  extends `CommonRiemann.tendsto_riemannStieltjes`, which asks for continuous weights.

The integral against `dv` is the one against the Stieltjes vector measure of a path. For a
continuous path it is the integral of `FiniteVariationIntegral`.

The result is classical. Jacod and Shiryaev have it for semimartingales with jumps, and a factor of
finite variation is a special case.

## Main results

* `tendstoInMeasure_sum_localItoMod`: the limit of the Riemann sums of a stochastic integral.
* `isStronglyPredictable_leftLim`: the family of left limits of an adapted process is predictable.
* `ae_leftLim_eq`, `ae_ae_leftLim_eq`: at almost every time the left limit of a path of finite
  variation is its value.
* `tendsto_sum_drift`: Riemann sums of a primitive against a weight with left limits.
* `ae_mul_itoProcess_sub_integral_eq`: integration by parts.
* `IsFiniteVariationProcess.integral_eq_setIntegral_vectorMeasure`: for a continuous path, the
  integral against the vector measure is `IsFiniteVariationProcess.integral`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §§3.2–3.3, for continuous semimartingales
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003], for
  semimartingales with jumps
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.1

## Tags

integration by parts, Itô process, bounded variation, Riemann sum, left limits, predictable process,
MSC 60H05
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open Function (leftLim)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_singleton)
open MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonContinuous
open MathFinLib.FilteredIto.CommonProcessGeneral MathFinLib.FilteredIto.CommonStopping
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonRiemann
open scoped ENNReal NNReal

namespace MathFinLib.FilteredIto.CommonRiemann

/-! ### The frozen weight at one time -/

variable {Ω : Type*}

/-- At a time `s` in `(0, T]` the frozen weight is the weight at a node `r < s` whose distance to
`s` is at most the mesh. -/
theorem exists_node_frozenFactor_eq {T s : ℝ≥0} (hs : s ∈ Ioc 0 T) {n : ℕ} (hn : n ≠ 0)
    (w : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ∃ r < s, (s : ℝ) - r ≤ T / n ∧ frozenFactor T n w (s, ω) = w r ω := by
  obtain ⟨k, hkn, hk1, hk2⟩ := exists_unifPart_lt_le hs hn
  refine ⟨unifPart T n k, hk1, ?_, ?_⟩
  · have := unifPart_succ_sub T n k
    have := NNReal.coe_le_coe.2 hk2
    linarith
  · rw [frozenFactor_eq, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkn)]
    · simp [bandInd, ← unifPart_eq_gridPt, hk1, hk2.not_gt]
    · intro j _ hj
      simp only [bandInd, ← unifPart_eq_gridPt]
      rcases lt_or_gt_of_ne hj with h | h
      · have h1 : unifPart T n (j + 1) < s := (unifPart_mono T n h).trans_lt hk1
        have h2 : unifPart T n j < s := (unifPart_mono T n j.le_succ).trans_lt h1
        simp [h1, h2]
      · have h1 : ¬ unifPart T n j < s := (hk2.trans (unifPart_mono T n h)).not_gt
        have h2 : ¬ unifPart T n (j + 1) < s :=
          (hk2.trans (unifPart_mono T n (Nat.le_trans h j.le_succ))).not_gt
        simp [h1, h2]

/-- **Pointwise convergence of the frozen weights** to the left limit, at a time in `(0, T]`. -/
theorem tendsto_frozenFactor_leftLim {T s : ℝ≥0} (hs : s ∈ Ioc 0 T) {w : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {l : ℝ} (hl : Tendsto (fun r ↦ w r ω) (𝓝[<] s) (𝓝 l)) :
    Tendsto (fun n ↦ frozenFactor T n w (s, ω)) atTop (𝓝 l) := by
  choose! r hr hrs hrw using fun (n : ℕ) (hn : n ≠ 0) ↦ exists_node_frozenFactor_eq hs hn w ω
  have hev : ∀ᶠ n : ℕ in atTop, n ≠ 0 := eventually_ne_atTop 0
  have hrlim : Tendsto r atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    have hlow := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).const_sub (s : ℝ)
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with n hn using by linarith [hrs n hn]
    · filter_upwards [hev] with n hn using NNReal.coe_le_coe.2 (hr n hn).le
  refine (hl.comp (tendsto_nhdsWithin_iff.2 ⟨hrlim, hev.mono hr⟩)).congr' ?_
  filter_upwards [hev] with n hn using (hrw n hn).symm

/-! ### Predictability -/

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The left limits of an adapted process form a predictable process. At time zero `leftLim` is the
value of the process. -/
theorem isStronglyPredictable_leftLim {v : ℝ≥0 → Ω → ℝ} (hv : StronglyAdapted ℱ v)
    (hvl : ∀ ω s, Tendsto (fun r ↦ v r ω) (𝓝[<] s) (𝓝 (leftLim (fun r ↦ v r ω) s))) :
    IsStronglyPredictable ℱ fun s ω ↦ leftLim (fun r ↦ v r ω) s := by
  rw [IsStronglyPredictable]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ isStronglyPredictable_gridPoint hv n)
    (tendsto_pi_nhds.2 fun ⟨s, ω⟩ ↦ ?_)
  rcases eq_or_ne s 0 with rfl | hs
  · simp [gridPoint, Function.uncurry,
      show leftLim (fun r ↦ v r ω) 0 = v 0 ω from leftLim_eq_of_isBot fun _ ↦ zero_le]
  · exact (hvl ω s).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_gridPoint s, .of_forall fun n ↦ gridPoint_lt n (pos_iff_ne_zero.2 hs)⟩)

/-! ### Convergence of the frozen kernels -/

variable [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- **Frozen kernels converge** in `L²` to the kernel weighted by the left limits. -/
theorem tendsto_frozenKernel_leftLim (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    {w wm : ℝ≥0 → Ω → ℝ} (hw : ∀ t, Measurable[ℱ t] (w t))
    (hwmP : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ wm p.1 p.2)) {C : ℝ}
    (hC : ∀ t ω, |w t ω| ≤ C) (hCm : ∀ t ω, |wm t ω| ≤ C)
    (hlim : ∀ ω, ∀ s ∈ Ioc 0 T, Tendsto (fun r ↦ w r ω) (𝓝[<] s) (𝓝 (wm s ω)))
    (φ : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ)) :
    Tendsto (fun n : ℕ ↦ frozenKernel T n hBmeas w hw C hC φ) atTop
      (𝓝 (mulKernel T hwmP hCm φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set F : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦
    ((frozenKernel T n hBmeas w hw C hC φ - mulKernel T hwmP hCm φ : Lp ℝ 2 _) p) ^ 2 with hF
  have hcoe : ∀ᵐ p ∂(trimMeasureT (μ := P) T ℱ), ∀ n : ℕ,
      F n p = ((frozenFactor T n w p - wm p.1 p.2) * φ p) ^ 2 := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_sub (frozenKernel T n hBmeas w hw C hC φ) (mulKernel T hwmP hCm φ),
      coeFn_frozenKernel T n hBmeas w hw C hC φ, coeFn_mulKernel T hwmP hCm φ] with p h1 h2 h3
    simp only [hF]
    rw [h1, Pi.sub_apply, h2, h3, ← sub_mul]
  have hconv : ∀ᵐ p ∂(trimMeasureT (μ := P) T ℱ),
      Tendsto (fun n ↦ frozenFactor T n w p - wm p.1 p.2) atTop (𝓝 0) := by
    refine ae_trim_of_forall_ae (measurableSet_tendsto (𝓝 0) fun n ↦
      (measurable_frozenFactor T n hBmeas hw).sub hwmP) fun s hs ↦ .of_forall fun ω ↦ ?_
    simpa using (tendsto_frozenFactor_leftLim hs (hlim ω s hs)).sub_const (wm s ω)
  have hint : Tendsto (fun n ↦ ∫ p, F n p ∂(trimMeasureT (μ := P) T ℱ)) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ≥0 × Ω) ℝ (μ := trimMeasureT (μ := P) T ℱ)]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ (2 * C) ^ 2 * (φ p) ^ 2)
      (fun n ↦ (Lp.aestronglyMeasurable _).pow 2)
      ((Lp.memLp φ).integrable_sq.const_mul _) (fun n ↦ ?_) ?_
    · filter_upwards [hcoe] with p hp
      rw [hp n, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (sq_nonneg _) <;>
      · have h2 := abs_le.mp (hCm p.1 p.2)
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [frozenFactor, Finset.range_zero, Finset.sum_empty]
          linarith
        · have h1 := abs_le.mp (abs_frozenFactor_le T hn hC p)
          linarith
    · filter_upwards [hcoe, hconv] with p hp hc
      simpa [hp] using (hc.mul_const (φ p)).pow 2
  have h3 := hint.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun n ↦ ?_
  rw [← MathFinLib.lp_two_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-! ### The Riemann sums -/

/-- **Riemann sums of a stochastic integral** converge in measure to the integral with the left
limits of the weight. The weight is bounded and adapted, and right continuity is not needed. -/
theorem tendstoInMeasure_sum_localItoMod (hB : IsFilteredPreBrownian B ℱ P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {T : ℝ≥0} {v γ : ℝ≥0 → Ω → ℝ}
    (hγ : PathwiseSquareIntegrable ℱ T γ)
    (hvγ : PathwiseSquareIntegrable ℱ T fun s ω ↦ leftLim (fun r ↦ v r ω) s * γ s ω)
    (hE : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hv : ∀ s, Measurable[ℱ s] (v s)) {C : ℝ} (hC : ∀ s ω, |v s ω| ≤ C)
    (hvl : ∀ ω s, Tendsto (fun r ↦ v r ω) (𝓝[<] s) (𝓝 (leftLim (fun r ↦ v r ω) s))) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ ∑ k ∈ Finset.range n, v (unifPart T n k) ω
        * (localItoMod hB hγ (unifPart T n (k + 1)) ω - localItoMod hB hγ (unifPart T n k) ω))
      atTop fun ω ↦ localItoMod hB hvγ T ω := by
  have hvP : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ leftLim (fun r ↦ v r p.2) p.1 :=
    (isStronglyPredictable_leftLim (fun s ↦ (hv s).stronglyMeasurable) hvl).measurable
  have hCl (s : ℝ≥0) (ω : Ω) := abs_leftLim_le (s := s) fun r ↦ hC r ω
  have hγL := memLp_trimMeasureT_of_energy_lt_top hγ.predictable hE
  set φ : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ) := hγL.toLp with hφ
  have hψ : ⇑(mulKernel T hvP hCl φ) =ᵐ[trimMeasureT (μ := P) T ℱ]
      Function.uncurry fun s ω ↦ leftLim (fun r ↦ v r ω) s * γ s ω := by
    filter_upwards [coeFn_mulKernel T hvP hCl φ, hγL.coeFn_toLp] with p h1 h2
    rw [h1, hφ, h2]
    rfl
  have hL := tendstoInMeasure_of_tendsto_Lp (((itoIntegralCLMT hB T).continuous.tendsto _).comp
    (tendsto_frozenKernel_leftLim T hB.measurable_eval hv hvP hC hCl (fun ω s _ ↦ hvl ω s) φ))
  refine hL.congr (fun n ↦ ?_) ?_
  · filter_upwards [frozenSum_eq_itoIntegral hB T n hB.measurable_eval hBc v hv C hC φ,
      localItoMod_eq_continuousMod hB hBc hγ φ hγL.coeFn_toLp] with ω h1 h2
    rw [Function.comp_apply, ← h1]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.1 hk
    rw [h2 _ (unifPart_le_T hk), h2 _ (unifPart_le_T hk.le)]
  · filter_upwards [localItoMod_eq_continuousMod hB hBc hvγ _ hψ,
      itoContinuousMod_modification hB T hB.measurable_eval hBc (mulKernel T hvP hCl φ) le_rfl]
      with ω h1 h2
    rw [h1 T le_rfl, h2, itoProcessCLM_terminal_eq]

end MathFinLib.FilteredIto.CommonRiemann

namespace MathFinLib

/-! ### One path -/

/-- The left limits of a path of finite variation agree with the path at almost every time. -/
theorem ae_leftLim_eq {v : ℝ≥0 → ℝ} (hv : BoundedVariationOn v univ) :
    ∀ᵐ s ∂timeMeasure, v.leftLim s = v s := by
  have : NullSingletonClass timeMeasure := ⟨timeMeasure_singleton⟩
  filter_upwards [hv.countable_not_continuousAt.ae_notMem timeMeasure] with s hs
  exact (not_not.1 hs : ContinuousAt v s).continuousWithinAt.leftLim_eq

/-- The primitive of a function that is integrable on `(0, t]` is continuous on `[0, t]`. -/
theorem continuousOn_setIntegral_timeMeasure {a : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ha : IntegrableOn a (Ioc 0 t) timeMeasure) :
    ContinuousOn (fun s ↦ ∫ r in Ioc 0 s, a r ∂timeMeasure) (Icc 0 t) :=
  (continuous_setIntegral_Ioc_min_timeMeasure ha).continuousOn.congr fun s hs ↦ by
    simp only [min_eq_left hs.2]

/-- The Riemann sum of a primitive is the integral of the frozen weight. -/
theorem sum_drift_eq_setIntegral {v a : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ha : IntegrableOn a (Ioc 0 t) timeMeasure) (n : ℕ) :
    ∑ k ∈ Finset.range n, v (unifPart t n k)
        * ((∫ r in Ioc 0 (unifPart t n (k + 1)), a r ∂timeMeasure)
          - ∫ r in Ioc 0 (unifPart t n k), a r ∂timeMeasure)
      = ∫ s in Ioc 0 t, frozenFactor t n (fun r (_ : Unit) ↦ v r) (s, ()) * a s ∂timeMeasure := by
  have hcell (k : ℕ) (s : ℝ≥0) :
      v (unifPart t n k) * bandInd (unifPart t n k) (unifPart t n (k + 1)) s * a s
        = (Ioc (unifPart t n k) (unifPart t n (k + 1))).indicator
          (fun s ↦ v (unifPart t n k) * a s) s := by
    have hmono := unifPart_mono t n k.le_succ
    by_cases h1 : unifPart t n k < s
    · by_cases h2 : unifPart t n (k + 1) < s
      · simp [bandInd, h1, h2]
      · simp [bandInd, h1, h2, not_lt.1 h2]
    · have h2 : ¬ unifPart t n (k + 1) < s := fun h ↦ h1 (hmono.trans_lt h)
      simp [bandInd, h1, h2]
  simp only [frozenFactor_eq, ← unifPart_eq_gridPt, Finset.sum_mul, hcell]
  rw [integral_finsetSum _ fun k _ ↦ (ha.const_mul _).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmono := unifPart_mono t n k.le_succ
  have hle := unifPart_le_T (T := t) (Finset.mem_range.1 hk)
  rw [setIntegral_indicator measurableSet_Ioc, integral_const_mul,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc zero_le hle),
    ← Ioc_union_Ioc_eq_Ioc zero_le hmono, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (ha.mono_set (Ioc_subset_Ioc_right (hmono.trans hle)))
      (ha.mono_set (Ioc_subset_Ioc zero_le hle)), add_sub_cancel_left]

/-- **Riemann sums of a primitive** against a bounded weight converge to the integral with the left
limits of the weight. -/
theorem tendsto_sum_drift {v a : ℝ≥0 → ℝ} {t : ℝ≥0} {C : ℝ} (hC : ∀ s, |v s| ≤ C)
    (hvl : ∀ s, Tendsto v (𝓝[<] s) (𝓝 (v.leftLim s)))
    (ha : IntegrableOn a (Ioc 0 t) timeMeasure) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, v (unifPart t n k)
        * ((∫ r in Ioc 0 (unifPart t n (k + 1)), a r ∂timeMeasure)
          - ∫ r in Ioc 0 (unifPart t n k), a r ∂timeMeasure)) atTop
      (𝓝 (∫ s in Ioc 0 t, v.leftLim s * a s ∂timeMeasure)) := by
  simp only [sum_drift_eq_setIntegral ha]
  have hband (x y : ℝ≥0) : Measurable (bandInd x y) :=
    (measurable_const.ite measurableSet_Ioi measurable_const).sub
      (measurable_const.ite measurableSet_Ioi measurable_const)
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ C * ‖a s‖)
    (.of_forall fun n ↦ ?_) ?_ (ha.norm.const_mul C) ?_
  · refine Measurable.aestronglyMeasurable ?_ |>.mul ha.aestronglyMeasurable
    simp only [frozenFactor_eq]
    exact Finset.measurable_sum _ fun k _ ↦ (hband _ _).const_mul _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine .of_forall fun s ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (abs_frozenFactor_le t hn (fun s _ ↦ hC s) _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (tendsto_frozenFactor_leftLim hs (hvl s)).mul_const _

/-! ### Processes -/

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- At almost every time the left limit of an adapted right-continuous process of finite variation
is almost surely its value. -/
theorem ae_ae_leftLim_eq [SFinite P] {ℱ : Filtration ℝ≥0 mΩ} {v : ℝ≥0 → Ω → ℝ}
    (hva : ∀ s, Measurable[ℱ s] (v s)) (hv : ∀ ω, BoundedVariationOn (fun s ↦ v s ω) univ)
    (hr : ∀ ω s, ContinuousWithinAt (fun r ↦ v r ω) (Ici s) s) :
    ∀ᵐ s ∂timeMeasure, ∀ᵐ ω ∂P, leftLim (fun r ↦ v r ω) s = v s ω := by
  have h₁ := ((isStronglyPredictable_leftLim (fun s ↦ (hva s).stronglyMeasurable)
    fun ω s ↦ (hv ω).tendsto_leftLim s).mono ℱ.predictable_le_prod).measurable
  have h₂ := measurable_uncurry_of_rightContinuous (fun s ↦ (hva s).mono (ℱ.le s) le_rfl) hr
  exact (Measure.ae_ae_comm (p := fun s ω ↦ leftLim (fun r ↦ v r ω) s = v s ω)
    (measurableSet_eq_fun h₁ h₂)).2 (ae_of_all _ fun ω ↦ ae_leftLim_eq (hv ω))

/-- A finite sum of sequences that converge in measure converges in measure to the sum of the
limits. -/
theorem tendstoInMeasure_finsetSum {S : J → ℕ → Ω → ℝ} {L : J → Ω → ℝ} (s : Finset J)
    (h : ∀ j ∈ s, TendstoInMeasure P (S j) atTop (L j)) :
    TendstoInMeasure P (fun n ω ↦ ∑ j ∈ s, S j n ω) atTop fun ω ↦ ∑ j ∈ s, L j ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun ε hε ↦ by simp [hε.ne']
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### Integration by parts -/

/-- **Integration by parts** for a continuous Itô process `X = c + ∫ α ds + Σ_j ∫ γ_j dB^j` and an
adapted right-continuous process `v` with paths of finite variation, bounded by a constant: at each
time `t`, almost surely, `v_t X_t - ∫_{(0,t]} X dv = v_0 c + ∫ v α ds + Σ_j ∫ v_{s-} γ_j dB^j`. The
`γ_j` have finite mean energy and `α` is integrable in time on every path. -/
theorem ae_mul_itoProcess_sub_integral_eq [IsProbabilityMeasure P] [Fintype J]
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ P)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {t : ℝ≥0} (c : Ω → ℝ) {v α : ℝ≥0 → Ω → ℝ}
    {γ : J → ℝ≥0 → Ω → ℝ} (hγ : ∀ j, PathwiseSquareIntegrable ℱ t (γ j))
    (hvγ : ∀ j, PathwiseSquareIntegrable ℱ t fun s ω ↦
      leftLim (fun r ↦ v r ω) s * γ j s ω)
    (hv : ∀ ω, BoundedVariationOn (fun s ↦ v s ω) univ)
    (hE : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hα : ∀ ω, IntegrableOn (fun s ↦ α s ω) (Ioc 0 t) timeMeasure)
    (hvad : ∀ s, Measurable[ℱ s] (v s)) {C : ℝ} (hvC : ∀ s ω, |v s ω| ≤ C)
    (hr : ∀ ω s, ContinuousWithinAt (fun r ↦ v r ω) (Ici s) s) :
    let X := fun s ω ↦ c ω + ∫ r in Ioc 0 s, α r ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ j) s ω
    ∀ᵐ ω ∂P, v t ω * X t ω - ∫ᵛ s in Ioc 0 t, X s ω ∂•(hv ω).vectorMeasure
      = v 0 ω * c ω + ∫ s in Ioc 0 t, v s ω * α s ω ∂timeMeasure
        + ∑ j, localItoMod (hB.filtered j) (hvγ j) t ω := by
  intro X
  have hvl (ω : Ω) (s : ℝ≥0) := (hv ω).tendsto_leftLim s
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_finsetSum Finset.univ fun j _ ↦
    tendstoInMeasure_sum_localItoMod (hB.filtered j) (hBc j) (hγ j) (hvγ j) (hE j) hvad hvC
      hvl).exists_seq_tendsto_ae
  filter_upwards [hsub,
    ae_all_iff.2 fun j ↦ localItoMod_continuousOn (hB.filtered j) (hBc j) (hγ j),
    ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hγ j)] with ω hS hM hM0
  have hX : ContinuousOn (fun s ↦ X s ω) (Icc 0 t) :=
    (continuousOn_const.add (continuousOn_setIntegral_timeMeasure (hα ω))).add
      (continuousOn_finsetSum _ fun j _ ↦ hM j)
  have hX0 : X 0 ω = c ω := by simp [X, hM0]
  have hleft := (tendsto_sum_mul_sub_of_boundedVariationOn (hv ω) (hr ω) hX).comp
    hns.tendsto_atTop
  have hright :=
    ((tendsto_sum_drift (fun s ↦ hvC s ω) (hvl ω) (hα ω)).comp hns.tendsto_atTop).add hS
  have hae : ∫ s in Ioc 0 t, leftLim (fun r ↦ v r ω) s * α s ω ∂timeMeasure
      = ∫ s in Ioc 0 t, v s ω * α s ω ∂timeMeasure := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_leftLim_eq (hv ω)] with s hs _ using by rw [hs]
  have hlim := tendsto_nhds_unique hleft (hright.congr fun i ↦ ?_)
  · simp only [hX0, hae] at hlim
    linarith
  · simp only [Function.comp_apply]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [X, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring

/-! ### Continuous integrators -/

/-- **For a continuous path both integrals agree.** `IsFiniteVariationProcess.integral` is a
difference of two Lebesgue–Stieltjes integrals. If the path has finite variation on the whole
half-line, then it is the integral against the Stieltjes vector measure of the path, which also
exists for paths with jumps. The integrand is predictable and bounded on bounded time intervals
along the path. -/
theorem IsFiniteVariationProcess.integral_eq_setIntegral_vectorMeasure
    {𝓕 : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ} (hF : IsFiniteVariationProcess 𝓕 F)
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω} (hb : IsPathBounded H ω)
    (hv : BoundedVariationOn (fun s ↦ F s ω) univ) (t : ℝ≥0) :
    hF.integral H t ω = ∫ᵛ s in Ioc 0 t, H (s, ω) ∂•hv.vectorMeasure := by
  set V := hF.variation.pathMeasure t ω with hV
  set W := hF.variationSub.pathMeasure t ω with hW
  have hr (s : ℝ≥0) : ContinuousWithinAt (fun s ↦ F s ω) (Ici s) s :=
    (hF.continuous ω).continuousWithinAt
  have hνμ : hv.vectorMeasure.restrict (Ioc 0 t) = V.toSignedMeasure - W.toSignedMeasure := by
    refine vectorMeasure_ext_of_Ioc (fun s ↦ ?_) fun s ↦ ?_
    · rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc, Ioc_inter_Ioc,
        max_self, vectorMeasure_Ioc_of_rightContinuous hv hr zero_le, sub_apply,
        Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
        Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
        measureReal_def, hV, hW, IsIncreasingProcess.pathMeasure_Ioc,
        IsIncreasingProcess.pathMeasure_Ioc, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal]
      · simp only [Pi.sub_apply, zero_min]
        ring
      · exact sub_nonneg.2 (hF.variationSub.mono ω (min_le_min zero_le le_rfl))
      · exact sub_nonneg.2 (hF.variation.mono ω (min_le_min zero_le le_rfl))
    · have h0 : Function.jump (fun s ↦ F s ω) s = 0 := by
        rw [jump_eq_sub_leftLim, (hF.continuous ω).continuousWithinAt.leftLim_eq, sub_self]
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc (measurableSet_singleton s),
        sub_apply, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton s),
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton s), measureReal_def,
        measureReal_def, hV, hW, IsIncreasingProcess.pathMeasure_singleton,
        IsIncreasingProcess.pathMeasure_singleton, sub_self]
      by_cases hs : s ∈ Ioc 0 t
      · rw [inter_eq_left.2 (singleton_subset_iff.2 hs), vectorMeasure_singleton_eq_jump hv hr,
          h0]
      · rw [singleton_inter_eq_empty.2 hs, VectorMeasure.empty]
  have hflip : ContinuousLinearMap.lsmul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
    ext; simp
  rw [hνμ, hflip, VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · rfl
  · simpa [VectorMeasure.Integrable] using hF.variation.integrable_pathMeasure hH hb t
  · simpa [VectorMeasure.Integrable] using hF.variationSub.integrable_pathMeasure hH hb t

end MathFinLib
