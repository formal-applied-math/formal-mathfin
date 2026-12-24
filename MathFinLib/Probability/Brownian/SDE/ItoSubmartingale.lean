/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.QuadraticEstimates

/-!
# Itô processes that are submartingales, and exponential martingales

Let `dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, with coefficients that are only integrable along the paths.
If `a ≥ 0`, the process grows on average, but in general only up to stopping times that make its
noise a martingale. This module gives two conditions under which the verification arguments of
stochastic control reach the horizon `T`.

* *Class D.* If `X`, taken at all stopping times up to `T`, is uniformly integrable, then `a ≥ 0`
  makes `X` a submartingale, and `X` keeps its mean if and only if `a` vanishes. No integrability of
  `a` or `σ` over the outcomes is asked.
* *Bounded mean oscillation.* The exponential `exp (∑ⱼ ∫ σⱼ dBʲ - ½ ∫ ∑ⱼ σⱼ² ds)` is a martingale of
  class D if `E[∫_t^T ∑ⱼ σⱼ² ds | ℱ_t] ≤ K` for all `t ≤ T`. This is Kazamaki's theorem in terms of
  Itô differentials.

The filtration has to contain the null sets of the sample space at the time `0`.

## Main results

* `HasItoDifferential.exists_isLocalMartingale`: the noise is a continuous local martingale.
* `HasItoDifferential.submartingale_of_classD`: nonnegative drift and class D.
* `HasItoDifferential.integral_eq_iff_of_classD`: a constant mean means no drift.
* `HasItoDifferential.exists_martingale_exp`: exponentials of integrals of bounded mean oscillation.

## References

* [N. Kazamaki, *Continuous Exponential Martingales and BMO*][Kazamaki1994], Theorem 2.3
* [Y. Hu, P. Imkeller and M. Müller, *Utility maximization in incomplete
  markets*][HuImkellerMuller2005], Section 2

## Tags

Itô process, submartingale, class D, uniform integrability, exponential martingale, BMO martingale,
verification theorem, MSC 60H05, MSC 60G44, MSC 60G48
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT trimMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}

/-- **The noise of an Itô process is a continuous local martingale.** For `dX = a dt + ∑ⱼ σⱼ dBʲ` on
`[0, T]` there is a continuous local martingale `M` from `0`, frozen after `T`, with
`X_t = X_0 + ∫_0^t a ds + M_t` for all `t ≤ T`, almost surely. -/
theorem HasItoDifferential.exists_isLocalMartingale (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : HasItoDifferential hB T X a σ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (HasItoDifferential hB T M (fun _ _ ↦ 0) σ) ∧
      ∀ᵐ ω ∂μ, ∀ t, X (min t T) ω = X 0 ω + driftPath a (min t T) ω + M t ω := by
  obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := hX
  obtain ⟨N, hNc, hNa, hN, hNe⟩ := CommonIto.exists_isLocalMartingale_sum_localItoMod h0
    (fun j ↦ hB.filtered j) hBc hσ'
  have hN0 : ∀ᵐ ω ∂μ, N 0 ω = 0 := by
    filter_upwards [hNe, ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)]
      with ω h1 h2
    rw [h1, min_eq_left zero_le]
    exact Finset.sum_eq_zero fun j _ ↦ h2 j
  have hMa : StronglyAdapted ℱ fun t ω ↦ N t ω - N 0 ω := fun t ↦
    (hNa t).sub ((hNa 0).mono (ℱ.mono zero_le))
  have hMc (ω : Ω) : Continuous fun t ↦ N t ω - N 0 ω := (hNc ω).sub continuous_const
  refine ⟨fun t ω ↦ N t ω - N 0 ω, isLocalMartingale_congr_ae hN hMa (fun ω ↦ (hMc ω).isCadlag) ?_,
    hMa, hMc, fun ω ↦ sub_self _, ?_, ?_⟩
  · filter_upwards [hN0] with ω h1 t
    rw [h1, sub_zero]
  · refine HasItoDifferential.of_eq (x := fun _ ↦ 0) measurable_const (.const 0) hσ' hσe ?_
    filter_upwards [hNe, hN0] with ω h1 h2 t ht
    rw [h1, h2, min_eq_left ht]
    simp [driftPath]
  · filter_upwards [he, hNe, hN0, hae] with ω h1 h2 h3 h4 t
    have h5 {t : ℝ≥0} (ht : t ≤ T) : driftPath a' t ω = driftPath a t ω :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) h4)
    have h6 := h1 0 zero_le
    have h7 := h2 0
    rw [min_eq_left zero_le] at h7
    rw [← h7, h3] at h6
    rw [h1 _ (min_le_right t T), h2, h6, h3, h5 (min_le_right t T)]
    simp [driftPath]

/-- **An Itô process of class D with a nonnegative drift is a submartingale.** The drift need not be
integrable over the outcomes. -/
theorem HasItoDifferential.submartingale_of_classD (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : HasItoDifferential hB T X a σ)
    (ha : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ a s ω)
    (hD : ClassD (fun t ω ↦ X (min t T) ω) ℱ μ) :
    Submartingale (fun t ω ↦ X (min t T) ω) ℱ μ := by
  obtain ⟨M, hM, hMa, hMc, hM0, -, hMe⟩ := hX.exists_isLocalMartingale h0 hBc
  have hai : ∀ᵐ ω ∂μ, Integrable (fun s ↦ a s ω) (timeMeasureT T) := by
    obtain ⟨v, -, hv, he⟩ := hX.drift
    filter_upwards [he] with ω h1
    exact (memLp_one_iff_integrable.1 (hv ω)).congr h1
  let V (t : ℝ≥0) (ω : Ω) : ℝ := X (min t T) ω
  let τ (n : ℕ) : Ω → WithTop ℝ≥0 := exitTime M (n + 1)
  have hτ (n : ℕ) : IsStoppingTime ℱ (τ n) :=
    isStoppingTime_exitTime_of_measurable (fun t ↦ (hMa t).measurable) hMc (n + 1)
  let ρ (t : ℝ≥0) (n : ℕ) : {S : Ω → WithTop ℝ≥0 | IsStoppingTime ℱ S ∧ ∀ ω, S ω ≠ ⊤} :=
    ⟨fun ω ↦ min (t : WithTop ℝ≥0) (τ n ω), (isStoppingTime_const ℱ t).min (hτ n),
      fun ω ↦ ((min_le_left _ _).trans_lt (WithTop.coe_lt_top t)).ne⟩
  have hU (t : ℝ≥0) : UniformIntegrable (fun n ↦ stoppedProcess V (τ n) t) 1 μ :=
    hD.uniformIntegrable.comp (ρ t)
  have hVi (t : ℝ≥0) : Integrable (V t) μ :=
    memLp_one_iff_integrable.1 (hD.uniformIntegrable.memLp
      ⟨fun _ ↦ t, isStoppingTime_const ℱ t, fun _ ↦ WithTop.coe_ne_top⟩)
  have hlim (t : ℝ≥0) (F : Set Ω) : Tendsto (fun n ↦ ∫ ω in F, stoppedProcess V (τ n) t ω ∂μ)
      atTop (𝓝 (∫ ω in F, V t ω ∂μ)) := by
    refine tendsto_setIntegral_of_L1' (V t)
      (.of_forall fun n ↦ memLp_one_iff_integrable.1 ((hU t).memLp n)) ?_ F
    refine tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ ((hU t).memLp n).aestronglyMeasurable) (memLp_one_iff_integrable.2 (hVi t))
      (hU t).unifIntegrable (ae_of_all _ fun ω ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    have h1 := (exitTime_tendsto_top hMc ω).comp (tendsto_add_atTop_nat 1)
    filter_upwards [h1.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact (stoppedProcess_eq_of_le (u := V) (τ := τ n) (LT.lt.le hn)).symm
  refine submartingale_of_setIntegral_le hD.isStronglyProgressive.stronglyAdapted hVi
    fun s t hst F hF ↦ le_of_tendsto_of_tendsto' (hlim s F) (hlim t F) fun n ↦ ?_
  have hN := martingale_stoppedProcess_exitTime hM hMa hMc hM0 n
  have h1 : ∫ ω in F, (stoppedProcess M (τ n) t ω - stoppedProcess M (τ n) s ω) ∂μ = 0 := by
    rw [integral_sub (hN.integrable t).integrableOn (hN.integrable s).integrableOn,
      hN.setIntegral_eq hst hF, sub_self]
  have hi (t : ℝ≥0) : Integrable (stoppedProcess V (τ n) t) μ :=
    memLp_one_iff_integrable.1 ((hU t).memLp n)
  rw [← sub_nonneg, ← integral_sub (hi t).integrableOn (hi s).integrableOn, ← h1]
  refine integral_mono_ae ((hN.integrable t).sub (hN.integrable s)).integrableOn
    ((hi t).sub (hi s)).integrableOn (ae_restrict_of_ae ?_)
  filter_upwards [hMe, ha, hai] with ω h2 h3 h4
  simp only [stoppedProcess, V]
  set u := (min (s : WithTop ℝ≥0) (τ n ω)).untopA
  set v := (min (t : WithTop ℝ≥0) (τ n ω)).untopA
  have huv : u ≤ v := WithTop.untopA_mono
    ((min_le_left _ _).trans_lt (WithTop.coe_lt_top t)).ne
    (min_le_min_right _ (WithTop.coe_le_coe.2 hst))
  have h5 : driftPath a (min u T) ω ≤ driftPath a (min v T) ω :=
    setIntegral_mono_set (h4.mono_measure (Measure.restrict_mono_set _
        (Ioc_subset_Ioc_right (min_le_right _ _))))
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (min_le_right _ _)) h3)
      (ae_of_all _ (Ioc_subset_Ioc_right (min_le_min_right _ huv)))
  rw [h2 u, h2 v]
  linarith

/-- **An Itô process of class D with a nonnegative drift keeps its mean only without drift**: its
mean at `T` is its mean at `0` if and only if the drift vanishes. -/
theorem HasItoDifferential.integral_eq_iff_of_classD (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : HasItoDifferential hB T X a σ)
    (ha : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ a s ω)
    (hD : ClassD (fun t ω ↦ X (min t T) ω) ℱ μ) :
    ∫ ω, X T ω ∂μ = ∫ ω, X 0 ω ∂μ ↔ ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, a s ω = 0 := by
  have key {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ} (hX : HasItoDifferential hB T X a σ)
      (ha : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, 0 ≤ a s ω)
      (hD : ClassD (fun t ω ↦ X (min t T) ω) ℱ μ) : ∫ ω, X 0 ω ∂μ ≤ ∫ ω, X T ω ∂μ := by
    simpa using (hX.submartingale_of_classD h0 hBc ha hD).setIntegral_le (zero_le (a := T))
      MeasurableSet.univ
  have hXi (t : ℝ≥0) : Integrable (fun ω ↦ X (min t T) ω) μ :=
    memLp_one_iff_integrable.1 (hD.uniformIntegrable.memLp
      ⟨fun _ ↦ t, isStoppingTime_const ℱ t, fun _ ↦ WithTop.coe_ne_top⟩)
  constructor
  · intro h
    -- subtract the drift, cut off at `1`
    obtain ⟨v, hv, -, hve⟩ := hX.drift
    let u (s : ℝ≥0) (ω : Ω) : ℝ := max 0 (min (v s ω) 1)
    have hu0 (s : ℝ≥0) (ω : Ω) : 0 ≤ u s ω := le_max_left _ _
    have hu1 (s : ℝ≥0) (ω : Ω) : u s ω ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have hup : IsStronglyPredictable ℱ u :=
      (measurable_const.max (hv.measurable.min measurable_const)).stronglyMeasurable
    have hui (ω : Ω) : Integrable (fun s ↦ u s ω) (timeMeasureT T) :=
      (integrable_const (1 : ℝ)).mono' ((hup.mono ℱ.predictable_le_prod).comp_measurable
        measurable_prodMk_right).aestronglyMeasurable
        (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hu0 s ω)]; exact hu1 s ω)
    let A (t : ℝ≥0) (ω : Ω) : ℝ := driftPath u (min t T) ω
    have hA0 (t : ℝ≥0) (ω : Ω) : 0 ≤ A t ω := integral_nonneg fun s ↦ hu0 s ω
    have hA1 (t : ℝ≥0) (ω : Ω) : A t ω ≤ ∫ s, u s ω ∂timeMeasureT T :=
      setIntegral_mono_set (hui ω) (ae_of_all _ fun s ↦ hu0 s ω)
        (ae_of_all _ (Ioc_subset_Ioc_right (min_le_right _ _)))
    have hA2 (t : ℝ≥0) (ω : Ω) : A t ω ≤ (timeMeasureT T).real univ := by
      refine (hA1 t ω).trans ((integral_mono (hui ω) (integrable_const 1) (hu1 · ω)).trans_eq ?_)
      simp
    have hAp : IsStronglyProgressive ℱ A := by
      refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦
        ((AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive
          hup.isStronglyProgressive) (min t T)).mono (ℱ.mono (min_le_left _ _))) fun ω ↦ ?_
      exact (AdaptedDrift.continuousOn_setIntegral_Ioc (hui ω)).comp_continuous
        (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right _ _⟩
    have h1D : ClassD (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) ℱ μ :=
      ⟨fun _ ↦ stronglyMeasurable_const, uniformIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_const _)⟩
    have hAD : ClassD A ℱ μ := h1D.of_ae_abs_le hAp (c := (timeMeasureT T).real univ)
      (ae_of_all _ fun ω t ↦ by simpa [abs_of_nonneg (hA0 t ω)] using hA2 t ω)
    have hAi : HasItoDifferential hB T A u fun _ _ _ ↦ 0 :=
      .of_driftPath hB hBc (x := fun _ ↦ 0) measurable_const
        ⟨u, hup, fun ω ↦ memLp_one_iff_integrable.2 (hui ω), by simp⟩
        (ae_of_all _ fun ω t ht ↦ by simp only [A, min_eq_left ht, zero_add])
    have h1 := key (hX.sub hAi hBc) ?_ (by simp only [A, min_assoc, min_self]; exact hD.sub hAD)
    · have h2 : A 0 = fun _ ↦ 0 := by ext ω; simp [A, driftPath]
      have h3 : Integrable (A T) μ := (integrable_const ((timeMeasureT T).real univ)).mono'
        ((hAp.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hA0 T ω)]; exact hA2 T ω)
      have hXT : Integrable (X T) μ := by simpa using hXi T
      rw [integral_sub hXT h3, h2] at h1
      simp only [sub_zero, h] at h1
      have h4 := (integral_eq_zero_iff_of_nonneg (hA0 T) h3).1
        (le_antisymm (by linarith) (integral_nonneg (hA0 T)))
      filter_upwards [h4, hve, ha] with ω h5 h6 h7
      have h8 : ∫ s, u s ω ∂timeMeasureT T = 0 := by
        simp only [A, min_self] at h5
        exact h5
      filter_upwards [(integral_eq_zero_iff_of_nonneg (hu0 · ω) (hui ω)).1 h8, h6, h7]
        with s h9 h10 h11
      simp only [u, h10, Pi.zero_apply] at h9
      by_contra h12
      have h13 : 0 < a s ω := lt_of_le_of_ne h11 (Ne.symm h12)
      exact ((lt_min h13 one_pos).trans_le (le_max_right _ _)).ne' h9
    · filter_upwards [hve, ha] with ω h1 h2
      filter_upwards [h1, h2] with s h3 h4
      simp only [u, h3]
      exact sub_nonneg.2 (max_le h4 (min_le_left _ _))
  · intro h
    refine le_antisymm ?_ (key hX ha hD)
    have h1 := key ((HasItoDifferential.const hB hBc T 0).sub hX hBc) ?_
      (by simp only [zero_sub]; exact hD.neg)
    · simp only [zero_sub, integral_neg] at h1
      linarith
    · filter_upwards [h] with ω h1
      filter_upwards [h1] with s h2
      rw [h2, sub_zero]

/-- **The exponential of an Itô integral of bounded mean oscillation is a martingale**, by
Kazamaki's theorem. For `dL = -½ ∑ⱼ σⱼ² dt + ∑ⱼ σⱼ dBʲ` on `[0, T]` with
`E[∫_t^T ∑ⱼ σⱼ² ds | ℱ_t] ≤ K`, the process `exp (L_t - L_0)`, frozen after `T`, is a continuous
martingale of class D. -/
theorem HasItoDifferential.exists_martingale_exp (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {L : ℝ≥0 → Ω → ℝ}
    (hL : HasItoDifferential hB T L (fun s ω ↦ -(1 / 2 * ∑ j, σ j s ω ^ 2)) σ) {K : ℝ}
    (hK : CondIntegralLE ℱ μ T (fun s ω ↦ ∑ j, σ j s ω ^ 2) K) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N ℱ μ ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧ ClassD N ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, N t ω = Real.exp (L (min t T) ω - L 0 ω) := by
  choose v hv hve using fun j ↦ (hL.noise j).exists_pathwiseSquareIntegrable
  obtain ⟨M, hM, hMa, hMc, hM0, hMd, hMe⟩ := hL.exists_isLocalMartingale h0 hBc
  obtain ⟨N, hN, -, -, -, -, hNe⟩ := (hMd.mul hBc h0 hMd).exists_isLocalMartingale h0 hBc
  let u (s : ℝ≥0) (ω : Ω) : ℝ := ∑ j, v j s ω ^ 2
  have hu0 (s : ℝ≥0) (ω : Ω) : 0 ≤ u s ω := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hup : IsStronglyPredictable ℱ u :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hv j).predictable.pow 2
  have hui (ω : Ω) : Integrable (fun s ↦ u s ω) (timeMeasureT T) :=
    integrable_finsetSum _ fun j _ ↦ (hv j).integrable_sq ω
  have hue : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, u s ω = ∑ j, σ j s ω ^ 2 := by
    filter_upwards [ae_all_iff.2 hve] with ω h1
    filter_upwards [ae_all_iff.2 h1] with s h2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]
  let A (t : ℝ≥0) (ω : Ω) : ℝ := driftPath u (min t T) ω
  have hAi : IsIncreasingProcess ℱ A :=
    { adapted := fun t ↦ ((AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive
        hup.isStronglyProgressive) (min t T)).mono (ℱ.mono (min_le_left _ _))
      zero := fun ω ↦ by simp [A, driftPath]
      mono := fun ω s t hst ↦ setIntegral_mono_set ((hui ω).mono_measure
          (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (min_le_right _ _))))
        (ae_of_all _ fun s ↦ hu0 s ω)
        (ae_of_all _ (Ioc_subset_Ioc_right (min_le_min_right _ hst)))
      continuous := fun ω ↦
        (AdaptedDrift.continuousOn_setIntegral_Ioc (hui ω)).comp_continuous
          (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right _ _⟩ }
  have hcongr {f g : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ∀ᵐ s ∂timeMeasureT T, f s ω = g s ω) {t : ℝ≥0}
      (ht : t ≤ T) : driftPath f t ω = driftPath g t ω :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) h)
  have hMf : ∀ᵐ ω ∂μ, ∀ t, M (min t T) ω = M t ω := by
    filter_upwards [hMe] with ω h1 t
    have h2 := h1 t
    have h3 := h1 (min t T)
    rw [min_assoc, min_self] at h3
    linarith
  have hb : IsLocalBracket ℱ μ M A := by
    refine ⟨hAi, isLocalMartingale_congr_ae hN (fun t ↦ ((hMa t).pow 2).sub (hAi.adapted t))
      (fun ω ↦ (((hMc ω).pow 2).sub (hAi.continuous ω)).isCadlag) ?_⟩
    filter_upwards [hNe, hMf, hue] with ω h1 h2 h3 t
    have h4 := h1 t
    rw [h2, hM0, hcongr (g := u) (h3.mono fun s hs ↦ ?_) (min_le_right t T)] at h4
    · simp only [A]
      linarith
    · rw [hs]
      simp [pow_two]
  have hKM : CondMeanLE ℱ μ T (fun t ω ↦ ENNReal.ofReal (A T ω - A t ω)) (ENNReal.ofReal K) := by
    refine CondMeanLE.mono hK (fun t ht ↦ ?_) le_rfl
    filter_upwards [hue] with ω h1
    have h2 : A T ω - A t ω = ∫ s in Ioc t T, u s ω ∂timeMeasure := by
      simp only [A, min_self, min_eq_left ht, driftPath]
      rw [← Ioc_union_Ioc_eq_Ioc zero_le ht, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc ((hui ω).mono_measure (Measure.restrict_mono_set _
          (Ioc_subset_Ioc_right ht))) ((hui ω).mono_measure (Measure.restrict_mono_set _
          (Ioc_subset_Ioc_left zero_le)))]
      ring
    rw [h2, ofReal_integral_eq_lintegral_ofReal ((hui ω).mono_measure (Measure.restrict_mono_set _
      (Ioc_subset_Ioc_left zero_le))) (ae_of_all _ fun s ↦ hu0 s ω)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left zero_le) h1]
      with s hs
    rw [hs]
  -- the exponential is a local martingale, by Itô's formula
  have hW : HasItoDifferential hB T (fun t ω ↦ M t ω - A t ω / 2)
      (fun s ω ↦ -(1 / 2 * ∑ j, σ j s ω ^ 2)) σ := by
    have h1 : PredictableMemLp ℱ μ T 1 fun s ω ↦ 1 / 2 * u s ω :=
      .const_mul _ ⟨u, hup, fun ω ↦ memLp_one_iff_integrable.2 (hui ω), by simp⟩
    refine (hMd.sub (.of_driftPath hB hBc (X := fun t ω ↦ A t ω / 2) (x := fun _ ↦ 0)
      measurable_const h1 (ae_of_all _ fun ω t ht ↦ ?_)) hBc).congr
      (ae_of_all _ fun ω t _ ↦ rfl) ?_ fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ sub_zero _
    · simp only [A, min_eq_left ht, driftPath, integral_const_mul]
      ring
    · filter_upwards [hue] with ω h2
      filter_upwards [h2] with s h3
      rw [h3, zero_sub]
  obtain ⟨E, hE, -, -, -, -, hEe⟩ := ((hW.comp_scalar hBc h0 isOpen_univ
    Real.contDiff_exp.contDiffOn (ae_of_all _ fun _ _ _ ↦ mem_univ _))).exists_isLocalMartingale
    h0 hBc
  have hAc (ω : Ω) : Continuous fun t ↦ M t ω - A t ω / 2 :=
    (hMc ω).sub ((hAi.continuous ω).div_const 2)
  have hAa : StronglyAdapted ℱ fun t ω ↦ M t ω - A t ω / 2 := fun t ↦
    (hMa t).sub ((hAi.adapted t).mul_const 2⁻¹ : StronglyMeasurable[ℱ t] fun ω ↦ A t ω / 2)
  have hexp : IsLocalMartingale (fun t ω ↦ Real.exp (M t ω - A t ω / 2)) ℱ μ := by
    refine isLocalMartingale_congr_ae (isLocalMartingale_add hE (Locally.of_prop
      ⟨martingale_const ℱ μ (1 : ℝ), fun _ ↦ continuous_const.isCadlag⟩))
      (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable (hAa t))
      (fun ω ↦ (Real.continuous_exp.comp (hAc ω)).isCadlag) ?_
    filter_upwards [hEe, hMf] with ω h1 h2 t
    have h3 := h1 t
    have h4 : A (min t T) ω = A t ω := by simp [A]
    rw [h2, h4, hM0, hAi.zero, hcongr (g := fun _ _ ↦ 0) (ae_of_all _ fun s ↦ ?_)
      (min_le_right t T)] at h3
    · simp only [driftPath, integral_zero, zero_div, sub_zero, Real.exp_zero, add_zero] at h3
      linarith
    · simp only [Real.deriv_exp, ← pow_two]
      ring
  obtain ⟨hN, hND⟩ :=
    hb.martingale_exp_of_isLocalMartingale hM hMa hMc hM0 hexp ENNReal.ofReal_ne_top hKM
  refine ⟨_, hN, fun ω ↦ (Real.continuous_exp.comp (hAc ω)).comp
    (continuous_id.min continuous_const), hND, ?_⟩
  filter_upwards [hMe, hMf, hue] with ω h1 h2 h3 t
  have h4 : driftPath (fun s ω ↦ -(1 / 2 * ∑ j, σ j s ω ^ 2)) (min t T) ω
      = -(1 / 2 * A t ω) := by
    rw [hcongr (g := fun s ω ↦ -(1 / 2 * u s ω)) (h3.mono fun s hs ↦ by rw [hs])
      (min_le_right t T)]
    simp only [A, driftPath, integral_neg, integral_const_mul]
  have h5 : A (min t T) ω = A t ω := by simp [A]
  have h6 := h1 t
  rw [h4] at h6
  rw [h2, h5, h6]
  ring_nf

end MathFinLib
