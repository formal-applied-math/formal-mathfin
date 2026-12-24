/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableProcess
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralRules
public import MathFinLib.Probability.Martingales.SupermartingaleMaximal

import MathFinLib.Probability.Analysis.BoundedDensity

/-!
# When a predictable process is integrable

Let `K` be predictable, not necessarily bounded, and `X` one integrator. For three kinds of `X` this
module says in terms of the paths when `K` is integrable in the sense of `VectorIntegral`, and
what the integral is. Here `|dF|` is the measure of the total variation of `F`.

* `X = F` is **predictable with finite variation**: exactly if `∫_(0,T] |K| |dF| < ∞` for all `T`,
  almost surely. The integral is the one along the paths.
* `X = M` is a **continuous local martingale** with the bracket `A`: exactly if
  `∫_(0,T] K² dA < ∞` for all `T`, almost surely.
* `X = X 0 + M + F` is a **continuous semimartingale**, with `X 0` measurable for `𝓕 0` and with `M`
  and `F` from `0`: exactly if both conditions hold, and `∫ K dX = ∫ K dM + ∫ K dF`.

So for continuous semimartingales the integral, defined as a limit of truncations, is the classical
one. If `F` has finite variation but is not predictable, the condition is sufficient, not necessary:
[ChouMeyerStricker1980], p. 133, give a martingale with random jumps against which a `K` without a
pathwise integral is integrable. That example is not proved here. For a locally square-integrable
`M` with jumps `PredictableBracketIntegral` characterises the `K` whose integral is locally square
integrable. What holds for every integrator `X`, jumps allowed, is `[Y, Y] = ∫ K² d[X, X]` for
`Y = ∫ K dX`, so `∫ K² d[X, X] < ∞` is necessary.

The first criterion needs the direction in which `F` moves as a predictable process: `|dF| - dF`
has a predictable density with respect to `|dF|`. It is the Radon–Nikodym density of two Doléans
measures; the difference of the two sides is a predictable martingale of finite variation, so `0`.
The second uses Lenglart's inequality, proved here for `∫ K dM`.

The filtration is complete throughout. The measure is finite, and a probability measure where a
bracket `A` occurs.

## Main results

* `IsCadlagFiniteVariation.exists_isVectorIntegral`: a pathwise integrable `K` is integrable.
* `IsCadlagFiniteVariation.isVectorIntegrable_iff`: the criterion for a predictable `F` of finite
  variation.
* `IsVectorIntegral.lintegral_sq_ae_eq`: `[Y, Y] = ∫ K² d[X, X]`.
* `IsLocalBracket.isVectorIntegrable_iff`: the criterion for a continuous local martingale.
* `IsLocalBracket.measure_exists_le_abs_le`: Lenglart's inequality.
* `IsSemimartingaleDecomposition.isVectorIntegrable_iff`,
  `IsSemimartingaleDecomposition.exists_isVectorIntegral`: the criterion and the integral for a
  continuous semimartingale.
* `IsLocalMartingaleIntegral.isVectorIntegral`,
  `IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff_isVectorIntegral`: for a locally
  bounded `K`, agreement with the integral built from the bracket.

## References

* [C.-S. Chou, P.-A. Meyer and C. Stricker, *Sur les intégrales stochastiques de processus
  prévisibles non bornés*][ChouMeyerStricker1980], pp. 129–134, theorem 2
* [J. Jacod, *Intégrales stochastiques par rapport à une semi-martingale vectorielle et changements
  de filtration*][Jacod1980], pp. 162–165
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I

## Tags

stochastic integral, predictable process, finite variation, quadratic variation, Lenglart
inequality, continuous semimartingale, Doléans measure, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A F M N X Y Z : ℝ≥0 → Ω → ℝ} {φ ψ K : ℝ≥0 × Ω → ℝ}

/-! ### Integrators of finite variation -/

/-- The tails of an integral along the paths which is finite almost surely tend to `0`. -/
private theorem tendsto_measure_tail [IsFiniteMeasure P] (hA : IsCadlagIncreasing 𝓕 A)
    (hK : StronglyMeasurable[𝓕.predictable] K) (p : ℕ) {T : ℝ≥0}
    (h : ∀ᵐ ω ∂P, ∫⁻ s, ‖K (s, ω)‖ₑ ^ p ∂hA.pathMeasure T ω ≠ ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P {ω | δ ≤ ∫⁻ s,
      {z | (n : ℝ) < |K z|}.indicator (fun z ↦ ‖K z‖ₑ ^ p) (s, ω) ∂hA.pathMeasure T ω}) atTop
        (𝓝 0) := by
  have hKm : Measurable K := (hK.mono 𝓕.predictable_le_prod).measurable
  have hm (n : ℕ) : Measurable ({z | (n : ℝ) < |K z|}.indicator fun z ↦ ‖K z‖ₑ ^ p) :=
    (hKm.eNorm.pow_const p).indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hKm))
  rw [← measure_empty (μ := P)]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
    (fun n ↦ measurableSet_le measurable_const (hA.measurable_lintegral_pathMeasure T (hm n))) ?_
  filter_upwards [h] with ω hω
  have h1 : Tendsto (fun n : ℕ ↦ ∫⁻ s, {z | (n : ℝ) < |K z|}.indicator (fun z ↦ ‖K z‖ₑ ^ p) (s, ω)
      ∂hA.pathMeasure T ω) atTop (𝓝 (∫⁻ _, 0 ∂hA.pathMeasure T ω)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun s ↦ ‖K (s, ω)‖ₑ ^ p)
      (fun n ↦ (hm n).comp measurable_prodMk_right) (fun n ↦ .of_forall fun s ↦
        indicator_le_self _ (fun z ↦ ‖K z‖ₑ ^ p) (s, ω)) hω (.of_forall fun s ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |K (s, ω)|] with n hn
    exact (indicator_of_notMem (s := {z | (n : ℝ) < |K z|}) (not_lt.2 hn) _).symm
  rw [lintegral_zero] at h1
  filter_upwards [h1.eventually (eventually_lt_nhds hδ)] with n hn
  exact iff_of_false (not_le.2 hn) (notMem_empty ω)

/-- **Agreement with the Stieltjes integral.** Let `A` be a process of finite variation and `K`
predictable with `∫_(0,T] |K| |dA| < ∞` for all `T`, almost surely. Then `K` is integrable against
`A`, and the integral is the one along the paths. For a predictable `A` the condition is also
necessary (`IsCadlagFiniteVariation.isVectorIntegrable_iff`). In general it is not, see the example
in [ChouMeyerStricker1980], p. 133. -/
theorem IsCadlagFiniteVariation.exists_isVectorIntegral [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hA : IsCadlagFiniteVariation 𝓕 A) (hK : StronglyMeasurable[𝓕.predictable] K)
    (h : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ∂hA.variation.pathMeasure T ω ≠ ∞) :
    ∃ Y, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ A) (fun _ ↦ K) Y ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = hA.integral K t ω := by
  have hAi : IsIntegrator 𝓕 P A := hA.isIntegrator
  have hV := hA.variation
  obtain ⟨Y, hY⟩ : IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ A) fun _ ↦ K := by
    refine (isVectorIntegrable_iff_tail (fun _ ↦ hAi) fun _ ↦ hK).2 fun T ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_tail hV hK 1 (T := T)
      (by simpa only [pow_one] using h.mono fun _ h ↦ h T) hε) ε hε).exists
    refine ⟨n, fun θ hθ hθ1 hθ0 ⟨c, hc⟩ ↦ (measure_mono_ae ?_).trans hn⟩
    filter_upwards [hAi.isIntegralOperator_stochInt.ae_eq_stieltjes hA (hθ.mul hK)
      (isLocallyBounded_of_bounded (hc ()))] with ω h1 h2
    refine le_trans (show ε ≤ _ from h2) (supUpTo_le_iff.2 fun t ht ↦ ?_)
    simp only [sumInt, Finset.univ_unique, Finset.sum_singleton, h1]
    refine (hA.eNorm_integral_le (hθ.mul hK) t ω).trans ?_
    rw [hV.pathMeasure_eq_restrict ht]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s ↦ ?_)
    by_cases hs : |K (s, ω)| ≤ n
    · simp [hθ0 (s, ω) fun _ ↦ hs]
    · rw [indicator_of_mem (s := {z | (n : ℝ) < |K z|}) (not_le.1 hs), pow_one, Pi.mul_apply,
        Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (hθ1 _))
  refine ⟨Y, hY, ?_⟩
  obtain ⟨φ, hφ, h1⟩ := hY.tendstoEmery.tendstoUcp.exists_subseq_ae_tendsto
  have hW := hA.variationSub
  have hm (n : ℕ) := predictable_truncate n (fun _ : Unit ↦ hK) ()
  filter_upwards [h, h1, ae_all_iff.2 fun n ↦ hAi.isIntegralOperator_stochInt.ae_eq_stieltjes hA
    (hm n) (isLocallyBounded_truncate n (fun _ : Unit ↦ K) ())] with ω h1 h2 h3 t
  have hs {f : ℝ≥0 × Ω → ℝ} (hf : StronglyMeasurable[𝓕.predictable] f) :
      StronglyMeasurable fun s ↦ f (s, ω) :=
    (hf.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hi : Integrable (fun s ↦ K (s, ω)) (hV.pathMeasure t ω) :=
    ⟨(hs hK).aestronglyMeasurable, (h1 t).lt_top⟩
  have hi' : Integrable (fun s ↦ K (s, ω)) (hW.pathMeasure t ω) := by
    have e : hW.pathMeasure t ω + hA.variationAdd.pathMeasure t ω
        = hV.pathMeasure t ω + hV.pathMeasure t ω := by
      rw [← hW.pathMeasure_add hA.variationAdd, ← hV.pathMeasure_add hV]
      refine IsCadlagIncreasing.pathMeasure_congr _ _ _ fun s _ ↦ ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    exact (e ▸ hi.add_measure hi).left_of_add_measure
  have hlim (s : ℝ≥0) :
      Tendsto (fun k ↦ truncate (φ k) (fun _ : Unit ↦ K) () (s, ω)) atTop (𝓝 (K (s, ω))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ).eventually_ge_atTop |K (s, ω)|]
      with k hk
    exact (indicator_of_mem (s := {z | ∀ _ : Unit, |K z| ≤ φ k}) (fun _ ↦ hk) _).symm
  have hle (k : ℕ) (s : ℝ≥0) : ‖truncate (φ k) (fun _ : Unit ↦ K) () (s, ω)‖ ≤ ‖K (s, ω)‖ :=
    norm_indicator_le_norm_self _ _
  refine tendsto_nhds_unique (h2 t) ?_
  simp only [sumInt, Finset.univ_unique, Finset.sum_singleton]
  refine (Tendsto.congr fun k ↦ (h3 (φ k) t).symm) ?_
  exact (tendsto_integral_of_dominated_convergence _ (fun k ↦ (hs (hm _)).aestronglyMeasurable)
      hi.norm (fun k ↦ .of_forall (hle k)) (.of_forall hlim)).sub
    (tendsto_integral_of_dominated_convergence _ (fun k ↦ (hs (hm _)).aestronglyMeasurable)
      hi'.norm (fun k ↦ .of_forall (hle k)) (.of_forall hlim))

/-! ### Predictable integrators of finite variation -/

/-- The increment of `∫ g dV` over a band, for a bounded `g ≥ 0`. -/
private theorem ofReal_pathIntegral_sub (hA : IsCadlagIncreasing 𝓕 A)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (h0 : ∀ z, 0 ≤ φ z ∧ φ z ≤ 2) {s t T : ℝ≥0}
    (hst : s ≤ t) (htT : t ≤ T) (ω : Ω) :
    ENNReal.ofReal (hA.pathIntegral φ t ω - hA.pathIntegral φ s ω)
      = ∫⁻ u in Ioc s t, ENNReal.ofReal (φ (u, ω)) ∂hA.pathMeasure T ω := by
  have hb : IsPathBounded φ ω :=
    fun _ ↦ ⟨2, fun _ _ ↦ by rw [abs_of_nonneg (h0 _).1]; exact (h0 _).2⟩
  have hi := hA.integrable_pathMeasure hφ hb T
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (.of_forall fun _ ↦ (h0 _).1)]
  simp only [IsCadlagIncreasing.pathIntegral]
  rw [hA.pathMeasure_eq_restrict htT, hA.pathMeasure_eq_restrict (hst.trans htT),
    ← Iic_union_Ioc_eq_Iic hst, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hi.integrableOn hi.integrableOn, add_sub_cancel_left]

/-- The variation minus `F` has a predictable density with respect to the variation, if the
variation is integrable. -/
private theorem exists_density_of_integrable [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hF : IsCadlagFiniteVariation 𝓕 F) (hFp : IsStronglyPredictable 𝓕 F) (T : ℝ≥0)
    (hint : Integrable (variationProcess F 0 T) P) :
    ∃ g : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] g ∧ (∀ z, 0 ≤ g z ∧ g z ≤ 2) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (variationProcess F 0 - F) t ω = hF.variation.pathIntegral g t ω := by
  have hV := hF.variation
  have hU := hF.variationSub
  have := hV.isFiniteMeasure_doleans T hint
  -- `d(|F| - F) ≤ 2 d|F|`
  have hle (ω : Ω) (s : Set ℝ≥0) : hU.pathMeasure T ω s ≤ 2 * hV.pathMeasure T ω s := by
    have h : hF.variationAdd.pathMeasure T ω + hU.pathMeasure T ω
        = hV.pathMeasure T ω + hV.pathMeasure T ω := by
      rw [← hF.variationAdd.pathMeasure_add hU, ← hV.pathMeasure_add hV]
      refine IsCadlagIncreasing.pathMeasure_congr _ _ _ fun s _ ↦ ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [two_mul, ← add_apply, ← h, add_apply]
    exact le_add_self
  -- so the Doléans measure of `|F| - F` has a predictable density `g` with values in `[0, 2]`
  have h2V : IsFiniteMeasure ((2 : ℝ≥0∞) • hV.doleans T P) :=
    (hV.doleans T P).smul_finite ENNReal.ofNat_ne_top
  obtain ⟨f, hf, hf1, hfd⟩ := @exists_withDensity_eq_of_le _ 𝓕.predictable
    ((2 : ℝ≥0∞) • hV.doleans T P) (hU.doleans T P) h2V (Measure.le_iff.2 fun s hs ↦ by
      rw [smul_apply, smul_eq_mul, hU.doleans_apply T hs, hV.doleans_apply T hs,
        ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact lintegral_mono fun ω ↦ hle ω _)
  obtain ⟨g, hge⟩ : ∃ g : ℝ≥0 × Ω → ℝ, g = fun z ↦ 2 * (f z).toReal := ⟨_, rfl⟩
  have hg : StronglyMeasurable[𝓕.predictable] g :=
    hge ▸ (hf.ennreal_toReal.const_mul 2).stronglyMeasurable
  have hg0 (z : ℝ≥0 × Ω) : 0 ≤ g z ∧ g z ≤ 2 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hf1 z)
    rw [ENNReal.toReal_one] at this
    exact hge ▸ ⟨by positivity, by linarith⟩
  have hgd (s : Set (ℝ≥0 × Ω)) (hs : MeasurableSet[𝓕.predictable] s) :
      hU.doleans T P s = ∫⁻ z in s, ENNReal.ofReal (g z) ∂hV.doleans T P := by
    rw [← hfd, withDensity_apply _ hs, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _ hf]
    refine lintegral_congr fun z ↦ ?_
    rw [hge, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 z))]
  refine ⟨g, hg, hg0, ?_⟩
  have hgb (ω : Ω) : IsPathBounded g ω :=
    fun _ ↦ ⟨2, fun _ _ ↦ by rw [abs_of_nonneg (hg0 _).1]; exact (hg0 _).2⟩
  set W := hV.pathIntegral g
  have hW : IsCadlagIncreasing 𝓕 W :=
    ⟨hV.stronglyAdapted_pathIntegral hg,
      fun ω ↦ (hV.isCadlag_pathIntegral hg (hgb ω)).isRightContinuous,
      hV.pathIntegral_zero g, fun ω ↦ hV.monotone_pathIntegral hg (hgb ω) fun z ↦ (hg0 z).1⟩
  -- `|F| - F` and `∫ g d|F|` have the same Doléans measure
  have hset {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
      ∫⁻ ω in A, ENNReal.ofReal ((variationProcess F 0 - F) t ω - (variationProcess F 0 - F) s ω) ∂P
        = ∫⁻ ω in A, ENNReal.ofReal (W t ω - W s ω) ∂P := by
    have hR := measurableSet_predictable_Ioc_prod s t hA
    have h1 := hgd _ hR
    rw [hU.doleans_apply T hR, ← @lintegral_indicator _ 𝓕.predictable _ _ hR,
      hV.lintegral_doleans T (hg.measurable.ennreal_ofReal.indicator hR)] at h1
    rw [← lintegral_indicator (𝓕.le s _ hA), ← lintegral_indicator (𝓕.le s _ hA)]
    convert h1 using 1
    · refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, show (fun t ↦ (t, ω)) ⁻¹' Ioc s t ×ˢ A = Ioc s t by ext; simp [hω],
          hU.pathMeasure_Ioc, min_eq_left ht, min_eq_left (hst.trans ht)]
      · rw [indicator_of_notMem hω, show (fun t ↦ (t, ω)) ⁻¹' Ioc s t ×ˢ A = ∅ by ext; simp [hω],
          measure_empty]
    · refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, ofReal_pathIntegral_sub hV hg hg0 hst ht,
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Ioc s t <;> simp [indicator, hu, hω]
      · simp [indicator, hω]
  set U := variationProcess F 0 - F
  have hUi {t : ℝ≥0} (ht : t ≤ T) : Integrable (U t) P := by
    refine (hint.const_mul 2).mono' (hU.measurable t).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have h1 := hF.variationAdd.nonneg T ω
    have h2 := hU.mono ω ht
    simp only [U, Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [Real.norm_of_nonneg (hU.nonneg t ω)]
    simp only [U, Pi.sub_apply]
    linarith
  have hWi {t : ℝ≥0} (ht : t ≤ T) : Integrable (W t) P := by
    refine ⟨(hW.measurable t).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (hW.nonneg t))]
    have h := hset (zero_le (a := t)) ht MeasurableSet.univ
    simp only [hU.zero, hW.zero, sub_zero, Measure.restrict_univ] at h
    rw [← h]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall (hU.nonneg t))).1 (hUi ht).2
  -- so their difference is a predictable martingale of finite variation
  set D : ℝ≥0 → Ω → ℝ := fun t ω ↦ U (min t T) ω - W (min t T) ω
  have hc (ω : Ω) : Continuous fun t : ℝ≥0 ↦ min t T := continuous_id.min continuous_const
  have hstop {B : ℝ≥0 → Ω → ℝ} (hB : IsCadlagIncreasing 𝓕 B) :
      IsCadlagIncreasing 𝓕 fun t ω ↦ B (min t T) ω :=
    ⟨fun t ↦ (hB.adapted _).mono (𝓕.mono (min_le_left _ _)), fun ω ↦
      (hB.rightContinuous ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min h le_rfl)
        (hc ω), fun ω ↦ by simp only [zero_min, hB.zero],
      fun ω _ _ h ↦ hB.mono ω (min_le_min h le_rfl)⟩
  have hDv : IsCadlagFiniteVariation 𝓕 D :=
    (hstop hU).isCadlagFiniteVariation.sub (hstop hW).isCadlagFiniteVariation
  have hDm : Martingale D 𝓕 P := by
    refine martingale_iff_setIntegral_eq.2 ⟨hDv.adapted, fun t ↦ (hUi (min_le_right _ _)).sub
      (hWi (min_le_right _ _)), fun s t hst A hA ↦ ?_⟩
    rcases le_or_gt T s with hs | hs
    · simp only [D, min_eq_right hs, min_eq_right (hs.trans hst)]
    · have h1 := hset (le_min hst hs.le) (min_le_right t T) hA
      have hUs := hUi hs.le
      have hWs := hWi hs.le
      have hUt := hUi (min_le_right t T)
      have hWt := hWi (min_le_right t T)
      have h2 := congrArg ENNReal.toReal h1
      rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ sub_nonneg.2
          (hU.mono ω (le_min hst hs.le))) (hUt.sub hUs).aestronglyMeasurable.restrict,
        ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ sub_nonneg.2
          (hW.mono ω (le_min hst hs.le))) (hWt.sub hWs).aestronglyMeasurable.restrict,
        integral_sub hUt.integrableOn hUs.integrableOn,
        integral_sub hWt.integrableOn hWs.integrableOn] at h2
      simp only [D, min_eq_left hs.le]
      rw [integral_sub hUt.integrableOn hWt.integrableOn,
        integral_sub hUs.integrableOn hWs.integrableOn]
      linarith
  have hDp : IsStronglyPredictable 𝓕 D := by
    have hUp : IsStronglyPredictable 𝓕 U := (hF.isStronglyPredictable_variationProcess hFp).sub hFp
    have hWp : IsStronglyPredictable 𝓕 W := by
      have h : Function.uncurry W = leftProcess W +
          g * (Function.uncurry (variationProcess F 0) - leftProcess (variationProcess F 0)) := by
        ext ⟨t, ω⟩
        have := hV.pathIntegral_sub_leftLim hg (hgb ω) t
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.uncurry_apply_pair,
          leftProcess]
        linarith
      rw [IsStronglyPredictable, h]
      exact (stronglyMeasurable_leftProcess hW.adapted hW.cadlag).add (hg.mul
        (StronglyMeasurable.sub (f := Function.uncurry (variationProcess F 0))
          (hF.isStronglyPredictable_variationProcess hFp)
            (stronglyMeasurable_leftProcess hV.adapted hV.cadlag)))
    have h := (hUp.sub hWp).stoppedProcess (isStoppingTime_const 𝓕 T)
    convert h using 1
    funext t ω
    have : (min (t : WithTop ℝ≥0) (T : WithTop ℝ≥0)).untopA = min t T :=
      WithTop.coe_injective ((coe_untopA_min t T).trans (WithTop.coe_min t T).symm)
    simp only [D, MeasureTheory.stoppedProcess, this, Pi.sub_apply]
  filter_upwards [ae_eq_zero_of_isLocalMartingale_of_isStronglyPredictable
    (Martingale.IsLocalMartingale hDm hDv.cadlag) hDp hDv] with ω h t ht
  have h1 := h t
  simp only [D, min_eq_left ht] at h1
  linarith

/-- The measure `d(|F| - F)` has a predictable density `g` with respect to `d|F|`, along almost all
paths. -/
private theorem exists_density_variationSub [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hF : IsCadlagFiniteVariation 𝓕 F) (hFp : IsStronglyPredictable 𝓕 F) (T : ℝ≥0) :
    ∃ g : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] g ∧ (∀ z, 0 ≤ g z ∧ g z ≤ 2) ∧
      ∀ᵐ ω ∂P, hF.variationSub.pathMeasure T ω
        = (hF.variation.pathMeasure T ω).withDensity fun s ↦ ENNReal.ofReal (g (s, ω)) := by
  have hV := hF.variation
  have hU := hF.variationSub
  -- an equivalent finite measure for which the variation is integrable
  have hm := (hV.measurable_mass T).inv
  set Q := P.withDensity fun ω ↦ (IsCadlagIncreasing.mass (variationProcess F 0) T ω)⁻¹
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous' hm.aemeasurable
    (.of_forall fun ω ↦ ENNReal.inv_ne_zero.2 (IsCadlagIncreasing.mass_ne_top T ω))
  have hint : ∫⁻ ω, ENNReal.ofReal (variationProcess F 0 T ω) ∂Q < ∞ := by
    refine (lintegral_withDensity_eq_lintegral_mul _ hm
      (hV.measurable T).ennreal_ofReal).trans_lt ?_
    refine (lintegral_mono (g := fun _ ↦ 1) fun ω ↦ ?_).trans_lt (by simp)
    rw [Pi.mul_apply, Pi.inv_apply, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    refine ((lintegral_mono (g := fun _ ↦ 1) fun ω ↦ ?_).trans_lt (by simp)).ne
    exact ENNReal.inv_le_one.2 le_self_add)
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hPQ
  obtain ⟨g, hg, hg0, h⟩ := exists_density_of_integrable (P := Q) hF hFp T
    ⟨(hV.measurable T).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (hV.nonneg T))).2 hint⟩
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [hPQ.ae_le h] with ω h
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hb : IsPathBounded g ω :=
    fun _ ↦ ⟨2, fun _ _ ↦ by rw [abs_of_nonneg (hg0 _).1]; exact (hg0 _).2⟩
  have e : (hV.pathMeasure T ω).restrict (Iic x) = hV.pathMeasure (min x T) ω :=
    Measure.ext_of_Iic _ _ fun y ↦ by
      rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, hV.pathMeasure_Iic,
        hV.pathMeasure_Iic, min_assoc]
  rw [hU.pathMeasure_Iic, withDensity_apply _ measurableSet_Iic, h _ (min_le_right x T), e,
    ← ofReal_integral_eq_lintegral_ofReal (hV.integrable_pathMeasure hg hb _)
      (.of_forall fun _ ↦ (hg0 _).1)]
  rfl

/-- The density of `dF` with respect to `d|F|` is `1` or `-1`. -/
private theorem abs_one_sub_ae_eq_one (hF : IsCadlagFiniteVariation 𝓕 F) {T : ℝ≥0} {ω : Ω}
    {g : ℝ≥0 → ℝ} (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s ∧ g s ≤ 2)
    (h : hF.variationSub.pathMeasure T ω
      = (hF.variation.pathMeasure T ω).withDensity fun s ↦ ENNReal.ofReal (g s)) :
    ∀ᵐ s ∂hF.variation.pathMeasure T ω, |1 - g s| = 1 := by
  have hV := hF.variation
  have hU := hF.variationSub
  set ν := hV.pathMeasure T ω
  have : IsFiniteMeasure ν := ⟨by rw [hV.pathMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 2 (.of_forall fun s ↦ by
    rw [Real.norm_of_nonneg (hg0 s).1]; exact (hg0 s).2)
  have h1 (s : ℝ≥0) : ‖1 - g s‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_one.2 (abs_le.2 ⟨by linarith [hg0 s], by linarith [hg0 s]⟩)
  -- an increment of `F` is at most `∫ |1 - g| d|F|`
  have hinc {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T) :
      edist (F b ω) (F a ω) ≤ ∫⁻ s in Ioc a b, ‖1 - g s‖ₑ ∂ν := by
    have h2 : ν.real (Ioc a b) = variationProcess F 0 b ω - variationProcess F 0 a ω := by
      rw [measureReal_def, hV.pathMeasure_Ioc, min_eq_left hb, min_eq_left (hab.trans hb),
        ENNReal.toReal_ofReal (sub_nonneg.2 (hV.mono ω hab))]
    have h3 : ∫ s in Ioc a b, g s ∂ν
        = (variationProcess F 0 - F) b ω - (variationProcess F 0 - F) a ω := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ (hg0 s).1)
        hg.aestronglyMeasurable.restrict, ← withDensity_apply _ measurableSet_Ioc, ← h,
        hU.pathMeasure_Ioc, min_eq_left hb, min_eq_left (hab.trans hb),
        ENNReal.toReal_ofReal (sub_nonneg.2 (hU.mono ω hab))]
    have h4 : F b ω - F a ω = ∫ s in Ioc a b, (1 - g s) ∂ν := by
      rw [integral_sub (integrable_const _) hgi.integrableOn, h3, setIntegral_const, h2,
        smul_eq_mul]
      simp only [Pi.sub_apply]
      ring
    rw [eDist_eq_eNorm_sub, h4]
    exact eNorm_integral_le_lintegral_eNorm _
  -- hence the variation is at most `∫ |1 - g| d|F|`
  have hvar : eVariationOn (F · ω) (Icc 0 T) ≤ ∫⁻ s, ‖1 - g s‖ₑ ∂ν := by
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    refine (Finset.sum_le_sum fun i _ ↦ hinc (hu i.le_succ) (hus _).2).trans ?_
    refine (lintegral_biUnion_finset (s := Finset.range n) (t := fun i ↦ Ioc (u i) (u (i + 1)))
      (fun i _ j _ hij ↦ hu.pairwise_disjoint_on_Ioc_succ hij) (fun _ _ ↦ measurableSet_Ioc)
        fun s ↦ ‖1 - g s‖ₑ).symm.trans_le (setLIntegral_le_lintegral _ _)
  rw [eVariationOn_Icc_eq_ofReal_variationProcess (hF.boundedVariation ω),
    ← hV.pathMeasure_univ, ← lintegral_one] at hvar
  have h2 := ae_eq_of_ae_le_of_lintegral_le (.of_forall h1) (by
    exact ((lintegral_mono h1).trans_lt (by simp)).ne) aemeasurable_const hvar
  filter_upwards [h2] with s h2
  rw [Real.eNorm_eq_ofReal_abs] at h2
  exact ENNReal.ofReal_eq_one.1 h2

/-- The integral against `F` through the density. -/
private theorem integral_eq_integral_density (hF : IsCadlagFiniteVariation 𝓕 F) {T : ℝ≥0} {ω : Ω}
    {g : ℝ≥0 → ℝ} (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s ∧ g s ≤ 2)
    (h : hF.variationSub.pathMeasure T ω
      = (hF.variation.pathMeasure T ω).withDensity fun s ↦ ENNReal.ofReal (g s))
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hb : IsPathBounded φ ω) :
    hF.integral φ T ω = ∫ s, φ (s, ω) * (1 - g s) ∂hF.variation.pathMeasure T ω := by
  have h1 := hF.variation.integrable_pathMeasure hφ hb T
  have h2 : Integrable (fun s ↦ g s * φ (s, ω)) (hF.variation.pathMeasure T ω) :=
    h1.bdd_mul hg.aestronglyMeasurable (c := 2) (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (hg0 s).1]; exact (hg0 s).2)
  have h3 : hF.variationSub.pathIntegral φ T ω
      = ∫ s, g s * φ (s, ω) ∂hF.variation.pathMeasure T ω := by
    rw [IsCadlagIncreasing.pathIntegral, h, integral_withDensity_eq_integral_toReal_smul
      hg.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hg0 s).1, smul_eq_mul]
  rw [IsCadlagFiniteVariation.integral, h3, IsCadlagIncreasing.pathIntegral, ← integral_sub h1 h2]
  exact integral_congr_ae (.of_forall fun s ↦ by ring)

/-- **Integrability against a predictable integrator of finite variation.** Let `F` be predictable
with finite variation, for instance continuous, a finite measure and a complete filtration. A
predictable `K` is integrable against `F` exactly if `∫_(0,T] |K| |dF| < ∞` for all `T`, almost
surely. -/
theorem IsCadlagFiniteVariation.isVectorIntegrable_iff [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hF : IsCadlagFiniteVariation 𝓕 F) (hFp : IsStronglyPredictable 𝓕 F)
    (hK : StronglyMeasurable[𝓕.predictable] K) :
    IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ F) (fun _ ↦ K) ↔
      ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ∂hF.variation.pathMeasure T ω ≠ ∞ := by
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun h ↦ (hF.exists_isVectorIntegral hK h).imp fun _ h ↦ h.1⟩
  have hV := hF.variation
  have hFi : IsIntegrator 𝓕 P F := hF.isIntegrator
  suffices h : ∀ n : ℕ, ∀ᵐ ω ∂P, ∫⁻ s, ‖K (s, ω)‖ₑ ∂hV.pathMeasure n ω ≠ ∞ by
    filter_upwards [ae_all_iff.2 h] with ω h T
    obtain ⟨n, hn⟩ := exists_nat_ge T
    refine ne_top_of_le_ne_top (h n) ?_
    rw [hV.pathMeasure_eq_restrict hn]
    exact setLIntegral_le_lintegral _ _
  intro n
  generalize (n : ℝ≥0) = T
  obtain ⟨g, hg, hg0, hd⟩ := exists_density_variationSub (P := P) hF hFp T
  -- `ψ d F = |K| d|F|`
  set ψ : ℝ≥0 × Ω → ℝ := fun z ↦ |K z| * (1 - g z)
  have hψ : StronglyMeasurable[𝓕.predictable] ψ :=
    (continuous_abs.comp_stronglyMeasurable hK).mul (stronglyMeasurable_const.sub hg)
  have hψK (z : ℝ≥0 × Ω) : |ψ z| ≤ |K z| := by
    rw [abs_mul, abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hg0 z], by linarith [hg0 z]⟩)
  obtain ⟨Z, hZ⟩ := hY.isVectorIntegrable_of_abs_le hψ hψK
  set C : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ {z | |K z| ≤ n}
  have hC (n : ℕ) : MeasurableSet[𝓕.predictable] (C n) :=
    measurableSet_le (continuous_abs.comp_stronglyMeasurable hK).measurable measurable_const
  have hψC (n : ℕ) (z : ℝ≥0 × Ω) : |(C n).indicator ψ z| ≤ n := by
    by_cases hz : z ∈ C n
    · rw [indicator_of_mem hz]
      exact (hψK z).trans hz
    · rw [indicator_of_notMem hz, abs_zero]
      exact n.cast_nonneg
  have hCψ (n : ℕ) : StronglyMeasurable[𝓕.predictable] ((C n).indicator ψ) :=
    hψ.indicator (hC n)
  have hlim := ((isVectorIntegral_iff_indicator (fun _ ↦ hFi) (fun _ ↦ hψ) hC
    (fun n ↦ ⟨n, fun z hz _ ↦ (hψK z).trans hz⟩) fun z ↦
      tendsto_natCast_atTop_atTop.eventually_ge_atTop |K z|).1 hZ).2.2
  obtain ⟨ns, hns, h1⟩ := hlim.tendstoUcp.exists_subseq_ae_tendsto
  filter_upwards [hd, h1, ae_all_iff.2 fun n ↦ hFi.isIntegralOperator_stochInt.ae_eq_stieltjes hF
    (hCψ n) (isLocallyBounded_of_bounded (hψC n))] with ω h2 h3 h4
  have hgm : Measurable fun s ↦ g (s, ω) :=
    ((hg.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
  have hKm : Measurable fun s ↦ K (s, ω) :=
    ((hK.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
  have hCm (n : ℕ) : MeasurableSet {s | (s, ω) ∈ C n} := measurableSet_le hKm.abs measurable_const
  have h5 (n : ℕ) : ENNReal.ofReal (stochInt 𝓕 P F ((C n).indicator ψ) T ω)
      = ∫⁻ s, {s | (s, ω) ∈ C n}.indicator (fun s ↦ ‖K (s, ω)‖ₑ) s ∂hV.pathMeasure T ω := by
    have hb : IsPathBounded ((C n).indicator ψ) ω := fun _ ↦ ⟨n, fun _ _ ↦ hψC n _⟩
    have e : (fun s ↦ (C n).indicator ψ (s, ω) * (1 - g (s, ω))) =ᵐ[hV.pathMeasure T ω]
        {s | (s, ω) ∈ C n}.indicator fun s ↦ |K (s, ω)| := by
      filter_upwards [abs_one_sub_ae_eq_one hF hgm (fun s ↦ hg0 (s, ω)) h2] with s hs
      have h6 : (1 - g (s, ω)) * (1 - g (s, ω)) = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
      by_cases hz : (s, ω) ∈ C n
      · rw [indicator_of_mem hz, indicator_of_mem (s := {s | (s, ω) ∈ C n}) hz, mul_assoc, h6,
          mul_one]
      · rw [indicator_of_notMem hz, indicator_of_notMem (s := {s | (s, ω) ∈ C n}) hz, zero_mul]
    rw [h4, integral_eq_integral_density hF hgm (fun s ↦ hg0 (s, ω)) h2 (hCψ n) hb,
      integral_congr_ae e, ofReal_integral_eq_lintegral_ofReal _
        (.of_forall fun s ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)]
    · refine lintegral_congr fun s ↦ ?_
      by_cases hz : (s, ω) ∈ C n
      · rw [indicator_of_mem (s := {s | (s, ω) ∈ C n}) hz,
          indicator_of_mem (s := {s | (s, ω) ∈ C n}) hz, Real.eNorm_eq_ofReal_abs]
      · rw [indicator_of_notMem (s := {s | (s, ω) ∈ C n}) hz,
          indicator_of_notMem (s := {s | (s, ω) ∈ C n}) hz, ENNReal.ofReal_zero]
    · have : IsFiniteMeasure (hV.pathMeasure T ω) :=
        ⟨by rw [hV.pathMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound (hKm.abs.indicator (hCm n)).aestronglyMeasurable n
        (.of_forall fun s ↦ ?_)
      by_cases hz : (s, ω) ∈ C n
      · rw [indicator_of_mem (s := {s | (s, ω) ∈ C n}) hz, Real.norm_eq_abs, abs_abs]
        exact hz
      · rw [indicator_of_notMem (s := {s | (s, ω) ∈ C n}) hz, norm_zero]
        exact n.cast_nonneg
  have h6 := ENNReal.tendsto_ofReal (h3 T)
  simp only [sumInt, Finset.univ_unique, Finset.sum_singleton, h5] at h6
  refine (tendsto_nhds_unique (Tendsto.comp (g := fun n ↦ ∫⁻ s, {s | (s, ω) ∈ C n}.indicator
    (fun s ↦ ‖K (s, ω)‖ₑ) s ∂hV.pathMeasure T ω) ?_ hns) h6).trans_ne ENNReal.ofReal_ne_top
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hKm.eNorm.indicator (hCm n)).aemeasurable) (.of_forall fun s m n hmn ↦ ?_)
      (.of_forall fun s ↦ ?_)
  · exact indicator_le_indicator_of_subset
      (fun s hs ↦ le_trans (show |K (s, ω)| ≤ m from hs) (Nat.cast_le.2 hmn)) (fun _ ↦ zero_le) s
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |K (s, ω)|] with n hn
    exact (indicator_of_mem (s := {s | (s, ω) ∈ C n}) hn fun s ↦ ‖K (s, ω)‖ₑ).symm

/-! ### The square bracket and continuous local martingales -/

/-- The integral of the square of a bounded predictable process along the paths. -/
private theorem ofReal_pathIntegral_mul_self (hA : IsCadlagIncreasing 𝓕 A)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) {c : ℝ} (hc : ∀ z, |φ z| ≤ c) (t : ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (hA.pathIntegral (φ * φ) t ω) = ∫⁻ s, ‖φ (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure t ω := by
  have hb : IsPathBounded (φ * φ) ω := fun T ↦ ⟨c * c, fun s _ ↦ by
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hc _) (hc _) (abs_nonneg _) ((abs_nonneg _).trans (hc (s, ω)))⟩
  rw [IsCadlagIncreasing.pathIntegral, ofReal_integral_eq_lintegral_ofReal
    (hA.integrable_pathMeasure (hφ.mul hφ) hb t) (.of_forall fun s ↦ mul_self_nonneg _)]
  refine lintegral_congr fun s ↦ ?_
  rw [Pi.mul_apply, ← abs_mul_abs_self, ENNReal.ofReal_mul (abs_nonneg _), pow_two,
    Real.eNorm_eq_ofReal_abs]

section Covariation

variable [IsFiniteMeasure P] [𝓕.IsComplete P] (hA : IsCadlagIncreasing 𝓕 A)
  (hX : IsIntegrator 𝓕 P X) {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I)
  (hXA : ∀ᵐ ω ∂P, ∀ t, covariation I I X X t ω = A t ω)

include hA hX hI hXA

/-- If `[X, X] = A`, the covariation of `N = ∫ φ dX` with itself is `∫ φ² dA`. -/
private theorem covariation_integral_self_ae_eq (hφ : StronglyMeasurable[𝓕.predictable] φ)
    (hφb : IsLocallyBounded 𝓕 P φ) : ∀ᵐ ω ∂P, ∀ t,
      covariation (fun G ↦ I (G * φ)) (fun G ↦ I (G * φ)) (I φ) (I φ) t ω
        = hA.pathIntegral (φ * φ) t ω := by
  have hAv := hA.isCadlagFiniteVariation
  have hL : IsIntegralOperator 𝓕 P (covariation I I X X) hAv.stieltjesOperator :=
    hAv.isIntegralOperator.iff_of_sub_zero.2 (hXA.mono fun ω h t ↦ by rw [h, h])
  filter_upwards [covariation_integral_ae_eq hI hI hL hX.adapted hX.cadlag hX.adapted hX.cadlag
    hφ hφb hφ hφb, hAv.stieltjesOperator_ae_eq (hφb.mul hφb)] with ω h1 h2 t
  rw [h1, h2, hA.integral_eq_pathIntegral]

omit hX in
/-- **The covariation of a vector integral with itself**, for one integrator `X`, jumps allowed, a
finite measure and a complete filtration: if `Y = ∫ K dX` and the increasing process `A` is
`[X, X]`, then `[Y, Y] = ∫ K² dA`. In particular `∫_(0,t] K² d[X, X] < ∞` for every `K` which is
integrable against `X`. -/
theorem IsVectorIntegral.lintegral_sq_ae_eq
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ K) Y) (hJ : IsIntegralOperator 𝓕 P Y J) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure t ω
      = ENNReal.ofReal (covariation J J Y Y t ω) := by
  have hX := hY.integrator ()
  have hYa := hY.adapted
  have hYc := hY.cadlag
  have hK := hY.predictable ()
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hJ hJ hYa hYc hYa hYc
  -- cut off where `|K| > n`
  set C : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ {z | |K z| ≤ n}.indicator 1
  have hC0 (n : ℕ) (z : ℝ≥0 × Ω) : C n z = if |K z| ≤ n then 1 else 0 := by
    classical
    simp only [C, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  have hC (n : ℕ) : StronglyMeasurable[𝓕.predictable] (C n) :=
    stronglyMeasurable_one.indicator (measurableSet_le hK.norm.measurable measurable_const)
  have hC1 (n : ℕ) (z : ℝ≥0 × Ω) : |C n z| ≤ 1 := by
    rw [hC0]
    split_ifs <;> simp
  have hCb (n : ℕ) : IsLocallyBounded 𝓕 P (C n) := isLocallyBounded_of_bounded (hC1 n)
  have hCK (n : ℕ) (z : ℝ≥0 × Ω) : |(C n * K) z| ≤ n := by
    rw [Pi.mul_apply, hC0]
    split_ifs with h
    · rwa [one_mul]
    · simp
  have hCKm (n : ℕ) := (hC n).mul hK
  have hCKb (n : ℕ) : IsLocallyBounded 𝓕 P (C n * K) := isLocallyBounded_of_bounded (hCK n)
  have hlim (z : ℝ≥0 × Ω) : Tendsto (fun n ↦ C n z) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |K z|] with n hn
    rw [hC0, ite_eq_left hn]
  -- `∫ 1_{|K| ≤ n} d[Y, Y] = ∫ 1_{|K| ≤ n} K² dA`
  have h1 (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      L (C n * C n) t ω = hA.pathIntegral (C n * K * (C n * K)) t ω := by
    have h2 := hY.stochInt_ae_eq (hC n) (hCb n) fun _ ↦ hCKb n
    simp only [sumInt, Finset.univ_unique, Finset.sum_singleton] at h2
    have h3 : ∀ᵐ ω ∂P, ∀ t, J (C n) t ω = I (C n * K) t ω := by
      filter_upwards [h2, hJ.ae_eq hY.isIntegrator.isIntegralOperator_stochInt (hC n)
        (hCb n), hI.ae_eq hX.isIntegralOperator_stochInt (hCKm n) (hCKb n)] with ω h2 h3 h4 t
      rw [h3, h2, h4]
    filter_upwards [covariation_integral_ae_eq hJ hJ hL hYa hYc hYa hYc (hC n) (hCb n) (hC n)
      (hCb n), covariation_integral_self_ae_eq hA hX hI hXA (hCKm n) (hCKb n),
      covariation_ae_eq (hJ.assoc (hC n) (hCb n)) (hI.assoc (hCKm n) (hCKb n))
        (hJ.assoc (hC n) (hCb n)) (hI.assoc (hCKm n) (hCKb n)) (hJ.adapted _ (hC n) (hCb n))
        (hJ.cadlag _ (hC n) (hCb n)) (hI.adapted _ (hCKm n) (hCKb n))
        (hI.cadlag _ (hCKm n) (hCKb n)) (hJ.adapted _ (hC n) (hCb n))
        (hJ.cadlag _ (hC n) (hCb n)) (hI.adapted _ (hCKm n) (hCKb n))
        (hI.cadlag _ (hCKm n) (hCKb n)) h3 h3] with ω h4 h5 h6 t
    rw [← h4, h6, h5]
  obtain ⟨ns, hns, h2⟩ := (hL.tendsto (fun n ↦ C n * C n) 1 (fun _ ↦ 1)
    (fun n ↦ (hC n).mul (hC n)) stronglyMeasurable_one
    (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp) (fun n z ↦ by
      rw [Pi.mul_apply, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hC1 n z)).trans (hC1 n z)) fun z ↦ by
        simpa using (hlim z).mul (hlim z)).exists_subseq_ae_tendsto
  filter_upwards [h2, ae_all_iff.2 h1, hL.one_ae_eq,
    ae_covariation_zero hJ hJ hYa hYc hYa hYc] with ω h3 h4 h5 h6 t
  have h7 : Tendsto (fun k ↦ ∫⁻ s, ‖(C (ns k) * K) (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure t ω) atTop
      (𝓝 (ENNReal.ofReal (covariation J J Y Y t ω))) := by
    have h8 := ENNReal.tendsto_ofReal (h3 t)
    simp only [h4, ofReal_pathIntegral_mul_self hA (hCKm _) (hCK _), h5, h6, sub_zero] at h8
    exact h8
  have hKs : Measurable fun s ↦ K (s, ω) :=
    ((hK.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
  refine tendsto_nhds_unique (Tendsto.comp (f := ns) (x := atTop) (y := atTop)
    (g := fun n ↦ ∫⁻ s, ‖(C n * K) (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure t ω) ?_ hns) h7
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) (.of_forall fun s m n hmn ↦ ?_)
    (.of_forall fun s ↦ ?_)
  · exact ((((hCKm n).mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).measurable.eNorm.pow_const 2).aemeasurable
  · simp only [Pi.mul_apply, hC0]
    by_cases h8 : |K (s, ω)| ≤ m
    · rw [ite_eq_left h8, ite_eq_left (h8.trans (Nat.cast_le.2 hmn))]
    · simp [h8]
  · have h8 := ((ENNReal.continuous_pow 2).tendsto _).comp
      ((hlim (s, ω)).mul_const (K (s, ω))).eNorm
    rwa [one_mul] at h8

end Covariation

section Bracket

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] (hA : IsLocalBracket 𝓕 P M A)
  (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, Continuous (M · ω))
  (hM0 : ∀ ω, M 0 ω = 0)

include hA hM hMa hMc hM0

/-- If `∫ ψ² dA ≤ δ`, then `|∫ ψ dM|` reaches `ε` with a probability of at most `δ / ε²`. -/
private theorem measure_exists_le_of_pathIntegral_le (hψ : StronglyMeasurable[𝓕.predictable] ψ)
    (hψb : IsLocallyBounded 𝓕 P ψ) {δ ε : ℝ} (hε : 0 < ε)
    (h : ∀ᵐ ω ∂P, ∀ t, hA.toIsCadlagIncreasing.pathIntegral (ψ * ψ) t ω ≤ δ) :
    P {ω | ∃ t, ε ≤ |stochInt 𝓕 P M ψ t ω|} ≤ ENNReal.ofReal (δ / ε ^ 2) := by
  have hMd (ω : Ω) : IsCadlag (M · ω) := (hMc ω).isCadlag
  have hMi := isIntegrator_of_isLocalMartingale hM hMa hMd
  have hI := hMi.isIntegralOperator_stochInt
  set N := stochInt 𝓕 P M ψ
  have hNa : StronglyAdapted 𝓕 N := hI.adapted ψ hψ hψb
  have hNc : ∀ ω, IsCadlag (N · ω) := hI.cadlag ψ hψ hψb
  have hG := (stronglyMeasurable_leftProcess hNa hNc).mul hψ
  have hGb := (isLocallyBounded_leftProcess (P := P) hNa hNc).mul hψb
  -- `N² - ∫ ψ² dA` is `2 ∫ N₋ ψ dM`
  set W := stochInt 𝓕 P M (leftProcess N * ψ)
  have hWa : StronglyAdapted 𝓕 W := hI.adapted _ hG hGb
  have hW : IsLocalMartingale (W + W) 𝓕 P :=
    have h := hI.isLocalMartingale hM hG hGb
    isLocalMartingale_add h h
  have hN0 : ∀ᵐ ω ∂P, N 0 ω = 0 := hI.zero_ae_eq hψ hψb
  have hNW : ∀ᵐ ω ∂P, ∀ t, N t ω ^ 2 = (W + W) t ω
      + hA.toIsCadlagIncreasing.pathIntegral (ψ * ψ) t ω := by
    filter_upwards [covariation_integral_self_ae_eq hA.toIsCadlagIncreasing hMi hI
      (hA.covariation_ae_eq hM hMa hMc hM0 hI) hψ hψb, hN0] with ω h1 h2 t
    have h3 := h1 t
    simp only [covariation] at h3
    change N t ω * N t ω - N 0 ω * N 0 ω - W t ω - W t ω = _ at h3
    rw [← h3, h2, Pi.add_apply, Pi.add_apply]
    ring
  have hle : ∀ᵐ ω ∂P, ∀ t, -δ ≤ (W + W) t ω := by
    filter_upwards [hNW, h] with ω h1 h2 t
    linarith [h1 t, h2 t, sq_nonneg (N t ω)]
  have hW0 : ∀ᵐ ω ∂P, (W + W) 0 ω = 0 := by
    filter_upwards [hI.zero_ae_eq hG hGb] with ω h1
    exact (congrArg₂ (· + ·) h1 h1).trans (add_zero 0)
  have hs := (supermartingale_of_isLocalMartingale_of_le hW (hWa.add hWa) hW0 hle).add
    (martingale_const 𝓕 P δ).supermartingale
  set D : ℝ≥0 → Ω → ℝ := fun _ _ ↦ δ
  have hc (ω : Ω) : IsRightContinuous ((W + W + D) · ω) :=
    (((hI.cadlag _ hG hGb ω).add (hI.cadlag _ hG hGb ω)).add
      (IsCadlag.const (c := δ))).isRightContinuous
  have h0 : ∫ ω, (W + W + D) ⊥ ω ∂P = δ := by
    refine (integral_congr_ae (g := fun _ ↦ δ) ?_).trans (by simp)
    filter_upwards [hW0] with ω h1
    change (W + W) 0 ω + δ = δ
    rw [h1, zero_add]
  have h1 := hs.measure_exists_le_le (fun t ↦ ?_) (.of_forall hc) (pow_pos hε 2)
  · rw [h0] at h1
    refine (measure_mono_ae ?_).trans h1
    filter_upwards [hNW, h] with ω h2 h3
    rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change ε ^ 2 ≤ (W + W) t ω + δ
    have h4 : ε ^ 2 ≤ N t ω ^ 2 := by
      rw [← sq_abs (N t ω)]
      exact pow_le_pow_left₀ hε.le ht 2
    linarith [h2 t, h3 t]
  · filter_upwards [hle] with ω h2
    change 0 ≤ (W + W) t ω + δ
    linarith [h2 t]

/-- Lenglart's inequality for a bounded integrand. -/
private theorem IsLocalBracket.measure_exists_le_abs_stochInt_le
    (hφ : StronglyMeasurable[𝓕.predictable] φ) {c : ℝ} (hc : ∀ z, |φ z| ≤ c) (T : ℝ≥0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    P {ω | ∃ t ≤ T, ε ≤ |stochInt 𝓕 P M φ t ω|} ≤ ENNReal.ofReal (δ / ε ^ 2) +
      P {ω | ENNReal.ofReal δ
        ≤ ∫⁻ s, ‖φ (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω} := by
  have hMd (ω : Ω) : IsCadlag (M · ω) := (hMc ω).isCadlag
  have hI := (isIntegrator_of_isLocalMartingale hM hMa hMd).isIntegralOperator_stochInt
  have hAi := hA.toIsCadlagIncreasing
  have hAv := hAi.isCadlagFiniteVariation
  have hJ := (hAv.isIntegrator (P := P)).isIntegralOperator_stochInt
  have hφb : IsLocallyBounded 𝓕 P φ := isLocallyBounded_of_bounded hc
  have hφ2 := hφ.mul hφ
  have hφ2b := hφb.mul hφb
  set B := stochInt 𝓕 P A (φ * φ)
  have hB : ∀ᵐ ω ∂P, ∀ t, B t ω = hAi.pathIntegral (φ * φ) t ω := by
    filter_upwards [hJ.ae_eq_stieltjes hAv hφ2 hφ2b] with ω h t
    exact (h t).trans (hAi.integral_eq_pathIntegral _ t ω)
  have hBr (ω : Ω) : IsRightContinuous (B · ω) := (hJ.cadlag _ hφ2 hφ2b ω).isRightContinuous
  -- stop when `∫ φ² dA` reaches `δ`
  set σ := supReachTime B (ENNReal.ofReal δ)
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_supReachTime (hJ.adapted _ hφ2 hφ2b) hBr _
  have hψ := stronglyMeasurable_cutIoc hσ hφ
  have hψb : IsLocallyBounded 𝓕 P (cutIoc σ φ) := hφb.of_abs_le fun z ↦ abs_cutIoc_le σ φ z
  have hBσ : ∀ᵐ ω ∂P, ∀ t, hAi.pathIntegral (cutIoc σ φ * cutIoc σ φ) t ω ≤ δ := by
    have e : cutIoc σ φ * cutIoc σ φ = cutIoc σ (φ * φ) := by
      funext z
      by_cases hz : z ∈ {z : ℝ≥0 × Ω | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ σ z.2}
      · simp only [cutIoc, Pi.mul_apply, indicator_of_mem hz]
      · simp only [cutIoc, Pi.mul_apply, indicator_of_notMem hz, mul_zero]
    filter_upwards [hJ.ae_eq_stieltjes hAv (hψ.mul hψ) (hψb.mul hψb),
      hJ.stoppedProcess_ae_eq hσ hφ2 hφ2b, hJ.zero_ae_eq hφ2 hφ2b,
      hJ.ae_continuous (.of_forall hA.continuous) hφ2 hφ2b] with ω h1 h2 h3 h4 t
    rw [← hAi.integral_eq_pathIntegral, ← h1, e, h2, MeasureTheory.stoppedProcess]
    have hlt {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) < σ ω) : B u ω ≤ δ := by
      have h5 := (enorm_le_supUpTo B le_rfl ω).trans_lt
        (not_le.1 (mt (supReachTime_le_iff (hBr ω)).2 (not_le.2 hu)))
      rw [Real.eNorm_eq_ofReal_abs] at h5
      exact (le_abs_self _).trans ((ENNReal.ofReal_lt_ofReal_iff hδ).1 h5).le
    have hs : ((min (t : WithTop ℝ≥0) (σ ω)).untopA : WithTop ℝ≥0) ≤ σ ω :=
      (coe_untopA_min t (σ ω)).trans_le (min_le_right _ _)
    set s := (min (t : WithTop ℝ≥0) (σ ω)).untopA
    rcases eq_or_ne s 0 with h0 | h0
    · rw [h0, h3]
      exact hδ.le
    · have := neBot_nhdsLT_of_pos (pos_iff_ne_zero.2 h0)
      refine le_of_tendsto (h4.continuousAt.continuousWithinAt (s := Iio s)) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have h5 : (u : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hu
      exact hlt (h5.trans_le hs)
  refine (measure_mono_ae (t := {ω | ∃ t, ε ≤ |stochInt 𝓕 P M (cutIoc σ φ) t ω|} ∪ {ω | σ ω ≤ T})
    ?_).trans ((measure_union_le _ _).trans (add_le_add
      (measure_exists_le_of_pathIntegral_le hA hM hMa hMc hM0 hψ hψb hε hBσ) (measure_mono_ae ?_)))
  · filter_upwards [hI.stoppedProcess_ae_eq hσ hφ hφb] with ω h1
    rintro ⟨t, ht, h2⟩
    rcases le_or_gt (σ ω) T with h3 | h3
    · exact .inr h3
    · refine .inl ⟨t, ?_⟩
      rwa [h1, stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 ht).trans h3.le)]
  · filter_upwards [hB] with ω h1 h2
    refine ((supReachTime_le_iff (hBr ω)).1 h2).trans (supUpTo_le_iff.2 fun t ht ↦ ?_)
    have h3 : 0 ≤ hAi.pathIntegral (φ * φ) t ω := integral_nonneg fun s ↦ mul_self_nonneg _
    rw [h1, Real.eNorm_of_nonneg h3, ofReal_pathIntegral_mul_self hAi hφ hc,
      hAi.pathMeasure_eq_restrict ht]
    exact setLIntegral_le_lintegral _ _

/-- **Integrability against a continuous local martingale.** Let `M` be a continuous local
martingale from `0` with the bracket `A`, for a probability measure and a complete filtration. A
predictable `K` is integrable against `M` exactly if `∫_(0,T] K² dA < ∞` for all `T`, almost
surely. -/
theorem IsLocalBracket.isVectorIntegrable_iff (hK : StronglyMeasurable[𝓕.predictable] K) :
    IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) ↔
      ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω ≠ ∞ := by
  have hMi := isIntegrator_of_isLocalMartingale hM hMa fun ω ↦ (hMc ω).isCadlag
  have hI := hMi.isIntegralOperator_stochInt
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun h ↦ (isVectorIntegrable_iff_tail (fun _ ↦ hMi) fun _ ↦ hK).2
    fun T ε hε ↦ ?_⟩
  · filter_upwards [hY.lintegral_sq_ae_eq hA.toIsCadlagIncreasing hI
      (hA.covariation_ae_eq hM hMa hMc hM0 hI) hY.isIntegrator.isIntegralOperator_stochInt]
      with ω h T
    rw [h]
    exact ENNReal.ofReal_ne_top
  · -- real numbers below `ε`
    obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε / 2 := by
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
      exact ⟨r, ENNReal.coe_pos.1 hr0, by simpa using hr⟩
    have hδ : 0 < r * r ^ 2 := by positivity
    obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_tail hA.toIsCadlagIncreasing hK
      2 (T := T) (h.mono fun _ h ↦ h T) (ENNReal.ofReal_pos.2 hδ)) (ε / 2)
        (ENNReal.half_pos hε.ne')).exists
    refine ⟨n, fun θ hθ hθ1 hθ0 ⟨c, hc⟩ ↦ ?_⟩
    have h1 := hA.measure_exists_le_abs_stochInt_le hM hMa hMc hM0 (hθ.mul hK) (hc ()) T hδ hr0
    rw [mul_div_cancel_right₀ _ (by positivity)] at h1
    refine (measure_mono fun ω hω ↦ ?_).trans (h1.trans ((add_le_add hrε.le
      ((measure_mono fun ω hω ↦ ?_).trans hn)).trans_eq (ENNReal.add_halves ε)))
    · by_contra hcon
      simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hcon
      have h2 : supUpTo T (sumInt 𝓕 P (fun _ : Unit ↦ M) fun _ ↦ θ * K) ω ≤ ENNReal.ofReal r := by
        refine supUpTo_le_iff.2 fun t ht ↦ ?_
        simp only [sumInt, Finset.univ_unique, Finset.sum_singleton, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hcon t ht).le
      exact absurd ((show ε ≤ _ from hω).trans h2)
        (not_le.2 (hrε.trans_le ENNReal.half_le_self))
    · refine le_trans (show ENNReal.ofReal _ ≤ _ from hω) (lintegral_mono fun s ↦ ?_)
      by_cases hs : |K (s, ω)| ≤ n
      · simp [hθ0 (s, ω) fun _ ↦ hs]
      · rw [indicator_of_mem (s := {z | (n : ℝ) < |K z|}) (not_le.1 hs), Pi.mul_apply, eNorm_mul]
        refine pow_le_pow_left' (mul_le_of_le_one_left' ?_) 2
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (hθ1 _)

omit hMa in
/-- **Lenglart's inequality for the stochastic integral**: let `Y = ∫ K dM` for a continuous local
martingale `M` with the bracket `A`. Then
`P(∃ t ≤ T, |Y t| ≥ ε) ≤ δ / ε² + P(∫_(0,T] K² dA ≥ δ)` for all `δ, ε > 0`. -/
theorem IsLocalBracket.measure_exists_le_abs_le
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) Y) (T : ℝ≥0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    P {ω | ∃ t ≤ T, ε ≤ |Y t ω|} ≤ ENNReal.ofReal (δ / ε ^ 2) +
      P {ω | ENNReal.ofReal δ
        ≤ ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω} := by
  have hMa := (hY.integrator ()).adapted
  set p := P {ω | ENNReal.ofReal δ
    ≤ ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω}
  set Kn : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ truncate n (fun _ : Unit ↦ K) ()
  -- first with a loss `η`
  have key {η : ℝ} (hη : 0 < η) (hηε : η < ε) : P {ω | ∃ t ≤ T, ε ≤ |Y t ω|}
      ≤ ENNReal.ofReal (δ / (ε - η) ^ 2) + p := by
    have h1 := (hY.tendstoEmery.tendstoUcp T (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).const_add
      (ENNReal.ofReal (δ / (ε - η) ^ 2) + p)
    rw [add_zero] at h1
    refine ge_of_tendsto' h1 fun n ↦ ?_
    refine (measure_mono (t := {ω | ∃ t ≤ T, ε - η ≤ |stochInt 𝓕 P M (Kn n) t ω|} ∪
      {ω | ENNReal.ofReal η ≤ supUpTo T (sumInt 𝓕 P (fun _ : Unit ↦ M)
        (truncate n fun _ : Unit ↦ K) - Y) ω}) ?_).trans ((measure_union_le _ _).trans
          (add_le_add_left ((hA.measure_exists_le_abs_stochInt_le hM hMa hMc hM0
            (predictable_truncate n hY.predictable ()) (abs_truncate_apply_le n _ ()) T hδ
              (sub_pos.2 hηε)).trans (add_le_add_right (measure_mono fun ω hω ↦ ?_) _)) _))
    · rintro ω ⟨t, ht, h2⟩
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
      have h3 := (enorm_le_supUpTo _ ht ω).trans_lt hcon.2
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hη] at h3
      simp only [sumInt, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at h3
      have h4 := hcon.1 t ht
      have h5 := abs_sub_abs_le_abs_sub (Y t ω) (stochInt 𝓕 P M (Kn n) t ω)
      rw [abs_sub_comm] at h5
      have h6 : |stochInt 𝓕 P M (Kn n) t ω - Y t ω| < η := h3
      linarith
    · refine le_trans (show ENNReal.ofReal δ ≤ _ from hω) (lintegral_mono fun s ↦ ?_)
      exact pow_le_pow_left' (eNorm_indicator_le_eNorm_self _ _) 2
  have h1 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (δ / (ε - η) ^ 2) + p) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (δ / ε ^ 2) + p)) := by
    refine (ENNReal.tendsto_ofReal ?_).add_const p
    have h2 : ContinuousAt (fun η : ℝ ↦ δ / (ε - η) ^ 2) 0 :=
      continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
        (by simpa using hε.ne')
    simpa only [sub_zero] using h2.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with η h2 h3
  exact key h2 h3

end Bracket

/-! ### Continuous semimartingales -/

section Continuous

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **The integral built from the bracket is the vector integral**, for a locally bounded `K` and a
continuous local martingale `M`. -/
theorem IsLocalMartingaleIntegral.isVectorIntegral {hK : IsIntegrandFor 𝓕 P M A K}
    (hN : IsLocalMartingaleIntegral hK N) :
    IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) N := by
  have hMi := isIntegrator_of_isLocalMartingale hK.localMartingale hK.adapted
    fun ω ↦ (hK.continuous ω).isCadlag
  refine (isVectorIntegral_stochInt hMi hK.predictable hK.locallyBounded).congr_ae hN.adapted
    (fun ω ↦ (hN.continuous ω).isCadlag) ?_
  filter_upwards [hN.ae_eq_of_isIntegralOperator hMi.isIntegralOperator_stochInt] with ω h t
  rw [h]

/-- **Agreement for continuous semimartingales and locally bounded integrands.** Let
`X = X 0 + M + F` at every outcome, with `X 0` measurable for `𝓕 0`, a continuous local martingale
`M` from `0` and a continuous `F` of finite variation from `0`, for a probability measure and a
complete filtration, and let `K` be predictable and locally bounded. Then `Y` is `∫ K dX` in the
sense of `IsSemimartingaleIntegral` exactly if it is the vector integral and has continuous
paths. -/
theorem IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff_isVectorIntegral
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F) (h0 : StronglyMeasurable[𝓕 0] (X 0))
    (hK : StronglyMeasurable[𝓕.predictable] K) (hb : IsLocallyBounded 𝓕 P K) :
    IsSemimartingaleIntegral 𝓕 P X K Y ↔ (∀ ω, Continuous (Y · ω)) ∧
      IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ K) Y := by
  have hXi := (hX.isSemimartingale h0).isIntegrator
  have h := isVectorIntegral_stochInt hXi hK hb
  rw [hX.isSemimartingaleIntegral_iff hXi.isIntegralOperator_stochInt hK hb]
  refine ⟨fun ⟨ha, hc, h1⟩ ↦ ⟨hc, h.congr_ae ha (fun ω ↦ (hc ω).isCadlag) ?_⟩,
    fun ⟨hc, hY⟩ ↦ ⟨hY.adapted, hc, hY.ae_eq h⟩⟩
  filter_upwards [h1] with ω h1 t using (h1 t).symm

/-- **General integrands against a continuous semimartingale.** Let `X = X 0 + M + F` at every
outcome, with `X 0` measurable for `𝓕 0`, a continuous local martingale `M` from `0`, its bracket
`A`, and a continuous `F` of finite variation from `0`, for a probability measure and a complete
filtration. If `K` is predictable with `∫_(0,T] K² dA < ∞` and `∫_(0,T] |K| |dF| < ∞` for all `T`,
almost surely, then `K` is integrable against `X` and against `M`, and `∫ K dX = ∫ K dM + ∫ K dF`,
where the last integral is taken along the paths. -/
theorem IsSemimartingaleDecomposition.exists_isVectorIntegral
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F) (h0 : StronglyMeasurable[𝓕 0] (X 0))
    (hA : IsLocalBracket 𝓕 P M A) (hK : StronglyMeasurable[𝓕.predictable] K)
    (h1 : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω ≠ ∞)
    (h2 : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ∂hX.finiteVariation.variation.pathMeasure T ω ≠ ∞) :
    ∃ Y N, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ K) Y ∧
      IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) N ∧
        ∀ᵐ ω ∂P, ∀ t, Y t ω = N t ω + hX.finiteVariation.integral K t ω := by
  have hMi := isIntegrator_of_isLocalMartingale hX.localMartingale hX.adapted
    fun ω ↦ (hX.continuous ω).isCadlag
  have hF := hX.finiteVariation.toIsCadlagFiniteVariation
  obtain ⟨N, hN⟩ := (hA.isVectorIntegrable_iff hX.localMartingale hX.adapted hX.continuous hX.zero
    hK).2 h1
  obtain ⟨Z, hZ, h3⟩ := hF.exists_isVectorIntegral hK h2
  refine ⟨N + Z, N, (isVectorIntegral_congr_integrator (fun _ ↦ hMi.add hF.isIntegrator)
    (fun _ ↦ (hX.isSemimartingale h0).isIntegrator) fun _ ↦ .of_forall fun ω t ↦ ?_).1
      (hN.add_integrator hZ), hN,
      h3.mono fun ω h t ↦ by rw [Pi.add_apply, Pi.add_apply, h]⟩
  simp only [Pi.add_apply, hX.zero, hF.zero, hX.eq_add t ω]
  ring

/-- **Integrability against a continuous semimartingale.** Let `X = X 0 + M + F` at every outcome,
with `X 0` measurable for `𝓕 0`, a continuous local martingale `M` from `0`, its bracket `A`, and a
continuous `F` of finite variation from `0`, for a probability measure and a complete filtration. A
predictable `K` is integrable against `X` exactly if `∫_(0,T] K² dA < ∞` and
`∫_(0,T] |K| |dF| < ∞` for all `T`, almost surely. -/
theorem IsSemimartingaleDecomposition.isVectorIntegrable_iff
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F) (h0 : StronglyMeasurable[𝓕 0] (X 0))
    (hA : IsLocalBracket 𝓕 P M A) (hK : StronglyMeasurable[𝓕.predictable] K) :
    IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ K) ↔ ∀ᵐ ω ∂P, ∀ T,
      ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω ≠ ∞ ∧
        ∫⁻ s, ‖K (s, ω)‖ₑ ∂hX.finiteVariation.variation.pathMeasure T ω ≠ ∞ := by
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hF := hX.finiteVariation
    have hFi : IsIntegrator 𝓕 P F := hF.toIsCadlagFiniteVariation.isIntegrator
    have hXi := (hX.isSemimartingale h0).isIntegrator
    have hMi := isIntegrator_of_isLocalMartingale hX.localMartingale hX.adapted
      fun ω ↦ (hX.continuous ω).isCadlag
    have hI := hXi.isIntegralOperator_stochInt
    have hJ := hMi.isIntegralOperator_stochInt
    have h1 : ∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P X) (stochInt 𝓕 P X) X X t ω = A t ω := by
      filter_upwards [hX.covariation_ae_eq hX h0 h0 hI hI hJ hJ, hA.covariation_ae_eq
        hX.localMartingale hX.adapted hX.continuous hX.zero hJ] with ω h3 h4 t
      rw [h3, h4]
    have h2 : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hA.toIsCadlagIncreasing.pathMeasure T ω ≠ ∞ := by
      filter_upwards [hY.lintegral_sq_ae_eq hA.toIsCadlagIncreasing hI h1
        hY.isIntegrator.isIntegralOperator_stochInt] with ω h T
      rw [h]
      exact ENNReal.ofReal_ne_top
    -- hence `K` is integrable against `M`, and against `F = X - X 0 - M`
    obtain ⟨N, hN⟩ := (hA.isVectorIntegrable_iff hX.localMartingale hX.adapted hX.continuous
      hX.zero hK).2 h2
    have hM' := hN.const_smul_integrator (-1)
    have h3 := (isVectorIntegral_congr_integrator (fun _ ↦ hXi.add (hMi.const_smul (-1)))
      (fun _ ↦ hFi) fun _ ↦ .of_forall fun ω t ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX.zero, hF.zero, hX.eq_add t ω]
        ring).1 (hY.add_integrator hM')
    have hFp : IsStronglyPredictable 𝓕 F :=
      StronglyAdapted.isStronglyPredictable_of_leftContinuous (X := F) hF.adapted
        fun ω t ↦ (hF.continuous ω).continuousWithinAt
    filter_upwards [h2, (hF.toIsCadlagFiniteVariation.isVectorIntegrable_iff hFp hK).1 ⟨_, h3⟩]
      with ω h2 h3 T using ⟨h2 T, h3 T⟩
  · obtain ⟨Y, _, hY, -⟩ := hX.exists_isVectorIntegral h0 hA hK
      (h.mono fun _ h T ↦ (h T).1) (h.mono fun _ h T ↦ (h T).2)
    exact ⟨Y, hY⟩

end Continuous

end MathFinLib
