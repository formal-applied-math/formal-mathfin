/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonProcessGeneral
public import MathFinLib.Probability.Brownian.Ito.Filtered.MartingaleIsometry
public import Mathlib.MeasureTheory.Function.Holder
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
import MathFinLib.Probability.Brownian.LevyFamily

/-!
# The Brownian family of a predictable orthonormal frame

Let `z` be a family of square integrable martingales with rates `⟪S i, S j⟫` and integral map `J`
(`MartingaleIsometry`), and `g k` predictable vectors with `⟪g k, g l⟫ = δ_kl` that lie at almost
every point in the closed span of the `S i`. The martingales `t ↦ J (𝟙_{(0,t]} g k)` have brackets
`δ_kl t`, so by Lévy's characterisation they are a Brownian family `B k` for the same filtration.

The Itô integral of a scalar `φ` against `B k` is `J (φ g k)`, because both are continuous and
linear in `φ` and agree on rectangles. So if a vector `G` of the closed span of the `S i` lies in
the span of the `g k`, then `J (𝟙_{(0,t]} G) = ∑ k, ∫₀ᵗ ⟪g k, G⟫ dB k`; for `G = S i` cut at a time
this represents the martingale `z i`.

## Main definitions

* `IsPredictableFrame 𝓕 g`: predictable vectors that are orthonormal at every point.
* `bandVector hg T`: the class of `𝟙_{(0,T]} g` for a bounded predictable vector `g`.
* `mulVector hg`: the map `φ ↦ φ g` from scalar to vector integrands.

## Main results

* `mem_predictableSpan`: a vector is in `predictableSpan S` if at almost every point it is
  orthogonal to all that is orthogonal to every `S i`, for countably many `S i`.
* `IsIntegralMap.exists_brownianFamily`: the Brownian family of a frame.
* `IsIntegralMap.itoIntegralCLMT_eq`: the Itô integral against `B k` is `J (φ g k)`.
* `IsIntegralMap.map_cutTime_eq_sum_itoProcessCLM`: for `G` in the span of the frame,
  `J (𝟙_{(0,t]} G) = ∑ k, ∫₀ᵗ ⟪g k, G⟫ dB k`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.4.2

## Tags

Lévy characterization, orthonormal frame, stable subspace, Itô integral, representation of
martingales, Brownian motion, MSC 60J65, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.MartingaleIsometry

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.FilteredIto.CommonIntegral MathFinLib.FilteredIto.CommonProcessGeneral
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : I → ℝ≥0 → Lp ℝ 2 P} {S : I → Lp E 2 (predMeasure 𝓕 P)}
  {J : Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp ℝ 2 P}

/-! ### The predictable measure of a rectangle -/

theorem predMeasure_rect [IsProbabilityMeasure P] {s t : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) :
    predMeasure 𝓕 P (Ioc s t ×ˢ F) = ENNReal.ofReal (t - s) * P F := by
  rw [predMeasure, trim_measurableSet_eq _ (measurableSet_predictable_Ioc_prod _ t hF),
    Measure.prod_prod, timeMeasure_Ioc]

theorem predMeasure_rect_ne_top [IsProbabilityMeasure P] {s t : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) : predMeasure 𝓕 P (Ioc s t ×ˢ F) ≠ ∞ := by
  rw [predMeasure_rect hF]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P F)

/-- A property that holds on every `(0, n] × Ω` holds almost everywhere. -/
theorem ae_predMeasure_of_forall [IsProbabilityMeasure P] {p : ℝ≥0 × Ω → Prop}
    (h : ∀ n : ℕ, ∀ᵐ x ∂(trimMeasureT (μ := P) (n : ℝ≥0) 𝓕), p x) :
    ∀ᵐ x ∂(predMeasure 𝓕 P), p x := by
  have h' (n : ℕ) : ∀ᵐ x ∂(predMeasure 𝓕 P), x ∈ Ioc 0 (n : ℝ≥0) ×ˢ (univ : Set Ω) → p x := by
    have := h n
    rw [trimMeasureT_eq_restrict] at this
    exact (ae_restrict_iff'
      (measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) 0 n MeasurableSet.univ)).1 this
  filter_upwards [ae_all_iff.2 h', ae_fst_ne_zero_trim 𝓕] with x hx h0
  obtain ⟨n, hn⟩ := exists_nat_ge x.1
  exact hx n ⟨⟨pos_iff_ne_zero.2 h0, hn⟩, mem_univ _⟩

/-! ### Membership in the closed span -/

/-- **A pointwise criterion for the closed span.** If at almost every point each vector orthogonal
to all `S i` is orthogonal to `G`, then `G` is in the closed span of the `𝟙_{(s,t] × F} S i`. The
family is countable, because the proof discards one null set for each `i`. -/
theorem mem_predictableSpan [IsProbabilityMeasure P] [CompleteSpace E] [Countable I]
    {G : Lp E 2 (predMeasure 𝓕 P)}
    (h : ∀ᵐ x ∂(predMeasure 𝓕 P), ∀ e : E, (∀ i, ⟪S i x, e⟫_ℝ = 0) → ⟪G x, e⟫_ℝ = 0) :
    G ∈ predictableSpan S := by
  have hcl : IsClosed (predictableSpan S : Set (Lp E 2 (predMeasure 𝓕 P))) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (predictableSpan S) := hcl.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal (predictableSpan S), Submodule.mem_orthogonal]
  intro H hH
  rw [Submodule.mem_orthogonal] at hH
  have hzero (i : I) : ∀ᵐ x ∂(predMeasure 𝓕 P), ⟪S i x, H x⟫_ℝ = 0 := by
    have hint : Integrable (fun x ↦ ⟪S i x, H x⟫_ℝ) (predMeasure 𝓕 P) := L2.integrable_inner _ _
    refine ae_predMeasure_of_forall fun n ↦ ?_
    have hint' : Integrable (fun x ↦ ⟪S i x, H x⟫_ℝ) (trimMeasureT (μ := P) (n : ℝ≥0) 𝓕) := by
      rw [trimMeasureT_eq_restrict]
      exact hint.integrableOn
    refine hint'.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    refine setIntegral_eq_zero_of_forall_rect (n : ℝ≥0) 𝓕 (ae_fst_mem_Ioc_trimMeasureT _ 𝓕) hint'
      (fun A hA ↦ ?_) s hs
    rw [trimMeasureT_eq_restrict]
    rcases hA with ⟨F, hF, rfl⟩ | ⟨a, b, hab, F, hF, rfl⟩
    · refine setIntegral_measure_zero _ (le_antisymm ((Measure.restrict_apply_le _ _).trans ?_)
        zero_le)
      exact (trim_singleton_zero_prod_eq_zero (ItoIntegralL2.timeMeasure_singleton 0) 𝓕 hF).le
    · rw [Measure.restrict_restrict (measurableSet_predictable_Ioc_prod _ b hF), prod_inter_prod,
        Ioc_inter_Ioc, inter_univ, max_eq_left (zero_le (a := a))]
      rcases le_total a (min b n) with hle | hle
      · have := hH _ (rectVector_mem S ⟨i, a, min b n, hle, F, hF⟩)
        rwa [rectVector, cutRect, inner_indicatorLpTwoCLM] at this
      · rw [Ioc_eq_empty (not_lt.2 hle), empty_prod, setIntegral_empty]
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h, ae_all_iff.2 hzero] with x hx hxi
  rw [real_inner_comm]
  exact hx _ hxi

/-! ### Bounded predictable vectors -/

/-- A predictable vector that is bounded by one. -/
structure IsUnitBounded (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ≥0 × Ω → E) : Prop where
  stronglyMeasurable : StronglyMeasurable[𝓕.predictable] g
  norm_le : ∀ x, ‖g x‖ ≤ 1

omit [InnerProductSpace ℝ E] in
theorem IsUnitBounded.memLp_band [IsProbabilityMeasure P] {g : ℝ≥0 × Ω → E}
    (hg : IsUnitBounded 𝓕 g) (T : ℝ≥0) :
    MemLp ((Ioc 0 T ×ˢ (univ : Set Ω)).indicator g) 2 (predMeasure 𝓕 P) := by
  have hR := measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) 0 T MeasurableSet.univ
  rw [memLp_indicator_iff_restrict hR.nullMeasurableSet]
  have : IsFiniteMeasure ((predMeasure 𝓕 P).restrict (Ioc 0 T ×ˢ (univ : Set Ω))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (predMeasure_rect_ne_top (𝓕 := 𝓕) (s := 0) MeasurableSet.univ).lt_top⟩
  exact MemLp.of_bound hg.stronglyMeasurable.aestronglyMeasurable 1 (ae_of_all _ hg.norm_le)

/-- The class of `𝟙_{(0,T]} g` for a bounded predictable vector `g`. -/
def bandVector [IsProbabilityMeasure P] {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g) (T : ℝ≥0) :
    Lp E 2 (predMeasure 𝓕 P) :=
  (hg.memLp_band T).toLp _

omit [InnerProductSpace ℝ E] in
theorem coeFn_bandVector [IsProbabilityMeasure P] {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g)
    (T : ℝ≥0) :
    bandVector (P := P) hg T =ᵐ[predMeasure 𝓕 P] (Ioc 0 T ×ˢ (univ : Set Ω)).indicator g :=
  (hg.memLp_band T).coeFn_toLp

theorem cutTime_bandVector [IsProbabilityMeasure P] {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g)
    {t T : ℝ≥0} (ht : t ≤ T) :
    cutTime 0 t (bandVector (P := P) hg T) = bandVector hg t := by
  refine (indicatorLpTwoCLM_eq_iff _).2 ?_
  filter_upwards [coeFn_bandVector (P := P) hg T, coeFn_bandVector (P := P) hg t] with x h1 h2
  rw [h2]
  by_cases hx : x ∈ Ioc 0 t ×ˢ (univ : Set Ω)
  · have hx' : x ∈ Ioc 0 T ×ˢ (univ : Set Ω) := ⟨⟨hx.1.1, hx.1.2.trans ht⟩, hx.2⟩
    rw [indicator_of_mem hx, indicator_of_mem hx, h1, indicator_of_mem hx']
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- The increment of the class of `𝟙_{(0,t]} g`. -/
theorem bandVector_sub [IsProbabilityMeasure P] {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g)
    {s t : ℝ≥0} (hst : s ≤ t) :
    bandVector (P := P) hg t - bandVector hg s = cutTime s t (bandVector hg t) := by
  have h := IsIntegralMap.cutTime_add hst (bandVector (P := P) hg t)
  rw [cutTime_bandVector hg le_rfl, cutTime_bandVector hg hst] at h
  rw [sub_eq_iff_eq_add', ← h]

/-! ### Products of martingales -/

/-- The product of the increments of two martingales has the mean of the increment of the
product. -/
theorem IsL2Martingale.inner_increment {b b' : ℝ≥0 → Lp ℝ 2 P} (hb : IsL2Martingale 𝓕 b)
    (hb' : IsL2Martingale 𝓕 b') {N N' : ℝ≥0 → Ω → ℝ} (hN : ∀ t, N t =ᵐ[P] b t)
    (hN' : ∀ t, N' t =ᵐ[P] b' t) {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) :
    ⟪cutEvent hF (b t - b s), b' t - b' s⟫_ℝ
      = (∫ ω in F, N t ω * N' t ω ∂P) - ∫ ω in F, N s ω * N' s ω ∂P := by
  have h1 : ⟪cutEvent hF (b s), b' t - b' s⟫_ℝ = 0 :=
    hb'.orthogonal s t hst _ (aestronglyMeasurable_indicatorLpTwoCLM _ hF (hb.adapted s))
  have h2 : ⟪cutEvent hF (b t - b s), b' s⟫_ℝ = 0 := by
    rw [inner_indicatorLpTwoCLM_comm, real_inner_comm]
    exact hb.orthogonal s t hst _ (aestronglyMeasurable_indicatorLpTwoCLM _ hF (hb'.adapted s))
  have h3 (u : ℝ≥0) : ⟪cutEvent hF (b u), b' u⟫_ℝ = ∫ ω in F, N u ω * N' u ω ∂P := by
    rw [inner_indicatorLpTwoCLM]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hN u, hN' u] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← h3, ← h3]
  have h4 : ⟪cutEvent hF (b t - b s), b' t - b' s⟫_ℝ
      = ⟪cutEvent hF (b t), b' t⟫_ℝ - ⟪cutEvent hF (b s), b' s⟫_ℝ
        - ⟪cutEvent hF (b s), b' t - b' s⟫_ℝ - ⟪cutEvent hF (b t - b s), b' s⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h4, h1, h2, sub_zero, sub_zero]

/-- The product of two square integrable martingales minus an adapted process with the same
increments in mean is a martingale. -/
theorem IsL2Martingale.martingale_mul_sub [IsProbabilityMeasure P] {b b' : ℝ≥0 → Lp ℝ 2 P}
    (hb : IsL2Martingale 𝓕 b) (hb' : IsL2Martingale 𝓕 b') {N N' A : ℝ≥0 → Ω → ℝ}
    (hNa : StronglyAdapted 𝓕 N) (hNa' : StronglyAdapted 𝓕 N') (hN : ∀ t, N t =ᵐ[P] b t)
    (hN' : ∀ t, N' t =ᵐ[P] b' t) (hA : StronglyAdapted 𝓕 A) (hAi : ∀ t, Integrable (A t) P)
    (h : ∀ s t, s ≤ t → ∀ F (hF : MeasurableSet[𝓕 s] F),
      ⟪cutEvent hF (b t - b s), b' t - b' s⟫_ℝ = ∫ ω in F, (A t ω - A s ω) ∂P) :
    Martingale (fun t ω ↦ N t ω * N' t ω - A t ω) 𝓕 P := by
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ N t ω * N' t ω) P :=
    MemLp.integrable_mul ((Lp.memLp (b t)).ae_eq (hN t).symm)
      ((Lp.memLp (b' t)).ae_eq (hN' t).symm)
  refine martingale_iff_setIntegral_eq.2 ⟨fun t ↦ ((hNa t).mul (hNa' t)).sub (hA t),
    fun t ↦ (hint t).sub (hAi t), fun s t hst F hF ↦ ?_⟩
  have h1 := hb.inner_increment hb' hN hN' hst hF
  rw [h s t hst F hF, integral_sub (hAi t).integrableOn (hAi s).integrableOn] at h1
  rw [integral_sub (hint s).integrableOn (hAi s).integrableOn,
    integral_sub (hint t).integrableOn (hAi t).integrableOn]
  linarith

/-! ### The Brownian family of a frame -/

/-- A predictable orthonormal family of vectors: `⟪g k x, g l x⟫ = δ_kl` at every point `x`. -/
structure IsPredictableFrame {κ : Type*} (𝓕 : Filtration ℝ≥0 mΩ) (g : κ → ℝ≥0 × Ω → E) : Prop where
  stronglyMeasurable : ∀ k, StronglyMeasurable[𝓕.predictable] (g k)
  norm_eq : ∀ k x, ‖g k x‖ = 1
  inner_eq : ∀ k l, k ≠ l → ∀ x, ⟪g k x, g l x⟫_ℝ = 0

theorem IsPredictableFrame.isUnitBounded {κ : Type*} {g : κ → ℝ≥0 × Ω → E}
    (hg : IsPredictableFrame 𝓕 g) (k : κ) : IsUnitBounded 𝓕 (g k) :=
  ⟨hg.stronglyMeasurable k, fun x ↦ (hg.norm_eq k x).le⟩

namespace IsIntegralMap

variable [IsProbabilityMeasure P] (hJ : IsIntegralMap z S J) (h : HasPredictableRate 𝓕 P z S)
include hJ h

theorem isL2Martingale_band {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g)
    (hS : ∀ T, bandVector hg T ∈ predictableSpan S) :
    IsL2Martingale 𝓕 fun t ↦ J (bandVector hg t) where
  adapted t := by
    rw [← cutTime_bandVector hg le_rfl]
    exact hJ.aestronglyMeasurable_map h (hS t) t
  orthogonal s t hst W hW := by
    rw [← map_sub, bandVector_sub hg hst]
    exact hJ.inner_past_eq_zero h (hS t) t hW

omit h in
/-- The rate of two bounded predictable vectors. -/
theorem inner_band {g g' : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g) (hg' : IsUnitBounded 𝓕 g')
    (hS : ∀ T, bandVector hg T ∈ predictableSpan S)
    (hS' : ∀ T, bandVector hg' T ∈ predictableSpan S) {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) :
    ⟪cutEvent hF (J (bandVector hg t) - J (bandVector hg s)),
      J (bandVector hg' t) - J (bandVector hg' s)⟫_ℝ
      = ∫ x in Ioc s t ×ˢ F, ⟪g x, g' x⟫_ℝ ∂(predMeasure 𝓕 P) := by
  have e (g : ℝ≥0 × Ω → E) (hg : IsUnitBounded 𝓕 g) (u : ℝ≥0) (hu : u ≤ t) :
      J (bandVector hg u) = J (cutTime 0 u (bandVector hg t)) := by rw [cutTime_bandVector hg hu]
  rw [e g hg t le_rfl, e g hg s hst, e g' hg' t le_rfl, e g' hg' s hst,
    hJ.inner_increment_map (hS t) (hS' t) hst hF]
  refine (inner_indicatorLpTwoCLM (measurableSet_predictable_Ioc_prod _ t hF) _ _).trans
    (setIntegral_congr_ae (measurableSet_predictable_Ioc_prod _ t hF) ?_)
  filter_upwards [coeFn_bandVector (P := P) hg t, coeFn_bandVector (P := P) hg' t] with x h1 h2 hx
  have hx0 : x ∈ Ioc 0 t ×ˢ (univ : Set Ω) := ⟨⟨zero_le.trans_lt hx.1.1, hx.1.2⟩, mem_univ _⟩
  rw [h1, h2, indicator_of_mem hx0, indicator_of_mem hx0]

/-- **The Brownian family of a frame.** Orthonormal predictable vectors in the closed span of the
`S i` give, through `J`, a Brownian family for the same filtration. -/
theorem exists_brownianFamily (h0 : nullsAlg mΩ P ≤ 𝓕 0) {κ : Type*} {g : κ → ℝ≥0 × Ω → E}
    (hg : IsPredictableFrame 𝓕 g)
    (hS : ∀ k T, bandVector (P := P) (hg.isUnitBounded k) T ∈ predictableSpan S) :
    ∃ B : κ → ℝ≥0 → Ω → ℝ, IsBrownianFamily B 𝓕 P ∧ (∀ k ω, Continuous fun t ↦ B k t ω) ∧
      (∀ k ω, B k 0 ω = 0) ∧ ∀ k t, B k t =ᵐ[P] J (bandVector (hg.isUnitBounded k) t) := by
  have hver (k : κ) : ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 N ∧
      (∀ ω, Continuous fun t ↦ N t ω) ∧ (∀ ω, N 0 ω = 0) ∧
      ∀ t, N t =ᵐ[P] J (bandVector (hg.isUnitBounded k) t) := by
    refine CommonIto.exists_continuous_version_of_forall h0 fun n ↦ ?_
    obtain ⟨N, hN, hNc, hN0, hNe⟩ := hJ.exists_continuous_version h h0 (hS k n)
    refine ⟨N, hN, hNc, hN0, fun t ht ↦ ?_⟩
    have := hNe t
    rwa [cutTime_bandVector (hg.isUnitBounded k) ht] at this
  choose B hB hBc hB0 hBe using hver
  have hL2 (k : κ) := hJ.isL2Martingale_band h (hg.isUnitBounded k) (hS k)
  refine ⟨B, isBrownianFamily_of_localMartingale hB hBc hB0 (fun k ↦ ?_) (fun k ↦ ?_)
    fun k l hkl ↦ ?_, hBc, hB0, hBe⟩
  · exact Martingale.IsLocalMartingale
      ((hL2 k).martingale (hB k) (hBe k)) fun ω ↦ (hBc k ω).isCadlag
  · have hm := (hL2 k).martingale_mul_sub (hL2 k) (hB k) (hB k) (hBe k) (hBe k)
      (A := fun t _ ↦ (t : ℝ)) (fun t ↦ stronglyMeasurable_const) (fun t ↦ integrable_const _)
      fun s t hst F hF ↦ by
        rw [hJ.inner_band _ _ (hS k) (hS k) hst hF]
        simp only [real_inner_self_eq_norm_sq, hg.norm_eq, one_pow, setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def, predMeasure_rect hF, ENNReal.toReal_mul]
        rw [ENNReal.toReal_ofReal (sub_nonneg.2 (by exact_mod_cast hst)), mul_comm]
    simp only [← sq] at hm
    exact Martingale.IsLocalMartingale hm fun ω ↦
      (((hBc k ω).pow 2).sub NNReal.continuous_coe).isCadlag
  · have hm := (hL2 k).martingale_mul_sub (hL2 l) (hB k) (hB l) (hBe k) (hBe l)
      (A := fun _ _ ↦ 0) (fun t ↦ stronglyMeasurable_const) (fun t ↦ integrable_const _)
      fun s t hst F hF ↦ by
        rw [hJ.inner_band _ _ (hS k) (hS l) hst hF]
        simp [hg.inner_eq k l hkl]
    simp only [sub_zero] at hm
    exact Martingale.IsLocalMartingale hm fun ω ↦ ((hBc k ω).mul (hBc l ω)).isCadlag

end IsIntegralMap

/-! ### Scalar times vector -/

omit [InnerProductSpace ℝ E] in
/-- A bounded predictable vector is in `L^∞`. -/
theorem IsUnitBounded.memLp_top {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g) :
    MemLp g ∞ (predMeasure 𝓕 P) :=
  memLp_top_of_bound hg.stronglyMeasurable.aestronglyMeasurable 1 (ae_of_all _ hg.norm_le)

/-- The map `φ ↦ φ g` from scalar to vector integrands, for a predictable vector `g` bounded by
one: Hölder's multiplication `L² × L^∞ → L²`. -/
def mulVector {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g) :
    Lp ℝ 2 (predMeasure 𝓕 P) →L[ℝ] Lp E 2 (predMeasure 𝓕 P) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).holderL (predMeasure 𝓕 P) 2 ∞ 2).flip (hg.memLp_top.toLp g)

theorem coeFn_mulVector {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g)
    (φ : Lp ℝ 2 (predMeasure 𝓕 P)) :
    mulVector hg φ =ᵐ[predMeasure 𝓕 P] fun x ↦ φ x • g x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) φ
    ((hg.memLp_top (P := P)).toLp g), (hg.memLp_top (P := P)).coeFn_toLp] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

variable [IsProbabilityMeasure P]

/-- A rectangle times the vector `g`. -/
theorem mulVector_rect {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g) {T a b : ℝ≥0} (hab : a ≤ b)
    (hbT : b ≤ T) {F : Set Ω} (hF : MeasurableSet[𝓕 a] F) :
    mulVector (P := P) hg (bandExtend T 𝓕 (simpleAssemblyT (μ := P) T 𝓕 (iocSPT 𝓕 hab hbT hF)))
      = cutRect b hF (bandVector hg b) := by
  symm
  refine (indicatorLpTwoCLM_eq_iff _).2 ?_
  filter_upwards [coeFn_mulVector (P := P) hg
      (bandExtend T 𝓕 (simpleAssemblyT (μ := P) T 𝓕 (iocSPT 𝓕 hab hbT hF))),
    bandExtend_toLp_ae_eq (μ := P) T 𝓕
      (fun x hx ↦ uncurry_eq_zero_of_lt (iocSPT 𝓕 hab hbT hF) hx x.2)
      (memLp_uncurry_trimMeasureT (μ := P) T 𝓕 (iocSPT 𝓕 hab hbT hF).val),
    coeFn_bandVector (P := P) hg b] with x h1 h2 h3
  have h2' : bandExtend T 𝓕 (simpleAssemblyT (μ := P) T 𝓕 (iocSPT 𝓕 hab hbT hF)) x
      = (Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) x :=
    h2.trans (congrFun (uncurry_iocSPT_eq 𝓕 hab hbT hF) x)
  rw [h1, h2']
  by_cases hx : x ∈ Ioc a b ×ˢ F
  · have hx0 : x ∈ Ioc 0 b ×ˢ (univ : Set Ω) := ⟨⟨zero_le.trans_lt hx.1.1, hx.1.2⟩, mem_univ _⟩
    rw [indicator_of_mem hx, indicator_of_mem hx, h3, indicator_of_mem hx0, one_smul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_smul]

namespace IsIntegralMap

variable (hJ : IsIntegralMap z S J) (h : HasPredictableRate 𝓕 P z S)

/-- Scalar multiples of a vector of the closed span stay in the closed span. -/
theorem mulVector_mem {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g) (T : ℝ≥0)
    (hS : ∀ t ≤ T, bandVector (P := P) hg t ∈ predictableSpan S)
    (φ : Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕)) :
    mulVector hg (bandExtend T 𝓕 φ) ∈ predictableSpan S := by
  have hcont : Continuous fun φ : Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕) ↦
      mulVector hg (bandExtend T 𝓕 φ) := (mulVector hg).continuous.comp (bandExtend T 𝓕).continuous
  have hcl : IsClosed (predictableSpan S : Set (Lp E 2 (predMeasure 𝓕 P))) :=
    Submodule.isClosed_topologicalClosure _
  let L : Submodule ℝ (Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕)) := (predictableSpan S).comap
    ((mulVector hg).toLinearMap.comp (bandExtend T 𝓕).toLinearMap)
  have hle : Submodule.span ℝ (rectangleIndicators (μ := P) T 𝓕) ≤ L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩
    change mulVector hg (bandExtend T 𝓕 _) ∈ predictableSpan S
    rw [mulVector_rect hg hab hbT hF]
    exact cutRect_mem (hS b hbT) b hF
  have hφ : φ ∈ closure (Submodule.span ℝ (rectangleIndicators (μ := P) T 𝓕) :
      Set (Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕))) := dense_span_rectangleIndicators T 𝓕 φ
  exact closure_minimal hle (hcl.preimage hcont) hφ

include hJ

/-- **The Itô integral against `B k` is the integral map.** -/
theorem itoIntegralCLMT_eq {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g) (T : ℝ≥0)
    (hS : ∀ t ≤ T, bandVector (P := P) hg t ∈ predictableSpan S) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBe : ∀ t ≤ T, B t =ᵐ[P] J (bandVector hg t))
    (φ : Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕)) :
    itoIntegralCLMT hB T φ = J (mulVector hg (bandExtend T 𝓕 φ)) := by
  have hext : itoIntegralCLMT hB T
      = (J.comp (mulVector hg)).comp (bandExtend T 𝓕).toContinuousLinearMap := by
    refine ext_rectangleIndicators ?_
    rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩
    change _ = J (mulVector hg (bandExtend T 𝓕 _))
    rw [mulVector_rect hg hab hbT hF, hJ.map_cutRect (hS b hbT), ← bandVector_sub hg hab, map_sub,
      itoIntegralCLMT_simpleAssembly]
    symm
    refine (indicatorLpTwoCLM_eq_iff _).2 ?_
    filter_upwards [(CommonL2.memLp_itoSimple hB hB.measurable_eval
      (iocSPT 𝓕 hab hbT hF).val).coeFn_toLp, hBe a (hab.trans hbT), hBe b hbT,
      Lp.coeFn_sub (J (bandVector hg b)) (J (bandVector hg a))] with ω h1 h2 h3 h4
    refine h1.trans ?_
    rw [CommonL2.itoSimple_iocSPT]
    by_cases hω : ω ∈ F
    · rw [indicator_of_mem hω, indicator_of_mem hω, h4, Pi.sub_apply, h2, h3]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  exact congrArg (fun L ↦ L φ) hext

include h

/-- The same identification at each time of the horizon. -/
theorem itoProcessCLM_eq (h0 : nullsAlg mΩ P ≤ 𝓕 0) {g : ℝ≥0 × Ω → E} (hg : IsUnitBounded 𝓕 g)
    {T : ℝ≥0} (hS : ∀ t ≤ T, bandVector (P := P) hg t ∈ predictableSpan S) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBe : ∀ t ≤ T, B t =ᵐ[P] J (bandVector hg t)) {t : ℝ≥0}
    (ht : t ≤ T) (φ : Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕)) :
    itoProcessCLM hB T t φ = J (cutTime 0 t (mulVector hg (bandExtend T 𝓕 φ))) := by
  set G := mulVector (P := P) hg (bandExtend T 𝓕 φ) with hG
  have hGS : G ∈ predictableSpan S := mulVector_mem hg T hS φ
  obtain ⟨N, hN, -, -, hNe⟩ := hJ.exists_continuous_version h h0 hGS
  have hmart : Martingale N 𝓕 P := (hJ.isL2Martingale h hGS).martingale hN hNe
  -- the band of `G` is `(0, T]`, so the terminal values agree
  have hGT : cutTime 0 T G = G := by
    refine indicatorLpTwoCLM_of_ae_eq_zero _ ?_
    filter_upwards [coeFn_mulVector (P := P) hg (bandExtend T 𝓕 φ), bandExtend_coeFn T 𝓕 φ]
      with x h1 h2 hx
    rw [hG, h1, h2, indicator_of_notMem hx, zero_smul]
  have hterm : (itoProcessCLM hB T T φ : Ω → ℝ) =ᵐ[P] N T := by
    rw [itoProcessCLM_terminal_eq, hJ.itoIntegralCLMT_eq hg T hS hB hBe, ← hG]
    have := hNe T
    rw [hGT] at this
    exact this.symm
  refine Lp.ext ?_
  exact ((itoIntegralProcessGen_isMartingale hB T φ ht).symm.trans
    ((condExp_congr_ae hterm).trans (hmart.condExp_ae_eq ht))).trans (hNe t)

/-- **The representation at the level of `L²`.** If the vector `G` of the closed span lies in the
span of the frame at almost every point, then `J (𝟙_{(0,t]} G)` is the sum of the Itô integrals of
`⟪g k, G⟫` against `B k`. -/
theorem map_cutTime_eq_sum_itoProcessCLM (h0 : nullsAlg mΩ P ≤ 𝓕 0) {κ : Type*} [Fintype κ]
    {g : κ → ℝ≥0 × Ω → E} (hg : ∀ k, IsUnitBounded 𝓕 (g k)) {T : ℝ≥0}
    (hS : ∀ k, ∀ t ≤ T, bandVector (P := P) (hg k) t ∈ predictableSpan S) {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsFilteredPreBrownian (B k) 𝓕 P)
    (hBe : ∀ k, ∀ t ≤ T, B k t =ᵐ[P] J (bandVector (hg k) t)) {G : Lp E 2 (predMeasure 𝓕 P)}
    (hGg : ∀ᵐ x ∂(predMeasure 𝓕 P), G x = ∑ k, ⟪g k x, G x⟫_ℝ • g k x) {t : ℝ≥0}
    (ht : t ≤ T) {φ : κ → Lp ℝ 2 (trimMeasureT (μ := P) T 𝓕)}
    (hφ : ∀ k, φ k =ᵐ[trimMeasureT (μ := P) T 𝓕] fun x ↦ ⟪g k x, G x⟫_ℝ) :
    J (cutTime 0 t G) = ∑ k, itoProcessCLM (hB k) T t (φ k) := by
  have hsum : cutTime 0 t G = ∑ k, cutTime 0 t (mulVector (hg k) (bandExtend T 𝓕 (φ k))) := by
    rw [← map_sum]
    refine (indicatorLpTwoCLM_eq_iff _).2 ?_
    have hall : ∀ᵐ x ∂(predMeasure 𝓕 P), ∀ k, mulVector (hg k) (bandExtend T 𝓕 (φ k)) x
        = (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (fun x ↦ ⟪g k x, G x⟫_ℝ) x • g k x := by
      refine ae_all_iff.2 fun k ↦ ?_
      filter_upwards [coeFn_mulVector (P := P) (hg k) (bandExtend T 𝓕 (φ k)),
        bandExtend_coeFn T 𝓕 (φ k), indicator_band_ae_eq T 𝓕 (hφ k)] with x h1 h2 h3
      rw [h1, h2, h3]
    filter_upwards [coeFn_indicatorLpTwoCLM
        (measurableSet_predictable_Ioc_prod _ t MeasurableSet.univ)
        (∑ k, mulVector (hg k) (bandExtend T 𝓕 (φ k))), hall, hGg,
      Lp.coeFn_finsetSum Finset.univ fun k ↦ mulVector (P := P) (hg k) (bandExtend T 𝓕 (φ k))]
      with x h1 h2 h3 h4
    refine h1.trans ?_
    by_cases hx : x ∈ Ioc 0 t ×ˢ (univ : Set Ω)
    · have hx' : x ∈ Ioc 0 T ×ˢ (univ : Set Ω) := ⟨⟨hx.1.1, hx.1.2.trans ht⟩, hx.2⟩
      rw [indicator_of_mem hx, indicator_of_mem hx, h4, Finset.sum_apply]
      conv_rhs => rw [h3]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [h2 k, indicator_of_mem hx']
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (hJ.itoProcessCLM_eq h h0 (hg k) (hS k) (hB k) (hBe k) ht
    (φ k)).symm

end IsIntegralMap

end MathFinLib.FilteredIto.MartingaleIsometry
