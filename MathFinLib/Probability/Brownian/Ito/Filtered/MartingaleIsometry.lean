/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.LpIndicator
public import MathFinLib.Probability.Analysis.LpMulIsometry
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableKernel
public import MathFinLib.Probability.Dependence.IndepLimit
public import MathFinLib.Probability.Martingales.ContinuousMartingaleIntegral
import MathFinLib.Probability.Analysis.ExtendOfNormIsometry
import MathFinLib.Probability.Brownian.Ito.Filtered.SimpleIntegralL2
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
import MathFinLib.Probability.Martingales.ContinuousMartingaleLimit
import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# The isometry of a family of square integrable martingales

Let `z i` be continuous square integrable martingales, and `S i` predictable square integrable
vectors with `E[𝟙_F (z i t - z i s) (z j t - z j s)] = ∫_{(s,t] × F} ⟪S i, S j⟫` for `F ∈ 𝓕 s`: the
bracket of `z i` and `z j` has the rate `⟪S i, S j⟫`. Then `𝟙_{(s,t] × F} S i ↦ 𝟙_F (z i t - z i s)`
is an isometry `J`, because the two families have the same Gram matrix. It extends to the closed
span `predictableSpan S`. For each `G` in this space `t ↦ J (𝟙_{(0,t]} G)` is a martingale with
continuous paths, if the filtration contains the measurable null sets: this holds for the
generators, for their linear combinations, and in the limit by Doob's inequality.

No integral against a martingale is used: the map `J` replaces it. The integral of
`Martingales/ContinuousMartingaleIntegral.lean` is for one martingale, and its bracket need not have
a rate; here the martingales are many, and the integrands are vectors. Where both are defined they
agree (`IsIntegralMap.map_eq_integralCLM`): for a real rate `S i`, `J` sends `H S i` to the integral
of `H` against `z i`.

## Main definitions

* `predMeasure 𝓕 P`: time times probability, on the predictable σ-algebra.
* `IsL2Martingale 𝓕 b`: the classes `b t` of a square integrable martingale.
* `HasPredictableRate 𝓕 P z S`: a family `z` of martingales with rates `⟪S i, S j⟫`.
* `predictableSpan S`: the closed span of the vectors `𝟙_{(s,t] × F} S i`.
* `IsIntegralMap z S J`: `J` is the isometry above.

## Main results

* `isL2Martingale_of_martingale`, `IsL2Martingale.martingale`: square integrable martingales and
  their classes.
* `HasPredictableRate.exists_isIntegralMap`: the isometry `J` exists, because the Gram matrices are
  equal (`exists_isometry_of_gram`).
* `IsIntegralMap.inner_increment_map`: the martingales `t ↦ J (𝟙_{(0,t]} G)` and
  `t ↦ J (𝟙_{(0,t]} G')` have the bracket rate `⟪G, G'⟫`.
* `IsIntegralMap.isL2Martingale`: `t ↦ J (𝟙_{(0,t]} G)` is a square integrable martingale.
* `IsIntegralMap.exists_continuous_version`: the continuous version of `t ↦ J (𝟙_{(0,t]} G)`.
* `HasPredictableRate.doleans_eq_sqWeight`: the Doléans measure of a bracket with a rate has the
  square of the rate as its density.
* `IsIntegralMap.map_eq_integralCLM`: for one martingale `J` is the stochastic integral
  `IsBracket.integralCLM`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2 (the isometry of the stochastic integral)

## Tags

martingale, quadratic covariation, Itô isometry, stable subspace, predictable, Gram matrix,
Doob's inequality, MSC 60G44, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.MartingaleIsometry

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.LpMulIsometry (sqWeight sqWeight_congr_ae mulLI coeFn_mulLI sqDensity_ne_zero
  measurable_sqDensity)
open MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time times probability, on the predictable σ-algebra. -/
abbrev predMeasure (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
  (timeMeasure.prod P).trim 𝓕.predictable_le_prod

/-- The restriction of a predictable vector to `(s, t] × F`, for `F ∈ 𝓕 s`. -/
def cutRect {s : ℝ≥0} (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp E 2 (predMeasure 𝓕 P) :=
  indicatorLpTwoCLM (measurableSet_predictable_Ioc_prod _ t hF)

/-- The restriction of a predictable vector to the times `(s, t]`. -/
abbrev cutTime (s t : ℝ≥0) : Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp E 2 (predMeasure 𝓕 P) :=
  cutRect (s := s) t MeasurableSet.univ

/-- Restriction of a random variable to an event known at `s`. -/
abbrev cutEvent {s : ℝ≥0} {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  indicatorLpTwoCLM (𝓕.le s F hF)

theorem cutEvent_univ {s : ℝ≥0} (W : Lp ℝ 2 P) :
    cutEvent (𝓕 := 𝓕) (s := s) MeasurableSet.univ W = W :=
  indicatorLpTwoCLM_of_ae_eq_zero _ (ae_of_all _ fun ω hω ↦ absurd (mem_univ ω) hω)

theorem cutRect_congr {s t s' t' : ℝ≥0} {F F' : Set Ω} (hF : MeasurableSet[𝓕 s] F)
    (hF' : MeasurableSet[𝓕 s'] F') (h : Ioc s t ×ˢ F = Ioc s' t' ×ˢ F')
    (G : Lp E 2 (predMeasure 𝓕 P)) : cutRect t hF G = cutRect t' hF' G :=
  indicatorLpTwoCLM_congr _ _ h G

/-- Two restrictions to rectangles compose to the restriction to a rectangle. The end of its time
interval is never before the start. -/
theorem cutRect_cutRect {s t u v : ℝ≥0} {F F' : Set Ω} (hF : MeasurableSet[𝓕 s] F)
    (hF' : MeasurableSet[𝓕 u] F') (G : Lp E 2 (predMeasure 𝓕 P)) :
    cutRect t hF (cutRect v hF' G) = cutRect (max (max s u) (min t v))
      ((𝓕.mono (le_max_left s u) _ hF).inter (𝓕.mono (le_max_right s u) _ hF')) G := by
  refine (indicatorLpTwoCLM_comp _ _ G).trans (indicatorLpTwoCLM_congr _ _ ?_ G)
  rw [Set.prod_inter_prod, Ioc_inter_Ioc]
  congr 1
  ext x
  rw [mem_Ioc, mem_Ioc, le_max_iff]
  exact ⟨fun h ↦ ⟨h.1, .inr h.2⟩, fun h ↦ ⟨h.1, h.2.resolve_left (not_le.2 h.1)⟩⟩

/-! ### Square integrable martingales and their classes -/

/-- The classes in `L²` of a square integrable martingale: `b t` is known at `t`, and its increments
are orthogonal to the past. -/
structure IsL2Martingale (𝓕 : Filtration ℝ≥0 mΩ) (b : ℝ≥0 → Lp ℝ 2 P) : Prop where
  adapted : ∀ t, AEStronglyMeasurable[𝓕 t] (b t) P
  orthogonal : ∀ s t, s ≤ t → ∀ W : Lp ℝ 2 P, AEStronglyMeasurable[𝓕 s] W P →
    ⟪W, b t - b s⟫_ℝ = 0

/-- The classes of a square integrable martingale. -/
theorem isL2Martingale_of_martingale [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) {b : ℝ≥0 → Lp ℝ 2 P} (hb : ∀ t, N t =ᵐ[P] b t) :
    IsL2Martingale 𝓕 b where
  adapted t := (hN.stronglyAdapted t).aestronglyMeasurable.congr (hb t)
  orthogonal s t hst W hW := by
    have hsub : (b t - b s : Lp ℝ 2 P) =ᵐ[P] N t - N s := by
      filter_upwards [Lp.coeFn_sub (b t) (b s), hb s, hb t] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
    have hint : Integrable (fun ω ↦ hW.mk W ω * (N t - N s) ω) P := by
      refine (MemLp.integrable_mul (Lp.memLp W) (Lp.memLp (b t - b s))).congr ?_
      filter_upwards [hW.ae_eq_mk, hsub] with ω h1 h2
      rw [Pi.mul_apply, h1, h2]
    have hzero : P[N t - N s | 𝓕 s] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub (hN.integrable t) (hN.integrable s) (𝓕 s),
        hN.condExp_ae_eq hst, hN.condExp_ae_eq (le_refl s)] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]
    have hpull := condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable_mk hint
      ((hN.integrable t).sub (hN.integrable s))
    calc ⟪W, b t - b s⟫_ℝ = ∫ ω, hW.mk W ω * (N t - N s) ω ∂P := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hW.ae_eq_mk, hsub] with ω h1 h2
          rw [RCLike.inner_apply, conj_trivial, mul_comm, ← h1, h2]
      _ = ∫ ω, P[fun ω ↦ hW.mk W ω * (N t - N s) ω | 𝓕 s] ω ∂P := (integral_condExp (𝓕.le s)).symm
      _ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hpull, hzero] with ω h1 h2
          exact h1.trans (by rw [Pi.mul_apply, h2, Pi.zero_apply, mul_zero])

/-- Conversely, an adapted version of such a family of classes is a martingale. -/
theorem IsL2Martingale.martingale [IsProbabilityMeasure P] {z : ℝ≥0 → Lp ℝ 2 P}
    (hz : IsL2Martingale 𝓕 z) {N : ℝ≥0 → Ω → ℝ} (hN : StronglyAdapted 𝓕 N)
    (hNz : ∀ t, N t =ᵐ[P] z t) : Martingale N 𝓕 P := by
  have hint (t : ℝ≥0) : Integrable (z t) P := (Lp.memLp (z t)).integrable one_le_two
  refine martingale_iff_setIntegral_eq.2 ⟨hN, fun t ↦ (hint t).congr (hNz t).symm,
    fun s t hst F hF ↦ ?_⟩
  have h := hz.orthogonal s t hst (indicatorConstLp 2 (𝓕.le s F hF) (measure_ne_top P F) (1 : ℝ))
    (AEStronglyMeasurable.congr
      ((stronglyMeasurable_const.indicator hF : StronglyMeasurable[𝓕 s]
        (F.indicator fun _ ↦ (1 : ℝ))).aestronglyMeasurable) indicatorConstLp_coeFn.symm)
  rw [L2.inner_indicatorConstLp_one, setIntegral_congr_ae (𝓕.le s F hF)
      ((Lp.coeFn_sub (z t) (z s)).mono fun ω hω _ ↦ hω)] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at h
  rw [integral_congr_ae (ae_restrict_of_ae (hNz s)), integral_congr_ae (ae_restrict_of_ae (hNz t))]
  linarith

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

/-! ### Families of martingales with a predictable rate -/

/-- Square integrable martingales `z i`, given by their classes in `L²`, with a continuous version,
whose brackets have the rates `⟪S i, S j⟫`. -/
structure HasPredictableRate (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (z : I → ℝ≥0 → Lp ℝ 2 P)
    (S : I → Lp E 2 (predMeasure 𝓕 P)) : Prop where
  isL2Martingale : ∀ i, IsL2Martingale 𝓕 (z i)
  rate : ∀ i j s t, s ≤ t → ∀ F (hF : MeasurableSet[𝓕 s] F),
    ⟪cutEvent hF (z i t - z i s), z j t - z j s⟫_ℝ = ⟪cutRect t hF (S i), S j⟫_ℝ
  continuous : ∀ i, ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 N ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
    ∀ t, N t =ᵐ[P] z i t

/-- The index of a generator: a member of the family, an interval of time and an event known at its
start. -/
structure RectIndex (𝓕 : Filtration ℝ≥0 mΩ) (I : Type*) where
  /-- the member of the family -/
  i : I
  /-- the start of the interval -/
  s : ℝ≥0
  /-- the end of the interval -/
  t : ℝ≥0
  le : s ≤ t
  /-- the event -/
  F : Set Ω
  meas : MeasurableSet[𝓕 s] F

/-- The generators `𝟙_{(s,t] × F} S i`. -/
def rectVector (S : I → Lp E 2 (predMeasure 𝓕 P)) (r : RectIndex 𝓕 I) :
    Lp E 2 (predMeasure 𝓕 P) :=
  cutRect r.t r.meas (S r.i)

/-- The weighted increments `𝟙_F (z i t - z i s)`. -/
def rectIncrement (z : I → ℝ≥0 → Lp ℝ 2 P) (r : RectIndex 𝓕 I) : Lp ℝ 2 P :=
  cutEvent r.meas (z r.i r.t - z r.i r.s)

/-- The closed span of the vectors `𝟙_{(s,t] × F} S i`. -/
def predictableSpan (S : I → Lp E 2 (predMeasure 𝓕 P)) : Submodule ℝ (Lp E 2 (predMeasure 𝓕 P)) :=
  (Submodule.span ℝ (range (rectVector S))).topologicalClosure

theorem predictableSpan_le {S : I → Lp E 2 (predMeasure 𝓕 P)}
    {L : Submodule ℝ (Lp E 2 (predMeasure 𝓕 P))}
    (hL : IsClosed (L : Set (Lp E 2 (predMeasure 𝓕 P)))) (h : ∀ r, rectVector S r ∈ L) :
    predictableSpan S ≤ L :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (range_subset_iff.2 h)) hL

theorem rectVector_mem (S : I → Lp E 2 (predMeasure 𝓕 P)) (r : RectIndex 𝓕 I) :
    rectVector S r ∈ predictableSpan S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self r))

/-- The restriction of a generator to a rectangle is a generator. -/
def RectIndex.cut (r : RectIndex 𝓕 I) {s : ℝ≥0} (t : ℝ≥0) {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) : RectIndex 𝓕 I where
  i := r.i
  s := max s r.s
  t := max (max s r.s) (min t r.t)
  le := le_max_left _ _
  F := F ∩ r.F
  meas := (𝓕.mono (le_max_left s r.s) _ hF).inter (𝓕.mono (le_max_right s r.s) _ r.meas)

theorem cutRect_rectVector (S : I → Lp E 2 (predMeasure 𝓕 P)) (r : RectIndex 𝓕 I) {s : ℝ≥0}
    (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    cutRect t hF (rectVector S r) = rectVector S (r.cut t hF) :=
  cutRect_cutRect hF r.meas (S r.i)

theorem cutRect_mem {S : I → Lp E 2 (predMeasure 𝓕 P)} {G : Lp E 2 (predMeasure 𝓕 P)}
    (hG : G ∈ predictableSpan S) {s : ℝ≥0} (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    cutRect t hF G ∈ predictableSpan S :=
  predictableSpan_le (L := (predictableSpan S).comap (cutRect t hF).toLinearMap)
    ((Submodule.isClosed_topologicalClosure _).preimage (cutRect t hF).continuous)
    (fun r ↦ by
      rw [Submodule.mem_comap]
      exact (cutRect_rectVector S r t hF).symm ▸ rectVector_mem S _) hG

/-! ### Equal Gram matrices -/

section Gram

variable {z : I → ℝ≥0 → Lp ℝ 2 P} {S : I → Lp E 2 (predMeasure 𝓕 P)}

theorem HasPredictableRate.adapted_sub (h : HasPredictableRate 𝓕 P z S) (i : I) {s t u : ℝ≥0}
    (hs : s ≤ u) (ht : t ≤ u) : AEStronglyMeasurable[𝓕 u] (z i t - z i s) P :=
  ((((h.isL2Martingale i).adapted t).mono (𝓕.mono ht)).sub
    (((h.isL2Martingale i).adapted s).mono (𝓕.mono hs))).congr (Lp.coeFn_sub _ _).symm

/-- The weighted increments have the Gram matrix of the generators. -/
theorem HasPredictableRate.inner_rectVector (h : HasPredictableRate 𝓕 P z S)
    (r r' : RectIndex 𝓕 I) :
    ⟪rectVector S r, rectVector S r'⟫_ℝ = ⟪rectIncrement z r, rectIncrement z r'⟫_ℝ := by
  wlog hs : r.s ≤ r'.s generalizing r r'
  · rw [real_inner_comm, this r' r (le_of_not_ge hs), real_inner_comm]
  obtain ⟨i, s, t, hst, F, hF⟩ := r
  obtain ⟨j, s', t', hst', F', hF'⟩ := r'
  simp only [rectVector, rectIncrement] at hs ⊢
  have hFF : MeasurableSet[𝓕 s'] (F' ∩ F) := hF'.inter (𝓕.mono hs _ hF)
  -- both sides with the restrictions on the left
  rw [show ⟪cutRect t hF (S i), cutRect t' hF' (S j)⟫_ℝ
      = ⟪cutRect t' hF' (cutRect t hF (S i)), S j⟫_ℝ from (inner_indicatorLpTwoCLM_comm _ _ _).symm,
    show ⟪cutEvent hF (z i t - z i s), cutEvent hF' (z j t' - z j s')⟫_ℝ
      = ⟪cutEvent hFF (z i t - z i s), z j t' - z j s'⟫_ℝ by
      rw [← inner_indicatorLpTwoCLM_comm, indicatorLpTwoCLM_comp], cutRect_cutRect]
  rcases le_or_gt t s' with hts | hts
  · -- the time intervals do not meet
    rw [(h.isL2Martingale j).orthogonal s' t' hst' _
      (aestronglyMeasurable_indicatorLpTwoCLM _ hFF (h.adapted_sub i hs hts))]
    have : Ioc (max s' s) (max (max s' s) (min t' t)) ×ˢ (F' ∩ F) = (∅ : Set (ℝ≥0 × Ω)) := by
      rw [max_eq_left hs, max_eq_left ((min_le_right _ _).trans hts), Ioc_self, empty_prod]
    refine (inner_indicatorLpTwoCLM _ _ _).trans ?_
    rw [this, setIntegral_empty]
  · set m := min t' t with hm
    have hm1 : s' ≤ m := le_min hst' hts.le
    have hmt : m ≤ t := min_le_right _ _
    have hmt' : m ≤ t' := min_le_left _ _
    have hsplit : z i t - z i s = (z i s' - z i s) + (z i m - z i s') + (z i t - z i m) := by abel
    have hsplit' : z j t' - z j s' = (z j m - z j s') + (z j t' - z j m) := by abel
    have h1 : ⟪cutEvent hFF (z i s' - z i s), z j t' - z j s'⟫_ℝ = 0 :=
      (h.isL2Martingale j).orthogonal s' t' hst' _
        (aestronglyMeasurable_indicatorLpTwoCLM _ hFF (h.adapted_sub i hs le_rfl))
    have h2 : ⟪cutEvent hFF (z i m - z i s'), z j t' - z j m⟫_ℝ = 0 :=
      (h.isL2Martingale j).orthogonal m t' hmt' _
        (aestronglyMeasurable_indicatorLpTwoCLM _ (𝓕.mono hm1 _ hFF) (h.adapted_sub i hm1 le_rfl))
    have h3 : ⟪cutEvent hFF (z i t - z i m), z j m - z j s'⟫_ℝ = 0 := by
      rw [inner_indicatorLpTwoCLM_comm, real_inner_comm]
      exact (h.isL2Martingale i).orthogonal m t hmt _
        (aestronglyMeasurable_indicatorLpTwoCLM _ (𝓕.mono hm1 _ hFF) (h.adapted_sub j hm1 le_rfl))
    have h4 : ⟪cutEvent hFF (z i t - z i m), z j t' - z j m⟫_ℝ = 0 := by
      rcases le_total t' t with ht | ht
      · rw [show m = t' from min_eq_left ht, sub_self (z j t'), inner_zero_right]
      · rw [show m = t from min_eq_right ht, sub_self (z i t), map_zero, inner_zero_left]
    have key : ⟪cutEvent hFF (z i t - z i s), z j t' - z j s'⟫_ℝ
        = ⟪cutEvent hFF (z i m - z i s'), z j m - z j s'⟫_ℝ := by
      rw [hsplit, map_add, map_add, inner_add_left, inner_add_left, h1, hsplit', inner_add_right,
        inner_add_right, h2, h3, h4]
      ring
    rw [key, h.rate i j s' m hm1 _ hFF]
    congr 1
    refine cutRect_congr _ _ ?_ _
    rw [max_eq_left hs, max_eq_right hm1]

end Gram

/-! ### The integral map -/

/-- `J` sends `𝟙_{(s,t] × F} S i` to `𝟙_F (z i t - z i s)` and is an isometry on the closed span of
these vectors. -/
structure IsIntegralMap (z : I → ℝ≥0 → Lp ℝ 2 P) (S : I → Lp E 2 (predMeasure 𝓕 P))
    (J : Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp ℝ 2 P) : Prop where
  map_rect : ∀ r : RectIndex 𝓕 I, J (rectVector S r) = rectIncrement z r
  inner_map : ∀ G ∈ predictableSpan S, ∀ G' ∈ predictableSpan S, ⟪J G, J G'⟫_ℝ = ⟪G, G'⟫_ℝ

variable {z : I → ℝ≥0 → Lp ℝ 2 P} {S : I → Lp E 2 (predMeasure 𝓕 P)}

theorem HasPredictableRate.exists_isIntegralMap [CompleteSpace E]
    (h : HasPredictableRate 𝓕 P z S) :
    ∃ J : Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp ℝ 2 P, IsIntegralMap z S J := by
  obtain ⟨J, h1, h2⟩ := exists_isometry_of_gram h.inner_rectVector
  exact ⟨J, h1, h2⟩

namespace IsIntegralMap

variable {J : Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp ℝ 2 P} (hJ : IsIntegralMap z S J)
  {G G' : Lp E 2 (predMeasure 𝓕 P)}
include hJ

/-- An event known at the start of the interval passes through `J`. -/
theorem map_cutRect (hG : G ∈ predictableSpan S) {s : ℝ≥0} (t : ℝ≥0) {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) : J (cutRect t hF G) = cutEvent hF (J (cutTime s t G)) := by
  refine sub_eq_zero.1 (predictableSpan_le
    (L := (J.comp (cutRect t hF) - (cutEvent hF).comp (J.comp (cutTime s t))).ker)
    (ContinuousLinearMap.isClosed_ker _) (fun r ↦ ?_) hG)
  change J (cutRect t hF (rectVector S r)) - cutEvent hF (J (cutTime s t (rectVector S r))) = 0
  rw [cutRect_rectVector, cutRect_rectVector, hJ.map_rect, hJ.map_rect, sub_eq_zero]
  exact ((indicatorLpTwoCLM_comp _ _ _).trans
    (indicatorLpTwoCLM_congr _ _ (by simp [RectIndex.cut]) _)).symm

/-- The increments of `J` are orthogonal to the past. -/
theorem inner_past_eq_zero (h : HasPredictableRate 𝓕 P z S) (hG : G ∈ predictableSpan S)
    {s : ℝ≥0} (t : ℝ≥0) {W : Lp ℝ 2 P} (hW : AEStronglyMeasurable[𝓕 s] W P) :
    ⟪W, J (cutTime s t G)⟫_ℝ = 0 := by
  refine predictableSpan_le (L := ((innerSL ℝ W).comp (J.comp (cutTime s t))).ker)
    (ContinuousLinearMap.isClosed_ker _) (fun r ↦ ?_) hG
  change ⟪W, J (cutTime s t (rectVector S r))⟫_ℝ = 0
  rw [cutRect_rectVector, hJ.map_rect, rectIncrement, ← inner_indicatorLpTwoCLM_comm]
  exact (h.isL2Martingale _).orthogonal _ _ (RectIndex.le _) _
    (aestronglyMeasurable_indicatorLpTwoCLM _ (RectIndex.meas _)
      (hW.mono (𝓕.mono (le_max_left s r.s))))

/-- `J` of a vector carried by `(0, t]` is known at `t`. -/
theorem aestronglyMeasurable_map (h : HasPredictableRate 𝓕 P z S) (hG : G ∈ predictableSpan S)
    (t : ℝ≥0) : AEStronglyMeasurable[𝓕 t] (J (cutTime 0 t G)) P := by
  refine predictableSpan_le (L := (lpMeas ℝ ℝ (𝓕 t) 2 P).comap (J.comp (cutTime 0 t)).toLinearMap)
    ((isClosed_aestronglyMeasurable (𝓕.le t)).preimage (J.comp (cutTime 0 t)).continuous)
    (fun r ↦ ?_) hG
  change AEStronglyMeasurable[𝓕 t] (J (cutTime 0 t (rectVector S r))) P
  rw [cutRect_rectVector, hJ.map_rect, rectIncrement]
  simp only [RectIndex.cut]
  rcases le_total r.s t with hr | hr
  · refine aestronglyMeasurable_indicatorLpTwoCLM _ (𝓕.mono (max_le zero_le hr) _
      (RectIndex.meas (r.cut t MeasurableSet.univ))) (h.adapted_sub _ (max_le zero_le hr)
      (max_le (max_le zero_le hr) (min_le_left _ _)))
  · rw [max_eq_left (a := max 0 r.s) ((min_le_left _ _).trans (hr.trans (le_max_right _ _))),
      sub_self, map_zero]
    exact aestronglyMeasurable_zero.congr (Lp.coeFn_zero _ _ _).symm

omit hJ in
/-- The times `(0, t]` split at `s`. -/
theorem cutTime_add {s t : ℝ≥0} (hst : s ≤ t) (G : Lp E 2 (predMeasure 𝓕 P)) :
    cutTime 0 t G = cutTime 0 s G + cutTime s t G := by
  rw [cutTime, cutTime, cutTime, cutRect, cutRect, cutRect, ← indicatorLpTwoCLM_union]
  · refine indicatorLpTwoCLM_congr _ _ ?_ G
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc zero_le hst]
  · exact Set.disjoint_left.2 fun x h1 h2 ↦ absurd h2.1.1 (not_lt.2 h1.1.2)

/-- The process `t ↦ J (𝟙_{(0,t]} G)` is a square integrable martingale. -/
theorem isL2Martingale (h : HasPredictableRate 𝓕 P z S) (hG : G ∈ predictableSpan S) :
    IsL2Martingale 𝓕 fun t ↦ J (cutTime 0 t G) where
  adapted t := hJ.aestronglyMeasurable_map h hG t
  orthogonal s t hst W hW := by
    rw [cutTime_add hst, map_add, add_sub_cancel_left]
    exact hJ.inner_past_eq_zero h hG t hW

/-- The martingales `t ↦ J (𝟙_{(0,t]} G)` and `t ↦ J (𝟙_{(0,t]} G')` have the rate `⟪G, G'⟫`. -/
theorem inner_increment_map (hG : G ∈ predictableSpan S) (hG' : G' ∈ predictableSpan S)
    {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    ⟪cutEvent hF (J (cutTime 0 t G) - J (cutTime 0 s G)),
      J (cutTime 0 t G') - J (cutTime 0 s G')⟫_ℝ = ⟪cutRect t hF G, G'⟫_ℝ := by
  rw [cutTime_add hst G, cutTime_add hst G', map_add, map_add, add_sub_cancel_left,
    add_sub_cancel_left, ← hJ.map_cutRect hG, hJ.inner_map _ (cutRect_mem hG t hF) _
      (cutRect_mem hG' t _)]
  refine (inner_indicatorLpTwoCLM_comm
    (measurableSet_predictable_Ioc_prod _ t MeasurableSet.univ) _ _).symm.trans ?_
  congr 1
  change cutTime s t (cutRect t hF G) = _
  refine (cutRect_cutRect (t := t) MeasurableSet.univ hF G).trans (cutRect_congr _ _ ?_ _)
  rw [max_self, min_self, max_eq_right hst, univ_inter]

omit hJ in
/-- The vectors `G` whose martingale `t ↦ J (𝟙_{(0,t]} G)` has a version on `[0, T]` with continuous
paths from zero. -/
def versionSubmodule (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (J : Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp ℝ 2 P) (T : ℝ≥0) :
    Submodule ℝ (Lp E 2 (predMeasure 𝓕 P)) where
  carrier := {G | ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 N ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
    (∀ ω, N 0 ω = 0) ∧ ∀ t ≤ T, N t =ᵐ[P] J (cutTime 0 t G)}
  zero_mem' := ⟨fun _ _ ↦ 0, fun _ ↦ stronglyMeasurable_const, fun _ ↦ continuous_const,
    fun _ ↦ rfl, fun t _ ↦ by
      rw [map_zero, map_zero]
      exact (Lp.coeFn_zero ℝ 2 P).symm⟩
  add_mem' := by
    rintro G G' ⟨N, hN, hNc, hN0, hNe⟩ ⟨N', hN', hNc', hN0', hNe'⟩
    refine ⟨fun t ω ↦ N t ω + N' t ω, fun t ↦ (hN t).add (hN' t), fun ω ↦ (hNc ω).add (hNc' ω),
      fun ω ↦ by simp [hN0, hN0'], fun t ht ↦ ?_⟩
    rw [map_add, map_add]
    filter_upwards [hNe t ht, hNe' t ht, Lp.coeFn_add (J (cutTime 0 t G)) (J (cutTime 0 t G'))]
      with ω h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c G ⟨N, hN, hNc, hN0, hNe⟩
    refine ⟨fun t ω ↦ c * N t ω, fun t ↦ (hN t).const_mul c, fun ω ↦ (hNc ω).const_mul c,
      fun ω ↦ by simp [hN0], fun t ht ↦ ?_⟩
    rw [map_smul, map_smul]
    filter_upwards [hNe t ht, Lp.coeFn_smul c (J (cutTime 0 t G))] with ω h1 h2
    rw [h2, Pi.smul_apply, h1, smul_eq_mul]

variable (h : HasPredictableRate 𝓕 P z S)
include h

/-- The generators have continuous versions. -/
theorem rectVector_mem_versionSubmodule (T : ℝ≥0) (r : RectIndex 𝓕 I) :
    rectVector S r ∈ versionSubmodule 𝓕 P J T := by
  obtain ⟨M, hM, hMc, hMz⟩ := h.continuous r.i
  refine ⟨fun t ↦ r.F.indicator fun ω ↦ M (max r.s (min t r.t)) ω - M r.s ω, fun t ↦ ?_,
    fun ω ↦ ?_, fun ω ↦ ?_, fun t _ ↦ ?_⟩
  · rcases le_total r.s t with hr | hr
    · have h1 : StronglyMeasurable[𝓕 t] (M (max r.s (min t r.t))) :=
        (hM _).mono (𝓕.mono (max_le hr (min_le_left _ _)))
      exact (h1.sub ((hM r.s).mono (𝓕.mono hr))).indicator (𝓕.mono hr _ r.meas)
    · simp only [max_eq_left ((min_le_left t r.t).trans hr), sub_self, indicator_zero]
      exact stronglyMeasurable_const
  · by_cases hω : ω ∈ r.F
    · simp only [indicator_of_mem hω]
      have h1 : Continuous fun t ↦ M (max r.s (min t r.t)) ω :=
        (hMc ω).comp (continuous_const.max (continuous_id.min continuous_const))
      exact h1.sub continuous_const
    · simp only [indicator_of_notMem hω]
      exact continuous_const
  · simp
  · rw [cutRect_rectVector, hJ.map_rect, rectIncrement]
    obtain ⟨r', hr'⟩ : ∃ r', r' = r.cut t (F := univ) (s := 0) MeasurableSet.univ := ⟨_, rfl⟩
    have hi : r'.i = r.i := hr' ▸ rfl
    have hs : r'.s = r.s := hr' ▸ max_eq_right zero_le
    have ht : r'.t = max r.s (min t r.t) := by simp [hr', RectIndex.cut]
    have hF : r'.F = r.F := hr' ▸ univ_inter _
    beta_reduce
    rw [← hr', ← ht, ← hs, ← hF]
    rw [← hi] at hMz
    filter_upwards [coeFn_indicatorLpTwoCLM (𝓕.le _ _ r'.meas) (z r'.i r'.t - z r'.i r'.s),
      hMz r'.t, hMz r'.s, Lp.coeFn_sub (z r'.i r'.t) (z r'.i r'.s)] with ω h1 h2 h3 h4
    refine Eq.trans ?_ h1.symm
    by_cases hω : ω ∈ r'.F
    · rw [indicator_of_mem hω, indicator_of_mem hω, h4, Pi.sub_apply, h2, h3]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]

/-- **Continuous versions pass to the closed span.** -/
theorem exists_continuous_version_le [IsProbabilityMeasure P] (h0 : nullsAlg mΩ P ≤ 𝓕 0)
    {G : Lp E 2 (predMeasure 𝓕 P)} (hG : G ∈ predictableSpan S) (T : ℝ≥0) :
    G ∈ versionSubmodule 𝓕 P J T := by
  have hspan : Submodule.span ℝ (range (rectVector S)) ≤ versionSubmodule 𝓕 P J T :=
    Submodule.span_le.2 (range_subset_iff.2 (hJ.rectVector_mem_versionSubmodule h T))
  have hGn (n : ℕ) : ∃ g ∈ Submodule.span ℝ (range (rectVector S)), dist G g < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.1 hG _ (by positivity)
  choose g hg hgG using hGn
  have hgS (n : ℕ) : g n ∈ predictableSpan S := Submodule.le_topologicalClosure _ (hg n)
  choose N hN hNc hN0 hNe using fun n ↦ hspan (hg n)
  -- the versions, frozen at `T`, are martingales
  let y (n : ℕ) (t : ℝ≥0) : Lp ℝ 2 P := J (cutTime 0 (min t T) (g n))
  have hy (n : ℕ) (t : ℝ≥0) : N n (min t T) =ᵐ[P] y n t := hNe n _ (min_le_right t T)
  have hmart (n : ℕ) : Martingale (fun t ↦ N n (min t T)) 𝓕 P := by
    refine IsL2Martingale.martingale (z := y n) ⟨fun t ↦ ?_, fun s t hst W hW ↦ ?_⟩
      (fun t ↦ (hN n _).mono (𝓕.mono (min_le_left t T))) (hy n)
    · exact (hJ.aestronglyMeasurable_map h (hgS n) _).mono (𝓕.mono (min_le_left t T))
    simp only [y]
    rcases le_total s T with hs | hs
    · rw [min_eq_left hs, cutTime_add (le_min hst hs), map_add, add_sub_cancel_left]
      exact hJ.inner_past_eq_zero h (hgS n) _ hW
    · rw [min_eq_right hs, min_eq_right (hs.trans hst), sub_self, inner_zero_right]
  have hdist (n m : ℕ) (hnm : n ≤ m) : ‖y n T - y m T‖ ≤ 2 / ((n : ℝ) + 1) := by
    have h1 : ‖y n T - y m T‖ = ‖cutTime 0 (min T T) (g n - g m)‖ := by
      have hmem : cutTime 0 (min T T) (g n - g m) ∈ predictableSpan S :=
        cutRect_mem ((predictableSpan S).sub_mem (hgS n) (hgS m)) _ _
      have := hJ.inner_map _ hmem _ hmem
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at this
      rw [← this, map_sub, map_sub]
    rw [h1]
    refine (norm_indicatorLpTwoCLM_le _ _).trans ?_
    rw [← dist_eq_norm]
    refine (dist_triangle_left _ _ G).trans ?_
    have hm : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    calc dist G (g n) + dist G (g m) ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) :=
          add_le_add (hgG n).le ((hgG m).le.trans hm)
      _ = 2 / ((n : ℝ) + 1) := by ring
  have hL2 (n : ℕ) : MemLp (N n (min T T)) 2 P := (Lp.memLp (y n T)).ae_eq (hy n T).symm
  obtain ⟨X, hX, hXc, -, -, hX0, -, φ, hφ, hlim⟩ := exists_martingale_limit h0 (T := T) hmart
    (fun n ω ↦ (hNc n ω).comp (continuous_id.min continuous_const))
    (fun n t ω ↦ by rw [min_assoc, min_self]) hL2 (β := fun n ↦ (2 / ((n : ℝ) + 1)) ^ 2)
    (by
      have : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using this.pow 2)
    fun n m hnm ↦ by
      have : ∫ ω, (N n (min T T) ω - N m (min T T) ω) ^ 2 ∂P = ‖y n T - y m T‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hy n T, hy m T, Lp.coeFn_sub (y n T) (y m T)] with ω h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdist n m hnm) 2
  refine ⟨X, hX.stronglyAdapted, hXc, fun ω ↦ hX0 ω fun n ↦ ?_, fun t ht ↦ ?_⟩
  · rw [min_eq_left (zero_le (a := T)), hN0]
  -- the almost sure limit is the limit in mean square
  have hgt : Tendsto g atTop (𝓝 G) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hgG n).le
  have h1 : TendstoInMeasure P (fun n ↦ N (φ n) (min t T)) atTop (X t) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hN _ _).mono (𝓕.le _)).aestronglyMeasurable) (hlim.mono fun ω hω ↦ hω.tendsto_at t)
  have h2 : TendstoInMeasure P (fun n ↦ N (φ n) (min t T)) atTop (J (cutTime 0 t G)) := by
    have := tendstoInMeasure_of_tendsto_Lp
      (((J.comp (cutTime 0 t)).continuous.tendsto G).comp (hgt.comp hφ.tendsto_atTop))
    refine this.congr (fun n ↦ ?_) .rfl
    have := hy (φ n) t
    simp only [y, min_eq_left ht] at this
    rw [min_eq_left ht]
    exact this.symm
  exact tendstoInMeasure_ae_unique h1 h2

/-- **The continuous version** of the martingale `t ↦ J (𝟙_{(0,t]} G)`. -/
theorem exists_continuous_version [IsProbabilityMeasure P] (h0 : nullsAlg mΩ P ≤ 𝓕 0)
    {G : Lp E 2 (predMeasure 𝓕 P)} (hG : G ∈ predictableSpan S) :
    ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 N ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ ω, N 0 ω = 0) ∧ ∀ t, N t =ᵐ[P] J (cutTime 0 t G) :=
  CommonIto.exists_continuous_version_of_forall h0 fun n ↦ hJ.exists_continuous_version_le h h0 hG n

end IsIntegralMap

/-! ### The integral against one martingale -/

section OneMartingale

variable [IsProbabilityMeasure P] {z : I → ℝ≥0 → Lp ℝ 2 P} {S : I → Lp ℝ 2 (predMeasure 𝓕 P)}
  {M A : ℝ≥0 → Ω → ℝ} {i : I}

/-- **The Doléans measure of a bracket with a rate.** If a member `M` of the family has the rate
`(S i)²`, then the Doléans measure of its bracket on `(0, T]` has the density `(S i)²` for time
times probability. -/
theorem HasPredictableRate.doleans_eq_sqWeight (h : HasPredictableRate 𝓕 P z S)
    (hA : IsBracket 𝓕 P M A) (hz : ∀ t, M t =ᵐ[P] z i t) (T : ℝ≥0) :
    hA.doleans T P = sqWeight (predMeasure 𝓕 P) (cutTime 0 T (S i)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hL2 (t : ℝ≥0) : MemLp (M t) 2 P := (memLp_congr_ae (hz t)).2 (Lp.memLp _)
  have hAi (t : ℝ≥0) : Integrable (A t) P := hA.integrable (hL2 t).integrable_sq
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  let D : Set (ℝ≥0 × Ω) := Ioc 0 T ×ˢ univ
  have hD : MeasurableSet D := measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have hS : ⇑(cutTime 0 T (S i)) =ᵐ[predMeasure 𝓕 P] D.indicator (S i) :=
    coeFn_indicatorLpTwoCLM _ _
  -- both measures are carried by `(0, T] × Ω`
  have h1 : hA.doleans T P Dᶜ = 0 :=
    measure_mono_null (t := {x | x.1 ∉ Ioc 0 T}) (fun x hx h ↦ hx ⟨h, mem_univ _⟩)
      (ae_iff.1 (hA.ae_fst_mem_Ioc_doleans T))
  have h2 : sqWeight (predMeasure 𝓕 P) (cutTime 0 T (S i)) Dᶜ = 0 := by
    rw [sqWeight_congr_ae hS, sqWeight, withDensity_apply _ hD.compl]
    refine (setLIntegral_congr_fun hD.compl fun x hx ↦ ?_).trans (lintegral_zero (μ := _))
    simp [indicator_of_notMem hx]
  -- the rectangles inside
  have hrect {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω} (hF : MeasurableSet[𝓕 a] F) :
      hA.doleans T P (Ioc a b ×ˢ F)
        = sqWeight (predMeasure 𝓕 P) (cutTime 0 T (S i)) (Ioc a b ×ˢ F) := by
    have hR : MeasurableSet (Ioc a b ×ˢ F) := measurableSet_predictable_Ioc_prod a b hF
    have hF' := 𝓕.le a F hF
    have h3 : ∫ ω in F, (A b ω - A a ω) ∂P = ∫ x in Ioc a b ×ˢ F, S i x ^ 2 ∂predMeasure 𝓕 P := by
      have h4 := hA.martingale.setIntegral_eq hab hF
      rw [integral_sub (hL2 a).integrable_sq.integrableOn (hAi a).integrableOn,
        integral_sub (hL2 b).integrable_sq.integrableOn (hAi b).integrableOn] at h4
      have h5 := (h.isL2Martingale i).inner_increment (h.isL2Martingale i) hz hz hab hF
      rw [h.rate i i a b hab F hF, cutRect, inner_indicatorLpTwoCLM] at h5
      rw [integral_sub (hAi b).integrableOn (hAi a).integrableOn]
      have h6 : ∫ x in Ioc a b ×ˢ F, S i x ^ 2 ∂predMeasure 𝓕 P
          = ∫ x in Ioc a b ×ˢ F, ⟪S i x, S i x⟫_ℝ ∂predMeasure 𝓕 P := by
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [h6, h5]
      simp only [← sq]
      linarith
    rw [hA.doleans_apply T hR, sqWeight_congr_ae hS, sqWeight, withDensity_apply _ hR]
    calc ∫⁻ ω, hA.pathMeasure T ω ((fun t ↦ (t, ω)) ⁻¹' Ioc a b ×ˢ F) ∂P
      _ = ∫⁻ ω in F, ENNReal.ofReal (A b ω - A a ω) ∂P := by
        rw [← lintegral_indicator hF']
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ F
        · rw [mk_preimage_prod_left hω, hA.pathMeasure_Ioc, min_eq_left hbT,
            min_eq_left (hab.trans hbT), indicator_of_mem hω]
        · rw [mk_preimage_prod_left_eq_empty hω, measure_empty, indicator_of_notMem hω]
      _ = ENNReal.ofReal (∫ ω in F, (A b ω - A a ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((hAi b).sub (hAi a)).integrableOn
          (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA.mono ω hab))).symm
      _ = ∫⁻ x in Ioc a b ×ˢ F, ENNReal.ofReal (S i x ^ 2) ∂predMeasure 𝓕 P := by
        rw [h3, ofReal_integral_eq_lintegral_ofReal (Lp.memLp (S i)).integrable_sq.integrableOn
          (ae_of_all _ fun x ↦ sq_nonneg _)]
      _ = _ := by
        refine setLIntegral_congr_fun hR fun x hx ↦ ?_
        have hx' : x ∈ D := ⟨⟨zero_le.trans_lt hx.1.1, hx.1.2.trans hbT⟩, mem_univ _⟩
        rw [indicator_of_mem hx', ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
          Real.eNorm_eq_ofReal_abs]
  refine ext_of_generate_finite 𝓕.predictableRectangles
    (generateFrom_predictableRectangles 𝓕).symm
    𝓕.isSetSemiring_predictableRectangles.isPiSystem (fun R hR ↦ ?_) ?_
  · rw [← measure_inter_conull h1, ← measure_inter_conull h2]
    rcases hR with ⟨F, hF, rfl⟩ | ⟨a, b, hab, F, hF, rfl⟩
    · have : {(⊥ : ℝ≥0)} ×ˢ F ∩ D = ∅ := by
        ext x
        simp only [D, mem_inter_iff, mem_prod, mem_singleton_iff, mem_Ioc, mem_empty_iff_false,
          iff_false, not_and]
        exact fun hx h ↦ absurd (hx.1 ▸ h.1) (lt_irrefl _)
      rw [this, measure_empty, measure_empty]
    · have : Ioc a b ×ˢ F ∩ D = Ioc a (min b T) ×ˢ F := by
        rw [prod_inter_prod, Ioc_inter_Ioc, inter_univ, max_eq_left zero_le]
      rw [this]
      rcases le_or_gt a (min b T) with hle | hlt
      · exact hrect hle (min_le_right _ _) hF
      · rw [Ioc_eq_empty hlt.not_gt, empty_prod, measure_empty, measure_empty]
  · rw [← measure_inter_conull h1, ← measure_inter_conull h2, univ_inter]
    exact hrect zero_le le_rfl MeasurableSet.univ

variable {J : Lp ℝ 2 (predMeasure 𝓕 P) →L[ℝ] Lp ℝ 2 P}

/-- **For one martingale the isometry is the stochastic integral.** If a member `M` of the family
has a bracket, then `J (H S i)` is the integral of `H` against `M` on `(0, T]`, for every `H` that
is square integrable for the Doléans measure. -/
theorem IsIntegralMap.map_eq_integralCLM (hJ : IsIntegralMap z S J)
    (h : HasPredictableRate 𝓕 P z S) (hA : IsBracket 𝓕 P M A) (hz : ∀ t, M t =ᵐ[P] z i t)
    (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) (H : Lp ℝ 2 (hA.doleans T P))
    {G : Lp ℝ 2 (predMeasure 𝓕 P)}
    (hG : G =ᵐ[predMeasure 𝓕 P] fun x ↦ cutTime 0 T (S i) x * H x) :
    G ∈ predictableSpan S ∧ J G = hA.integralCLM hL2 T H := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have := hA.isFiniteMeasure_doleans_of_memLp T hL2
  have hν := h.doleans_eq_sqWeight hA hz T
  have hf : Measurable (cutTime 0 T (S i)) := (Lp.stronglyMeasurable _).measurable
  -- multiplication by `S i`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Lp ℝ 2 (hA.doleans T P) →L[ℝ] Lp ℝ 2 (predMeasure 𝓕 P),
      ∀ K, Φ K =ᵐ[predMeasure 𝓕 P] fun x ↦ cutTime 0 T (S i) x * K x := by
    rw [hν]
    exact ⟨(mulLI _ hf).toContinuousLinearMap, coeFn_mulLI _ hf⟩
  obtain rfl : G = Φ H := Lp.ext (hG.trans (hΦ H).symm)
  have htr {p : ℝ≥0 × Ω → Prop} (hp : ∀ᵐ x ∂hA.doleans T P, p x) :
      ∀ᵐ x ∂predMeasure 𝓕 P, cutTime 0 T (S i) x ≠ 0 → p x := by
    rw [hν, sqWeight, ae_withDensity_iff (measurable_sqDensity hf)] at hp
    exact hp.mono fun x hx h0 ↦ hx (sqDensity_ne_zero h0)
  have hMm (t : ℝ≥0) : Measurable (M t) := ((hM.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hcut : ⇑(cutTime 0 T (S i)) =ᵐ[predMeasure 𝓕 P] (Ioc 0 T ×ˢ univ).indicator (S i) :=
    coeFn_indicatorLpTwoCLM _ _
  -- both maps on the rectangles
  have hrect {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω} (hF : MeasurableSet[𝓕 a] F) :
      Φ (simpleAssemblyOfMeasure T 𝓕 _ (iocSPT 𝓕 hab hbT hF))
        = rectVector S ⟨i, a, b, hab, F, hF⟩ := by
    refine Lp.ext ?_
    filter_upwards [hΦ (simpleAssemblyOfMeasure T 𝓕 _ (iocSPT 𝓕 hab hbT hF)),
      htr (coeFn_simpleAssemblyOfMeasure T 𝓕 (hA.doleans T P) (iocSPT 𝓕 hab hbT hF)),
      coeFn_indicatorLpTwoCLM (measurableSet_predictable_Ioc_prod a b hF) (S i),
      hcut] with x h1 h2 h3 h4
    rw [h1, rectVector, cutRect, h3]
    by_cases hx : x ∈ Ioc a b ×ˢ F
    · have hx' : x ∈ Ioc 0 T ×ˢ (univ : Set Ω) :=
        ⟨⟨zero_le.trans_lt hx.1.1, hx.1.2.trans hbT⟩, mem_univ _⟩
      rw [indicator_of_mem hx, ← indicator_of_mem hx' (S i), ← h4]
      rcases eq_or_ne (cutTime 0 T (S i) x) 0 with h0 | h0
      · rw [h0, zero_mul]
      · rw [h2 h0, uncurry_iocSPT_eq, indicator_of_mem hx, mul_one]
    · rw [indicator_of_notMem hx]
      rcases eq_or_ne (cutTime 0 T (S i) x) 0 with h0 | h0
      · rw [h0, zero_mul]
      · rw [h2 h0, uncurry_iocSPT_eq, indicator_of_notMem hx, mul_zero]
  have hint {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω} (hF : MeasurableSet[𝓕 a] F) :
      rectIncrement z ⟨i, a, b, hab, F, hF⟩
        = hA.integralCLM hL2 T (simpleAssemblyOfMeasure T 𝓕 _ (iocSPT 𝓕 hab hbT hF)) := by
    refine Lp.ext (EventuallyEq.trans ?_ (hA.integralCLM_simple hM hL2 T _).symm)
    have h1 : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) (iocSPT 𝓕 hab hbT hF).val M T
        = F.indicator fun ω ↦ M b ω - M a ω := by
      rw [← CommonL2.itoSimple_iocSPT 𝓕 hab hbT hF]
      exact funext fun ω ↦ simpleIntegral_horizon _ M ω
    rw [h1]
    filter_upwards [coeFn_indicatorLpTwoCLM (𝓕.le a F hF) (z i b - z i a),
      Lp.coeFn_sub (z i b) (z i a), hz a, hz b] with ω h2 h3 h4 h5
    rw [rectIncrement, cutEvent, h2]
    by_cases hω : ω ∈ F
    · rw [indicator_of_mem hω, indicator_of_mem hω, h3, Pi.sub_apply, h4, h5]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  -- the rectangles span a dense subspace
  have hd := dense_span_rectangles T 𝓕 (hA.doleans T P) (hA.ae_fst_mem_Ioc_doleans T)
  constructor
  · refine closure_minimal (t := ((predictableSpan S).comap Φ.toLinearMap : Set _))
      (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage Φ.continuous) (hd H)
    rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩
    change Φ _ ∈ predictableSpan S
    rw [hrect hab hbT hF]
    exact rectVector_mem S _
  · refine DFunLike.congr_fun (ContinuousLinearMap.ext_on (f := J.comp Φ) hd ?_) H
    rintro _ ⟨a, b, hab, hbT, F, hF, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hrect hab hbT hF, hJ.map_rect, hint hab hbT hF]

end OneMartingale

end MathFinLib.FilteredIto.MartingaleIsometry
