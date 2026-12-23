/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.MatrixBracket
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral
public import MathFinLib.Probability.Dependence.Compatible
import MathFinLib.Probability.Analysis.MeasurableCluster
import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedMartingale
import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoTransport
import MathFinLib.Probability.Martingales.LocalBracket
import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# Doob's representation on an enlarged space

Let `M i` be countably many continuous local martingales from zero with
`⟨M i, M j⟩ t = ∫₀ᵗ ∑ k, σ i k s * σ j k s ds`, and let `W` be a Brownian family with continuous
paths from zero on another space, with one member for each column of `σ`. On the product of the two
spaces there is a Brownian family `B` with `M i = ∑ k, ∫ σ i k dB k`. Nothing is asked of the rank
of `σ`.

On `Ω × Ω'` with the product measure, `enlargedFiltration 𝓕 P 𝓖 Q` knows at time `t` what `𝓕` knows
of the first coordinate and `𝓖` of the second, and all measurable null sets. The product of a
martingale of the first space and one of the second is a martingale for it, so martingales, local
martingales and predictable integrands of `Ω` keep their properties on the larger space.

At each time and outcome let `p` be the projection of the row space `ℝ^L` on the span of the rows of
`σ`. The rows `(σ i, 0)` and `(0, e k)` are the bracket rates of `M` and `W` together, and
`g k = (p (e k), e k - p (e k))` is an orthonormal family in their span with `⟪g k, (σ i, 0)⟫ =
σ i k`. The representation along the frame `g` is the claim. In words: `B` uses `M` where `σ` moves
it and `W` elsewhere.

## Main definitions

* `enlargedFiltration 𝓕 P 𝓖 Q`: the filtration `t ↦ 𝓕 t ⊗ 𝓖 t` with the null sets of `P.prod Q`.
* `splitVector U e`: the vector with parts `p e` and `e - p e`, for the projection `p` on `U`.
* `enlargedMatrix σ`, `enlargedMartingale M W`: the data of the pair `(M, W)`.

## Main results

* `martingale_mul_enlarge`: the product of two martingales of the factors is a martingale.
* `isLocalMartingale_enlarge`: a local martingale on `Ω` is one on `Ω × Ω'`.
* `HasMatrixBracket.exists_brownianFamily_enlarged`: Doob's representation on the product space.
* `HasMatrixBracket.exists_extension`: the same on some extension of the space.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.4.2
* [J. L. Doob, *Stochastic Processes*][Doob1953]
* [N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion
  Processes*][IkedaWatanabe1989], Theorem II.7.1'
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Theorem V.3.9

## Tags

representation of local martingales, Doob, enlargement of a probability space, product filtration,
degenerate diffusion, Itô integral, MSC 60H05, MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.AdaptedDrift MathFinLib.ItoLocalMartingale
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.MartingaleIsometry
open scoped NNReal ENNReal InnerProductSpace

universe u v

/-! ### The product of a filtered space with an independent one -/

section Product

variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ} {𝓖 : Filtration ℝ≥0 mΩ'}

/-- The filtration of the enlarged space `Ω × Ω'`: what `𝓕` and `𝓖` know at time `t`, and the null
sets of the product measure. -/
def enlargedFiltration (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (𝓖 : Filtration ℝ≥0 mΩ')
    (Q : Measure Ω') : Filtration ℝ≥0 (mΩ.prod mΩ') :=
  nullAugmentation (prodFiltration 𝓕 𝓖) (P.prod Q)

/-- The enlarged filtration contains the null sets of the product measure. -/
theorem nullsAlg_le_enlargedFiltration :
    nullsAlg (mΩ.prod mΩ') (P.prod Q) ≤ enlargedFiltration 𝓕 P 𝓖 Q 0 := le_sup_right

/-- The first projection is measurable from the enlarged filtration to the old one. -/
theorem measurable_fst_enlargedFiltration (t : ℝ≥0) :
    @Measurable _ _ (enlargedFiltration 𝓕 P 𝓖 Q t) (𝓕 t) Prod.fst :=
  measurable_iff_comap_le.2 (le_sup_left.trans le_sup_left)

/-- The second projection is measurable from the enlarged filtration to that of the new space. -/
theorem measurable_snd_enlargedFiltration (t : ℝ≥0) :
    @Measurable _ _ (enlargedFiltration 𝓕 P 𝓖 Q t) (𝓖 t) Prod.snd :=
  measurable_iff_comap_le.2 (le_sup_right.trans le_sup_left)

theorem stronglyAdapted_fst {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted (enlargedFiltration 𝓕 P 𝓖 Q) fun t (z : Ω × Ω') ↦ X t z.1 := fun t ↦
  (hX t).comp_measurable (measurable_fst_enlargedFiltration t)

theorem stronglyAdapted_snd {Y : ℝ≥0 → Ω' → ℝ} (hY : StronglyAdapted 𝓖 Y) :
    StronglyAdapted (enlargedFiltration 𝓕 P 𝓖 Q) fun t (z : Ω × Ω') ↦ Y t z.2 := fun t ↦
  (hY t).comp_measurable (measurable_snd_enlargedFiltration t)

section Martingale

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **The product of two martingales of the factors is a martingale of the product space.** -/
theorem martingale_mul_enlarge {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ} (hX : Martingale X 𝓕 P)
    (hY : Martingale Y 𝓖 Q) :
    Martingale (fun t (z : Ω × Ω') ↦ X t z.1 * Y t z.2) (enlargedFiltration 𝓕 P 𝓖 Q)
      (P.prod Q) := by
  refine martingale_nullAugmentation_of_ac Measure.AbsolutelyContinuous.rfl ?_
  have hint (t : ℝ≥0) : Integrable (fun z : Ω × Ω' ↦ X t z.1 * Y t z.2) (P.prod Q) :=
    (hX.integrable t).mul_prod (hY.integrable t)
  refine martingale_iff_setIntegral_eq.2 ⟨fun t ↦ ?_, hint, fun s t hst F hF ↦ ?_⟩
  · exact ((hX.stronglyAdapted t).comp_measurable (measurable_iff_comap_le.2 le_sup_left)).mul
      ((hY.stronglyAdapted t).comp_measurable (measurable_iff_comap_le.2 le_sup_right))
  · have hrect {A : Set Ω} {B : Set Ω'} (hA : MeasurableSet[𝓕 s] A) (hB : MeasurableSet[𝓖 s] B) :
        ∫ z in A ×ˢ B, X s z.1 * Y s z.2 ∂(P.prod Q)
          = ∫ z in A ×ˢ B, X t z.1 * Y t z.2 ∂(P.prod Q) := by
      rw [setIntegral_prod_mul (X s) (Y s), setIntegral_prod_mul (X t) (Y t),
        hX.setIntegral_eq hst hA, hY.setIntegral_eq hst hB]
    refine setIntegral_eq_of_isPiSystem (MeasurableSpace.prod_mono (𝓕.le s) (𝓖.le s))
      (@generateFrom_prod _ _ (𝓕 s) (𝓖 s)).symm (@isPiSystem_prod _ _ (𝓕 s) (𝓖 s)) (hint s) (hint t)
      ?_ ?_ hF
    · have := hrect MeasurableSet.univ MeasurableSet.univ
      rwa [univ_prod_univ, setIntegral_univ, setIntegral_univ] at this
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect hA hB

/-- A martingale of the old space stays a martingale on the enlarged space. -/
theorem martingale_enlarge {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P) :
    Martingale (fun t (z : Ω × Ω') ↦ X t z.1) (enlargedFiltration 𝓕 P 𝓖 Q) (P.prod Q) := by
  simpa only [mul_one] using martingale_mul_enlarge hX (martingale_const 𝓖 Q (1 : ℝ))

/-- A martingale of the added space is a martingale on the enlarged space. -/
theorem martingale_enlarge_snd {Y : ℝ≥0 → Ω' → ℝ} (hY : Martingale Y 𝓖 Q) :
    Martingale (fun t (z : Ω × Ω') ↦ Y t z.2) (enlargedFiltration 𝓕 P 𝓖 Q) (P.prod Q) := by
  simpa only [one_mul] using martingale_mul_enlarge (martingale_const 𝓕 P (1 : ℝ)) hY

/-- A local martingale of the old space stays a local martingale on the enlarged space. -/
theorem isLocalMartingale_enlarge {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalMartingale X 𝓕 P) :
    IsLocalMartingale (fun t (z : Ω × Ω') ↦ X t z.1) (enlargedFiltration 𝓕 P 𝓖 Q)
      (P.prod Q) := by
  obtain ⟨τ, hτ, hloc⟩ := hX
  have hae {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂(P.prod Q), p z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hp
  refine ⟨fun n z ↦ τ n z.1, ⟨⟨fun n t ↦ ?_, hae hτ.tendsto_top⟩, hae hτ.mono⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · exact measurable_fst_enlargedFiltration t (hτ.isStoppingTime n t)
  · exact martingale_enlarge (hloc n).1
  · exact fun z ↦ (hloc n).2 z.1

/-- The product of a continuous local martingale from zero of the old space and a continuous
martingale of the added space is a local martingale. -/
theorem isLocalMartingale_mul_enlarge {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hX : IsLocalMartingale X 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hX0 : ∀ ω, X 0 ω = 0) (hY : Martingale Y 𝓖 Q)
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) :
    IsLocalMartingale (fun t (z : Ω × Ω') ↦ X t z.1 * Y t z.2) (enlargedFiltration 𝓕 P 𝓖 Q)
      (P.prod Q) := by
  have hloc := isLocalizingSequence_exitTime_succ (μ := P.prod Q)
    (fun t ↦ (stronglyAdapted_fst (P := P) (𝓖 := 𝓖) (Q := Q) hXa t).measurable)
    (fun z ↦ hXc z.1)
  refine ⟨_, hloc, fun n ↦ ?_⟩
  have hprod := martingale_stoppedProcess_of_zero
    (martingale_mul_enlarge (martingale_stoppedProcess_exitTime hX hXa hXc hX0 n) hY)
    (fun z ↦ (continuous_stoppedProcess hXc _ z.1).mul (hYc z.2))
    (fun z ↦ by rw [stoppedProcess, untopA_min_zero, hX0, zero_mul]) (hloc.isStoppingTime n)
  rw [stoppedProcess_indicator_of_zero fun z ↦ by rw [hX0, zero_mul]]
  have e : stoppedProcess (fun t (z : Ω × Ω') ↦ stoppedProcess X (exitTime X (n + 1)) t z.1
      * Y t z.2) (exitTime (fun t (z : Ω × Ω') ↦ X t z.1) (n + 1))
      = stoppedProcess (fun t (z : Ω × Ω') ↦ X t z.1 * Y t z.2)
        (exitTime (fun t (z : Ω × Ω') ↦ X t z.1) (n + 1)) := by
    funext t z
    change X _ z.1 * _ = X _ z.1 * _
    congr 2
    change (min _ (exitTime X (n + 1) z.1)).untopA = (min _ (exitTime X (n + 1) z.1)).untopA
    rw [coe_untopA_min, min_assoc]
    exact congrArg (fun c ↦ (min (t : WithTop ℝ≥0) c).untopA) (min_self _)
  rw [e] at hprod
  exact ⟨hprod, fun z ↦ (continuous_stoppedProcess (fun z : Ω × Ω' ↦
    (hXc z.1).mul (hYc z.2)) _ z).isCadlag⟩

end Martingale

/-- An integrand of the old space is an integrand on the enlarged space. -/
theorem LocalIto.PathwiseSquareIntegrable.enlarge {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : PathwiseSquareIntegrable 𝓕 T ξ) :
    PathwiseSquareIntegrable (enlargedFiltration 𝓕 P 𝓖 Q) T fun t z ↦ ξ t z.1 := by
  simpa only [zero_add] using PathwiseSquareIntegrable.transport (r := 0) (φ := Prod.fst)
    (ℱ' := enlargedFiltration 𝓕 P 𝓖 Q)
    (fun t ↦ by rw [zero_add]; exact measurable_fst_enlargedFiltration t)
    (by rwa [zero_add] : PathwiseSquareIntegrable 𝓕 (0 + T) ξ)

end Product

/-! ### The frame -/

section Frame

variable {L : Type*} [Fintype L]

/-- The vector of `ℝ^(L ⊕ L)` with the parts `a` and `b`. -/
def sumVector {L : Type*} (a b : EuclideanSpace ℝ L) : EuclideanSpace ℝ (L ⊕ L) :=
  WithLp.toLp 2 (Sum.elim a b)

theorem inner_sumVector (a b : EuclideanSpace ℝ L) (e : EuclideanSpace ℝ (L ⊕ L)) :
    ⟪sumVector a b, e⟫_ℝ = ⟪a, (WithLp.toLp 2 fun k ↦ e (.inl k) : EuclideanSpace ℝ L)⟫_ℝ
      + ⟪b, (WithLp.toLp 2 fun k ↦ e (.inr k) : EuclideanSpace ℝ L)⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

theorem inner_sumVector_sumVector (a b c d : EuclideanSpace ℝ L) :
    ⟪sumVector a b, sumVector c d⟫_ℝ = ⟪a, c⟫_ℝ + ⟪b, d⟫_ℝ := inner_sumVector a b _

/-- The vector with the parts `p e` and `e - p e`, for the orthogonal projection `p` on `U`. -/
def splitVector (U : Submodule ℝ (EuclideanSpace ℝ L)) :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ (L ⊕ L) where
  toFun e := sumVector (U.starProjection e) (e - U.starProjection e)
  map_add' e f := by
    ext k
    rcases k with k | k
    · exact congrFun (congrArg WithLp.ofLp (map_add U.starProjection e f)) k
    · change (e + f - U.starProjection (e + f)) k
        = (e - U.starProjection e) k + (f - U.starProjection f) k
      rw [map_add, add_sub_add_comm]
      rfl
  map_smul' c e := by
    ext k
    rcases k with k | k
    · exact congrFun (congrArg WithLp.ofLp (map_smul U.starProjection c e)) k
    · change (c • e - U.starProjection (c • e)) k = c • (e - U.starProjection e) k
      rw [map_smul, ← smul_sub]
      rfl

theorem splitVector_apply (U : Submodule ℝ (EuclideanSpace ℝ L)) (e : EuclideanSpace ℝ L) :
    splitVector U e = sumVector (U.starProjection e) (e - U.starProjection e) := rfl

/-- Splitting along `U` and its complement preserves inner products. -/
theorem inner_splitVector (U : Submodule ℝ (EuclideanSpace ℝ L)) (e f : EuclideanSpace ℝ L) :
    ⟪splitVector U e, splitVector U f⟫_ℝ = ⟪e, f⟫_ℝ := by
  have h1 : ⟪e - U.starProjection e, U.starProjection f⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero e _ (Submodule.starProjection_apply_mem U f)
  have h2 : ⟪U.starProjection e, f - U.starProjection f⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero f _ (Submodule.starProjection_apply_mem U e)
  rw [splitVector_apply, splitVector_apply, inner_sumVector_sumVector]
  rw [inner_sub_right, sub_eq_zero] at h2
  rw [inner_sub_right (e - _), h1, sub_zero, inner_sub_left, ← h2, add_sub_cancel]

theorem splitVector_of_mem {U : Submodule ℝ (EuclideanSpace ℝ L)} {u : EuclideanSpace ℝ L}
    (hu : u ∈ U) : splitVector U u = sumVector u 0 := by
  rw [splitVector_apply, Submodule.starProjection_eq_self_iff.2 hu, sub_self]

end Frame

/-! ### The pair of the local martingales and the new Brownian family -/

section Enlarge

variable {Ω Ω' ι L : Type*} [Fintype L] [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ} {𝓖 : Filtration ℝ≥0 mΩ'}
  {M : ι → ℝ≥0 → Ω → ℝ} {σ : ι → L → ℝ≥0 → Ω → ℝ} {W : L → ℝ≥0 → Ω' → ℝ}

/-- The local martingales `M` and the family `W`, on the product space. -/
def enlargedMartingale {Ω Ω' ι L : Type*} (M : ι → ℝ≥0 → Ω → ℝ) (W : L → ℝ≥0 → Ω' → ℝ) :
    ι ⊕ L → ℝ≥0 → Ω × Ω' → ℝ
  | .inl i => fun t z ↦ M i t z.1
  | .inr l => fun t z ↦ W l t z.2

/-- The block matrix with the blocks `σ` and `1`: the bracket rate of `M` and `W` together. -/
def enlargedMatrix (Ω' : Type*) {Ω ι L : Type*} [DecidableEq L] (σ : ι → L → ℝ≥0 → Ω → ℝ) :
    ι ⊕ L → L ⊕ L → ℝ≥0 → Ω × Ω' → ℝ
  | .inl i, .inl k => fun t z ↦ σ i k t z.1
  | .inl _, .inr _ => fun _ _ ↦ 0
  | .inr _, .inl _ => fun _ _ ↦ 0
  | .inr l, .inr k => fun _ _ ↦ if k = l then 1 else 0

omit [Fintype L] mΩ mΩ' in
theorem matrixRow_enlargedMatrix_inl [DecidableEq L] (i : ι) (x : ℝ≥0 × (Ω × Ω')) :
    matrixRow (enlargedMatrix Ω' σ) (.inl i) x = sumVector (matrixRow σ i (x.1, x.2.1)) 0 := by
  ext k
  rcases k with k | k <;> rfl

omit mΩ mΩ' in
theorem inner_matrixRow_enlargedMatrix_inr [DecidableEq L] (l : L) (x : ℝ≥0 × (Ω × Ω'))
    (e : EuclideanSpace ℝ (L ⊕ L)) :
    ⟪matrixRow (enlargedMatrix Ω' σ) (.inr l) x, e⟫_ℝ = e (.inr l) := by
  rw [inner_matrixRow, Fintype.sum_sum_type]
  simp [enlargedMatrix]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The pair of `M` and an independent Brownian family has the block matrix as its bracket rate. -/
theorem HasMatrixBracket.enlarge [DecidableEq L] (h : HasMatrixBracket 𝓕 P M σ)
    (hW : IsBrownianFamily W 𝓖 Q)
    (hWc : ∀ k ω, Continuous fun t ↦ W k t ω) (hW0 : ∀ k ω, W k 0 ω = 0) :
    HasMatrixBracket (enlargedFiltration 𝓕 P 𝓖 Q) (P.prod Q) (enlargedMartingale M W)
      (enlargedMatrix Ω' σ) := by
  have hWm (l : L) : Martingale (W l) 𝓖 Q := by
    have := hW.filtered l
    exact IsPreBrownianReal.isMartingale (W l) 𝓖 Q
  have hconst (c : ℝ) (T : ℝ≥0) :
      PathwiseSquareIntegrable (enlargedFiltration 𝓕 P 𝓖 Q) T fun _ (_ : Ω × Ω') ↦ c :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hcross (i : ι) (l : L) := isLocalMartingale_mul_enlarge (𝓖 := 𝓖) (Q := Q)
    (h.localMartingale i) (h.adapted i) (h.continuous i) (h.zero i) (hWm l) (hWc l)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | l)
    exacts [stronglyAdapted_fst (h.adapted i), stronglyAdapted_snd (hW.adapted l)]
  · rintro (i | l) z
    exacts [h.continuous i z.1, hWc l z.2]
  · rintro (i | l) z
    exacts [h.zero i z.1, hW0 l z.2]
  · rintro (i | l)
    · exact isLocalMartingale_enlarge (h.localMartingale i)
    · exact Martingale.IsLocalMartingale (martingale_enlarge_snd (hWm l))
        fun z ↦ (hWc l z.2).isCadlag
  · rintro (i | l) (k | k) T
    exacts [(h.integrand i k T).enlarge, hconst 0 T, hconst 0 T, hconst _ T]
  · rintro (i | l) (j | m)
    · have e := isLocalMartingale_enlarge (𝓖 := 𝓖) (Q := Q) (h.bracket i j)
      simpa [driftPath, enlargedMartingale, enlargedMatrix, Fintype.sum_sum_type] using e
    · simpa [driftPath, enlargedMartingale, enlargedMatrix, Fintype.sum_sum_type] using hcross i m
    · simpa [driftPath, enlargedMartingale, enlargedMatrix, Fintype.sum_sum_type, mul_comm]
        using hcross j l
    · rcases eq_or_ne l m with rfl | hlm
      · have := Martingale.IsLocalMartingale (martingale_enlarge_snd (𝓕 := 𝓕) (P := P)
          (hW.filtered l).squareSubTime_isMartingale)
          fun z ↦ (((hWc l z.2).pow 2).sub NNReal.continuous_coe).isCadlag
        simpa [driftPath, enlargedMartingale, enlargedMatrix, Fintype.sum_sum_type, sq,
          measureReal_def, timeMeasure_Ioc] using this
      · have := Martingale.IsLocalMartingale (martingale_enlarge_snd (𝓕 := 𝓕) (P := P)
          (hW.martingale_mul hlm)) fun z ↦ ((hWc l z.2).mul (hWc m z.2)).isCadlag
        simpa [driftPath, enlargedMartingale, enlargedMatrix, Fintype.sum_sum_type, hlm, hlm.symm]
          using this

/-- **Doob's representation on the enlarged space.** Countably many continuous local martingales
with bracket rate `σ σᵀ` are Itô integrals of the rows of `σ` against one Brownian family of the
product of the space with one that carries a Brownian family `W` with continuous paths from zero.
Nothing is asked of the rank of `σ`, nor of the null sets of `𝓕`. -/
theorem HasMatrixBracket.exists_brownianFamily_enlarged [Countable ι]
    (h : HasMatrixBracket 𝓕 P M σ)
    (hW : IsBrownianFamily W 𝓖 Q) (hWc : ∀ k ω, Continuous fun t ↦ W k t ω)
    (hW0 : ∀ k ω, W k 0 ω = 0) :
    ∃ (B : L → ℝ≥0 → Ω × Ω' → ℝ)
      (hB : IsBrownianFamily B (enlargedFiltration 𝓕 P 𝓖 Q) (P.prod Q)),
      (∀ k z, Continuous fun t ↦ B k t z) ∧ (∀ k z, B k 0 z = 0) ∧
      ∀ T i, ∀ᵐ z ∂P.prod Q, ∀ t ≤ T, M i t z.1 =
        ∑ k, localItoMod (hB.filtered k) (h.integrand i k T).enlarge t z := by
  classical
  let b := EuclideanSpace.basisFun L ℝ
  -- the span of the rows of `σ`
  let U : ℝ≥0 × (Ω × Ω') → Submodule ℝ (EuclideanSpace ℝ L) := fun x ↦
    Submodule.span ℝ (range fun i ↦ matrixRow σ i (x.1, x.2.1))
  have hrow (i : ι) (x : ℝ≥0 × (Ω × Ω')) : matrixRow σ i (x.1, x.2.1) ∈ U x :=
    Submodule.subset_span (mem_range_self i)
  have hg : IsPredictableFrame (enlargedFiltration 𝓕 P 𝓖 Q) fun k x ↦ splitVector (U x) (b k) := by
    refine ⟨fun k ↦ ?_, fun k x ↦ ?_, fun k l hkl x ↦ ?_⟩
    · have hfst := measurable_timeShift (r := 0) (φ := Prod.fst)
        (ℱ' := enlargedFiltration 𝓕 P 𝓖 Q) (ℱ := 𝓕)
        fun t ↦ by rw [zero_add]; exact measurable_fst_enlargedFiltration t
      have he : timeShift 0 Prod.fst = fun x : ℝ≥0 × (Ω × Ω') ↦ (x.1, x.2.1) :=
        funext fun x ↦ by rw [timeShift, zero_add]
      have hv (i : ι) := (stronglyMeasurable_matrixRow h.integrand i).comp_measurable (he ▸ hfst)
      have hp := stronglyMeasurable_starProjection_span hv
        (stronglyMeasurable_const (b := b k))
      refine stronglyMeasurable_toLp fun l ↦ ?_
      rcases l with l | l
      · exact (EuclideanSpace.proj l).continuous.comp_stronglyMeasurable hp
      · exact (EuclideanSpace.proj l).continuous.comp_stronglyMeasurable
          (stronglyMeasurable_const.sub hp)
    · have := inner_splitVector (U x) (b k) (b k)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    · rw [inner_splitVector]
      exact b.inner_eq_zero hkl
  obtain ⟨B, hB, hBc, hB0, hrep⟩ := (h.enlarge hW hWc hW0).exists_brownianFamily_frame
    nullsAlg_le_enlargedFiltration hg fun k ↦ ae_of_all _ fun x e he ↦ by
      -- the first part of `e` is orthogonal to the rows, the second part is zero
      have h2 : (WithLp.toLp 2 fun k ↦ e (.inr k) : EuclideanSpace ℝ L) = 0 := by
        ext l
        exact (inner_matrixRow_enlargedMatrix_inr l x e).symm.trans (he (.inr l))
      have h1 (u : EuclideanSpace ℝ L) (hu : u ∈ U x) :
          ⟪u, (WithLp.toLp 2 fun k ↦ e (.inl k) : EuclideanSpace ℝ L)⟫_ℝ = 0 := by
        refine Submodule.mem_orthogonal_singleton_iff_inner_left.1
          ((Submodule.span_le (p := (ℝ ∙ _)ᗮ)).2 ?_ hu)
        rintro _ ⟨i, rfl⟩
        have := he (.inl i)
        rw [matrixRow_enlargedMatrix_inl, inner_sumVector, inner_zero_left, add_zero] at this
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 this
      rw [splitVector_apply, inner_sumVector, h2, inner_zero_right, add_zero]
      exact h1 _ (Submodule.starProjection_apply_mem _ _)
  refine ⟨B, hB, hBc, hB0, fun T i ↦ hrep (.inl i) (ae_of_all _ fun x ↦ ?_) T
    (fun k t z ↦ σ i k t z.1) (fun k ↦ (h.integrand i k T).enlarge) fun k t z ↦ ?_⟩
  · rw [matrixRow_enlargedMatrix_inl, ← splitVector_of_mem (hrow i x)]
    simp only [inner_splitVector, ← map_smul]
    rw [← map_sum, b.sum_repr']
  · rw [matrixRow_enlargedMatrix_inl, ← splitVector_of_mem (hrow i (t, z)), inner_splitVector]
    exact (EuclideanSpace.basisFun_inner _ _ (matrixRow σ i (t, z.1)) k).symm

end Enlarge

/-! ### Extensions of the space -/

namespace HasMatrixBracket

variable {Ω : Type u} {ι : Type*} {L : Type v} [Fintype L] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ} {σ : ι → L → ℝ≥0 → Ω → ℝ}
  (h : HasMatrixBracket 𝓕 P M σ)
include h

variable [Countable ι] [IsProbabilityMeasure P]

/-- **Doob's representation, with the added space hidden.** For countably many `M i` there are an
extension `π : Ω₁ → Ω` of the space, with a filtration that contains the measurable null sets and in
which every local martingale of the old space stays one, and a Brownian family `B` on it with
`M i = ∑ k, ∫ σ i k dB k`. Nothing is asked of the rank of `σ`, nor of the null sets of `𝓕`. -/
theorem exists_extension :
    ∃ (Ω₁ : Type max u v) (m₁ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁)
      (_ : IsProbabilityMeasure P₁) (𝓕₁ : Filtration ℝ≥0 m₁) (π : Ω₁ → Ω),
      MeasurePreserving π P₁ P ∧ nullsAlg m₁ P₁ ≤ 𝓕₁ 0 ∧
      (∀ t, @Measurable _ _ (𝓕₁ t) (𝓕 t) π) ∧
      (∀ X : ℝ≥0 → Ω → ℝ, IsLocalMartingale X 𝓕 P →
        IsLocalMartingale (fun t z ↦ X t (π z)) 𝓕₁ P₁) ∧
      ∃ (B : L → ℝ≥0 → Ω₁ → ℝ) (hB : IsBrownianFamily B 𝓕₁ P₁)
        (hσ : ∀ i k T, PathwiseSquareIntegrable 𝓕₁ T fun t z ↦ σ i k t (π z)),
        (∀ k z, Continuous fun t ↦ B k t z) ∧ (∀ k z, B k 0 z = 0) ∧
        ∀ T i, ∀ᵐ z ∂P₁, ∀ t ≤ T,
          M i t (π z) = ∑ k, localItoMod (hB.filtered k) (hσ i k T) t z := by
  obtain ⟨Ω', mΩ', Q, hQ, 𝓖, W, hW, hWc, hW0⟩ := exists_isBrownianFamily L
  obtain ⟨B, hB, hrep⟩ := h.exists_brownianFamily_enlarged hW hWc hW0
  exact ⟨Ω × Ω', inferInstance, P.prod Q, inferInstance, enlargedFiltration 𝓕 P 𝓖 Q, Prod.fst,
    measurePreserving_fst, nullsAlg_le_enlargedFiltration, measurable_fst_enlargedFiltration,
    fun X hX ↦ isLocalMartingale_enlarge hX, B, hB, fun i k T ↦ (h.integrand i k T).enlarge, hrep⟩

end HasMatrixBracket

end MathFinLib.FilteredIto
