/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableFrame
public import MathFinLib.Probability.Martingales.DriftPath
import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
import MathFinLib.Probability.Brownian.Ito.Filtered.CorrelatedMartingale
import MathFinLib.Probability.Martingales.LocalBracket

/-!
# Local martingales with a given matrix of brackets are Itô integrals

Let `M i` be continuous local martingales from zero with brackets
`⟨M i, M j⟩ t = ∫₀ᵗ ∑ k, σ i k s * σ j k s ds`, for a predictable matrix `σ` with finitely many
columns and countably many rows, square integrable on every bounded interval of time. Then the
`M i` are Itô integrals of the rows of `σ` against one Brownian family:
`M i t = ∑ k, ∫₀ᵗ σ i k dB k`. This is Doob's representation theorem.

Here it is proved on the given space, for a filtration that contains the measurable null sets,
when `σ` is injective at almost every time and outcome. Without this condition the space may carry
no Brownian motion at all, for instance if `σ = 0` on a one-point space, and the theorem holds on an
enlarged space (`EnlargedRepresentation`).

Each `M i` is stopped when it, or `∫₀ᵗ ∑ k, σ i k² ds`, reaches `n + 1`, or at time `n + 1`. The
stopped martingales, for all `i` and `n` together, are a family of square integrable martingales
with predictable rates (`MartingaleIsometry`), and the Brownian family is the one of the unit
vectors (`PredictableFrame`). The construction is done once for the whole family, so no gluing of
Brownian motions is needed.

The converse needs no condition on the rank: Itô integrals of the rows of `σ` against one Brownian
family have the brackets `∫ σ σᵀ ds`. The same localisation reduces it to square integrable
integrands, where it is the isometry of `MartingaleIsometry` for the Brownian family itself.

## Main definitions

* `HasMatrixBracket 𝓕 P M σ`: continuous local martingales from zero with bracket rates `σ σᵀ`.
* `matrixRow σ i`: the row `i` of `σ` as a vector.

## Main results

* `HasMatrixBracket.exists_brownianFamily_frame`: the representation along predictable orthonormal
  vectors in the span of the rows, with no condition on the rank.
* `HasMatrixBracket.exists_brownianFamily`: the representation on the given space, if `σ` is
  injective at almost every point.
* `hasMatrixBracket_of_isBrownianFamily`: the converse, for every `σ`.
* `hasMatrixBracket_iff_exists_brownianFamily`: the two together, if `σ` is injective at almost
  every point.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.4.2
* [J. L. Doob, *Stochastic Processes*][Doob1953]
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Theorem V.3.9

## Tags

representation of local martingales, Doob, bracket, localization, Itô integral, Brownian motion,
MSC 60H05, MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.AdaptedDrift MathFinLib.ItoLocalMartingale
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonIntegral
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.FilteredIto.CommonProcessGeneral MathFinLib.FilteredIto.CommonStopping
open MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.MartingaleIsometry
open scoped NNReal ENNReal InnerProductSpace

/-! ### Cutting an integrand at a stopping time -/

section Stop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The predictable set of the times in `(0, τ]`. -/
def beforeStop {Ω : Type*} (τ : Ω → ℝ≥0) : Set (ℝ≥0 × Ω) := {x | x.1 ∈ Ioc 0 (τ x.2)}

theorem measurableSet_beforeStop {τ : Ω → ℝ≥0} (hτ : IsStop 𝓕 τ) :
    MeasurableSet[𝓕.predictable] (beforeStop τ) := by
  have h0 : MeasurableSet[𝓕.predictable] {x : ℝ≥0 × Ω | 0 < x.1} := by
    have e : {x : ℝ≥0 × Ω | 0 < x.1} = ⋃ n : ℕ, Ioc 0 (n : ℝ≥0) ×ˢ (univ : Set Ω) := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioc, mem_univ, and_true, exists_and_left]
      exact ⟨fun h ↦ ⟨h, exists_nat_ge x.1⟩, fun h ↦ h.1⟩
    rw [e]
    exact .iUnion fun n ↦ measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) 0 n MeasurableSet.univ
  exact h0.inter (measurableSet_stochInterval hτ)

theorem beforeStop_indicator_apply {Ω E : Type*} [Zero E] (τ : Ω → ℝ≥0) (f : ℝ≥0 × Ω → E)
    (s : ℝ≥0) (ω : Ω) :
    (beforeStop τ).indicator f (s, ω) = (Ioc 0 (τ ω)).indicator (fun s ↦ f (s, ω)) s := rfl

/-- Cutting the integrand at `τ` stops the integral at `τ`. -/
theorem driftPath_beforeStop {Ω : Type*} (τ : Ω → ℝ≥0) (f : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftPath (fun s ω ↦ (beforeStop τ).indicator f (s, ω)) t ω
      = driftPath (fun s ω ↦ f (s, ω)) (min t (τ ω)) ω := by
  simp only [driftPath, beforeStop_indicator_apply]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_comm, Ioc_inter_Ioc, max_self]

/-- An integrand cut at a stopping time `τ` is an integrand, on each horizon `T'` for which `τ` or
`T'` is within the horizon of the integrand. -/
theorem LocalIto.PathwiseSquareIntegrable.indicator_beforeStop {T T' : ℝ≥0} {ψ : ℝ≥0 → Ω → ℝ}
    (hψ : PathwiseSquareIntegrable 𝓕 T ψ) {τ : Ω → ℝ≥0} (hτ : IsStop 𝓕 τ)
    (hT : ∀ ω, min T' (τ ω) ≤ T) :
    PathwiseSquareIntegrable 𝓕 T' fun t ω ↦
      (beforeStop τ).indicator (Function.uncurry ψ) (t, ω) := by
  refine ⟨StronglyMeasurable.indicator hψ.predictable (measurableSet_beforeStop hτ), fun ω ↦ ?_⟩
  have e : (fun s ↦ (beforeStop τ).indicator (Function.uncurry ψ) (s, ω) ^ 2)
      = (Ioc 0 (τ ω)).indicator fun s ↦ ψ s ω ^ 2 := by
    funext s
    rw [beforeStop_indicator_apply]
    by_cases hs : s ∈ Ioc 0 (τ ω)
    · rw [indicator_of_mem hs, indicator_of_mem hs]; rfl
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_pow two_ne_zero]
  rw [e, integrable_indicator_iff measurableSet_Ioc, IntegrableOn, timeMeasureT,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_comm]
  exact IntegrableOn.mono_set (hψ.integrable_sq ω) (Ioc_subset_Ioc_right (hT ω))

/-- The mean over a predictable rectangle, one path at a time. -/
theorem setIntegral_predMeasure_rect [IsProbabilityMeasure P] {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[𝓕.predictable] f) (hfi : Integrable f (predMeasure 𝓕 P)) {s : ℝ≥0}
    (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    ∫ x in Ioc s t ×ˢ F, f x ∂(predMeasure 𝓕 P)
      = ∫ ω in F, ∫ u in Ioc s t, f (u, ω) ∂timeMeasure ∂P := by
  have hi : Integrable f (timeMeasure.prod P) := integrable_of_integrable_trim _ hfi
  rw [predMeasure, restrict_trim _ _ (measurableSet_predictable_Ioc_prod s t hF),
    ← integral_trim _ hf, ← Measure.prod_restrict, integral_prod_symm]
  rw [Measure.prod_restrict]
  exact hi.integrableOn

variable {E : Type*} [NormedAddCommGroup E]

theorem norm_sq_indicator_beforeStop {Ω : Type*} (τ : Ω → ℝ≥0) (v : ℝ≥0 × Ω → E) (ω : Ω) :
    (fun s ↦ ‖(beforeStop τ).indicator v (s, ω)‖ ^ 2)
      = (Ioc 0 (τ ω)).indicator fun s ↦ ‖v (s, ω)‖ ^ 2 := by
  funext s
  rw [beforeStop_indicator_apply]
  by_cases hs : s ∈ Ioc 0 (τ ω)
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero, zero_pow two_ne_zero]

/-- A predictable vector with bounded energy before `τ` is square integrable before `τ`. -/
theorem memLp_indicator_beforeStop [IsProbabilityMeasure P] {v : ℝ≥0 × Ω → E}
    (hv : StronglyMeasurable[𝓕.predictable] v)
    (hi : ∀ ω T, IntegrableOn (fun s ↦ ‖v (s, ω)‖ ^ 2) (Ioc 0 T) timeMeasure) {τ : Ω → ℝ≥0}
    (hτ : IsStop 𝓕 τ) {C : ℝ}
    (hC : ∀ ω, driftPath (fun s ω ↦ ‖v (s, ω)‖ ^ 2) (τ ω) ω ≤ C) :
    MemLp ((beforeStop τ).indicator v) 2 (predMeasure 𝓕 P) := by
  have hm := hv.indicator (measurableSet_beforeStop hτ)
  have hm2 := hm.norm.pow 2
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (Integrable.trim 𝓕.predictable_le_prod ?_ hm2)
  have hm2' := hm2.mono 𝓕.predictable_le_prod
  refine (integrable_prod_iff' hm2'.aestronglyMeasurable).2 ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
  · change Integrable (fun s ↦ ‖(beforeStop τ).indicator v (s, ω)‖ ^ 2) timeMeasure
    rw [norm_sq_indicator_beforeStop, integrable_indicator_iff measurableSet_Ioc]
    exact hi ω _
  · refine (integrable_const C).mono'
      (hm2'.norm.integral_prod_left' (μ := timeMeasure)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have e : (fun s ↦ ‖((fun x ↦ ‖(beforeStop τ).indicator v x‖) ^ 2) (s, ω)‖)
        = (Ioc 0 (τ ω)).indicator fun s ↦ ‖v (s, ω)‖ ^ 2 := by
      rw [← norm_sq_indicator_beforeStop]
      funext s
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [e, integral_indicator measurableSet_Ioc]
    exact hC ω

variable [IsProbabilityMeasure P] [InnerProductSpace ℝ E] {G G' : Lp E 2 (predMeasure 𝓕 P)}
  {v v' : ℝ≥0 × Ω → E} (hv : StronglyMeasurable[𝓕.predictable] v)
  (hv' : StronglyMeasurable[𝓕.predictable] v') (hG : G =ᵐ[predMeasure 𝓕 P] v)
  (hG' : G' =ᵐ[predMeasure 𝓕 P] v')
include hv hv' hG hG'

/-- The rate `⟪v, v'⟫` of two predictable vectors, one path at a time. -/
theorem inner_cutRect_eq
    (hi : ∀ ω T, IntegrableOn (fun s ↦ ⟪v (s, ω), v' (s, ω)⟫_ℝ) (Ioc 0 T) timeMeasure)
    {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    ⟪cutRect t hF G, G'⟫_ℝ = ∫ ω in F, (driftPath (fun s ω ↦ ⟪v (s, ω), v' (s, ω)⟫_ℝ) t ω
      - driftPath (fun s ω ↦ ⟪v (s, ω), v' (s, ω)⟫_ℝ) s ω) ∂P := by
  have hae : (fun x ↦ ⟪G x, G' x⟫_ℝ) =ᵐ[predMeasure 𝓕 P] fun x ↦ ⟪v x, v' x⟫_ℝ := by
    filter_upwards [hG, hG'] with x h1 h2
    rw [h1, h2]
  refine (inner_indicatorLpTwoCLM (measurableSet_predictable_Ioc_prod s t hF) _ _).trans ?_
  rw [setIntegral_congr_ae (measurableSet_predictable_Ioc_prod s t hF) (hae.mono fun x hx _ ↦ hx),
    setIntegral_predMeasure_rect (hv.inner hv') ((L2.integrable_inner _ _).congr hae) t hF]
  exact setIntegral_congr_fun (𝓕.le s F hF) fun ω _ ↦
    (driftPath_sub_of_integrableOn (b := fun s ω ↦ ⟪v (s, ω), v' (s, ω)⟫_ℝ) hst (hi ω t)).symm

omit hv hv' in
/-- The integral `∫₀ᵗ ⟪v, v'⟫ ds` of two square integrable vectors is integrable. -/
theorem integrable_driftPath_inner (t : ℝ≥0) :
    Integrable (driftPath (fun s ω ↦ ⟪v (s, ω), v' (s, ω)⟫_ℝ) t) P := by
  have hae : (fun x ↦ ⟪G x, G' x⟫_ℝ) =ᵐ[predMeasure 𝓕 P] fun x ↦ ⟪v x, v' x⟫_ℝ := by
    filter_upwards [hG, hG'] with x h1 h2
    rw [h1, h2]
  have hi : Integrable (fun x : ℝ≥0 × Ω ↦ ⟪v x, v' x⟫_ℝ) (timeMeasure.prod P) :=
    integrable_of_integrable_trim _ ((L2.integrable_inner _ _).congr hae)
  have h := hi.integrableOn (s := Ioc 0 t ×ˢ (univ : Set Ω))
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h.integral_prod_right

end Stop

/-- **The martingale of a vector is a sum of local Itô integrals.** Let `B` be the Brownian family
of the frame `g` under the integral map `J`, and let the vector `G` of the closed span lie in the
span of the frame. If the coordinates `⟪g k, G⟫` are the processes `ψ k` cut at a stopping time `τ`,
then a continuous version of `t ↦ J (𝟙_{(0,t]} G)` is `∑ k, ∫ ψ k dB k` up to `τ`. -/
theorem ae_forall_eq_sum_localItoMod {Ω E I κ : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] {z : I → ℝ≥0 → Lp ℝ 2 P} {S : I → Lp E 2 (predMeasure 𝓕 P)}
    {J : Lp E 2 (predMeasure 𝓕 P) →L[ℝ] Lp ℝ 2 P} (hJ : IsIntegralMap z S J)
    (h : HasPredictableRate 𝓕 P z S) (h0 : nullsAlg mΩ P ≤ 𝓕 0) {g : κ → ℝ≥0 × Ω → E}
    (hg : ∀ k, IsUnitBounded 𝓕 (g k)) {T : ℝ≥0}
    (hS : ∀ k, ∀ t ≤ T, bandVector (P := P) (hg k) t ∈ predictableSpan S) {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsFilteredPreBrownian (B k) 𝓕 P) (hBc : ∀ k ω, Continuous fun t ↦ B k t ω)
    (hBe : ∀ k, ∀ t ≤ T, B k t =ᵐ[P] J (bandVector (hg k) t)) {G : Lp E 2 (predMeasure 𝓕 P)}
    (hGg : ∀ᵐ x ∂(predMeasure 𝓕 P), G x = ∑ k, ⟪g k x, G x⟫_ℝ • g k x) {N : ℝ≥0 → Ω → ℝ}
    (hNc : ∀ ω, Continuous fun t ↦ N t ω) (hN : ∀ t ≤ T, N t =ᵐ[P] J (cutTime 0 t G))
    {ψ : κ → ℝ≥0 → Ω → ℝ} (hψ : ∀ k, PathwiseSquareIntegrable 𝓕 T (ψ k)) {τ : Ω → ℝ≥0}
    (hτ : IsStop 𝓕 τ) (hGψ : ∀ k, ∀ᵐ x ∂(predMeasure 𝓕 P),
      (beforeStop τ).indicator (Function.uncurry (ψ k)) x = ⟪g k x, G x⟫_ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, t ≤ τ ω → N t ω = ∑ k, localItoMod (hB k) (hψ k) t ω := by
  -- the integrand cut at the stopping time, as a process and as a class
  let ξ : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ (beforeStop τ).indicator (Function.uncurry (ψ k)) (t, ω)
  have hξ (k : κ) : PathwiseSquareIntegrable 𝓕 T (ξ k) :=
    (hψ k).indicator_beforeStop hτ fun _ ↦ min_le_left _ _
  have hξL (k : κ) : MemLp (Function.uncurry (ξ k)) 2 (trimMeasureT (μ := P) T 𝓕) := by
    rw [trimMeasureT_eq_restrict]
    refine MemLp.restrict _ ((Lp.memLp G).mono (hξ k).predictable.aestronglyMeasurable ?_)
    filter_upwards [hGψ k] with x hx
    refine (congrArg norm hx).le.trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) ((hg k).norm_le x)
  have hφ (k : κ) : (hξL k).toLp _ =ᵐ[trimMeasureT (μ := P) T 𝓕] fun x ↦ ⟪g k x, G x⟫_ℝ := by
    refine (hξL k).coeFn_toLp.trans ?_
    rw [trimMeasureT_eq_restrict]
    exact ae_restrict_of_ae (hGψ k)
  have hall := ae_forall_eq_of_continuousOn T (X := N)
    (Y := fun t ω ↦ ∑ k, itoContinuousMod T (hB k).measurable_eval ((hξL k).toLp _) t ω)
    (ae_of_all _ fun ω ↦ (hNc ω).continuousOn) (by
      filter_upwards [ae_all_iff.2 fun k ↦ itoContinuousMod_continuousOn (hB k) T
        (hB k).measurable_eval (hBc k) ((hξL k).toLp _)] with ω hω
      exact continuousOn_finsetSum _ fun k _ ↦ hω k) fun t ht ↦ by
    filter_upwards [hN t ht, Lp.coeFn_finsetSum Finset.univ fun k ↦
        itoProcessCLM (hB k) T t ((hξL k).toLp _),
      ae_all_iff.2 fun k ↦ itoContinuousMod_modification (hB k) T
        (hB k).measurable_eval (hBc k) ((hξL k).toLp _) ht] with ω h1 h2 h3
    rw [h1, hJ.map_cutTime_eq_sum_itoProcessCLM h h0 hg hS hB hBe hGg ht hφ, h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (h3 k).symm
  have hloc (k : κ) := localItoMod_eq_continuousMod (hB k) (hBc k) (hξ k) ((hξL k).toLp _)
    (hξL k).coeFn_toLp
  have huntil (k : κ) := localItoMod_eq_until (hB k) (hBc k) (hψ k) (hξ k) hτ
    (ae_of_all _ fun ω t ht htτ ↦
      (indicator_of_mem (show (t, ω) ∈ beforeStop τ from ⟨ht.1, htτ⟩)
        (Function.uncurry (ψ k))).symm)
  filter_upwards [hall, ae_all_iff.2 hloc, ae_all_iff.2 huntil] with ω h1 h2 h3 t ht htτ
  rw [h1 t ht]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h3 k t ht htτ, h2 k t ht]

/-- Continuous local martingales `M i` from zero whose brackets are
`⟨M i, M j⟩ t = ∫₀ᵗ ∑ k, σ i k s * σ j k s ds`, for a predictable `σ` that is square integrable on
each bounded interval of time. -/
structure HasMatrixBracket {Ω ι L : Type*} [Fintype L] [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M : ι → ℝ≥0 → Ω → ℝ) (σ : ι → L → ℝ≥0 → Ω → ℝ) :
    Prop where
  adapted : ∀ i, StronglyAdapted 𝓕 (M i)
  continuous : ∀ i ω, Continuous fun t ↦ M i t ω
  zero : ∀ i ω, M i 0 ω = 0
  localMartingale : ∀ i, IsLocalMartingale (M i) 𝓕 P
  integrand : ∀ i k T, PathwiseSquareIntegrable 𝓕 T (σ i k)
  bracket : ∀ i j, IsLocalMartingale (fun t ω ↦ M i t ω * M j t ω
    - driftPath (fun s ω ↦ ∑ k, σ i k s ω * σ j k s ω) t ω) 𝓕 P

variable {Ω ι L : Type*} [Fintype L] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ} {σ : ι → L → ℝ≥0 → Ω → ℝ}

/-- A vector with strongly measurable coordinates is strongly measurable. -/
theorem stronglyMeasurable_toLp {X L : Type*} [Finite L] {m : MeasurableSpace X} {f : L → X → ℝ}
    (hf : ∀ k, StronglyMeasurable (f k)) :
    StronglyMeasurable fun x ↦ (WithLp.toLp 2 fun k ↦ f k x : EuclideanSpace ℝ L) := by
  have := Fintype.ofFinite L
  exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
    (measurable_pi_iff.2 fun k ↦ (hf k).measurable).stronglyMeasurable

/-- The row `i` of the matrix `σ`, as a vector. -/
def matrixRow {Ω ι L : Type*} (σ : ι → L → ℝ≥0 → Ω → ℝ) (i : ι) (x : ℝ≥0 × Ω) :
    EuclideanSpace ℝ L :=
  WithLp.toLp 2 fun k ↦ σ i k x.1 x.2

theorem inner_matrixRow {Ω ι L : Type*} [Fintype L] (σ : ι → L → ℝ≥0 → Ω → ℝ) (i : ι)
    (x : ℝ≥0 × Ω) (e : EuclideanSpace ℝ L) :
    ⟪matrixRow σ i x, e⟫_ℝ = ∑ k, σ i k x.1 x.2 * e k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl

theorem norm_sq_matrixRow {Ω ι L : Type*} [Fintype L] (σ : ι → L → ℝ≥0 → Ω → ℝ) (i : ι)
    (x : ℝ≥0 × Ω) : ‖matrixRow σ i x‖ ^ 2 = ∑ k, σ i k x.1 x.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matrixRow]
  exact Finset.sum_congr rfl fun k _ ↦ (sq _).symm

/-! ### The localising times -/

/-- The energy `∫₀ᵗ ∑ k, σ i k² ds` of the row `i`. -/
def rowEnergy {Ω ι L : Type*} [Fintype L] (σ : ι → L → ℝ≥0 → Ω → ℝ) (i : ι) : ℝ≥0 → Ω → ℝ :=
  driftPath fun s ω ↦ ‖matrixRow σ i (s, ω)‖ ^ 2

theorem rowEnergy_zero {Ω ι L : Type*} [Fintype L] (σ : ι → L → ℝ≥0 → Ω → ℝ) (i : ι) (ω : Ω) :
    rowEnergy σ i 0 ω = 0 := by
  rw [rowEnergy, driftPath, Ioc_self, setIntegral_empty]

section Row

variable (hσ : ∀ i k T, PathwiseSquareIntegrable 𝓕 T (σ i k))
include hσ

theorem stronglyMeasurable_matrixRow (i : ι) : StronglyMeasurable[𝓕.predictable] (matrixRow σ i) :=
  stronglyMeasurable_toLp fun k ↦ (hσ i k 0).predictable

theorem integrable_sq_matrixRow (i : ι) (ω : Ω) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ ‖matrixRow σ i (s, ω)‖ ^ 2) (Ioc 0 T) timeMeasure := by
  simp only [norm_sq_matrixRow]
  exact integrable_finsetSum _ fun k _ ↦ (hσ i k T).integrable_sq ω

theorem rowEnergy_continuous (i : ι) (ω : Ω) : Continuous fun t ↦ rowEnergy σ i t ω :=
  continuous_driftPath_of_integrableOn (b := fun s ω ↦ ‖matrixRow σ i (s, ω)‖ ^ 2)
    (integrable_sq_matrixRow hσ i ω)

theorem rowEnergy_stronglyAdapted (i : ι) : StronglyAdapted 𝓕 (rowEnergy σ i) :=
  stronglyAdapted_driftPath_of_isStronglyPredictable
    (b := fun s ω ↦ ‖matrixRow σ i (s, ω)‖ ^ 2) ((stronglyMeasurable_matrixRow hσ i).norm.pow 2)

/-- The products of two rows have integrable paths. -/
theorem integrableOn_inner_matrixRow (i j : ι) (ω : Ω) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ ⟪matrixRow σ i (s, ω), matrixRow σ j (s, ω)⟫_ℝ) (Ioc 0 T)
      timeMeasure := by
  have hL (i : ι) : MemLp (fun s ↦ matrixRow σ i (s, ω)) 2 (timeMeasure.restrict (Ioc 0 T)) :=
    (memLp_two_iff_integrable_sq_norm (((stronglyMeasurable_matrixRow hσ i).mono
      𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).aestronglyMeasurable).2
        (integrable_sq_matrixRow hσ i ω T)
  exact integrable_inner (hL i) (hL j)

end Row

/-- The first time that `M i`, or the energy of the row `i`, reaches `n + 1`, and at most
`n + 1`. -/
def localStop {Ω ι L : Type*} [Fintype L] (M : ι → ℝ≥0 → Ω → ℝ) (σ : ι → L → ℝ≥0 → Ω → ℝ)
    (p : ι × ℕ) (ω : Ω) : ℝ≥0 :=
  (min ((p.2 + 1 : ℝ≥0) : WithTop ℝ≥0) (min (exitTime (M p.1) (p.2 + 1) ω)
    (exitTime (rowEnergy σ p.1) (p.2 + 1) ω))).untopA

/-- The local martingale `M i` stopped at its `n`-th localising time. -/
def stopped {Ω ι L : Type*} [Fintype L] (M : ι → ℝ≥0 → Ω → ℝ) (σ : ι → L → ℝ≥0 → Ω → ℝ)
    (p : ι × ℕ) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess (M p.1) fun ω ↦ (localStop M σ p ω : WithTop ℝ≥0)

/-- The row `i` cut at the `n`-th localising time of `M i`. -/
def stoppedRow {Ω ι L : Type*} [Fintype L] (M : ι → ℝ≥0 → Ω → ℝ) (σ : ι → L → ℝ≥0 → Ω → ℝ)
    (p : ι × ℕ) : ℝ≥0 × Ω → EuclideanSpace ℝ L :=
  (beforeStop (localStop M σ p)).indicator (matrixRow σ p.1)

omit mΩ in
theorem stopped_apply (p : ι × ℕ) (t : ℝ≥0) (ω : Ω) :
    stopped M σ p t ω = M p.1 (min t (localStop M σ p ω)) ω :=
  stoppedProcess_coe _ _ t ω

omit mΩ in
/-- The product of two rows, each cut at its time, is the product cut at the earlier time. -/
theorem inner_stoppedRow (p q : ι × ℕ) (x : ℝ≥0 × Ω) :
    ⟪stoppedRow M σ p x, stoppedRow M σ q x⟫_ℝ
      = (beforeStop fun ω ↦ min (localStop M σ p ω) (localStop M σ q ω)).indicator
        (fun x ↦ ⟪matrixRow σ p.1 x, matrixRow σ q.1 x⟫_ℝ) x := by
  obtain ⟨s, ω⟩ := x
  simp only [stoppedRow, beforeStop_indicator_apply, indicator_apply, mem_Ioc, le_min_iff]
  by_cases h0 : 0 < s <;> by_cases h1 : s ≤ localStop M σ p ω <;>
    by_cases h2 : s ≤ localStop M σ q ω <;> simp [h0, h1, h2]

namespace HasMatrixBracket

section Local

variable (h : HasMatrixBracket 𝓕 P M σ)
include h

theorem isStop (p : ι × ℕ) : IsStop 𝓕 (localStop M σ p) :=
  isStop_cap ((isStoppingTime_exitTime_of_measurable (fun t ↦ (h.adapted p.1 t).measurable)
    (h.continuous p.1) (p.2 + 1)).min (isStoppingTime_exitTime_of_measurable
      (fun t ↦ (rowEnergy_stronglyAdapted h.integrand p.1 t).measurable)
      (rowEnergy_continuous h.integrand p.1) (p.2 + 1))) _

theorem stop_pos (p : ι × ℕ) (ω : Ω) : 0 < localStop M σ p ω := by
  rw [← WithTop.coe_lt_coe, localStop, coe_untopA_min]
  exact lt_min (WithTop.coe_lt_coe.2 (by positivity))
    (lt_min (bot_lt_exitTime_succ (h.continuous p.1) (h.zero p.1) p.2 ω)
      (bot_lt_exitTime_succ (rowEnergy_continuous h.integrand p.1) (rowEnergy_zero σ p.1) p.2 ω))

/-- The localising times pass every fixed time. -/
theorem eventually_le_stop (i : ι) (t : ℝ≥0) (ω : Ω) :
    ∀ᶠ n in atTop, t ≤ localStop M σ (i, n) ω := by
  have h1 := ((exitTime_tendsto_top (h.continuous i) ω).eventually
    (eventually_gt_nhds (WithTop.coe_lt_top t)))
  have h2 := ((exitTime_tendsto_top (rowEnergy_continuous h.integrand i) ω).eventually
    (eventually_gt_nhds (WithTop.coe_lt_top t)))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h1, (tendsto_add_atTop_nat 1).eventually h2,
    eventually_ge_atTop ⌈t⌉₊] with n h1 h2 h3
  rw [← WithTop.coe_le_coe, localStop, coe_untopA_min]
  refine le_min (WithTop.coe_le_coe.2 ?_) (le_min h1.le h2.le)
  exact (Nat.le_ceil t).trans ((Nat.cast_le.2 h3).trans (le_add_of_nonneg_right zero_le))

theorem abs_le_of_le_stop {p : ι × ℕ} {ω : Ω} {t : ℝ≥0} (ht : t ≤ localStop M σ p ω) :
    |M p.1 t ω| ≤ p.2 + 1 := by
  rw [← WithTop.coe_le_coe, localStop, coe_untopA_min] at ht
  have := abs_le_of_le_exitTime (h.continuous p.1)
    (bot_lt_exitTime_succ (h.continuous p.1) (h.zero p.1) p.2 ω)
    (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
  exact_mod_cast this

theorem rowEnergy_le_of_le_stop {p : ι × ℕ} {ω : Ω} {t : ℝ≥0} (ht : t ≤ localStop M σ p ω) :
    rowEnergy σ p.1 t ω ≤ p.2 + 1 := by
  rw [← WithTop.coe_le_coe, localStop, coe_untopA_min] at ht
  have := abs_le_of_le_exitTime (rowEnergy_continuous h.integrand p.1)
    (bot_lt_exitTime_succ (rowEnergy_continuous h.integrand p.1) (rowEnergy_zero σ p.1) p.2 ω)
    (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact (le_abs_self _).trans (by exact_mod_cast this)

/-! ### The stopped family is square integrable -/

theorem stronglyMeasurable_stoppedRow (p : ι × ℕ) :
    StronglyMeasurable[𝓕.predictable] (stoppedRow M σ p) :=
  (stronglyMeasurable_matrixRow h.integrand p.1).indicator (measurableSet_beforeStop (h.isStop p))

theorem norm_stopped_le (p : ι × ℕ) (t : ℝ≥0) (ω : Ω) : ‖stopped M σ p t ω‖ ≤ p.2 + 1 := by
  rw [stopped_apply]
  exact h.abs_le_of_le_stop (min_le_right _ _)

/-- The bracket is bounded before both localising times. -/
theorem abs_driftPath_inner_le {p q : ι × ℕ} {ω : Ω} {t : ℝ≥0} (hp : t ≤ localStop M σ p ω)
    (hq : t ≤ localStop M σ q ω) :
    |driftPath (fun s ω ↦ ⟪matrixRow σ p.1 (s, ω), matrixRow σ q.1 (s, ω)⟫_ℝ) t ω|
      ≤ p.2 + q.2 + 2 := by
  have h1 := h.rowEnergy_le_of_le_stop hp
  have h2 := h.rowEnergy_le_of_le_stop hq
  have hle : |driftPath (fun s ω ↦ ⟪matrixRow σ p.1 (s, ω), matrixRow σ q.1 (s, ω)⟫_ℝ) t ω|
      ≤ rowEnergy σ p.1 t ω + rowEnergy σ q.1 t ω := by
    simp only [rowEnergy, driftPath]
    rw [← integral_add (integrable_sq_matrixRow h.integrand p.1 ω t)
      (integrable_sq_matrixRow h.integrand q.1 ω t)]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (integrableOn_inner_matrixRow h.integrand p.1 q.1 ω t).abs
      ((integrable_sq_matrixRow h.integrand p.1 ω t).add
        (integrable_sq_matrixRow h.integrand q.1 ω t)) fun s ↦ ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    change _ ≤ ‖matrixRow σ p.1 (s, ω)‖ ^ 2 + ‖matrixRow σ q.1 (s, ω)‖ ^ 2
    nlinarith [sq_nonneg (‖matrixRow σ p.1 (s, ω)‖ - ‖matrixRow σ q.1 (s, ω)‖),
      sq_nonneg ‖matrixRow σ p.1 (s, ω)‖, sq_nonneg ‖matrixRow σ q.1 (s, ω)‖]
  linarith

variable [IsProbabilityMeasure P]

theorem memLp_stoppedRow (p : ι × ℕ) : MemLp (stoppedRow M σ p) 2 (predMeasure 𝓕 P) :=
  memLp_indicator_beforeStop (stronglyMeasurable_matrixRow h.integrand p.1)
    (integrable_sq_matrixRow h.integrand p.1) (h.isStop p)
    fun _ ↦ h.rowEnergy_le_of_le_stop le_rfl

/-- The class of the row cut at a localising time. -/
def stopVector (p : ι × ℕ) : Lp (EuclideanSpace ℝ L) 2 (predMeasure 𝓕 P) :=
  (h.memLp_stoppedRow p).toLp _

theorem coeFn_stopVector (p : ι × ℕ) :
    h.stopVector p =ᵐ[predMeasure 𝓕 P] stoppedRow M σ p := (h.memLp_stoppedRow p).coeFn_toLp

theorem martingale_stopped (p : ι × ℕ) : Martingale (stopped M σ p) 𝓕 P :=
  martingale_stoppedProcess_of_locally_bounded (h.localMartingale p.1) (h.adapted p.1)
    (h.continuous p.1) (h.isStop p).isStoppingTime
    (fun ω ↦ WithTop.coe_lt_coe.2 (h.stop_pos p ω))
    fun _ ↦ ⟨p.2 + 1, fun t _ ω ↦ h.norm_stopped_le p t ω⟩

theorem memLp_stopped (p : ι × ℕ) (t : ℝ≥0) : MemLp (stopped M σ p t) 2 P :=
  MemLp.of_bound (((h.martingale_stopped p).stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
    (p.2 + 1) (ae_of_all _ (h.norm_stopped_le p t))

/-- The class of the martingale stopped at a localising time. -/
def stopProcess (p : ι × ℕ) (t : ℝ≥0) : Lp ℝ 2 P := (h.memLp_stopped p t).toLp _

theorem stopped_ae_eq (p : ι × ℕ) (t : ℝ≥0) : stopped M σ p t =ᵐ[P] h.stopProcess p t :=
  (h.memLp_stopped p t).coeFn_toLp.symm

/-- The product of two stopped martingales, less the stopped bracket, is a martingale. -/
theorem martingale_stopped_mul_sub (p q : ι × ℕ) :
    Martingale (fun t ω ↦ stopped M σ p t ω * stopped M σ q t ω
      - driftPath (fun s ω ↦ ⟪matrixRow σ p.1 (s, ω), matrixRow σ q.1 (s, ω)⟫_ℝ)
        (min t (min (localStop M σ p ω) (localStop M σ q ω))) ω) 𝓕 P := by
  have hp : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  have hc := martingale_mul_stopped_sub (h.adapted p.1) (h.continuous p.1) (h.adapted q.1)
    (h.continuous q.1) (stronglyAdapted_driftPath_of_isStronglyPredictable
      (b := fun s ω ↦ ⟪matrixRow σ p.1 (s, ω), matrixRow σ q.1 (s, ω)⟫_ℝ)
      ((stronglyMeasurable_matrixRow h.integrand p.1).inner
        (stronglyMeasurable_matrixRow h.integrand q.1)))
    (fun ω ↦ continuous_driftPath_of_integrableOn
      (integrableOn_inner_matrixRow h.integrand p.1 q.1 ω))
    (by simp only [inner_matrixRow]; exact h.bracket p.1 q.1)
    (h.isStop p).isStoppingTime (h.isStop q).isStoppingTime
    (fun ω ↦ WithTop.coe_lt_coe.2 (h.stop_pos p ω))
    (fun ω ↦ WithTop.coe_lt_coe.2 (h.stop_pos q ω))
    (h.martingale_stopped p) (h.martingale_stopped q) (C := p.2 + q.2 + 2)
    (fun t ω ↦ (h.norm_stopped_le p t ω).trans (by linarith))
    (fun t ω ↦ (h.norm_stopped_le q t ω).trans (by linarith))
    (fun t ω ↦ by
      simp only [← WithTop.coe_min]
      rw [stoppedProcess_coe]
      exact h.abs_driftPath_inner_le ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _)))
  simp only [← WithTop.coe_min, stoppedProcess_coe _ (fun ω ↦ min _ _)] at hc
  exact hc

/-- **The stopped martingales are a family with predictable rates.** -/
theorem hasPredictableRate : HasPredictableRate 𝓕 P h.stopProcess h.stopVector where
  isL2Martingale p := isL2Martingale_of_martingale (h.martingale_stopped p) (h.stopped_ae_eq p)
  continuous p := ⟨stopped M σ p, (h.martingale_stopped p).stronglyAdapted,
    fun ω ↦ continuous_stoppedProcess (h.continuous p.1) _ ω, h.stopped_ae_eq p⟩
  rate p q s t hst F hF := by
    have hmp := h.stronglyMeasurable_stoppedRow p
    have hmq := h.stronglyMeasurable_stoppedRow q
    set A : ℝ≥0 → Ω → ℝ :=
      driftPath fun s ω ↦ ⟪stoppedRow M σ p (s, ω), stoppedRow M σ q (s, ω)⟫_ℝ with hA
    have hAeq (t : ℝ≥0) (ω : Ω) :
        A t ω = driftPath (fun s ω ↦ ⟪matrixRow σ p.1 (s, ω), matrixRow σ q.1 (s, ω)⟫_ℝ)
          (min t (min (localStop M σ p ω) (localStop M σ q ω))) ω := by
      simp only [hA, inner_stoppedRow]
      exact driftPath_beforeStop (fun ω ↦ min (localStop M σ p ω) (localStop M σ q ω)) _ t ω
    have hAi (t : ℝ≥0) : Integrable (A t) P :=
      integrable_driftPath_inner (h.coeFn_stopVector p) (h.coeFn_stopVector q) t
    have hm := h.martingale_stopped_mul_sub p q
    simp only [← hAeq] at hm
    have hNi (t : ℝ≥0) : Integrable (fun ω ↦ stopped M σ p t ω * stopped M σ q t ω) P :=
      (h.memLp_stopped p t).integrable_mul (h.memLp_stopped q t)
    have hset := hm.setIntegral_eq hst hF
    rw [integral_sub (hNi s).integrableOn (hAi s).integrableOn,
      integral_sub (hNi t).integrableOn (hAi t).integrableOn] at hset
    rw [(isL2Martingale_of_martingale (h.martingale_stopped p) (h.stopped_ae_eq p)).inner_increment
      (isL2Martingale_of_martingale (h.martingale_stopped q) (h.stopped_ae_eq q))
      (h.stopped_ae_eq p) (h.stopped_ae_eq q) hst hF,
      inner_cutRect_eq hmp hmq (h.coeFn_stopVector p) (h.coeFn_stopVector q) (fun ω T ↦ ?_) hst hF,
      integral_sub (hAi t).integrableOn (hAi s).integrableOn]
    · linarith
    have : (fun u ↦ ⟪stoppedRow M σ p (u, ω), stoppedRow M σ q (u, ω)⟫_ℝ)
        = (Ioc 0 (min (localStop M σ p ω) (localStop M σ q ω))).indicator
          fun u ↦ ⟪matrixRow σ p.1 (u, ω), matrixRow σ q.1 (u, ω)⟫_ℝ :=
      funext fun u ↦ inner_stoppedRow p q (u, ω)
    rw [this]
    exact (integrableOn_inner_matrixRow h.integrand p.1 q.1 ω T).indicator measurableSet_Ioc

/-! ### The representation along a frame -/

variable [Countable ι]

/-- At almost every point each row can be read from its stopped versions, one time each. -/
theorem ae_exists_stopVector_eq :
    ∀ᵐ x ∂(predMeasure 𝓕 P), ∀ i, ∃ n, h.stopVector (i, n) x = matrixRow σ i x := by
  filter_upwards [ae_all_iff.2 h.coeFn_stopVector, ae_fst_ne_zero_trim 𝓕] with x hx h0 i
  obtain ⟨n, hn⟩ := (h.eventually_le_stop i x.1 x.2).exists
  refine ⟨n, (hx (i, n)).trans (indicator_of_mem ?_ _)⟩
  exact ⟨pos_iff_ne_zero.2 h0, hn⟩

/-- A bounded predictable vector in the span of the rows lies in the closed span of the stopped
rows. -/
theorem bandVector_mem {g : ℝ≥0 × Ω → EuclideanSpace ℝ L} (hg : IsUnitBounded 𝓕 g)
    (hgS : ∀ᵐ x ∂(predMeasure 𝓕 P), ∀ e, (∀ i, ⟪matrixRow σ i x, e⟫_ℝ = 0) → ⟪g x, e⟫_ℝ = 0)
    (T : ℝ≥0) : bandVector (P := P) hg T ∈ predictableSpan h.stopVector := by
  refine mem_predictableSpan ?_
  filter_upwards [h.ae_exists_stopVector_eq, hgS, coeFn_bandVector (P := P) hg T]
    with x h1 h2 h3 e he
  have hge : ⟪g x, e⟫_ℝ = 0 := h2 e fun i ↦ by
    obtain ⟨n, hn⟩ := h1 i
    rw [← hn]
    exact he (i, n)
  rw [h3]
  by_cases hx : x ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · rw [indicator_of_mem hx, hge]
  · rw [indicator_of_notMem hx, inner_zero_left]

/-- **Representation along a frame.** Let the predictable orthonormal vectors `g k` be in the span
of the rows of `σ` at almost every point, and let `𝓕` contain the measurable `P`-null sets. Then
there is one Brownian family `B` for `𝓕` with `M i = ∑ k, ∫ ⟪g k, σ i⟫ dB k` for each row `i` that
is a combination of the `g k` at almost every point. -/
theorem exists_brownianFamily_frame (h0 : nullsAlg mΩ P ≤ 𝓕 0) {K : Type*} [Fintype K]
    {g : K → ℝ≥0 × Ω → EuclideanSpace ℝ L} (hg : IsPredictableFrame 𝓕 g)
    (hgS : ∀ k, ∀ᵐ x ∂(predMeasure 𝓕 P), ∀ e,
      (∀ i, ⟪matrixRow σ i x, e⟫_ℝ = 0) → ⟪g k x, e⟫_ℝ = 0) :
    ∃ (B : K → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B 𝓕 P),
      (∀ k ω, Continuous fun t ↦ B k t ω) ∧ (∀ k ω, B k 0 ω = 0) ∧
      ∀ i, (∀ᵐ x ∂(predMeasure 𝓕 P),
          matrixRow σ i x = ∑ k, ⟪g k x, matrixRow σ i x⟫_ℝ • g k x) →
        ∀ (T : ℝ≥0) (ψ : K → ℝ≥0 → Ω → ℝ) (hψ : ∀ k, PathwiseSquareIntegrable 𝓕 T (ψ k)),
          (∀ k t ω, ψ k t ω = ⟪g k (t, ω), matrixRow σ i (t, ω)⟫_ℝ) →
          ∀ᵐ ω ∂P, ∀ t ≤ T, M i t ω = ∑ k, localItoMod (hB.filtered k) (hψ k) t ω := by
  have hr := h.hasPredictableRate
  obtain ⟨J, hJ⟩ := hr.exists_isIntegralMap
  have hS (k : K) (T : ℝ≥0) := h.bandVector_mem (hg.isUnitBounded k) (hgS k) T
  obtain ⟨B, hB, hBc, hB0, hBe⟩ := hJ.exists_brownianFamily hr h0 hg hS
  refine ⟨B, hB, hBc, hB0, fun i hSg T ψ hψ hψg ↦ ?_⟩
  -- the representation up to the `n`-th localising time
  have key (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, t ≤ localStop M σ (i, n) ω →
      M i t ω = ∑ k, localItoMod (hB.filtered k) (hψ k) t ω := by
    have hrow : ∀ᵐ x ∂(predMeasure 𝓕 P), h.stopVector (i, n) x
        = ∑ k, ⟪g k x, h.stopVector (i, n) x⟫_ℝ • g k x := by
      filter_upwards [h.coeFn_stopVector (i, n), hSg] with x h1 h2
      rw [h1, stoppedRow]
      by_cases hx : x ∈ beforeStop (localStop M σ (i, n))
      · rw [indicator_of_mem hx]
        exact h2
      · rw [indicator_of_notMem hx]
        simp
    have hfst (t : ℝ≥0) : stopped M σ (i, n) t =ᵐ[P] J (cutTime 0 t (h.stopVector (i, n))) := by
      have hz : J (cutTime 0 t (h.stopVector (i, n)))
          = h.stopProcess (i, n) t - h.stopProcess (i, n) 0 :=
        (hJ.map_rect ⟨(i, n), 0, t, zero_le, univ, MeasurableSet.univ⟩).trans (cutEvent_univ _)
      rw [hz]
      filter_upwards [h.stopped_ae_eq (i, n) t, h.stopped_ae_eq (i, n) 0,
        Lp.coeFn_sub (h.stopProcess (i, n) t) (h.stopProcess (i, n) 0)] with ω h1 h2 h3
      rw [h3, Pi.sub_apply, ← h1, ← h2, stopped_apply (t := 0), min_eq_left zero_le, h.zero,
        sub_zero]
    filter_upwards [ae_forall_eq_sum_localItoMod hJ hr h0 (fun k ↦ hg.isUnitBounded k)
      (N := stopped M σ (i, n)) (fun k t _ ↦ hS k t) hB.filtered hBc (fun k t _ ↦ hBe k t) hrow
      (continuous_stoppedProcess (h.continuous i) _) (fun t _ ↦ hfst t) hψ (h.isStop (i, n))
      fun k ↦ by
        filter_upwards [h.coeFn_stopVector (i, n)] with x hx
        rw [hx, stoppedRow]
        by_cases hx : x ∈ beforeStop (localStop M σ (i, n))
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          exact hψg k x.1 x.2
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_right]]
      with ω hω t ht htτ
    rw [← hω t ht htτ, stopped_apply, min_eq_left htτ]
  filter_upwards [ae_all_iff.2 key] with ω hω t ht
  obtain ⟨n, hn⟩ := (h.eventually_le_stop i t ω).exists
  exact hω n t ht hn

end Local

/-! ### The representation on the given space -/

variable [IsProbabilityMeasure P] [Countable ι] (h : HasMatrixBracket 𝓕 P M σ)
include h

/-- **Doob's representation on the given space.** Let the map `y ↦ (∑ k, σ i k * y k)_i` be
injective at almost every point for the measure `ds × P` on the predictable sets, and let `𝓕`
contain the measurable `P`-null sets. Then the `M i` are Itô integrals of the rows of `σ` against
one Brownian family for `𝓕`. A square `σ` that is invertible at almost every point satisfies the
condition. There may be infinitely many rows, but only countably many: with
`ι = ℝ≥0`, one column and `σ i t = 1` if `t = i`, else `0`, the map is injective at every time while
all the brackets vanish, so `M i = 0` is a solution, and `Ω` may be a single point. -/
theorem exists_brownianFamily (h0 : nullsAlg mΩ P ≤ 𝓕 0)
    (hinj : ∀ᵐ x ∂(predMeasure 𝓕 P), ∀ y : L → ℝ, (∀ i, ∑ k, σ i k x.1 x.2 * y k = 0) → y = 0) :
    ∃ (B : L → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B 𝓕 P),
      (∀ k ω, Continuous fun t ↦ B k t ω) ∧ (∀ k ω, B k 0 ω = 0) ∧
      ∀ T i, ∀ᵐ ω ∂P, ∀ t ≤ T,
        M i t ω = ∑ k, localItoMod (hB.filtered k) (h.integrand i k T) t ω := by
  classical
  let b := EuclideanSpace.basisFun L ℝ
  obtain ⟨B, hB, hBc, hB0, hrep⟩ := h.exists_brownianFamily_frame h0 (g := fun k _ ↦ b k)
    ⟨fun k ↦ stronglyMeasurable_const, fun k _ ↦ b.norm_eq_one k,
      fun k l hkl _ ↦ b.inner_eq_zero hkl⟩ fun k ↦ by
    filter_upwards [hinj] with x hx e he
    have hzero := hx (fun k ↦ e k) fun i ↦ (inner_matrixRow σ i x e).symm.trans (he i)
    have he0 : e = 0 := by
      ext k
      exact congrFun hzero k
    rw [he0, inner_zero_right]
  exact ⟨B, hB, hBc, hB0, fun T i ↦ hrep i (ae_of_all _ fun x ↦ (b.sum_repr' _).symm) T (σ i)
    (fun k ↦ h.integrand i k T)
    fun k t ω ↦ (EuclideanSpace.basisFun_inner _ _ (matrixRow σ i (t, ω)) k).symm⟩

end HasMatrixBracket

/-! ### The converse -/

section Converse

variable [IsProbabilityMeasure P] {κ : Type*} {B : κ → ℝ≥0 → Ω → ℝ}


/-- **A Brownian family, frozen at `T`, is a family with predictable rates**: those of the vectors
`g k` of any predictable orthonormal family, on `(0, T]`. -/
theorem hasPredictableRate_of_isBrownianFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ k ω, Continuous fun t ↦ B k t ω) {g : κ → ℝ≥0 × Ω → E}
    (hg : IsPredictableFrame 𝓕 g) (T : ℝ≥0) :
    HasPredictableRate 𝓕 P (fun k t ↦ (hB.memLp k (min t T)).toLp _)
      fun k ↦ bandVector (hg.isUnitBounded k) T := by
  have hmart (k : κ) : Martingale (fun t ↦ B k (min t T)) 𝓕 P :=
    have := hB.filtered k
    martingale_min_of_martingale (IsPreBrownianReal.isMartingale (B k) 𝓕 P) T
  have hae (k : κ) (t : ℝ≥0) : B k (min t T) =ᵐ[P] (hB.memLp k (min t T)).toLp _ :=
    (hB.memLp k (min t T)).coeFn_toLp.symm
  have hL2 (k : κ) := isL2Martingale_of_martingale (hmart k) (hae k)
  refine ⟨hL2, fun k l s t hst F hF ↦ ?_, fun k ↦
    ⟨_, (hmart k).stronglyAdapted, fun ω ↦ (hBc k ω).comp (continuous_id.min continuous_const),
      hae k⟩⟩
  -- the covariation of `B k` and `B l` is `c t`, with `c = ⟪g k, g l⟫`
  obtain ⟨c, hc, hm⟩ : ∃ c : ℝ, (∀ x, ⟪g k x, g l x⟫_ℝ = c) ∧
      Martingale (fun t ω ↦ B k t ω * B l t ω - c * t) 𝓕 P := by
    rcases eq_or_ne k l with rfl | hkl
    · have := (hB.filtered k).squareSubTime_isMartingale
      exact ⟨1, fun x ↦ by rw [real_inner_self_eq_norm_sq, hg.norm_eq, one_pow],
        by simpa only [one_mul, ← sq] using this⟩
    · exact ⟨0, hg.inner_eq k l hkl, by simpa using hB.martingale_mul hkl⟩
  have hset := (martingale_min_of_martingale hm T).setIntegral_eq hst hF
  have hNi (t : ℝ≥0) : Integrable (fun ω ↦ B k (min t T) ω * B l (min t T) ω) P :=
    (hB.memLp k _).integrable_mul (hB.memLp l _)
  rw [integral_sub (hNi s).integrableOn (integrable_const _).integrableOn,
    integral_sub (hNi t).integrableOn (integrable_const _).integrableOn, setIntegral_const,
    setIntegral_const] at hset
  rw [(hL2 k).inner_increment (hL2 l) (hae k) (hae l) hst hF]
  have hR := measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) 0 T MeasurableSet.univ
  have hrate : ⟪cutRect t hF (bandVector (P := P) (hg.isUnitBounded k) T),
      bandVector (hg.isUnitBounded l) T⟫_ℝ = P.real F * (c * (min t T - min s T)) := by
    refine (inner_indicatorLpTwoCLM (measurableSet_predictable_Ioc_prod s t hF) _ _).trans ?_
    have hae : (fun x ↦ ⟪bandVector (P := P) (hg.isUnitBounded k) T x,
        bandVector (P := P) (hg.isUnitBounded l) T x⟫_ℝ)
        =ᵐ[predMeasure 𝓕 P] (Ioc 0 T ×ˢ (univ : Set Ω)).indicator fun _ ↦ c := by
      filter_upwards [coeFn_bandVector (P := P) (hg.isUnitBounded k) T,
        coeFn_bandVector (P := P) (hg.isUnitBounded l) T] with x h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ Ioc 0 T ×ˢ (univ : Set Ω)
      · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, hc]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx,
          inner_zero_left]
    rw [setIntegral_congr_ae (measurableSet_predictable_Ioc_prod s t hF) (hae.mono fun x hx _ ↦ hx),
      setIntegral_indicator hR, prod_inter_prod, Ioc_inter_Ioc, max_eq_left (zero_le (a := s)),
      inter_univ, setIntegral_const, measureReal_def, predMeasure_rect hF, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal', smul_eq_mul, ← measureReal_def]
    have : max (((min t T : ℝ≥0) : ℝ) - s) 0 = (min t T : ℝ≥0) - (min s T : ℝ≥0) := by
      rcases le_total s T with hs | hs
      · rw [min_eq_left hs, max_eq_left (sub_nonneg.2 (NNReal.coe_le_coe.2 (le_min hst hs)))]
      · rw [min_eq_right hs, min_eq_right (hs.trans hst), sub_self,
          max_eq_right (sub_nonpos.2 (NNReal.coe_le_coe.2 hs))]
    rw [this]
    push_cast
    ring
  rw [hrate]
  simp only [smul_eq_mul, NNReal.coe_min] at hset ⊢
  linarith

/-- The converse for finitely many rows: all of them are stopped together. -/
private theorem hasMatrixBracket_of_finite [Finite ι] (h0 : nullsAlg mΩ P ≤ 𝓕 0)
    {B : L → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ k ω, Continuous fun t ↦ B k t ω) (hM : ∀ i, StronglyAdapted 𝓕 (M i))
    (hMc : ∀ i ω, Continuous fun t ↦ M i t ω) (hM0 : ∀ i ω, M i 0 ω = 0)
    (hσ : ∀ i k T, PathwiseSquareIntegrable 𝓕 T (σ i k))
    (hrep : ∀ T i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      M i t ω = ∑ k, localItoMod (hB.filtered k) (hσ i k T) t ω) :
    HasMatrixBracket 𝓕 P M σ := by
  have := Fintype.ofFinite ι
  let b := EuclideanSpace.basisFun L ℝ
  have hg : IsPredictableFrame 𝓕 fun (k : L) (_ : ℝ≥0 × Ω) ↦ b k :=
    ⟨fun k ↦ stronglyMeasurable_const, fun k _ ↦ b.norm_eq_one k,
      fun k l hkl _ ↦ b.inner_eq_zero hkl⟩
  -- the localising times: the first time that the total energy reaches `n + 1`, capped at `n + 1`
  set E : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, rowEnergy σ i t ω with hE
  have hEc (ω : Ω) : Continuous fun t ↦ E t ω :=
    continuous_finsetSum _ fun i _ ↦ rowEnergy_continuous hσ i ω
  have hEa (t : ℝ≥0) : Measurable[𝓕 t] (E t) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (rowEnergy_stronglyAdapted hσ i t).measurable
  have hE0 (ω : Ω) : E 0 ω = 0 := Finset.sum_eq_zero fun i _ ↦ rowEnergy_zero σ i ω
  let ρ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min ((n : ℝ≥0) : WithTop ℝ≥0) (exitTime E (n + 1) ω)
  have hρ : IsLocalizingSequence 𝓕 ρ P :=
    (isLocalizingSequence_natCast 𝓕 P).min (isLocalizingSequence_exitTime_succ hEa hEc)
  let r (n : ℕ) (ω : Ω) : ℝ≥0 := (ρ n ω).untopA
  have hr (n : ℕ) (ω : Ω) : (r n ω : WithTop ℝ≥0) = ρ n ω := coe_untopA_min _ _
  have hrs (n : ℕ) : IsStop 𝓕 (r n) :=
    isStop_cap ((isLocalizingSequence_exitTime_succ (μ := P) hEa hEc).isStoppingTime n) _
  let v (n : ℕ) (i : ι) : ℝ≥0 × Ω → EuclideanSpace ℝ L :=
    (beforeStop (r n)).indicator (matrixRow σ i)
  have hvm (n : ℕ) (i : ι) : StronglyMeasurable[𝓕.predictable] (v n i) :=
    (stronglyMeasurable_matrixRow hσ i).indicator (measurableSet_beforeStop (hrs n))
  have hvi (n : ℕ) (i j : ι) (x : ℝ≥0 × Ω) : ⟪v n i x, v n j x⟫_ℝ
      = (beforeStop (r n)).indicator (fun x ↦ ⟪matrixRow σ i x, matrixRow σ j x⟫_ℝ) x := by
    by_cases hx : x ∈ beforeStop (r n)
    · simp only [v, indicator_of_mem hx]
    · simp only [v, indicator_of_notMem hx, inner_zero_left]
  have hvL (n : ℕ) (i : ι) : MemLp (v n i) 2 (predMeasure 𝓕 P) := by
    refine memLp_indicator_beforeStop (stronglyMeasurable_matrixRow hσ i)
      (integrable_sq_matrixRow hσ i) (hrs n) (C := n + 1) fun ω ↦ ?_
    have h1 : rowEnergy σ i (r n ω) ω ≤ E (r n ω) ω :=
      Finset.single_le_sum (f := fun i ↦ rowEnergy σ i (r n ω) ω)
        (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 := abs_le_of_le_exitTime hEc (bot_lt_exitTime_succ hEc hE0 n ω)
      ((hr n ω).le.trans (min_le_right _ _))
    exact h1.trans ((le_abs_self _).trans (by exact_mod_cast h2))
  -- up to the `n`-th time the `M i` are square integrable martingales with rates
  have key (n : ℕ) : ∃ N : ι → ℝ≥0 → Ω → ℝ, (∀ i ω, Continuous fun t ↦ N i t ω) ∧
      (∀ i, Martingale (N i) 𝓕 P) ∧
      (∀ i j, Martingale (fun t ω ↦ N i t ω * N j t ω
        - driftPath (fun s ω ↦ ⟪v n i (s, ω), v n j (s, ω)⟫_ℝ) t ω) 𝓕 P) ∧
      ∀ i, ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ ρ n ω → M i u ω = N i u ω := by
    have hrate := hasPredictableRate_of_isBrownianFamily hB hBc hg (n : ℝ≥0)
    obtain ⟨J, hJ⟩ := hrate.exists_isIntegralMap
    have hrect (k : L) {t : ℝ≥0} (ht : t ≤ n) : rectVector
        (fun k ↦ bandVector (P := P) (hg.isUnitBounded k) (n : ℝ≥0))
          ⟨k, 0, t, zero_le, univ, MeasurableSet.univ⟩ = bandVector (hg.isUnitBounded k) t :=
      cutTime_bandVector (hg.isUnitBounded k) ht
    have hS (k : L) (t : ℝ≥0) (ht : t ≤ n) : bandVector (P := P) (hg.isUnitBounded k) t
        ∈ predictableSpan fun k ↦ bandVector (P := P) (hg.isUnitBounded k) (n : ℝ≥0) :=
      hrect k ht ▸ rectVector_mem _ _
    have hBe (k : L) (t : ℝ≥0) (ht : t ≤ n) :
        B k t =ᵐ[P] J (bandVector (hg.isUnitBounded k) t) := by
      rw [← hrect k ht, hJ.map_rect, rectIncrement, cutEvent_univ]
      filter_upwards [Lp.coeFn_sub ((hB.memLp k (min t n)).toLp _)
        ((hB.memLp k (min 0 (n : ℝ≥0))).toLp _), (hB.memLp k (min t n)).coeFn_toLp,
        (hB.memLp k (min 0 (n : ℝ≥0))).coeFn_toLp, (hB.law k).eval_zero_ae_eq_zero]
        with ω h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, min_eq_left ht, min_eq_left zero_le, h4, sub_zero]
    let G (i : ι) : Lp (EuclideanSpace ℝ L) 2 (predMeasure 𝓕 P) := (hvL n i).toLp _
    have hGv (i : ι) : G i =ᵐ[predMeasure 𝓕 P] v n i := (hvL n i).coeFn_toLp
    have hG (i : ι) : G i
        ∈ predictableSpan fun k ↦ bandVector (P := P) (hg.isUnitBounded k) (n : ℝ≥0) := by
      refine mem_predictableSpan ?_
      filter_upwards [hGv i, ae_all_iff.2 fun k ↦
        coeFn_bandVector (P := P) (hg.isUnitBounded k) (n : ℝ≥0)] with x h1 h2 e he
      rw [h1]
      by_cases hx : x ∈ beforeStop (r n)
      · have hxn : x ∈ Ioc 0 (n : ℝ≥0) ×ˢ (univ : Set Ω) :=
          ⟨⟨hx.1, hx.2.trans (WithTop.coe_le_coe.1 ((hr n x.2).le.trans (min_le_left _ _)))⟩,
            mem_univ _⟩
        have he0 : e = 0 := by
          ext k
          have := he k
          rwa [h2 k, indicator_of_mem hxn, EuclideanSpace.basisFun_inner] at this
        rw [he0, inner_zero_right]
      · rw [show v n i x = 0 from indicator_of_notMem hx _, inner_zero_left]
    choose N hN hNc hN0 hNe using fun i ↦ hJ.exists_continuous_version hrate h0 (hG i)
    have hL2 (i : ι) := hJ.isL2Martingale hrate (hG i)
    refine ⟨N, hNc, fun i ↦ (hL2 i).martingale (hN i) (hNe i), fun i j ↦ ?_, fun i ↦ ?_⟩
    · refine (hL2 i).martingale_mul_sub (hL2 j) (hN i) (hN j) (hNe i) (hNe j)
        (stronglyAdapted_driftPath_of_isStronglyPredictable
          (b := fun s ω ↦ ⟪v n i (s, ω), v n j (s, ω)⟫_ℝ) ((hvm n i).inner (hvm n j)))
        (integrable_driftPath_inner (hGv i) (hGv j)) fun s t hst F hF ↦ ?_
      rw [hJ.inner_increment_map (hG i) (hG j) hst hF]
      refine inner_cutRect_eq (hvm n i) (hvm n j) (hGv i) (hGv j) (fun ω T ↦ ?_) hst hF
      simp only [hvi, beforeStop_indicator_apply]
      exact (integrableOn_inner_matrixRow hσ i j ω T).indicator measurableSet_Ioc
    · filter_upwards [hrep n i, ae_forall_eq_sum_localItoMod hJ hrate h0
        (fun k ↦ hg.isUnitBounded k) hS hB.filtered hBc hBe
        (ae_of_all _ fun x ↦ (b.sum_repr' (G i x)).symm) (hNc i) (fun t _ ↦ hNe i t)
        (fun k ↦ hσ i k n) (hrs n) fun k ↦ by
          filter_upwards [hGv i] with x hx
          rw [hx]
          by_cases hx : x ∈ beforeStop (r n)
          · rw [show v n i x = matrixRow σ i x from indicator_of_mem hx _, indicator_of_mem hx]
            exact (EuclideanSpace.basisFun_inner _ _ (matrixRow σ i x) k).symm
          · rw [show v n i x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx,
              inner_zero_right]] with ω h1 h2 u hu
      have hun : u ≤ n := WithTop.coe_le_coe.1 (hu.trans (min_le_left _ _))
      rw [h1 u hun, h2 u hun (WithTop.coe_le_coe.1 (hu.trans (hr n ω).ge))]
  choose N hNc hNm hNN hNe using key
  have hloc {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
      {Y : ℕ → ℝ≥0 → Ω → ℝ} (hY : ∀ n, Martingale (Y n) 𝓕 P)
      (hYc : ∀ n ω, Continuous fun t ↦ Y n t ω)
      (hXY : ∀ n, ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ ρ n ω → X u ω = Y n u ω) :
      IsLocalMartingale X 𝓕 P :=
    ⟨ρ, hρ, fun n ↦ ⟨martingale_stoppedProcess_of_ae_eq (hρ.isStoppingTime n) hX
      (fun ω ↦ (hXc ω).isCadlag.isRightContinuous) (hY n)
      (fun ω ↦ (hYc n ω).isCadlag.isRightContinuous) ((hXY n).mono fun _ h _ ↦ h),
      isStable_isCadlag X (fun ω ↦ (hXc ω).isCadlag) _ (hρ.isStoppingTime n)⟩⟩
  refine ⟨hM, hMc, hM0, fun i ↦ hloc (hM i) (hMc i) (fun n ↦ hNm n i) (fun n ↦ hNc n i)
    fun n ↦ hNe n i, hσ, fun i j ↦ ?_⟩
  have hAc (ω : Ω) := continuous_driftPath_of_integrableOn
    (b := fun s ω ↦ ⟪matrixRow σ i (s, ω), matrixRow σ j (s, ω)⟫_ℝ)
      (integrableOn_inner_matrixRow hσ i j ω)
  have hAv (n : ℕ) (u : ℝ≥0) (ω : Ω) :
      driftPath (fun s ω ↦ ⟪v n i (s, ω), v n j (s, ω)⟫_ℝ) u ω
        = driftPath (fun s ω ↦ ⟪matrixRow σ i (s, ω), matrixRow σ j (s, ω)⟫_ℝ)
          (min u (r n ω)) ω := by
    simp only [hvi]
    exact driftPath_beforeStop (r n) _ u ω
  have := hloc (X := fun t ω ↦ M i t ω * M j t ω
      - driftPath (fun s ω ↦ ⟪matrixRow σ i (s, ω), matrixRow σ j (s, ω)⟫_ℝ) t ω)
    (fun t ↦ ((hM i t).mul (hM j t)).sub (stronglyAdapted_driftPath_of_isStronglyPredictable
      (b := fun s ω ↦ ⟪matrixRow σ i (s, ω), matrixRow σ j (s, ω)⟫_ℝ)
      ((stronglyMeasurable_matrixRow hσ i).inner (stronglyMeasurable_matrixRow hσ j)) t))
    (fun ω ↦ ((hMc i ω).mul (hMc j ω)).sub (hAc ω)) (fun n ↦ hNN n i j)
    (fun n ω ↦ by
      refine ((hNc n i ω).mul (hNc n j ω)).sub ?_
      simp only [hAv]
      exact (hAc ω).comp (continuous_id.min continuous_const)) fun n ↦ by
      filter_upwards [hNe n i, hNe n j] with ω h1 h2 u hu
      rw [h1 u hu, h2 u hu, hAv, min_eq_left (WithTop.coe_le_coe.1 (hu.trans (hr n ω).ge))]
  simp only [inner_matrixRow] at this
  exact this

/-- **The converse.** Itô integrals of the rows of `σ` against one Brownian family have the brackets
`∫ σ σᵀ ds`, whatever the rank of `σ`. The rows may be uncountable in number. -/
theorem hasMatrixBracket_of_isBrownianFamily (h0 : nullsAlg mΩ P ≤ 𝓕 0)
    {B : L → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B 𝓕 P)
    (hBc : ∀ k ω, Continuous fun t ↦ B k t ω) (hM : ∀ i, StronglyAdapted 𝓕 (M i))
    (hMc : ∀ i ω, Continuous fun t ↦ M i t ω) (hM0 : ∀ i ω, M i 0 ω = 0)
    (hσ : ∀ i k T, PathwiseSquareIntegrable 𝓕 T (σ i k))
    (hrep : ∀ T i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      M i t ω = ∑ k, localItoMod (hB.filtered k) (hσ i k T) t ω) :
    HasMatrixBracket 𝓕 P M σ := by
  have hpair (i j : ι) := hasMatrixBracket_of_finite (M := fun l ↦ M (![i, j] l))
    (σ := fun l ↦ σ (![i, j] l)) h0 hB hBc (fun l ↦ hM _) (fun l ↦ hMc _) (fun l ↦ hM0 _)
    (fun l ↦ hσ _) fun T l ↦ hrep T _
  exact ⟨hM, hMc, hM0, fun i ↦ (hpair i i).localMartingale 0, hσ,
    fun i j ↦ (hpair i j).bracket 0 1⟩

/-- **Brackets `∫ σ σᵀ ds` and Itô integrals of `σ` are the same thing**, for countably many
continuous adapted processes from zero and a matrix `σ` that is injective at almost every point. -/
theorem hasMatrixBracket_iff_exists_brownianFamily [Countable ι] (h0 : nullsAlg mΩ P ≤ 𝓕 0)
    (hM : ∀ i, StronglyAdapted 𝓕 (M i)) (hMc : ∀ i ω, Continuous fun t ↦ M i t ω)
    (hM0 : ∀ i ω, M i 0 ω = 0) (hσ : ∀ i k T, PathwiseSquareIntegrable 𝓕 T (σ i k))
    (hinj : ∀ᵐ x ∂(predMeasure 𝓕 P), ∀ y : L → ℝ, (∀ i, ∑ k, σ i k x.1 x.2 * y k = 0) → y = 0) :
    HasMatrixBracket 𝓕 P M σ ↔
      ∃ (B : L → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B 𝓕 P),
        (∀ k ω, Continuous fun t ↦ B k t ω) ∧
        ∀ T i, ∀ᵐ ω ∂P, ∀ t ≤ T,
          M i t ω = ∑ k, localItoMod (hB.filtered k) (hσ i k T) t ω := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB, hBc, h⟩ ↦
    hasMatrixBracket_of_isBrownianFamily h0 hB hBc hM hMc hM0 hσ h⟩
  obtain ⟨B, hB, hBc, -, hrep⟩ := h.exists_brownianFamily h0 hinj
  exact ⟨B, hB, hBc, hrep⟩

end Converse

end MathFinLib.FilteredIto
