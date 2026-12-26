/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.BassPlanShape
public import MathFinLib.Probability.Brownian.MartingaleRepresentation
public import MathFinLib.Probability.Brownian.Ito.Filtered.AdaptedMultiplier
public import MathFinLib.Probability.Brownian.Ito.Filtered.IntegralCovariation
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoIntegralProcess
public import MathFinLib.Probability.Brownian.BrownianMarkov
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
public import MathFinLib.Probability.Dependence.IndepPast

/-!
# The Bass martingale

Among the martingales `M₁ = M₀ + ∫₀¹ φ dW` with `M₀ ~ μ` and `M₁ ~ ν`, the Bass martingale
maximises `E ∫₀¹ φ dt`: it is `E[f (a M₀ + W 1) | ℱ t]` for a nondecreasing `f` and a measurable
`a`. Here `W` is any pre-Brownian motion for the filtration `ℱ`, and `μ`, `ν` are laws on `ℝ` with
second moments, in convex order, forming an irreducible pair. The static problem is the optimal
Bass plan of `Probability/Laws/WeakTransport/BassPlanShape`.

## Main definitions

* `MathFinLib.IsItoMartingaleBetween`: `M₀ + ∫ φ dW` starts with law `μ` and ends with law `ν`.
* `MathFinLib.bassLaw`: the law of `(X, f (a X + Z), Z)`.

## Main results

* `MathFinLib.IsItoMartingaleBetween.integral_eq`: `E ∫₀¹ φ dt = E[M₁ W 1]`.
* `MathFinLib.IsItoMartingaleBetween.isBassPlan`: every such martingale gives a Bass plan, whose
  transport cost determines the objective (`integral_sq_sub`).
* `MathFinLib.exists_itoIntegralCLM_eq_comp_prodMk`: a function of an initial value and of `W T`
  whose average over the noise vanishes is an Itô integral.
* `MathFinLib.IsBassPlan.exists_isItoMartingaleBetween`: a Bass plan given by `f` and `a` is
  realised on every space that carries the Brownian motion and the initial value.
* `MathFinLib.bass_martingale`: existence, optimality, the equality case and uniqueness in law.

## References

* [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale Benamou–Brenier:
  a probabilistic perspective*][BackhoffBeiglbockHuesmannKallblad2020]

## Tags

Bass martingale, martingale optimal transport, Benamou–Brenier, Brownian motion,
martingale representation, MSC 60G44, MSC 60H05, MSC 49Q22, MSC 91G20
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 (natFiltration stronglyAdapted_natFiltration)
open scoped ENNReal NNReal InnerProductSpace

namespace MathFinLib

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ ν : Measure ℝ} {M₀ X : Ω → ℝ}

/-! ### The Brownian motion -/

omit [IsProbabilityMeasure P] in
/-- A variable known at time `0` is independent of any family of values of the Brownian
motion. -/
theorem indepFun_brownian_of_measurable_zero {E : Type*} {mE : MeasurableSpace E} {X : Ω → E}
    (hW : IsFilteredPreBrownian W ℱ P) (hX : Measurable[ℱ 0] X) {ι : Type*} (τ : ι → ℝ≥0) :
    IndepFun X (fun ω i ↦ W (τ i) ω) P :=
  ((FilteredIto.IsBrownianFamily.singleton hW).indepFun_paths_of_measurable_zero
    hX).comp (φ := id) (ψ := fun (w : Unit → ℝ≥0 → ℝ) i ↦ w () (τ i)) measurable_id
    (by fun_prop)

/-- A variable known at time `0` and `W T` have the product law. -/
lemma measurePreserving_prodMk_brownian (hW : IsFilteredPreBrownian W ℱ P)
    (hX : Measurable[ℱ 0] X) (T : ℝ≥0) :
    MeasurePreserving (fun ω ↦ (X ω, W T ω)) P ((P.map X).prod (gaussianReal 0 T)) := by
  have hXm : Measurable X := hX.mono (ℱ.le 0) le_rfl
  have h1 := hW.toIsPreBrownianReal.hasLaw_eval T
  have hind : IndepFun X (W T) P :=
    (indepFun_brownian_of_measurable_zero hW hX fun _ : Unit ↦ T).comp measurable_id
      (measurable_pi_apply ())
  refine ⟨hXm.prodMk (hW.measurable_eval T), ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable h1.aemeasurable).1 hind, h1.map_eq]

/-! ### The Itô representation of a function of the initial value and `W 1` -/

private lemma isClosed_range_itoIntegralCLM (hW : IsFilteredPreBrownian W ℱ P) (T : ℝ≥0) :
    IsClosed (LinearMap.range (itoIntegralCLM hW T).toLinearMap : Set (Lp ℝ 2 P)) :=
  (AddMonoidHomClass.isometry_of_norm (itoIntegralCLM hW T)
    (itoIntegralCLM_norm hW T)).isClosedEmbedding.isClosed_range

/-- The range of the terminal Itô integral contains the integrals taken in the natural filtration
of a continuous modification of the driver. -/
private lemma itoIntegralCLM_natural_mem_range (hW : IsFilteredPreBrownian W ℱ P)
    {W' : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (W' t)) (heq : ∀ t, W' t =ᵐ[P] W t)
    (hW' : IsFilteredPreBrownian W' (natFiltration hm) P)
    (T : ℝ≥0) (φ : Lp ℝ 2 (trimMeasureT (μ := P) T (natFiltration hm))) :
    itoIntegralCLM hW' T φ ∈ LinearMap.range (itoIntegralCLM hW T).toLinearMap := by
  set K := LinearMap.range (itoIntegralCLM hW T).toLinearMap with hK
  have hKc : IsClosed (K : Set (Lp ℝ 2 P)) := isClosed_range_itoIntegralCLM hW T
  have hle (a : ℝ≥0) : natFiltration hm a ≤ eventuallyMeasurableSpace (ℱ a) (ae P) := by
    refine iSup₂_le fun s hs ↦ ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨W s ⁻¹' B, ℱ.mono hs _ ((hW.stronglyAdapted s).measurable hB), (heq s).preimage B⟩
  have hrect : Submodule.span ℝ (rectangleIndicators (μ := P) T (natFiltration hm))
      ≤ K.comap (itoIntegralCLM hW' T).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, hab, hb1, F, hF, rfl⟩
    obtain ⟨G, hG, hFG⟩ := hle a F hF
    refine ⟨simpleAssemblyT (μ := P) T ℱ (FilteredIto.iocSPT ℱ hab hb1 hG),
      Lp.ext ?_⟩
    simp only [ContinuousLinearMap.coe_coe, itoIntegralCLM_simpleAssembly]
    filter_upwards [(FilteredIto.memLp_itoSimple hW
        (FilteredIto.iocSPT ℱ hab hb1 hG).val).coeFn_toLp,
      (FilteredIto.memLp_itoSimple hW'
        (FilteredIto.iocSPT (natFiltration hm) hab hb1 hF).val).coeFn_toLp,
      hFG, heq a, heq b] with ω h1 h2 h3 ha hb
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [FilteredIto.itoSimple_iocSPT, FilteredIto.itoSimple_iocSPT]
    by_cases hω : ω ∈ F
    · rw [indicator_of_mem (show ω ∈ G from h3.1 hω), indicator_of_mem hω, ha, hb]
    · rw [indicator_of_notMem (show ω ∉ G from fun h ↦ hω (h3.2 h)), indicator_of_notMem hω]
  have h := closure_minimal hrect (hKc.preimage (itoIntegralCLM hW' T).continuous)
  exact h (dense_span_rectangleIndicators T (natFiltration hm) φ)

/-- The centred indicator of an event of `W T` is an Itô integral against `W`, in any filtration
for which `W` is a Brownian motion. -/
theorem exists_itoIntegralCLM_eq_indicator_sub (hW : IsFilteredPreBrownian W ℱ P) (T : ℝ≥0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ), (itoIntegralCLM hW T φ : Ω → ℝ) =ᵐ[P]
      fun ω ↦ B.indicator 1 (W T ω) - (gaussianReal 0 T).real B := by
  have h := hW.toIsPreBrownianReal
  set W' := h.mk W
  have hm : ∀ t, Measurable (W' t) := h.measurable_mk
  have heq : ∀ t, W' t =ᵐ[P] W t := h.mk_ae_eq
  have hpre : IsPreBrownianReal W' P := h.isBrownianReal_mk.toIsPreBrownianReal
  have hW' := hpre.isFilteredPreBrownian hm
  have hset : MeasurableSet (W' T ⁻¹' B) := hm T hB
  set F : Lp ℝ 2 P := indicatorConstLp 2 hset (measure_ne_top P _) 1
  have hF : (F : Ω → ℝ) =ᵐ[P] (W' T ⁻¹' B).indicator fun _ ↦ 1 := indicatorConstLp_coeFn
  have hFm : AEStronglyMeasurable[natFiltration hm T] F P := by
    refine AEStronglyMeasurable.congr (StronglyMeasurable.aestronglyMeasurable ?_) hF.symm
    exact stronglyMeasurable_const.indicator
      ((stronglyAdapted_natFiltration hm T).measurable hB)
  obtain ⟨ψ, hψ, -⟩ := exists_itoIntegral_representation hpre hm h.continuous_mk T F hFm
  obtain ⟨φ, hφ⟩ := itoIntegralCLM_natural_mem_range hW hm heq hW' T ψ
  have hint : ∫ x, F x ∂P = (gaussianReal 0 T).real B := by
    rw [integral_congr_ae hF, integral_indicator_const _ hset, smul_eq_mul, mul_one,
      ← (hpre.hasLaw_eval T).map_eq, map_measureReal_apply (hm T) hB]
  refine ⟨φ, ?_⟩
  rw [show itoIntegralCLM hW T φ = _ from hφ]
  filter_upwards [hψ, hF, heq T] with ω h1 h2 h3
  rw [h2, hint] at h1
  have h4 : (W' T ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω = B.indicator 1 (W T ω) := by
    rw [← h3]
    rfl
  rw [← h4, h1]
  exact (add_sub_cancel_left _ _).symm

/-- A square-integrable function of a variable known at time `0` and of `W T`, whose average over
the noise vanishes, is an Itô integral. -/
theorem exists_itoIntegralCLM_eq_comp_prodMk (hW : IsFilteredPreBrownian W ℱ P)
    (hX : Measurable[ℱ 0] X) (T : ℝ≥0) {h : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 ((P.map X).prod (gaussianReal 0 T)))
    (h0 : ∀ᵐ x ∂P.map X, ∫ z, h (x, z) ∂gaussianReal 0 T = 0) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := P) T ℱ),
      (itoIntegralCLM hW T φ : Ω → ℝ) =ᵐ[P] fun ω ↦ h (X ω, W T ω) := by
  have hXm : Measurable X := hX.mono (ℱ.le 0) le_rfl
  set I := itoIntegralCLM hW T with hI
  set ρ := (P.map X).prod (gaussianReal 0 T) with hρ
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  set Φ : Ω → ℝ × ℝ := fun ω ↦ (X ω, W T ω) with hΦdef
  have hΦ : MeasurePreserving Φ P ρ := measurePreserving_prodMk_brownian hW hX T
  set K := LinearMap.range I.toLinearMap with hK
  have hKc : IsClosed (K : Set (Lp ℝ 2 P)) := isClosed_range_itoIntegralCLM hW T
  set E₀ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (lpMeas ℝ ℝ (ℱ 0) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (ℱ.le 0))
  set S : Submodule ℝ (Lp ℝ 2 P) := K.comap (ContinuousLinearMap.id ℝ _ - E₀).toLinearMap
  have hSc : IsClosed (S : Set (Lp ℝ 2 P)) :=
    hKc.preimage (ContinuousLinearMap.id ℝ _ - E₀).continuous
  have hE (ξ : Lp ℝ 2 P) : (E₀ ξ : Ω → ℝ) =ᵐ[P] P[ξ | ℱ 0] := by
    have h := (Lp.memLp ξ).condExpL2_ae_eq_condExp (𝕜 := ℝ) (ℱ.le 0)
    rwa [Lp.toLp_coeFn] at h
  have hEI (φ) : E₀ (I φ) = 0 := by
    refine Lp.ext ((hE _).trans ((itoProcessCLM_ae_eq_condExp hW T 0 φ).symm.trans ?_))
    rw [itoProcessCLM_zero_time]
  have hKS (φ) : I φ ∈ S := by
    change I φ - E₀ (I φ) ∈ K
    rw [hEI, sub_zero]
    exact ⟨φ, rfl⟩
  have h0S (ξ : Lp ℝ 2 P) (hξ : AEStronglyMeasurable[ℱ 0] ξ P) : ξ ∈ S := by
    have : E₀ ξ = ξ := Lp.ext ((hE ξ).trans (condExp_of_aestronglyMeasurable' (ℱ.le 0) hξ
      ((Lp.memLp ξ).integrable one_le_two)))
    change ξ - E₀ ξ ∈ K
    rw [this, sub_self]
    exact zero_mem K
  let ξ (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) : Lp ℝ 2 P :=
    indicatorConstLp 2 (hΦ.measurable hs) (measure_ne_top P _) 1
  have hξ (s) (hs : MeasurableSet s) :
      (ξ s hs : Ω → ℝ) =ᵐ[P] (Φ ⁻¹' s).indicator fun _ ↦ 1 := indicatorConstLp_coeFn
  have hsets : ∀ s (hs : MeasurableSet s), ξ s hs ∈ S := by
    refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · simp [ξ]
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      obtain ⟨ψ, hψ⟩ := exists_itoIntegralCLM_eq_indicator_sub hW T hB
      set Z : Ω → ℝ := (X ⁻¹' A).indicator 1 with hZ
      have hZm : Measurable[ℱ 0] Z := measurable_const.indicator (hX hA)
      have hZb (ω) : |Z ω| ≤ 1 := by
        by_cases hω : ω ∈ X ⁻¹' A <;> simp [hZ, hω]
      have hψ0 : ∀ᵐ p ∂trimMeasureT (μ := P) T ℱ, p.1 ≤ 0 → ψ p = 0 := by
        filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := P) T ℱ] with p hp h
        exact absurd hp.1 (not_lt.2 h)
      have hmul := FilteredIto.itoIntegralCLM_smulAdapted hW T 0 Z hZm 1 hZb ψ hψ0
      have hZ2 : MemLp Z 2 P :=
        MemLp.of_bound (hZm.mono (ℱ.le 0) le_rfl).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by simpa using hZb ω)
      set c := (gaussianReal 0 T).real B
      have hc : c • hZ2.toLp Z ∈ S := by
        refine S.smul_mem c (h0S _ ?_)
        exact hZm.stronglyMeasurable.aestronglyMeasurable.congr hZ2.coeFn_toLp.symm
      convert S.add_mem (hKS (FilteredIto.smulAdapted T 0 Z hZm 1 hZb ψ)) hc
      refine Lp.ext ?_
      filter_upwards [hξ _ (hA.prod hB), hmul, hψ, Lp.coeFn_add
          (I (FilteredIto.smulAdapted T 0 Z hZm 1 hZb ψ)) (c • hZ2.toLp Z),
        Lp.coeFn_smul c (hZ2.toLp Z), hZ2.coeFn_toLp] with ω h1 h2 h3 h4 h5 h6
      rw [h1, h4, Pi.add_apply, h5, Pi.smul_apply, h6, h2, h3, smul_eq_mul]
      by_cases ha : X ω ∈ A <;> by_cases hb : W T ω ∈ B <;> simp [hZ, hΦdef, ha, hb, c]
    · intro s hs ih
      have h1 : Lp.const 2 P (1 : ℝ) ∈ S :=
        h0S _ (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 P (1 : ℝ)).symm)
      convert S.sub_mem h1 ih
      refine Lp.ext ?_
      filter_upwards [hξ _ hs.compl, hξ _ hs, Lp.coeFn_sub (Lp.const 2 P (1 : ℝ)) (ξ s hs),
        Lp.coeFn_const 2 P (1 : ℝ)] with ω h1 h2 h3 h4
      rw [h1, h3, Pi.sub_apply, h4, h2]
      by_cases hω : Φ ω ∈ s <;> simp [hω]
    · intro f hd hf ih
      have hU (n : ℕ) : MeasurableSet (accumulate f n) := .biUnion (to_countable _) fun i _ ↦ hf i
      have hmem (n : ℕ) : ξ _ (hU n) ∈ S := by
        induction n with
        | zero => simpa [ξ, accumulate_zero_nat] using ih 0
        | succ n ihn =>
          have hdisj : Disjoint (Φ ⁻¹' accumulate f n) (Φ ⁻¹' f (n + 1)) :=
            (disjoint_accumulate hd n.lt_succ_self).preimage Φ
          have : ξ _ (hU (n + 1)) = ξ _ (hU n) + ξ _ (hf (n + 1)) := by
            refine Eq.trans ?_ (indicatorConstLp_disjoint_union (hΦ.measurable (hU n))
              (hΦ.measurable (hf (n + 1))) (measure_ne_top P _) (measure_ne_top P _) hdisj 1)
            simp only [ξ, accumulate_succ, preimage_union]
          rw [this]
          exact S.add_mem ihn (ih _)
      refine hSc.mem_of_tendsto (b := atTop) (f := fun n ↦ ξ _ (hU n)) ?_
        (Eventually.of_forall hmem)
      refine tendsto_indicatorConstLp_set (by norm_num) ?_
      have hsub (n : ℕ) : accumulate f n ⊆ ⋃ i, f i := accumulate_subset_iUnion n
      have hlim : Tendsto (fun n ↦ P (Φ ⁻¹' ((⋃ i, f i) \ accumulate f n))) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := P)
          (s := fun n ↦ Φ ⁻¹' ((⋃ i, f i) \ accumulate f n))
          (fun n ↦ (hΦ.measurable ((MeasurableSet.iUnion hf).diff (hU n))).nullMeasurableSet)
          (fun m n hmn ↦ preimage_mono (sdiff_subset_sdiff_right (monotone_accumulate hmn)))
          ⟨0, measure_ne_top P _⟩
        have he : ⋂ n, Φ ⁻¹' ((⋃ i, f i) \ accumulate f n) = ∅ := by
          rw [← preimage_iInter, ← sdiff_iUnion, iUnion_accumulate, Set.sdiff_self]
          rfl
        rwa [he, measure_empty] at h
      refine hlim.congr fun n ↦ ?_
      rw [symmDiff_of_le (preimage_mono (hsub n)), preimage_sdiff]
  set J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Φ hΦ
  have hJ (g : Lp ℝ 2 ρ) : J g ∈ S := by
    refine Lp.induction (p := 2) (by norm_num) (motive := fun g ↦ J g ∈ S) ?_ ?_
      (hSc.preimage J.continuous) g
    · intro c s hs hμs
      have : J (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c) = c • ξ s hs := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c
            : Lp ℝ 2 ρ) hΦ, hΦ.quasiMeasurePreserving.ae_eq_comp
            (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)),
          Lp.coeFn_smul c (ξ s hs), hξ s hs] with ω h1 h2 h3 h4
        refine h1.trans (h2.trans ?_)
        rw [h3, Pi.smul_apply, h4]
        by_cases hω : Φ ω ∈ s <;> simp [hω]
      rw [this]
      exact S.smul_mem c (hsets s hs)
    · intro f g hf hg _ hfS hgS
      rw [map_add]
      exact S.add_mem hfS hgS
  obtain ⟨φ, hφ⟩ := hJ (hh.toLp h)
  have hval : (J (hh.toLp h) : Ω → ℝ) =ᵐ[P] fun ω ↦ h (Φ ω) :=
    (Lp.coeFn_compMeasurePreserving _ hΦ).trans
      (hΦ.quasiMeasurePreserving.ae_eq_comp hh.coeFn_toLp)
  have hhΦ : MemLp (fun ω ↦ h (Φ ω)) 2 P := hh.comp_measurePreserving hΦ
  have hzero : E₀ (J (hh.toLp h)) = 0 := by
    have hcond : P[fun ω ↦ h (Φ ω) | ℱ 0] =ᵐ[P] 0 := by
      obtain ⟨g, hg, hgh⟩ := hh.aestronglyMeasurable
      have hgΦ : (fun ω ↦ h (Φ ω)) =ᵐ[P] fun ω ↦ g (X ω, W T ω) :=
        hΦ.quasiMeasurePreserving.ae_eq_comp hgh
      have hlaw := hW.toIsPreBrownianReal.hasLaw_eval T
      have hind : Indep (MeasurableSpace.comap (W T) inferInstance) (ℱ 0) P := by
        have h3 := (indepFun_brownian_of_measurable_zero (X := id) (mE := ℱ 0) hW (fun _ h ↦ h)
          fun _ : Unit ↦ T).comp measurable_id (measurable_pi_apply ())
        exact (indep_of_indep_of_le_left h3
          fun s hs ↦ ⟨s, hs, rfl⟩).symm
      have hfr := condExp_comp_prodMk_of_indep (P := P) (ℱ.le 0) hX hlaw.aemeasurable hind hg
        ((hhΦ.integrable one_le_two).congr hgΦ)
      refine (condExp_congr_ae hgΦ).trans (hfr.trans ?_)
      have h0' : ∀ᵐ x ∂P.map X, ∫ z, g (x, z) ∂gaussianReal 0 T = 0 := by
        filter_upwards [h0, Measure.ae_ae_of_ae_prod hgh] with x hx hx'
        rwa [← integral_congr_ae hx']
      filter_upwards [ae_of_ae_map hXm.aemeasurable h0'] with ω hω
      rwa [hlaw.map_eq]
    exact Lp.ext ((hE _).trans ((condExp_congr_ae hval).trans
      (hcond.trans (Lp.coeFn_zero ℝ 2 P).symm)))
  have hφ' : I φ = J (hh.toLp h) := by
    refine hφ.trans ?_
    change J (hh.toLp h) - E₀ (J (hh.toLp h)) = J (hh.toLp h)
    rw [hzero, sub_zero]
  exact ⟨φ, hφ' ▸ hval⟩

/-! ### Martingales between two laws -/

/-- `M₀ + ∫ φ dW` on `[0, 1]` is a martingale starting with law `μ` and ending with law `ν`. -/
structure IsItoMartingaleBetween (hW : IsFilteredPreBrownian W ℱ P) (μ ν : Measure ℝ)
    (M₀ : Ω → ℝ) (φ : Lp ℝ 2 (trimMeasureT (μ := P) 1 ℱ)) : Prop where
  /-- The initial value is known at time `0`. -/
  measurable_zero : Measurable[ℱ 0] M₀
  /-- The initial value has law `μ`. -/
  map_zero : P.map M₀ = μ
  /-- The terminal value has law `ν`. -/
  map_one : P.map (fun ω ↦ M₀ ω + itoIntegralCLM hW 1 φ ω) = ν

namespace IsItoMartingaleBetween

variable {hW : IsFilteredPreBrownian W ℱ P} {φ : Lp ℝ 2 (trimMeasureT (μ := P) 1 ℱ)}

private lemma memLp_zero (h : IsItoMartingaleBetween hW μ ν M₀ φ) (hμ : MemLp id 2 μ) :
    MemLp M₀ 2 P :=
  (h.map_zero.symm ▸ hμ : MemLp id 2 (P.map M₀)).comp_of_map
    (h.measurable_zero.mono (ℱ.le 0) le_rfl).aemeasurable

/-- **The objective of a martingale** is its correlation with the driver:
`E ∫₀¹ φ dt = E[M₁ W₁]`. -/
theorem integral_eq (h : IsItoMartingaleBetween hW μ ν M₀ φ) (hμ : MemLp id 2 μ) :
    ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ
      = ∫ ω, (M₀ ω + itoIntegralCLM hW 1 φ ω) * W 1 ω ∂P := by
  set I := itoIntegralCLM hW 1 with hI
  set one := FilteredIto.oneKernel (μ := P) (ℱ := ℱ) 1
  have hone : (I one : Ω → ℝ) =ᵐ[P] W 1 := by
    rw [hI, ← itoProcessCLM_terminal_eq hW]
    refine (FilteredIto.itoProcessCLM_oneKernel hW 1 1 le_rfl).trans ?_
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    simp [h0]
  have hinner : ⟪I φ, I one⟫_ℝ = ⟪φ, one⟫_ℝ :=
    (LinearIsometry.mk I.toLinearMap (itoIntegralCLM_norm hW 1)).inner_map_map φ one
  have h1 : ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ = ∫ ω, I φ ω * W 1 ω ∂P := by
    rw [L2.inner_def, L2.inner_def] at hinner
    refine (integral_congr_ae ?_).trans (hinner.symm.trans (integral_congr_ae ?_))
    · filter_upwards [FilteredIto.coeFn_oneKernel (μ := P) (ℱ := ℱ) 1] with p hp
      simp [one, hp]
    · filter_upwards [hone] with ω hω
      simp [hω, mul_comm]
  have hM₀ := h.memLp_zero hμ
  have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 1
  have hW1 : MemLp (W 1) 2 P := ItoIntegralBrownian.memLp_eval hW 1
  have h2 : ∫ ω, M₀ ω * W 1 ω ∂P = 0 := by
    have hind : IndepFun M₀ (W 1) P :=
      (indepFun_brownian_of_measurable_zero hW h.measurable_zero fun _ : Unit ↦ 1).comp
        measurable_id (measurable_pi_apply ())
    rw [hind.integral_fun_mul_eq_mul_integral hM₀.aestronglyMeasurable hW1.aestronglyMeasurable,
      hlaw.integral_eq, integral_id_gaussianReal, mul_zero]
  simp only [add_mul]
  have hA : Integrable (fun ω ↦ M₀ ω * W 1 ω) P := hM₀.integrable_mul hW1
  have hB : Integrable (fun ω ↦ I φ ω * W 1 ω) P := (Lp.memLp (I φ)).integrable_mul hW1
  rw [integral_add hA hB, h2, zero_add, h1]

/-- The initial value, the terminal value and `W 1` of a martingale between `μ` and `ν` have a
Bass plan as their law. -/
theorem isBassPlan (h : IsItoMartingaleBetween hW μ ν M₀ φ) (hμ : MemLp id 2 μ) :
    IsBassPlan μ ν (P.map fun ω ↦ (M₀ ω, M₀ ω + itoIntegralCLM hW 1 φ ω, W 1 ω)) := by
  set I := itoIntegralCLM hW 1 with hI
  have hM₀m : Measurable M₀ := h.measurable_zero.mono (ℱ.le 0) le_rfl
  have hIm : Measurable (I φ : Ω → ℝ) := (Lp.stronglyMeasurable (I φ)).measurable
  set T : Ω → ℝ × ℝ × ℝ := fun ω ↦ (M₀ ω, M₀ ω + I φ ω, W 1 ω) with hTdef
  have hT : Measurable T := hM₀m.prodMk ((hM₀m.add hIm).prodMk (hW.measurable_eval 1))
  have hM₀i : Integrable M₀ P := (h.memLp_zero hμ).integrable one_le_two
  have hIi : Integrable (I φ) P := (Lp.memLp (I φ)).integrable one_le_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hT]
    exact h.map_zero
  · rw [Measure.map_map (by fun_prop) hT]
    exact h.map_one
  · rw [Measure.map_map (by fun_prop) hT, ← h.map_zero]
    exact (measurePreserving_prodMk_brownian hW h.measurable_zero 1).map_eq
  have hcond : P[(I φ : Ω → ℝ) | ℱ 0] =ᵐ[P] 0 := by
    refine (itoProcessCLM_ae_eq_condExp hW 1 0 φ).symm.trans ?_
    rw [itoProcessCLM_zero_time]
    exact Lp.coeFn_zero ℝ 2 P
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ × ℝ → ℝ) inferInstance
      ≤ Prod.instMeasurableSpace :=
    measurable_fst.comap_le
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hf1 : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.1) (P.map T) :=
    (integrable_map_measure (by fun_prop) hT.aemeasurable).2 hM₀i
  have hf2 : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (P.map T) :=
    (integrable_map_measure (by fun_prop) hT.aemeasurable).2 (hM₀i.add hIi)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf2 (fun _ _ _ ↦ hf1.integrableOn)
    ?_ (comap_measurable Prod.fst).stronglyMeasurable.aestronglyMeasurable).symm
  rintro _ ⟨A, hA, rfl⟩ -
  rw [setIntegral_map (measurable_fst hA) (by fun_prop) hT.aemeasurable,
    setIntegral_map (measurable_fst hA) (by fun_prop) hT.aemeasurable]
  have hpre : T ⁻¹' (Prod.fst ⁻¹' A) = M₀ ⁻¹' A := rfl
  have hAm : MeasurableSet[ℱ 0] (M₀ ⁻¹' A) := h.measurable_zero hA
  have hzero : ∫ ω in M₀ ⁻¹' A, I φ ω ∂P = 0 := by
    rw [← setIntegral_condExp (ℱ.le 0) hIi hAm]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae hcond)
  rw [hpre]
  exact ((integral_add hM₀i.integrableOn hIi.integrableOn).trans (by rw [hzero, add_zero])).symm

/-- The transport cost of the Bass plan of a martingale determines its objective. -/
theorem integral_sq_sub (h : IsItoMartingaleBetween hW μ ν M₀ φ) (hμ : MemLp id 2 μ) :
    ∫ p, (p.2.1 - p.2.2) ^ 2 ∂(P.map fun ω ↦ (M₀ ω, M₀ ω + itoIntegralCLM hW 1 φ ω, W 1 ω))
      = (∫ y, y ^ 2 ∂ν) + 1 - 2 * ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ := by
  have hM₀m : Measurable M₀ := h.measurable_zero.mono (ℱ.le 0) le_rfl
  have hIm : Measurable (itoIntegralCLM hW 1 φ : Ω → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  set M : Ω → ℝ := fun ω ↦ M₀ ω + itoIntegralCLM hW 1 φ ω with hMdef
  have hMm : Measurable M := hM₀m.add hIm
  have hM : MemLp M 2 P := (h.memLp_zero hμ).add (Lp.memLp _)
  have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 1
  have hW1 : MemLp (W 1) 2 P := ItoIntegralBrownian.memLp_eval hW 1
  have hsqM : ∫ ω, M ω ^ 2 ∂P = ∫ y, y ^ 2 ∂ν := by
    rw [← h.map_one, integral_map hMm.aemeasurable (by fun_prop)]
  have hsqW : ∫ ω, W 1 ω ^ 2 ∂P = 1 := by
    have h1 : ∫ ω, W 1 ω ^ 2 ∂P = ∫ y, y ^ 2 ∂gaussianReal 0 1 := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
    have h2 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at h2
    exact h1.trans h2.symm
  rw [integral_map (hM₀m.prodMk (hMm.prodMk (hW.measurable_eval 1))).aemeasurable (by fun_prop),
    h.integral_eq hμ]
  have hA : Integrable (fun ω ↦ M ω ^ 2) P := hM.integrable_sq
  have hB : Integrable (fun ω ↦ W 1 ω ^ 2) P := hW1.integrable_sq
  have hC : Integrable (fun ω ↦ M ω * W 1 ω) P := hM.integrable_mul hW1
  have he : (fun ω ↦ (M ω - W 1 ω) ^ 2)
      = fun ω ↦ M ω ^ 2 + W 1 ω ^ 2 - 2 * (M ω * W 1 ω) := by
    funext ω
    ring
  change ∫ ω, (M ω - W 1 ω) ^ 2 ∂P = _ - 2 * ∫ ω, M ω * W 1 ω ∂P
  rw [he, integral_sub (f := fun ω ↦ M ω ^ 2 + W 1 ω ^ 2) (hA.add hB) (hC.const_mul 2),
    integral_add hA hB, integral_const_mul, hsqM, hsqW]

end IsItoMartingaleBetween

/-! ### Bass plans given by a monotone function -/

/-- The law of `(X, f (a X + Z), Z)` for `X ~ μ` and an independent standard normal `Z`. This is
meant for measurable `f` and `a`: otherwise it is the zero measure by convention. -/
def bassLaw (μ : Measure ℝ) (f a : ℝ → ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (μ.prod (gaussianReal 0 1)).map fun p ↦ (p.1, f (a p.1 + p.2), p.2)

variable {f a : ℝ → ℝ} {Θ : Measure (ℝ × ℝ × ℝ)}

/-- A Bass plan whose target is `f (a X + Z)` is the law `bassLaw μ f a`. -/
theorem IsBassPlan.eq_bassLaw (h : IsBassPlan μ ν Θ) (hf : Measurable f) (ha : Measurable a)
    (hae : ∀ᵐ p ∂Θ, p.2.1 = f (a p.1 + p.2.2)) : Θ = bassLaw μ f a := by
  rw [bassLaw, ← h.map_noise, Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_id.symm.trans (Measure.map_congr ?_))
  filter_upwards [hae] with p hp
  exact Prod.ext rfl (Prod.ext hp rfl)

private lemma map_eq_of_isBassPlan (h : IsBassPlan μ ν (bassLaw μ f a)) (hf : Measurable f)
    (ha : Measurable a) :
    (μ.prod (gaussianReal 0 1)).map (fun p ↦ f (a p.1 + p.2)) = ν := by
  rw [← h.map_snd, bassLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- In a Bass plan given by `f` and `a`, the average of `f (a x + Z)` is `x`. -/
theorem IsBassPlan.ae_integral_eq [IsProbabilityMeasure μ] (h : IsBassPlan μ ν (bassLaw μ f a))
    (hf : Measurable f) (ha : Measurable a) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∀ᵐ x ∂μ, ∫ z, f (a x + z) ∂gaussianReal 0 1 = x := by
  set ρ := μ.prod (gaussianReal 0 1) with hρ
  set T : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, f (a p.1 + p.2), p.2)
  have hT : Measurable T := by fun_prop
  have hg : Measurable fun p : ℝ × ℝ ↦ f (a p.1 + p.2) := by fun_prop
  have hgi : Integrable (fun p : ℝ × ℝ ↦ f (a p.1 + p.2)) ρ := by
    have h2 : MemLp id 2 (ρ.map fun p ↦ f (a p.1 + p.2)) :=
      (map_eq_of_isBassPlan h hf ha).symm ▸ hν
    exact (h2.comp_of_map hg.aemeasurable).integrable one_le_two
  have hxi : Integrable id μ := hμ.integrable one_le_two
  have hfi : Integrable (fun p : ℝ × ℝ ↦ p.1) ρ := hxi.comp_fst _
  have : IsProbabilityMeasure (bassLaw μ f a) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hΘ2 : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (bassLaw μ f a) :=
    (integrable_map_measure (by fun_prop) hT.aemeasurable).2 hgi
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ × ℝ → ℝ) inferInstance
      ≤ Prod.instMeasurableSpace :=
    measurable_fst.comap_le
  have hF : Integrable (fun x ↦ (∫ z, f (a x + z) ∂gaussianReal 0 1) - x) μ :=
    hgi.integral_prod_left.sub hxi
  have hzero : ∀ᵐ x ∂μ, (∫ z, f (a x + z) ∂gaussianReal 0 1) - x = 0 := by
    refine hF.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ ↦ ?_
    have h1 : ∫ p in Prod.fst ⁻¹' A, p.2.1 ∂bassLaw μ f a
        = ∫ p in Prod.fst ⁻¹' A, p.1 ∂bassLaw μ f a := by
      rw [← setIntegral_condExp hm hΘ2 ⟨A, hA, rfl⟩]
      exact setIntegral_congr_ae (measurable_fst hA) (h.condExp_eq.mono fun _ hp _ ↦ hp)
    rw [bassLaw, setIntegral_map (measurable_fst hA) (by fun_prop) hT.aemeasurable,
      setIntegral_map (measurable_fst hA) (by fun_prop) hT.aemeasurable] at h1
    have hpre : T ⁻¹' (Prod.fst ⁻¹' A) = A ×ˢ univ := by
      ext p
      simp [T]
    rw [hpre] at h1
    have h2 : ∫ p in A ×ˢ univ, f (a p.1 + p.2) ∂ρ
        = ∫ x in A, ∫ z, f (a x + z) ∂gaussianReal 0 1 ∂μ := by
      rw [hρ, setIntegral_prod _ hgi.integrableOn]
      simp
    have h3 : ∫ p in A ×ˢ univ, p.1 ∂ρ = ∫ x in A, x ∂μ := by
      rw [hρ, setIntegral_prod _ hfi.integrableOn]
      simp
    have h4 : ∫ x in A, ((∫ z, f (a x + z) ∂gaussianReal 0 1) - x) ∂μ
        = (∫ x in A, ∫ z, f (a x + z) ∂gaussianReal 0 1 ∂μ) - ∫ x in A, x ∂μ :=
      integral_sub hgi.integral_prod_left.integrableOn hxi.integrableOn
    rw [h4, ← h2, ← h3, sub_eq_zero]
    exact h1
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.1 hx

/-- **A Bass plan given by `f` and `a` is realised** on every filtered space that carries a
Brownian motion and an initial value of law `μ`: the terminal value is `f (a M₀ + W₁)`. -/
theorem IsBassPlan.exists_isItoMartingaleBetween [IsProbabilityMeasure μ]
    (h : IsBassPlan μ ν (bassLaw μ f a)) (hf : Measurable f) (ha : Measurable a)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hW : IsFilteredPreBrownian W ℱ P)
    (hX : Measurable[ℱ 0] X) (hXμ : P.map X = μ) :
    ∃ φ, IsItoMartingaleBetween hW μ ν X φ ∧
      (fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω) =ᵐ[P] fun ω ↦ f (a (X ω) + W 1 ω) := by
  have hg : Measurable fun p : ℝ × ℝ ↦ f (a p.1 + p.2) := by fun_prop
  have hlaw := map_eq_of_isBassPlan h hf ha
  have hg2 : MemLp (fun p : ℝ × ℝ ↦ f (a p.1 + p.2)) 2 (μ.prod (gaussianReal 0 1)) :=
    (hlaw.symm ▸ hν : MemLp id 2 (_)).comp_of_map hg.aemeasurable
  have hbar := h.ae_integral_eq hf ha hμ hν
  obtain ⟨φ, hφ⟩ := exists_itoIntegralCLM_eq_comp_prodMk hW hX 1
    (h := fun p ↦ f (a p.1 + p.2) - p.1) (by rw [hXμ]; exact hg2.sub (hμ.comp_fst _)) (by
      rw [hXμ]
      filter_upwards [hbar, (hg2.integrable one_le_two).prod_right_ae] with x hx hi
      rw [integral_sub hi (integrable_const _), hx]
      simp)
  have hM : (fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω) =ᵐ[P] fun ω ↦ f (a (X ω) + W 1 ω) := by
    filter_upwards [hφ] with ω hω
    rw [hω]
    ring
  refine ⟨φ, ⟨hX, hXμ, ?_⟩, hM⟩
  have hT := measurePreserving_prodMk_brownian hW hX 1
  rw [hXμ] at hT
  rw [Measure.map_congr hM, ← hlaw, ← hT.map_eq, Measure.map_map hg hT.measurable]
  rfl

/-- The value at time `t ≤ 1` of a martingale that ends at `f (a M₀ + W 1)`. -/
private lemma condExp_terminal {hW : IsFilteredPreBrownian W ℱ P}
    {φ : Lp ℝ 2 (trimMeasureT (μ := P) 1 ℱ)} (h : IsItoMartingaleBetween hW μ ν X φ)
    (hf : Measurable f) (ha : Measurable a) (hμ : MemLp id 2 μ)
    (hM : (fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω) =ᵐ[P] fun ω ↦ f (a (X ω) + W 1 ω))
    {t : ℝ≥0} (ht : t ≤ 1) :
    P[fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ z, f (a (X ω) + W t ω + Real.sqrt (1 - t) * z) ∂gaussianReal 0 1 := by
  have hi : Integrable (fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω) P :=
    ((h.memLp_zero hμ).add (Lp.memLp _)).integrable one_le_two
  have h' := condExp_comp_add_brownian hW ht (Y := fun ω ↦ a (X ω))
    (ha.comp (h.measurable_zero.mono (ℱ.mono zero_le) le_rfl)) hf (hi.congr hM)
  rw [NNReal.coe_one] at h'
  exact (condExp_congr_ae hM).trans h'

/-- The finite-dimensional laws of a martingale that ends at `f (a M₀ + W 1)` are determined by
`μ` and the law of the Brownian motion. -/
private lemma map_condExp_terminal {hW : IsFilteredPreBrownian W ℱ P}
    {φ : Lp ℝ 2 (trimMeasureT (μ := P) 1 ℱ)} (h : IsItoMartingaleBetween hW μ ν X φ)
    (hf : Measurable f) (ha : Measurable a) (hμ : MemLp id 2 μ)
    (hM : (fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω) =ᵐ[P] fun ω ↦ f (a (X ω) + W 1 ω))
    {n : ℕ} {τ : Fin n → ℝ≥0} (hτ : ∀ i, τ i ≤ 1) :
    P.map (fun ω i ↦ P[fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω | ℱ (τ i)] ω)
      = (μ.prod (P.map fun ω i ↦ W (τ i) ω)).map fun p i ↦
          ∫ z, f (a p.1 + p.2 i + Real.sqrt (1 - τ i) * z) ∂gaussianReal 0 1 := by
  set F : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun p i ↦
    ∫ z, f (a p.1 + p.2 i + Real.sqrt (1 - τ i) * z) ∂gaussianReal 0 1
  have hF : Measurable F := by
    refine Measurable.of_eval fun i ↦ StronglyMeasurable.measurable ?_
    exact StronglyMeasurable.integral_prod_right'
      (f := fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦
        f (a q.1.1 + q.1.2 i + Real.sqrt (1 - τ i) * q.2))
      (hf.comp (by fun_prop)).stronglyMeasurable
  have hXm : Measurable X := h.measurable_zero.mono (ℱ.le 0) le_rfl
  have hWm : Measurable fun ω i ↦ W (τ i) ω :=
    Measurable.of_eval fun i ↦ hW.measurable_eval (τ i)
  have hind := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hWm.aemeasurable).1
    (indepFun_brownian_of_measurable_zero hW h.measurable_zero τ)
  rw [← h.map_zero, ← hind, Measure.map_map hF (hXm.prodMk hWm)]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun i ↦ condExp_terminal h hf ha hμ hM (hτ i)] with ω hω
  exact funext hω

universe u v

/-- **The Bass martingale.** For an irreducible pair of laws with second moments in convex order
there are a nondecreasing `f` and a measurable `a` such that the martingale
`E[f (a M₀ + W 1) | ℱ t]`, `M₀ ~ μ`, ends with law `ν`, exists on every filtered space with a
Brownian motion and an initial value of law `μ`, and maximises `E ∫₀¹ φ dt` among all martingales
between `μ` and `ν` on all such spaces. At each date `t ≤ 1` it is the initial value plus the Itô
integral process. A martingale between `μ` and `ν` is a maximiser exactly when it ends at
`f (a M'₀ + W' 1)`, and then it has the same finite-dimensional laws at dates in `[0, 1]`. -/
theorem bass_martingale {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hcx : ConvexOrder μ ν)
    (hirr : IsIrreduciblePair μ ν) :
    ∃ f a : ℝ → ℝ, Monotone f ∧ Measurable a ∧
      (∀ᵐ x ∂μ, ∫ z, f (a x + z) ∂gaussianReal 0 1 = x) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
        (hW : IsFilteredPreBrownian W ℱ P) (X : Ω → ℝ), Measurable[ℱ 0] X → P.map X = μ →
        ∃ φ, IsItoMartingaleBetween hW μ ν X φ ∧
          (fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω) =ᵐ[P] (fun ω ↦ f (a (X ω) + W 1 ω)) ∧
          (∀ t ≤ 1, P[fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω | ℱ t] =ᵐ[P]
            fun ω ↦ X ω + itoProcessCLM hW 1 t φ ω) ∧
          (∀ t ≤ 1, P[fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω | ℱ t] =ᵐ[P]
            fun ω ↦ ∫ z, f (a (X ω) + W t ω + Real.sqrt (1 - t) * z) ∂gaussianReal 0 1) ∧
          ∀ (Ω' : Type v) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
            (W' : ℝ≥0 → Ω' → ℝ) (ℱ' : Filtration ℝ≥0 ‹MeasurableSpace Ω'›)
            (hW' : IsFilteredPreBrownian W' ℱ' P') (X' : Ω' → ℝ) φ',
            IsItoMartingaleBetween hW' μ ν X' φ' →
            ∫ p, φ' p ∂trimMeasureT (μ := P') 1 ℱ' ≤ ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ ∧
            (∫ p, φ' p ∂trimMeasureT (μ := P') 1 ℱ' = ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ ↔
              (fun ω ↦ X' ω + itoIntegralCLM hW' 1 φ' ω) =ᵐ[P']
                (fun ω ↦ f (a (X' ω) + W' 1 ω))) ∧
            (∫ p, φ' p ∂trimMeasureT (μ := P') 1 ℱ' = ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ →
              ∀ (n : ℕ) (τ : Fin n → ℝ≥0), (∀ i, τ i ≤ 1) →
                P'.map (fun ω i ↦ P'[fun ω ↦ X' ω + itoIntegralCLM hW' 1 φ' ω | ℱ' (τ i)] ω)
                  = P.map (fun ω i ↦
                      P[fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω | ℱ (τ i)] ω)) := by
  obtain ⟨Θ, hΘ⟩ := exists_isOptimalBassPlan hμ hν hcx
  obtain ⟨f, a, hf, ha, hae⟩ := hΘ.exists_monotone_eq hμ hν hirr
  have hfm := hf.measurable
  obtain rfl := hΘ.1.eq_bassLaw hfm ha hae
  refine ⟨f, a, hf, ha, hΘ.1.ae_integral_eq hfm ha hμ hν, ?_⟩
  intro Ω _ P _ W ℱ hW X hX hXμ
  obtain ⟨φ, hφ, hM⟩ := hΘ.1.exists_isItoMartingaleBetween hfm ha hμ hν hW hX hXμ
  have hproc (t : ℝ≥0) : P[fun ω ↦ X ω + itoIntegralCLM hW 1 φ ω | ℱ t] =ᵐ[P]
      fun ω ↦ X ω + itoProcessCLM hW 1 t φ ω := by
    have hXi : Integrable X P := (hφ.memLp_zero hμ).integrable one_le_two
    refine (condExp_add hXi ((Lp.memLp _).integrable one_le_two) _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le t)
      (hX.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable hXi]
    exact EventuallyEq.rfl.add (itoProcessCLM_ae_eq_condExp hW 1 t φ).symm
  refine ⟨φ, hφ, hM, fun t _ ↦ hproc t, fun t ht ↦ condExp_terminal hφ hfm ha hμ hM ht, ?_⟩
  intro Ω' _ P' _ W' ℱ' hW' X' φ' hφ'
  have hlaw : P.map (fun ω ↦ (X ω, X ω + itoIntegralCLM hW 1 φ ω, W 1 ω)) = bassLaw μ f a := by
    refine (hφ.isBassPlan hμ).eq_bassLaw hfm ha ?_
    have hXm : Measurable X := hX.mono (ℱ.le 0) le_rfl
    have hIm : Measurable (itoIntegralCLM hW 1 φ : Ω → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hW1 : Measurable (W 1) := hW.measurable_eval 1
    exact (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 hM
  have hΘ' := hφ'.isBassPlan hμ
  have h1 := hφ.integral_sq_sub hμ
  have h2 := hφ'.integral_sq_sub hμ
  rw [hlaw] at h1
  have h3 := hΘ.2 _ hΘ'
  have hXm' : Measurable X' := hφ'.measurable_zero.mono (ℱ'.le 0) le_rfl
  have hIm' : Measurable (itoIntegralCLM hW' 1 φ' : Ω' → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hW1' : Measurable (W' 1) := hW'.measurable_eval 1
  have key : ∫ p, φ' p ∂trimMeasureT (μ := P') 1 ℱ' = ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ →
      (fun ω ↦ X' ω + itoIntegralCLM hW' 1 φ' ω) =ᵐ[P'] fun ω ↦ f (a (X' ω) + W' 1 ω) := by
    intro heq
    have hopt' : IsOptimalBassPlan μ ν
        (P'.map fun ω ↦ (X' ω, X' ω + itoIntegralCLM hW' 1 φ' ω, W' 1 ω)) := by
      refine ⟨hΘ', fun Θ'' h'' ↦ le_trans (le_of_eq ?_) (hΘ.2 _ h'')⟩
      rw [h1, h2, heq]
    have hsame := IsOptimalBassPlan.unique hopt' hΘ hμ hν hirr
    have hΘae : ∀ᵐ p ∂bassLaw μ f a, p.2.1 = f (a p.1 + p.2.2) := hae
    rw [← hsame] at hΘae
    exact ae_of_ae_map (by fun_prop) hΘae
  have conv : (fun ω ↦ X' ω + itoIntegralCLM hW' 1 φ' ω) =ᵐ[P']
      (fun ω ↦ f (a (X' ω) + W' 1 ω)) →
      ∫ p, φ' p ∂trimMeasureT (μ := P') 1 ℱ' = ∫ p, φ p ∂trimMeasureT (μ := P) 1 ℱ := by
    intro hM'
    have hlaw' : P'.map (fun ω ↦ (X' ω, X' ω + itoIntegralCLM hW' 1 φ' ω, W' 1 ω))
        = bassLaw μ f a :=
      hΘ'.eq_bassLaw hfm ha
        ((ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 hM')
    rw [hlaw'] at h2
    linarith
  refine ⟨by linarith, ⟨key, conv⟩, fun heq n τ hτ ↦ ?_⟩
  have hM' := key heq
  have hfd : P'.map (fun ω i ↦ W' (τ i) ω) = P.map (fun ω i ↦ W (τ i) ω) := by
    have hg : Measurable fun (w : ℝ≥0 → ℝ) i ↦ w (τ i) := by fun_prop
    have h1 := hW.toIsPreBrownianReal.hasLaw_gaussianLimit
      (Measurable.of_eval hW.measurable_eval).aemeasurable
    have h2 := hW'.toIsPreBrownianReal.hasLaw_gaussianLimit
      (Measurable.of_eval hW'.measurable_eval).aemeasurable
    exact ((HasLaw.mk hg.aemeasurable rfl).comp h2).map_eq.trans
      ((HasLaw.mk hg.aemeasurable rfl).comp h1).map_eq.symm
  rw [map_condExp_terminal hφ' hfm ha hμ hM' hτ, map_condExp_terminal hφ hfm ha hμ hM hτ, hfd]

end MathFinLib
