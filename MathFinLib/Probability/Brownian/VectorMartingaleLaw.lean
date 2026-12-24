/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.VectorMartingaleRepresentation
public import MathFinLib.Probability.Martingales.DensityIncrements

/-!
# One martingale law on the Brownian filtration

Let `(Bʲ)` be a Brownian family with continuous paths, with its joint natural filtration `𝒢`,
and let `Xⁱ` be `𝒢`-martingales under `μ` whose increments are Itô integrals,
`Xⁱ_T − Xⁱ_0 = ∑ⱼ ∫₀ᵀ ψᵢⱼ dBʲ`. Suppose the only vector of integrands orthogonal to all the
`ψᵢ` is zero: a vector `φ` of predictable integrands with `∑ⱼ φⱼ ψᵢⱼ = 0` for every `i`
vanishes. Then every probability `Q = D·μ` with `D ∈ L²(μ)` under which the `Xⁱ`, stopped at
`T`, are martingales agrees with `μ` on `𝒢_T`. The family of martingales may be of any size.

The conditional density of `D` is `1 + ∑ⱼ ∫ φⱼ dBʲ` by martingale representation. The
martingale property of `Xⁱ` under `Q` and under `μ` makes this sum orthogonal to every
increment `1_A (Xⁱ_u − Xⁱ_s)`. The isometry turns that into the vanishing of the integral of
`∑ⱼ φⱼ ψᵢⱼ` over every predictable rectangle, hence over every predictable set.

The density is square integrable here. The extension to every `Q ≪ μ` uses continuous versions
of the martingales; it is in `Pricing/VectorMarketCompleteness`.

## Main results

* `exists_rectIntegrand`: for a bounded weight `Z` known at `s`, the integral of
  `1_{(s,u]} Z ψ` is `Z` times the increment over `(s,u]` of the integral process of `ψ`.
* `ae_sum_itoProcessCLM_eq_of_martingale`: the integral processes of the terminal integrands
  give the increments of the martingale.
* `setIntegral_sum_mul_eq_setIntegral_mul_increment`: the product of two integrands over a
  predictable rectangle, paired with the increment of a martingale.
* `ae_sum_mul_eq_zero_of_orthogonal_increments`: an integral orthogonal to the increments has
  an integrand pointwise orthogonal to the martingale's integrand.
* `trim_eq_of_vectorMartingales_withDensity`: one martingale law on `𝒢_T`.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

martingale measure, uniqueness, several Brownian motions, martingale representation theorem,
MSC 60H05, MSC 60G44, MSC 91G20
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonLocality (smulAdapted coeFn_smulAdapted restrictAfterCLM
  coeFn_restrictAfterCLM itoIntegralCLMT_restrictAfterCLM itoIntegralCLMT_smulAdapted)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT predictableRect
  setIntegral_eq_zero_of_orthogonal_pred setIntegral_eq_setIntegral_inter_supp)
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- **The integrand of a weighted increment.** For a Brownian motion `W` of `ℱ`, `s ≤ u ≤ T` and
a bounded `ℱ s`-measurable weight `Z`, the integrand `1_{(s,u]} Z ψ` is square integrable and its
integral is `Z` times the increment of the integral process of `ψ` over `(s,u]`. -/
theorem exists_rectIntegrand {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ) (T : ℝ≥0)
    (ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T)
    {Z : Ω → ℝ} (hZm : Measurable[ℱ s] Z) {C : ℝ} (hZb : ∀ ω, |Z ω| ≤ C) :
    ∃ χ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      ⇑χ =ᵐ[trimMeasureT (μ := μ) T ℱ]
        (fun z ↦ (Set.Ioc s u).indicator (fun _ ↦ Z z.2 * ψ z) z.1) ∧
      ⇑(itoIntegralCLMT hW T χ) =ᵐ[μ]
        fun ω ↦ Z ω * (itoProcessCLM hW T u ψ ω - itoProcessCLM hW T s ψ ω) := by
  have hWm := hW.measurable_eval
  set ρ := restrictAfterCLM T s hWm ψ - restrictAfterCLM T u hWm ψ with hρ
  have hρc : ⇑ρ =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ (if s < z.1 then ψ z else 0) - (if u < z.1 then ψ z else 0) := by
    filter_upwards [Lp.coeFn_sub (restrictAfterCLM T s hWm ψ) (restrictAfterCLM T u hWm ψ),
      coeFn_restrictAfterCLM T s hWm ψ, coeFn_restrictAfterCLM T u hWm ψ] with z h1 h2 h3
    rw [hρ, h1, Pi.sub_apply, h2, h3]
  have hρ0 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ≤ s → ρ z = 0 := by
    filter_upwards [hρc] with z hz hzs
    rw [hz, ite_eq_right (not_lt.mpr hzs), ite_eq_right (not_lt.mpr (hzs.trans hsu)), sub_self]
  have hIρ : itoIntegralCLMT hW T ρ = itoProcessCLM hW T u ψ - itoProcessCLM hW T s ψ := by
    rw [hρ, map_sub, itoIntegralCLMT_restrictAfterCLM hW T s (hsu.trans huT) hWm ψ,
      itoIntegralCLMT_restrictAfterCLM hW T u huT hWm ψ]
    abel
  refine ⟨smulAdapted T s hWm Z hZm C hZb ρ, ?_, ?_⟩
  · filter_upwards [coeFn_smulAdapted T s hWm Z hZm C hZb ρ hρ0, hρc] with z h1 h2
    rw [h1, h2]
    by_cases hs : s < z.1
    · by_cases hu : u < z.1
      · rw [ite_eq_left hs, ite_eq_left hu, sub_self, mul_zero,
          Set.indicator_of_notMem
            (show z.1 ∉ Set.Ioc s u from fun hm ↦ hm.2.not_gt hu)]
      · rw [ite_eq_left hs, ite_eq_right hu, sub_zero,
          Set.indicator_of_mem (show z.1 ∈ Set.Ioc s u from ⟨hs, not_lt.mp hu⟩)]
    · rw [ite_eq_right hs, ite_eq_right (fun hu ↦ hs (hsu.trans_lt hu)), sub_self, mul_zero,
        Set.indicator_of_notMem
          (show z.1 ∉ Set.Ioc s u from fun hm ↦ hs hm.1)]
  · refine (itoIntegralCLMT_smulAdapted hW T s hWm Z hZm C hZb ρ hρ0).trans ?_
    rw [hIρ]
    filter_upwards [Lp.coeFn_sub (itoProcessCLM hW T u ψ) (itoProcessCLM hW T s ψ)] with ω hω
    rw [hω, Pi.sub_apply]

variable [Fintype J] (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0)

/-- **The integral processes give the increments.** If `X` is a martingale of `ℱ` and
`X_T − X_0` is the sum of the terminal integrals of `ψⱼ`, then `X_t − X_0` is the sum of the
integral processes at every `t ≤ T`. -/
lemma ae_sum_itoProcessCLM_eq_of_martingale {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ μ)
    (ψ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (ψ j)))
    {t : ℝ≥0} (ht : t ≤ T) :
    ⇑(∑ j, itoProcessCLM (h.filtered j) T t (ψ j)) =ᵐ[μ] fun ω ↦ X t ω - X 0 ω := by
  set S := ∑ j, itoIntegralCLMT (h.filtered j) T (ψ j) with hS
  have hsum : ∑ j, itoProcessCLM (h.filtered j) T t (ψ j)
      = (condExpL2 ℝ ℝ (ℱ.le t) S : Lp ℝ 2 μ) := by
    simp only [hS, map_sum, AddSubmonoidClass.coe_finsetSum]
    rfl
  have hce := (Lp.memLp S).condExpL2_ae_eq_condExp (𝕜 := ℝ) (ℱ.le t)
  rw [Lp.toLp_coeFn] at hce
  rw [hsum]
  refine hce.trans ((condExp_congr_ae hψ.symm).trans ?_)
  refine (condExp_sub (hX.integrable T) (hX.integrable 0) _).trans ?_
  rw [condExp_of_stronglyMeasurable (ℱ.le t) ((hX.stronglyAdapted 0).mono (ℱ.mono zero_le))
    (hX.integrable 0)]
  filter_upwards [hX.condExp_ae_eq ht] with ω hω
  rw [Pi.sub_apply, hω]

/-- **An integral paired with a martingale's increment.** Let `X_T − X_0` be the sum of the
integrals of `ψⱼ`. For `s ≤ u ≤ T` and `A ∈ ℱ s`, the integral of `∑ⱼ φⱼ ψⱼ` over the
predictable rectangle `(s,u] × A` is the integral of `(∑ⱼ ∫₀ᵀ φⱼ dBʲ) (X_u − X_s)` over `A`. -/
theorem setIntegral_sum_mul_eq_setIntegral_mul_increment {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ μ) (ψ φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (ψ j)))
    {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ z in Set.Ioc s u ×ˢ A, (∑ j, φ j z * ψ j z) ∂(trimMeasureT (μ := μ) T ℱ)
      = ∫ ω in A, (∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) ω * (X u ω - X s ω) ∂μ := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hR : MeasurableSet[ℱ.predictable] (Set.Ioc s u ×ˢ A) :=
    measurableSet_predictable_Ioc_prod (𝓕 := ℱ) s u hA
  have hZm : Measurable[ℱ s] (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  have hZb (ω : Ω) : |A.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
    by_cases hω : ω ∈ A <;> simp [hω]
  choose χ hχ hIχ using fun j ↦
    exists_rectIntegrand (h.filtered j) T (ψ j) hsu huT hZm hZb
  -- the integral over the rectangle is the inner product of the two vectors of integrands
  have h1 : ∫ z in Set.Ioc s u ×ˢ A, (∑ j, φ j z * ψ j z) ∂(trimMeasureT (μ := μ) T ℱ)
      = ⟪WithLp.toLp 2 φ, WithLp.toLp 2 χ⟫_ℝ := by
    rw [← integral_indicator hR, PiLp.inner_apply]
    have hae : (Set.Ioc s u ×ˢ A).indicator (fun z ↦ ∑ j, φ j z * ψ j z)
        =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ∑ j, φ j z * χ j z := by
      filter_upwards [ae_all_iff.mpr hχ] with z hz
      simp only [hz]
      by_cases hzs : z.1 ∈ Set.Ioc s u <;> by_cases hzA : z.2 ∈ A <;>
        simp [Set.indicator, Set.mem_prod, hzs, hzA]
    rw [integral_congr_ae hae, integral_finsetSum _ fun j _ ↦ ?_]
    · exact Finset.sum_congr rfl fun j _ ↦ (inner_eq_integral_mul (φ j) (χ j)).symm
    · exact (Lp.memLp (φ j)).integrable_mul (Lp.memLp (χ j))
  have h2 : ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (χ j)) =ᵐ[μ]
      A.indicator fun ω ↦ X u ω - X s ω := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun j ↦ itoIntegralCLMT (h.filtered j) T (χ j)), ae_all_iff.mpr hIχ,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ itoProcessCLM (h.filtered j) T u (ψ j)),
      Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ itoProcessCLM (h.filtered j) T s (ψ j)),
      ae_sum_itoProcessCLM_eq_of_martingale h T hX ψ hψ huT,
      ae_sum_itoProcessCLM_eq_of_martingale h T hX ψ hψ (hsu.trans huT)]
      with ω e1 e2 e3 e4 e5 e6
    rw [e1]
    simp only [e2]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← e3, ← e4, e5, e6]
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [h1, ← (vectorItoIsometry h T).inner_map_map, vectorItoIsometry_apply,
    vectorItoIsometry_apply, inner_eq_integral_mul]
  rw [← integral_indicator (ℱ.le s A hA)]
  refine integral_congr_ae ?_
  filter_upwards [h2] with ω hω
  rw [hω]
  by_cases hωA : ω ∈ A <;> simp [hωA]

/-- **A sum of integrals orthogonal to a martingale's increments.** Let `X_T − X_0` be the sum
of the integrals of `ψⱼ`. If `∑ⱼ ∫₀ᵀ φⱼ dBʲ` is orthogonal to every `1_A (X_u − X_s)`,
`s ≤ u ≤ T`, `A ∈ ℱ s`, then `∑ⱼ φⱼ ψⱼ = 0` almost everywhere. -/
theorem ae_sum_mul_eq_zero_of_orthogonal_increments {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ μ)
    (ψ φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (ψ j)))
    (hφ : ∀ {s u : ℝ≥0}, s ≤ u → u ≤ T → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      ∫ ω in A, (∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) ω * (X u ω - X s ω) ∂μ = 0) :
    (fun z ↦ ∑ j, φ j z * ψ j z) =ᵐ[trimMeasureT (μ := μ) T ℱ] 0 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hmul (j : J) : Integrable (fun z ↦ φ j z * ψ j z) (trimMeasureT (μ := μ) T ℱ) :=
    (Lp.memLp (φ j)).integrable_mul (Lp.memLp (ψ j))
  have hg : Integrable (fun z ↦ ∑ j, φ j z * ψ j z) (trimMeasureT (μ := μ) T ℱ) :=
    integrable_finsetSum _ fun j _ ↦ hmul j
  have hrect {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
      ∫ z in Set.Ioc s u ×ˢ A, (∑ j, φ j z * ψ j z) ∂(trimMeasureT (μ := μ) T ℱ) = 0 :=
    (setIntegral_sum_mul_eq_setIntegral_mul_increment h T hX ψ φ hψ hsu huT hA).trans
      (hφ hsu huT hA)
  have h_orth : ∀ R ∈ predictableRect (mΩ := mΩ) ℱ,
      ∫ z in R, (∑ j, φ j z * ψ j z) ∂(trimMeasureT (μ := μ) T ℱ) = 0 := by
    rintro R (⟨F₀, hF₀, rfl⟩ | ⟨a, b, _, F, hF, rfl⟩)
    · rw [setIntegral_eq_setIntegral_inter_supp ℱ _ _
        (measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) hF₀),
        show ({(⊥ : ℝ≥0)} ×ˢ F₀) ∩ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) = ∅ by
          rw [Set.prod_inter_prod,
            show ({(⊥ : ℝ≥0)} ∩ Set.Ioc 0 T : Set ℝ≥0) = ∅ by ext x; simp, Set.empty_prod],
        setIntegral_empty]
    · rw [setIntegral_eq_setIntegral_inter_supp ℱ _ _
        (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b hF),
        show (Set.Ioc a b ×ˢ F) ∩ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω))
            = Set.Ioc a (min b T) ×ˢ F by
          rw [Set.prod_inter_prod, Set.inter_univ, Set.Ioc_inter_Ioc, max_eq_left zero_le]]
      rcases le_or_gt a (min b T) with hab | hab
      · exact hrect hab (min_le_right _ _) hF
      · rw [Set.Ioc_eq_empty hab.not_gt, Set.empty_prod, setIntegral_empty]
  exact hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦
    setIntegral_eq_zero_of_orthogonal_pred T ℱ hg h_orth S hS

/-- **One martingale law on the terminal events.** Let `Xⁱ` be martingales of the joint natural
filtration with `Xⁱ_T − Xⁱ_0 = ∑ⱼ ∫₀ᵀ ψᵢⱼ dBʲ`, such that the only vector `φ` of integrands
with `∑ⱼ φⱼ ψᵢⱼ = 0` for every `i` is zero. A probability `Q = D·μ` with `D ∈ L²(μ)`
nonnegative under which every `Xⁱ`, stopped at `T`, is a martingale agrees with `μ` on `ℱ T`.
The null set in the orthogonality condition may depend on `i`. -/
theorem trim_eq_of_vectorMartingales_withDensity {hBmeas : ∀ j t, Measurable (B j t)}
    (h : IsBrownianFamily B ℱ μ) (hℱ : ℱ = jointNatFiltration hBmeas)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0)
    {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, Martingale (X i) ℱ μ)
    (ψ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hψ : ∀ i, (fun ω ↦ X i T ω - X i 0 ω)
      =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (ψ i j)))
    (horth : ∀ φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (∀ i, (fun z ↦ ∑ j, φ j z * ψ i j z) =ᵐ[trimMeasureT (μ := μ) T ℱ] 0) → φ = 0)
    (D : Lp ℝ 2 μ) (hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQD : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω))
    (hQ : ∀ i, Martingale (fun t ↦ X i (min t T)) ℱ Q) :
    Q.trim (ℱ.le T) = μ.trim (ℱ.le T) := by
  have hD1 : Integrable D μ := (Lp.memLp D).integrable one_le_two
  have hD : ∫ ω, D ω ∂μ = 1 := by
    refine ENNReal.ofReal_eq_one.1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hD1 hD0, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hQD, measure_univ]
  have hF2 : MemLp (μ[D | ℱ T]) 2 μ := (Lp.memLp D).condExp one_le_two
  -- the conditional density is one plus a sum of integrals
  obtain ⟨φ, hφ⟩ : ∃ φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) =ᵐ[μ] fun ω ↦ (μ[D | ℱ T]) ω - 1 := by
    subst hℱ
    obtain ⟨φ, hφ, -⟩ := existsUnique_sum_itoIntegral_representation h hBcont T (hF2.toLp _)
      (stronglyMeasurable_condExp.aestronglyMeasurable.congr hF2.coeFn_toLp.symm)
    have hint : ∫ x, (hF2.toLp _) x ∂μ = 1 := by
      rw [integral_congr_ae hF2.coeFn_toLp,
        integral_condExp ((jointNatFiltration hBmeas).le T), hD]
    refine ⟨φ, ?_⟩
    filter_upwards [hφ, hF2.coeFn_toLp] with ω h1 h2
    rw [← h2, h1, hint]
    ring
  have hφ0 : φ = 0 := by
    refine horth φ fun i ↦ ae_sum_mul_eq_zero_of_orthogonal_increments h T (hX i) (ψ i) φ
      (hψ i) fun {s u} hsu huT {A} hA ↦ ?_
    have hL2 : MemLp (fun ω ↦ X i u ω - X i s ω) 2 μ := by
      refine ((Lp.memLp (∑ j, itoProcessCLM (h.filtered j) T u (ψ i j))).sub
        (Lp.memLp (∑ j, itoProcessCLM (h.filtered j) T s (ψ i j)))).ae_eq ?_
      filter_upwards [ae_sum_itoProcessCLM_eq_of_martingale h T (hX i) (ψ i) (hψ i) huT,
        ae_sum_itoProcessCLM_eq_of_martingale h T (hX i) (ψ i) (hψ i) (hsu.trans huT)]
        with ω h1 h2
      rw [Pi.sub_apply, h1, h2]
      ring
    exact (hX i).setIntegral_mul_increment_of_density D hD0 hQD (hQ i) hφ hsu huT hA hL2
  have hF1 : μ[D | ℱ T] =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [hφ, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
    simp only [hφ0, Pi.zero_apply, map_zero, Finset.sum_const_zero, h2] at h1
    linarith
  refine @Measure.ext Ω (ℱ T) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA]
  have hAm := ℱ.le T A hA
  rw [hQD, withDensity_apply _ hAm, ← ofReal_integral_eq_lintegral_ofReal hD1.integrableOn
    (ae_restrict_of_ae hD0), ← setIntegral_condExp (ℱ.le T) hD1 hA,
    setIntegral_congr_ae hAm (hF1.mono fun ω h _ ↦ h)]
  simp

end MathFinLib
