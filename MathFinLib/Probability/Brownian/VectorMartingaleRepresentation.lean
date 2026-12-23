/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralCovariation
public import MathFinLib.Probability.Brownian.VectorExponentialTotality
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonMixed
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLocality

/-!
# Martingale representation for several Brownian motions

Let `Bʲ`, `j ∈ J` finite, be a Brownian family with continuous paths and let
`𝒢_t = ⨆ⱼ σ(Bʲ_s : s ≤ t)` be the joint natural filtration. Every square-integrable
`𝒢_T`-measurable variable `F` is

  `F = 𝔼[F] + ∑ⱼ ∫₀ᵀ φⱼ dBʲ`

for exactly one vector of `𝒢`-predictable square-integrable integrands `φⱼ`. Hence
`φ ↦ ∑ⱼ ∫₀ᵀ φⱼ dBʲ` is a linear isometric equivalence from the `ℓ²`-sum of the integrand
spaces onto the mean-zero `𝒢_T`-measurable part of `L²(μ)`, and every square-integrable
`𝒢`-martingale is its initial value plus the sum of the integral processes on `[0,T]`.

The filtration matters. If `k ∉ S`, no constant plus integrals against the drivers `Bʲ`,
`j ∈ S`, comes closer to `∫ψ dBᵏ` in `L²` than `‖ψ‖`, even when the integrands may depend on
all the drivers. So the drivers in `S` do not represent the variables of the joint filtration.

The statements concern the measure under which the `Bʲ` are Brownian motions. Nothing is
said about filtrations larger than `𝒢`, or about local martingales that are not square
integrable.

## Main definitions

* `vectorItoIsometry`: `φ ↦ ∑ⱼ ∫₀ᵀ φⱼ dBʲ` as a linear isometry into `L²(μ)`.
* `centeredJointL2`: the mean-zero `𝒢_T`-measurable part of `L²(μ)`.
* `vectorItoIsometryEquiv`: the isometry as an equivalence onto `centeredJointL2`.

## Main results

* `IsBrownianFamily.linearCombination`: a unit linear combination of the drivers is a
  Brownian motion of the filtration.
* `IsBrownianFamily.itoIntegralCLMT_linearCombination`: the integral against it.
* `exists_itoIntegralCLMT_eq_doleans_band`, `exists_sum_itoIntegral_eq_prod_stepDoleans_sub_one`:
  Doléans exponentials of step integrands as sums of integrals.
* `exists_unique_sum_itoIntegral_representation`: the representation of a terminal variable.
* `vector_martingale_representation`: the representation of a martingale.
* `exists_unique_itoIntegral_representation_of_unique`: the case of one driver.
* `itoIntegralCLMT_const_one`: a Brownian motion as the integral of the constant kernel.
* `IsBrownianFamily.norm_le_norm_itoIntegral_sub`: the distance from `∫ψ dBᵏ` to the
  integrals against the other drivers.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.4.15
* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], Chapter 10

## Tags

martingale representation theorem, several Brownian motions, joint natural filtration,
Itô isometry, market completeness, unspanned risk, MSC 60H05, MSC 60G44, MSC 91G20
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT itoIntegralCLMT_norm
  itoIntegralCLMT_simpleAssembly)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### The constants, and recentring -/

/-- Pairing against the constant `1` is the mean. -/
lemma inner_lpConst_one_left (F : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ (1 : ℝ), F⟫_ℝ = ∫ ω, F ω ∂μ := by
  rw [real_inner_comm, inner_lpConst_right, mul_one]

/-- Subtracting the mean, pointwise. -/
lemma coeFn_sub_lpConst_integral (F : Lp ℝ 2 μ) :
    (⇑(F - Lp.const 2 μ (∫ x, F x ∂μ)) : Ω → ℝ) =ᵐ[μ] fun ω ↦ F ω - ∫ x, F x ∂μ := by
  filter_upwards [Lp.coeFn_sub F (Lp.const 2 μ (∫ x, F x ∂μ)),
    Lp.coeFn_const 2 μ (∫ x, F x ∂μ)] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, Function.const_apply]

/-- Subtracting the mean centers. -/
lemma integral_sub_lpConst_integral (F : Lp ℝ 2 μ) :
    ∫ ω, (F - Lp.const 2 μ (∫ x, F x ∂μ)) ω ∂μ = 0 := by
  rw [integral_congr_ae (coeFn_sub_lpConst_integral F),
    integral_sub ((Lp.memLp F).integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]

/-! ### Unit linear combinations of the drivers -/

/-- A linear combination `∑ⱼ cⱼ Bʲ` with `∑ⱼ cⱼ² = 1` of a Brownian family on `ℱ` is a
Brownian motion of `ℱ`. -/
theorem FilteredIto.CommonNoise.IsBrownianFamily.linearCombination [Fintype J]
    (h : IsBrownianFamily B ℱ μ) (c : J → ℝ) (hc : ∑ j, c j ^ 2 = 1) :
    IsFilteredPreBrownian (fun t ω ↦ ∑ j, c j * B j t ω) ℱ μ := by
  classical
  have hmem (j : J) (t : ℝ≥0) : MemLp (fun ω ↦ c j * B j t ω) 2 μ :=
    (((h.law j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two).const_mul (c j)
  have hgauss : IsGaussianProcess (fun t ω ↦ ∑ j, c j * B j t ω) μ := by
    constructor
    intro I
    have hsum := iIndepFun.hasGaussianLaw_fun_sum
      (X := fun j ω (t : I) ↦ c j * B j t ω) (P := μ)
      (fun j ↦ ((h.law j).isGaussianProcess.smul fun _ ↦ c j).hasGaussianLaw I)
      (h.paths_independent.comp (fun j (p : ℝ≥0 → ℝ) (t : I) ↦ c j * p t)
        fun j ↦ by fun_prop)
    convert hsum using 1
    funext ω t
    simp [Finset.sum_apply, Finset.restrict]
  have hlaw : IsPreBrownianReal (fun t ω ↦ ∑ j, c j * B j t ω) μ := by
    refine hgauss.isPreBrownianReal_of_covariance (fun t ↦ ?_) fun s t hst ↦ ?_
    · rw [integral_finsetSum _ fun j _ ↦ (hmem j t).integrable one_le_two]
      simp [integral_const_mul, (h.law _).integral_eval]
    · rw [covariance_fun_sum_fun_sum (fun j ↦ hmem j s) (fun j ↦ hmem j t)]
      have hcov (j k : J) : cov[fun ω ↦ c j * B j s ω, fun ω ↦ c k * B k t ω; μ]
          = if j = k then c j ^ 2 * (s : ℝ) else 0 := by
        rw [covariance_const_mul_left, covariance_const_mul_right]
        split_ifs with hjk
        · subst hjk
          rw [(h.law j).covariance_eval s t, min_eq_left hst]
          ring
        · have h0 : cov[B j s, B k t; μ] = 0 :=
            ((h.indepFun_paths hjk).comp (measurable_pi_apply s)
              (measurable_pi_apply t)).covariance_eq_zero
                ((h.law j).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
                ((h.law k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
          rw [h0, mul_zero, mul_zero]
      simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, hc,
        one_mul]
  refine isFilteredPreBrownian_of_indep_shift hlaw
    (fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (h.adapted j t).const_mul (c j))
    fun s f hf ↦ ?_
  have hi := (h.indepFun_future hf).comp measurable_id
    (show Measurable (fun x : J → ℝ≥0 → ℝ ↦ fun u ↦ ∑ j, c j * x j u) by fun_prop)
  have he : (fun ω u ↦ (∑ j, c j * B j (s + u) ω) - ∑ j, c j * B j s ω)
      = fun ω u ↦ ∑ j, c j * (B j (s + u) ω - B j s ω) := by
    funext ω u
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [he]
  exact hi

/-- The Itô integral against a unit linear combination of the drivers is the same
combination of the integrals against the drivers. -/
theorem FilteredIto.CommonNoise.IsBrownianFamily.itoIntegralCLMT_linearCombination [Fintype J]
    (h : IsBrownianFamily B ℱ μ) (c : J → ℝ) (hc : ∑ j, c j ^ 2 = 1) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoIntegralCLMT (h.linearCombination c hc) T f
      = ∑ j, c j • itoIntegralCLMT (h.filtered j) T f := by
  have he : ⇑(itoIntegralCLMT (h.linearCombination c hc) T)
      = ⇑(∑ j, c j • itoIntegralCLMT (h.filtered j) T) := by
    refine (FilteredIto.CommonPredictable.simpleAssemblyT_denseRange (μ := μ) T ℱ).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_
    funext V
    simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, itoIntegralCLMT_simpleAssembly]
    have hsimple (ω : Ω) :
        FilteredIto.CommonL2.itoSimple (h.linearCombination c hc).measurable_eval V.val ω
          = ∑ j, c j *
              FilteredIto.CommonL2.itoSimple (h.filtered j).measurable_eval V.val ω := by
      simp only [FilteredIto.CommonL2.itoSimple, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine Lp.ext ?_
    have hterm : ∀ᵐ ω ∂μ, ∀ j,
        (c j • FilteredIto.CommonL2.itoSimpleLp (h.filtered j) (h.filtered j).measurable_eval
          V.val) ω
          = c j * FilteredIto.CommonL2.itoSimple (h.filtered j).measurable_eval V.val ω := by
      refine ae_all_iff.mpr fun j ↦ ?_
      filter_upwards [Lp.coeFn_smul (c j) (FilteredIto.CommonL2.itoSimpleLp (h.filtered j)
          (h.filtered j).measurable_eval V.val),
        (FilteredIto.CommonL2.memLp_itoSimple (h.filtered j)
          (h.filtered j).measurable_eval V.val).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      exact congrArg _ h2
    filter_upwards [(FilteredIto.CommonL2.memLp_itoSimple (h.linearCombination c hc)
        (h.linearCombination c hc).measurable_eval V.val).coeFn_toLp, hterm,
      Lp.coeFn_finsetSum Finset.univ fun j ↦ c j • FilteredIto.CommonL2.itoSimpleLp
        (h.filtered j) (h.filtered j).measurable_eval V.val] with ω h1 h2 h3
    rw [h3, Finset.sum_apply]
    simp only [h2]
    exact h1.trans (hsimple ω)
  simpa only [FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply] using congrFun he f

/-! ### Exponentials of step integrands as sums of integrals -/

/-- **The band increment of a Doléans exponential on an arbitrary filtration.** For a Brownian
motion `W` of `ℱ` with continuous paths, `M_t = exp(σW_t − σ²t/2)` and `a ≤ b ≤ T`, the
increment `M_b − M_a` is the Itô integral over `[0,T]` of an `ℱ`-predictable integrand
vanishing up to time `a`. -/
theorem exists_itoIntegralCLMT_eq_doleans_band {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ μ) (hWc : ∀ ω, Continuous fun u : ℝ≥0 ↦ W u ω)
    (a b T : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (σ : ℝ) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), p.1 ≤ a → φ p = 0) ∧
      (fun ω ↦ Real.exp (σ * W b ω - σ ^ 2 * (b : ℝ) / 2)
          - Real.exp (σ * W a ω - σ ^ 2 * (a : ℝ) / 2))
        =ᵐ[μ] ⇑(itoIntegralCLMT hW T φ) := by
  have haT : a ≤ T := hab.trans hbT
  have hWm := hW.measurable_eval
  have hW₀ : IsPreBrownianReal W μ := hW.toIsPreBrownianReal
  obtain ⟨ψ₀, hψ₀⟩ := constDoleans_sub_one_mem_range hW₀ hWm hWc T σ
  set ψ := FilteredIto.CommonLift.lpLift (FilteredIto.CommonLift.natural_le hW) T ψ₀ with hψdef
  have hψ : (fun ω ↦ Real.exp (σ * W T ω - σ ^ 2 * (T : ℝ) / 2) - 1)
      =ᵐ[μ] ⇑(itoIntegralCLMT hW T ψ) := by
    rw [hψdef, FilteredIto.CommonLift.integral_commutes (FilteredIto.CommonLift.natural_le hW)
      (hW₀.isFilteredPreBrownian hWm) hW T ψ₀]
    exact hψ₀
  have hproc (u : ℝ≥0) (huT : u ≤ T) : ⇑(itoProcessCLM hW T u ψ)
      =ᵐ[μ] fun ω ↦ Real.exp (σ * W u ω - σ ^ 2 * (u : ℝ) / 2) - 1 := by
    have hcond : ⇑(itoProcessCLM hW T u ψ) =ᵐ[μ] μ[⇑(itoIntegralCLMT hW T ψ) | ℱ u] := by
      rw [FilteredIto.CommonProcessGeneral.itoProcessCLM_eq_condExpL2 hW T u ψ]
      have h := (Lp.memLp (itoIntegralCLMT hW T ψ)).condExpL2_ae_eq_condExp (𝕜 := ℝ) (ℱ.le u)
      rwa [Lp.toLp_coeFn] at h
    have := hW
    refine hcond.trans ((condExp_congr_ae hψ.symm).trans ?_)
    exact ((IsFilteredPreBrownian.waldExponential_isMartingale σ).sub
      (martingale_const _ _ 1)).2 u T huT
  set φ := FilteredIto.CommonLocality.restrictAfterCLM T a hWm ψ
    - FilteredIto.CommonLocality.restrictAfterCLM T b hWm ψ with hφ
  refine ⟨φ, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (FilteredIto.CommonLocality.restrictAfterCLM T a hWm ψ)
        (FilteredIto.CommonLocality.restrictAfterCLM T b hWm ψ),
      FilteredIto.CommonLocality.coeFn_restrictAfterCLM T a hWm ψ,
      FilteredIto.CommonLocality.coeFn_restrictAfterCLM T b hWm ψ] with p h1 h2 h3 hpa
    rw [hφ, h1, Pi.sub_apply, h2, h3, ite_eq_right (not_lt.mpr hpa),
      ite_eq_right (not_lt.mpr (hpa.trans hab)), sub_self]
  · rw [hφ, map_sub,
      FilteredIto.CommonLocality.itoIntegralCLMT_restrictAfterCLM hW T a haT hWm ψ,
      FilteredIto.CommonLocality.itoIntegralCLMT_restrictAfterCLM hW T b hbT hWm ψ]
    filter_upwards [Lp.coeFn_sub (itoIntegralCLMT hW T ψ - itoProcessCLM hW T a ψ)
        (itoIntegralCLMT hW T ψ - itoProcessCLM hW T b ψ),
      Lp.coeFn_sub (itoIntegralCLMT hW T ψ) (itoProcessCLM hW T a ψ),
      Lp.coeFn_sub (itoIntegralCLMT hW T ψ) (itoProcessCLM hW T b ψ),
      hproc a haT, hproc b hbT] with ω h1 h2 h3 ha hb
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.sub_apply, ha, hb]
    ring

/-- The product over the drivers of the step Doléans exponentials is square integrable. -/
lemma memLp_prod_stepDoleans [Fintype J] (hB : ∀ j, IsPreBrownianReal (B j) μ) (s : ℕ → ℝ≥0)
    (g : J → ℕ → ℝ) (m : ℕ) :
    MemLp (fun ω ↦ ∏ j, stepDoleansExp (B j) s (g j) m ω) 2 μ := by
  have hsum := memLp_exp_mul_sum (μ := μ)
    (X := fun (p : J × ℕ) ω ↦ g p.1 p.2 * (B p.1 (s (p.2 + 1)) ω - B p.1 (s p.2) ω))
    (Finset.univ ×ˢ Finset.range m) (fun p _ c ↦ by
      simpa only [← mul_assoc] using
        memLp_exp_incr (hB p.1) (s p.2) (s (p.2 + 1)) (c * g p.1 p.2)) 1
  have hrw : (fun ω ↦ ∏ j, stepDoleansExp (B j) s (g j) m ω) = fun ω ↦
      Real.exp (-∑ j, ∑ k ∈ Finset.range m, g j k ^ 2 * ((s (k + 1) : ℝ) - (s k : ℝ)) / 2) *
        Real.exp (1 * ∑ p ∈ Finset.univ ×ˢ Finset.range m,
          g p.1 p.2 * (B p.1 (s (p.2 + 1)) ω - B p.1 (s p.2) ω)) := by
    funext ω
    simp only [stepDoleansExp, ← Real.exp_sum, Finset.sum_product, one_mul]
    rw [← Real.exp_add]
    congr 1
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hrw]
  exact hsum.const_mul _

/-- **The step Doléans exponential of several drivers is a sum of Itô integrals.** For a
Brownian family on `ℱ` with continuous paths, a monotone partition `s` and deterministic
heights `gⱼ`, the product `∏ⱼ stepDoleansExp Bʲ s gⱼ N`, minus one, is `∑ⱼ ∫₀ᵀ φⱼ dBʲ` for
`ℱ`-predictable `φⱼ`, when `s N ≤ T`. -/
theorem exists_sum_itoIntegral_eq_prod_stepDoleans_sub_one [Fintype J]
    (h : IsBrownianFamily B ℱ μ) (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0)
    {s : ℕ → ℝ≥0} (hs : Monotone s) (g : J → ℕ → ℝ) (N : ℕ) (hsN : s N ≤ T) :
    ∃ φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (fun ω ↦ (∏ j, stepDoleansExp (B j) s (g j) N ω) - 1)
        =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
    refine EventuallyEq.trans (Eventually.of_forall fun ω ↦ ?_) (Lp.coeFn_zero ℝ 2 μ).symm
    simp [stepDoleansExp]
  | succ n ih =>
    have hstep : s n ≤ s (n + 1) := hs n.le_succ
    obtain ⟨φ, hφ⟩ := ih (hstep.trans hsN)
    set D : ℕ → Ω → ℝ := fun m ω ↦ ∏ j, stepDoleansExp (B j) s (g j) m ω with hD
    set r : ℝ := Real.sqrt (∑ j, g j n ^ 2) with hr
    have hr2 : r ^ 2 = ∑ j, g j n ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsucc (ω : Ω) : D (n + 1) ω = D n ω * Real.exp
        ((∑ j, g j n * (B j (s (n + 1)) ω - B j (s n) ω))
          - r ^ 2 * ((s (n + 1) : ℝ) - (s n : ℝ)) / 2) := by
      simp only [hD, stepDoleansExp, Finset.prod_range_succ, Finset.prod_mul_distrib]
      rw [← Real.exp_sum Finset.univ fun j ↦ g j n * (B j (s (n + 1)) ω - B j (s n) ω)
        - g j n ^ 2 * ((s (n + 1) : ℝ) - (s n : ℝ)) / 2, Finset.sum_sub_distrib, hr2,
        Finset.sum_mul, Finset.sum_div]
    rcases eq_or_ne r 0 with hr0 | hr0
    · have hg (j : J) : g j n = 0 := by
        have h0 : ∑ j, g j n ^ 2 = 0 := by rw [← hr2, hr0, zero_pow two_ne_zero]
        exact pow_eq_zero_iff two_ne_zero |>.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 j (Finset.mem_univ _)
      refine ⟨φ, EventuallyEq.trans (Eventually.of_forall fun ω ↦ ?_) hφ⟩
      have : D (n + 1) ω = D n ω := by simp [hsucc ω, hg, hr0]
      exact congrArg (· - 1) this
    set c : J → ℝ := fun j ↦ g j n / r with hc_def
    have hc : ∑ j, c j ^ 2 = 1 := by
      simp only [hc_def, div_pow, ← Finset.sum_div, ← hr2]
      exact div_self (pow_ne_zero _ hr0)
    set W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ j, c j * B j t ω with hWdef
    have hW : IsFilteredPreBrownian W ℱ μ := h.linearCombination c hc
    have hWc (ω : Ω) : Continuous fun u : ℝ≥0 ↦ W u ω :=
      continuous_finsetSum _ fun j _ ↦ (hBcont j ω).const_mul _
    obtain ⟨χ, hχ0, hχ⟩ :=
      exists_itoIntegralCLMT_eq_doleans_band hW hWc (s n) (s (n + 1)) T hstep hsN r
    set Z : Ω → ℝ := fun ω ↦ D n ω * Real.exp (-(r * W (s n) ω) + r ^ 2 * (s n : ℝ) / 2)
      with hZdef
    have halg (ω : Ω) : Z ω * (Real.exp (r * W (s (n + 1)) ω - r ^ 2 * (s (n + 1) : ℝ) / 2)
        - Real.exp (r * W (s n) ω - r ^ 2 * (s n : ℝ) / 2)) = D (n + 1) ω - D n ω := by
      have hrW : (∑ j, g j n * (B j (s (n + 1)) ω - B j (s n) ω))
          = r * W (s (n + 1)) ω - r * W (s n) ω := by
        simp only [hWdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hc_def]
        field_simp
      have e1 : Real.exp (-(r * W (s n) ω) + r ^ 2 * (s n : ℝ) / 2) *
          Real.exp (r * W (s (n + 1)) ω - r ^ 2 * (s (n + 1) : ℝ) / 2)
          = Real.exp ((∑ j, g j n * (B j (s (n + 1)) ω - B j (s n) ω))
              - r ^ 2 * ((s (n + 1) : ℝ) - (s n : ℝ)) / 2) := by
        rw [← Real.exp_add, hrW]
        congr 1
        ring
      have e2 : Real.exp (-(r * W (s n) ω) + r ^ 2 * (s n : ℝ) / 2) *
          Real.exp (r * W (s n) ω - r ^ 2 * (s n : ℝ) / 2) = 1 := by
        rw [← Real.exp_add,
          show -(r * W (s n) ω) + r ^ 2 * (s n : ℝ) / 2
            + (r * W (s n) ω - r ^ 2 * (s n : ℝ) / 2) = 0 by ring, Real.exp_zero]
      rw [hsucc ω, hZdef, mul_assoc, mul_sub, e1, e2]
      ring
    have hZm : Measurable[ℱ (s n)] Z := by
      have hDm : Measurable[ℱ (s n)] (D n) := by
        refine Finset.measurable_prod _ fun j _ ↦ Finset.measurable_prod _ fun k hk ↦ ?_
        have hk1 : k + 1 ≤ n := Finset.mem_range.mp hk
        have hBm {v : ℝ≥0} (hv : v ≤ s n) : Measurable[ℱ (s n)] (B j v) :=
          (h.adapted j v).measurable.mono (ℱ.mono hv) le_rfl
        exact Real.measurable_exp.comp ((((hBm (hs hk1)).sub
          (hBm (hs (Nat.le_of_succ_le hk1)))).const_mul _).sub measurable_const)
      exact hDm.mul (Real.measurable_exp.comp
        (((hW.stronglyAdapted (s n)).measurable.const_mul r).neg.add_const _))
    have hZI : MemLp (fun ω ↦ Z ω * itoIntegralCLMT hW T χ ω) 2 μ := by
      refine (memLp_congr_ae ?_).mp
        ((memLp_prod_stepDoleans h.law s g (n + 1)).sub (memLp_prod_stepDoleans h.law s g n))
      filter_upwards [hχ] with ω hω
      rw [Pi.sub_apply, ← hω, halg ω]
    obtain ⟨ψ, -, hψ⟩ := FilteredIto.CommonLocality.itoIntegralCLMT_smul_of_memLp hW T (s n)
      hW.measurable_eval Z hZm χ hχ0 hZI
    refine ⟨fun j ↦ φ j + c j • ψ, ?_⟩
    have hsum : ∑ j, itoIntegralCLMT (h.filtered j) T (φ j + c j • ψ)
        = (∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) + itoIntegralCLMT hW T ψ := by
      simp only [map_add, map_smul, Finset.sum_add_distrib]
      rw [← h.itoIntegralCLMT_linearCombination c hc T ψ]
    rw [hsum]
    filter_upwards [Lp.coeFn_add (∑ j, itoIntegralCLMT (h.filtered j) T (φ j))
      (itoIntegralCLMT hW T ψ), hφ, hψ, hχ] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, ← h2, h3, ← h4, halg ω]
    change D (n + 1) ω - 1 = D n ω - 1 + (D (n + 1) ω - D n ω)
    ring

/-! ### The vector Itô isometry -/

/-- The sum of the Itô integrals against the members of a Brownian family, as a linear
isometry from the `ℓ²`-sum of the integrand spaces into `L²(μ)`. -/
def vectorItoIsometry [Fintype J] (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0) :
    PiLp 2 (fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun φ := ∑ j, itoIntegralCLMT (h.filtered j) T (φ j)
  map_add' φ ψ := by simp [Finset.sum_add_distrib]
  map_smul' c φ := by simp [Finset.smul_sum]
  norm_map' φ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    change ‖∑ j, itoIntegralCLMT (h.filtered j) T (φ j)‖ ^ 2 = ‖φ‖ ^ 2
    rw [h.norm_sum_itoIntegralCLMT_sq, PiLp.norm_sq_eq_of_L2]

@[simp] lemma vectorItoIsometry_apply [Fintype J] (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (φ : PiLp 2 (fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))) :
    vectorItoIsometry h T φ = ∑ j, itoIntegralCLMT (h.filtered j) T (φ j) := rfl

/-- A sum of Itô integrals over `[0,T]` is `ℱ T`-measurable. -/
lemma vectorItoIsometry_mem_lpMeas [Fintype J] (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (φ : PiLp 2 (fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))) :
    vectorItoIsometry h T φ ∈ lpMeas ℝ ℝ (ℱ T) 2 μ := by
  refine sum_mem fun j _ ↦ mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
  rw [← FilteredIto.CommonProcessGeneral.itoProcessCLM_terminal_eq (h.filtered j) T (φ j)]
  exact FilteredIto.CommonProcessGeneral.itoProcessCLM_aeStronglyMeasurable (h.filtered j) T T (φ j)

/-- A sum of Itô integrals has mean zero. -/
lemma integral_vectorItoIsometry [Fintype J] (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (φ : PiLp 2 (fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))) :
    ∫ ω, vectorItoIsometry h T φ ω ∂μ = 0 := by
  rw [← inner_lpConst_one_left, vectorItoIsometry_apply, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_lpConst_one_left]
  exact FilteredIto.CommonProcessGeneral.integral_itoIntegralCLMT (h.filtered j) T (φ j)

/-! ### The representation theorem on the joint filtration -/

section Joint

variable [Fintype J] {hBmeas : ∀ j t, Measurable (B j t)}
  (h : IsBrownianFamily B (jointNatFiltration hBmeas) μ)
  (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0)

include h hBcont

/-- **Representation, kernel form.** A mean-zero `𝒢_T`-measurable variable in `L²` is a sum
of Itô integrals against the drivers. -/
theorem mem_range_vectorItoIsometry_of_centered (F : Lp ℝ 2 μ)
    (hFmeas : AEStronglyMeasurable[jointNatFiltration hBmeas T] (⇑F) μ)
    (hF0 : ∫ ω, F ω ∂μ = 0) :
    F ∈ LinearMap.range (vectorItoIsometry h T).toLinearMap := by
  set K := LinearMap.range (vectorItoIsometry h T).toLinearMap with hK
  have : CompleteSpace
      (PiLp 2 fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))) :=
    inferInstance
  have : CompleteSpace K :=
    ((vectorItoIsometry h T).isometry.isClosedEmbedding.isClosed_range).completeSpace_coe
  obtain ⟨y, hy, z, hz, hFyz⟩ := K.exists_add_mem_mem_orthogonal F
  obtain ⟨ψ, hψ⟩ := id hy
  have hymem : y ∈ lpMeas ℝ ℝ (jointNatFiltration hBmeas T) 2 μ := by
    rw [← hψ]
    exact vectorItoIsometry_mem_lpMeas h T ψ
  have hy0 : ∫ ω, y ω ∂μ = 0 := by
    rw [← hψ]
    exact integral_vectorItoIsometry h T ψ
  have hz0 : ∫ ω, z ω ∂μ = 0 := by
    have h' := integral_congr_ae (show (⇑F : Ω → ℝ) =ᵐ[μ] fun ω ↦ y ω + z ω by
      rw [hFyz]; exact Lp.coeFn_add y z)
    rw [integral_add ((Lp.memLp y).integrable one_le_two)
      ((Lp.memLp z).integrable one_le_two), hy0, hF0, zero_add] at h'
    exact h'.symm
  have hzmem : z ∈ lpMeas ℝ ℝ (jointNatFiltration hBmeas T) 2 μ := by
    rw [eq_sub_of_add_eq' hFyz.symm]
    exact sub_mem hFmeas hymem
  have hperp (s : ℕ → ℝ≥0) (hs : Monotone s) (g : J → ℕ → ℝ) (N : ℕ) (hsN : s N = T) :
      ∫ ω, z ω * ∏ j, stepDoleansExp (B j) s (g j) N ω ∂μ = 0 := by
    obtain ⟨χ, hχ⟩ :=
      exists_sum_itoIntegral_eq_prod_stepDoleans_sub_one h hBcont T hs g N hsN.le
    set X : Lp ℝ 2 μ := ∑ j, itoIntegralCLMT (h.filtered j) T (χ j) with hX
    have hXz : ∫ ω, X ω * z ω ∂μ = 0 := by
      rw [← inner_eq_integral_mul]
      exact (Submodule.mem_orthogonal _ z).mp hz _ ⟨WithLp.toLp 2 χ, rfl⟩
    have hmul : Integrable (fun ω ↦ X ω * z ω) μ :=
      MemLp.integrable_mul (Lp.memLp X) (Lp.memLp z)
    rw [integral_congr_ae (show (fun ω ↦ z ω * ∏ j, stepDoleansExp (B j) s (g j) N ω)
        =ᵐ[μ] fun ω ↦ X ω * z ω + z ω by
      filter_upwards [hχ] with ω hω
      rw [sub_eq_iff_eq_add.mp hω]
      ring), integral_add hmul ((Lp.memLp z).integrable one_le_two), hXz, hz0, add_zero]
  rw [hFyz, eq_zero_of_orthogonal_prod_stepDoleans h.law hBmeas hBcont T z
    (mem_lpMeas_iff_aestronglyMeasurable.mp hzmem)
    (fun s hs g N _ hsN ↦ hperp s hs g N hsN), add_zero]
  exact hy

/-- **Martingale representation for several Brownian motions, terminal form.** Every
square-integrable `𝒢_T`-measurable variable is its mean plus `∑ⱼ ∫₀ᵀ φⱼ dBʲ`, for exactly one
vector `φ` of predictable integrands. -/
theorem exists_unique_sum_itoIntegral_representation (F : Lp ℝ 2 μ)
    (hFmeas : AEStronglyMeasurable[jointNatFiltration hBmeas T] (⇑F) μ) :
    ∃! φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
      (⇑F) =ᵐ[μ] fun ω ↦ (∫ x, F x ∂μ) + (∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) ω := by
  obtain ⟨ψ, hψ⟩ := mem_range_vectorItoIsometry_of_centered h hBcont T
    (F - Lp.const 2 μ (∫ x, F x ∂μ))
    (mem_lpMeas_iff_aestronglyMeasurable.mp <|
      (lpMeas ℝ ℝ (jointNatFiltration hBmeas T) 2 μ).sub_mem
        (mem_lpMeas_iff_aestronglyMeasurable.mpr hFmeas)
        (mem_lpMeas_iff_aestronglyMeasurable.mpr
          (stronglyMeasurable_const.aestronglyMeasurable.congr (Lp.coeFn_const 2 μ _).symm)))
    (integral_sub_lpConst_integral F)
  have hval : (⇑F : Ω → ℝ) =ᵐ[μ] fun ω ↦
      (∫ x, F x ∂μ) + (∑ j, itoIntegralCLMT (h.filtered j) T (ψ j)) ω := by
    have h1 : (⇑(∑ j, itoIntegralCLMT (h.filtered j) T (ψ j)) : Ω → ℝ)
        =ᵐ[μ] fun ω ↦ F ω - ∫ x, F x ∂μ := by
      rw [show ∑ j, itoIntegralCLMT (h.filtered j) T (ψ j)
        = F - Lp.const 2 μ (∫ x, F x ∂μ) from hψ]
      exact coeFn_sub_lpConst_integral F
    filter_upwards [h1] with ω hω
    rw [hω]
    ring
  refine ⟨fun j ↦ ψ j, hval, fun χ hχ ↦ ?_⟩
  have heq : vectorItoIsometry h T (WithLp.toLp 2 χ) = vectorItoIsometry h T ψ := by
    refine Lp.ext ?_
    filter_upwards [hχ, hval] with ω h1 h2
    exact add_left_cancel (h1.symm.trans h2)
  exact congrArg WithLp.ofLp ((vectorItoIsometry h T).injective heq)

omit h hBcont in
/-- The mean-zero `𝒢_T`-measurable part of `L²(μ)`, "mean zero" being orthogonality to the
constants. -/
def centeredJointL2 (hBmeas : ∀ j t, Measurable (B j t)) (T : ℝ≥0) : Submodule ℝ (Lp ℝ 2 μ) :=
  lpMeas ℝ ℝ (jointNatFiltration hBmeas T) 2 μ ⊓ (ℝ ∙ (Lp.const 2 μ (1 : ℝ)))ᗮ

omit h hBcont [Fintype J] in
/-- Membership in `centeredJointL2`: `𝒢_T`-measurable with mean zero. -/
lemma mem_centeredJointL2 (F : Lp ℝ 2 μ) :
    F ∈ centeredJointL2 (μ := μ) hBmeas T ↔
      AEStronglyMeasurable[jointNatFiltration hBmeas T] (⇑F) μ ∧ ∫ ω, F ω ∂μ = 0 := by
  rw [centeredJointL2, Submodule.mem_inf]
  refine and_congr Iff.rfl ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · rw [← inner_lpConst_one_left]
    exact (Submodule.mem_orthogonal _ F).mp hF _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_left, inner_lpConst_one_left, hF, mul_zero]

/-- **The Itô isometry of several drivers as an equivalence.** `φ ↦ ∑ⱼ ∫₀ᵀ φⱼ dBʲ` is a linear
isometric equivalence from the `ℓ²`-sum of the predictable `L²` integrand spaces onto the
mean-zero `𝒢_T`-measurable part of `L²(μ)`. -/
def vectorItoIsometryEquiv :
    PiLp 2 (fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))) ≃ₗᵢ[ℝ]
      centeredJointL2 (μ := μ) hBmeas T :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := LinearMap.codRestrict (centeredJointL2 (μ := μ) hBmeas T)
        (vectorItoIsometry h T).toLinearMap fun φ ↦ (mem_centeredJointL2 T _).mpr
          ⟨mem_lpMeas_iff_aestronglyMeasurable.mp (vectorItoIsometry_mem_lpMeas h T φ),
            integral_vectorItoIsometry h T φ⟩
      norm_map' := (vectorItoIsometry h T).norm_map }
    fun y ↦
      let ⟨hy1, hy2⟩ := (mem_centeredJointL2 T _).mp y.2
      let ⟨ψ, hψ⟩ := mem_range_vectorItoIsometry_of_centered h hBcont T y hy1 hy2
      ⟨ψ, Subtype.ext hψ⟩

@[simp] lemma coe_vectorItoIsometryEquiv
    (φ : PiLp 2 (fun _ : J ↦ Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)))) :
    (vectorItoIsometryEquiv h hBcont T φ : Lp ℝ 2 μ)
      = ∑ j, itoIntegralCLMT (h.filtered j) T (φ j) := rfl

/-- **Martingale representation for several Brownian motions, process form.** A
`𝒢`-martingale with `M_T ∈ L²` is, at every `t ≤ T`, its initial value plus the sum of the
integral processes of one vector of integrands. -/
theorem vector_martingale_representation (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M (jointNatFiltration hBmeas) μ) (hMT : MemLp (M T) 2 μ) :
    ∃ φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
      ∀ t ≤ T, M t =ᵐ[μ] fun ω ↦
        M 0 ω + (∑ j, itoProcessCLM (h.filtered j) T t (φ j)) ω := by
  obtain ⟨φ, hφ, -⟩ := exists_unique_sum_itoIntegral_representation h hBcont T (hMT.toLp (M T))
    ((hM.1 T).aestronglyMeasurable.congr hMT.coeFn_toLp.symm)
  set X : Lp ℝ 2 μ := ∑ j, itoIntegralCLMT (h.filtered j) T (φ j) with hX
  set m : ℝ := ∫ x, (hMT.toLp (M T)) x ∂μ with hm
  have hsum (t : ℝ≥0) : ∑ j, itoProcessCLM (h.filtered j) T t (φ j)
      = (condExpL2 ℝ ℝ ((jointNatFiltration hBmeas).le t) X : Lp ℝ 2 μ) := by
    simp only [hX, map_sum, AddSubmonoidClass.coe_finsetSum]
    rfl
  have key (t : ℝ≥0) (ht : t ≤ T) :
      M t =ᵐ[μ] fun ω ↦ m + (∑ j, itoProcessCLM (h.filtered j) T t (φ j)) ω := by
    have hproc : μ[(⇑X : Ω → ℝ) | jointNatFiltration hBmeas t]
        =ᵐ[μ] ⇑(∑ j, itoProcessCLM (h.filtered j) T t (φ j)) := by
      have h' := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜 := ℝ)
        ((jointNatFiltration hBmeas).le t)
      rw [Lp.toLp_coeFn] at h'
      rw [hsum t]
      exact h'.symm
    have hrep : μ[(⇑(hMT.toLp (M T)) : Ω → ℝ) | jointNatFiltration hBmeas t]
        =ᵐ[μ] μ[((fun _ ↦ m) + ⇑X : Ω → ℝ) | jointNatFiltration hBmeas t] :=
      condExp_congr_ae hφ
    exact ((hM.2 t T ht).symm.trans (condExp_congr_ae hMT.coeFn_toLp.symm)).trans
      (hrep.trans ((condExp_add (integrable_const _)
        ((Lp.memLp X).integrable one_le_two) (jointNatFiltration hBmeas t)).trans
        ((condExp_const ((jointNatFiltration hBmeas).le t) m).eventuallyEq.add hproc)))
  have hzero : ∀ᵐ ω ∂μ, (∑ j, itoProcessCLM (h.filtered j) T 0 (φ j)) ω = 0 := by
    simp only [FilteredIto.CommonProcessGeneral.itoProcessCLM_zero_time, Finset.sum_const_zero]
    exact Lp.coeFn_zero ℝ 2 μ
  refine ⟨φ, fun t ht ↦ ?_⟩
  filter_upwards [key t ht, key 0 zero_le, hzero] with ω h1 h2 h3
  rw [h1, h2, h3, add_zero]

end Joint

/-! ### One driver -/

/-- **The case of one driver.** A square-integrable variable measurable for the natural
filtration of the single driver is its mean plus one Itô integral, with a unique integrand. -/
theorem exists_unique_itoIntegral_representation_of_unique [Unique J]
    {hBmeas : ∀ j t, Measurable (B j t)}
    (h : IsBrownianFamily B (jointNatFiltration hBmeas) μ)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω) (T : ℝ≥0) (F : Lp ℝ 2 μ)
    (hFmeas : AEStronglyMeasurable[jointNatFiltration hBmeas T] (⇑F) μ) :
    ∃! φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
      (⇑F) =ᵐ[μ] fun ω ↦ (∫ x, F x ∂μ) + itoIntegralCLMT (h.filtered default) T φ ω := by
  obtain ⟨φ, hφ, huniq⟩ := exists_unique_sum_itoIntegral_representation h hBcont T F hFmeas
  rw [Fintype.sum_unique] at hφ
  refine ⟨φ default, hφ, fun ψ hψ ↦ ?_⟩
  refine congrFun (huniq (fun _ ↦ ψ) ?_) default
  beta_reduce
  rw [Fintype.sum_unique]
  exact hψ

/-! ### A missing driver -/

/-- **A driver that is not traded is not replicated.** If `k ∉ S`, then `∫₀ᵀ ψ dBᵏ` is at
`L²` distance at least `‖ψ‖` from every constant plus Itô integrals against the drivers in
`S`, whatever the common filtration the integrands are predictable for. -/
theorem FilteredIto.CommonNoise.IsBrownianFamily.norm_le_norm_itoIntegral_sub
    (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0) {k : J} {S : Finset J} (hk : k ∉ S) (a : ℝ)
    (ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (χ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    ‖ψ‖ ≤ ‖itoIntegralCLMT (h.filtered k) T ψ
      - (Lp.const 2 μ a + ∑ j ∈ S, itoIntegralCLMT (h.filtered j) T (χ j))‖ := by
  set X := itoIntegralCLMT (h.filtered k) T ψ with hX
  set Y := Lp.const 2 μ a + ∑ j ∈ S, itoIntegralCLMT (h.filtered j) T (χ j) with hY
  have hconst : ⟪X, Lp.const 2 μ a⟫_ℝ = 0 := by
    have ha : Lp.const 2 μ a = a • Lp.const 2 μ (1 : ℝ) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_const 2 μ a, Lp.coeFn_smul a (Lp.const 2 μ (1 : ℝ)),
        Lp.coeFn_const 2 μ (1 : ℝ)] with ω h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      simp
    rw [ha, real_inner_smul_right, real_inner_comm, inner_lpConst_one_left,
      FilteredIto.CommonProcessGeneral.integral_itoIntegralCLMT (h.filtered k) T ψ, mul_zero]
  have horth : ⟪X, Y⟫_ℝ = 0 := by
    rw [hY, inner_add_right, hconst, zero_add, inner_sum]
    exact Finset.sum_eq_zero fun j hj ↦
      (h.pair (ne_of_mem_of_not_mem hj hk).symm).inner_itoIntegral T ψ (χ j)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sub_sq_real, horth, hX, itoIntegralCLMT_norm, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A filtered Brownian motion at time `T` is the integral of the constant kernel `1`. -/
theorem itoIntegralCLMT_const_one {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun u : ℝ≥0 ↦ W u ω) (T : ℝ≥0) :
    W T =ᵐ[μ] ⇑(itoIntegralCLMT hW T (Lp.const 2 (trimMeasureT (μ := μ) T ℱ) 1)) := by
  have hWm := hW.measurable_eval
  have hW₀ : IsPreBrownianReal W μ := hW.toIsPreBrownianReal
  obtain ⟨e₀, hec, he₀⟩ := exists_itoIntegral_const hW₀ hWm hWc T 1
  have hWn : IsFilteredPreBrownian W (natFiltration hWm) μ := hW₀.isFilteredPreBrownian hWm
  have he₁ : (fun ω ↦ 1 * (W T ω - W 0 ω)) =ᵐ[μ] ⇑(itoIntegralCLMT hWn T e₀) := he₀
  have hle := FilteredIto.CommonLift.natural_le hW
  have hconst : FilteredIto.CommonLift.lpLift hle T e₀
      = Lp.const 2 (trimMeasureT (μ := μ) T ℱ) 1 := by
    refine Lp.ext ?_
    have h1 : (⇑e₀ : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun _ ↦ 1 :=
      FilteredIto.CommonLift.ae_lift hle T (Lp.stronglyMeasurable e₀) stronglyMeasurable_const hec
    exact ((FilteredIto.CommonLift.coeFn_lpLift hle T e₀).trans h1).trans
      (Lp.coeFn_const 2 _ 1).symm
  rw [← hconst, FilteredIto.CommonLift.integral_commutes hle hWn hW T e₀]
  filter_upwards [he₁, ItoIntegralBrownian.eval_zero_ae hW₀ hWm] with ω h1 h2
  rw [← h1, show W 0 ω = 0 from h2]
  ring

/-- The constant kernel `1` on `(0,T]` has squared norm `T`. -/
theorem norm_sq_const_one {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun u : ℝ≥0 ↦ W u ω) (T : ℝ≥0) :
    ‖Lp.const 2 (trimMeasureT (μ := μ) T ℱ) (1 : ℝ)‖ ^ 2 = T := by
  have hW₀ : IsPreBrownianReal W μ := hW.toIsPreBrownianReal
  rw [← itoIntegralCLMT_norm hW T, MathFinLib.lp_two_norm_sq,
    integral_congr_ae (g := fun ω ↦ W T ω ^ 2)
      (by filter_upwards [itoIntegralCLMT_const_one hW hWc T] with ω hω; rw [hω])]
  have hvar := (hW₀.hasLaw_eval T).variance_eq
  rwa [variance_id_gaussianReal, variance_of_integral_eq_zero
    (hW₀.hasLaw_eval T).aemeasurable (hW₀.integral_eval T)] at hvar

end MathFinLib
