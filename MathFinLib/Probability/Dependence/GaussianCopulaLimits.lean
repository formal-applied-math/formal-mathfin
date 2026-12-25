/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.GaussianCopula
public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
public import MathFinLib.Probability.Gaussian.NormalSmoothing
public import MathFinLib.Probability.Gaussian.NormalTail
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Tail dependence, loading limits and equicorrelation for the one-factor Gaussian copula

Three facts about `gaussianFactorCopula n ρ`, the copula of `Xᵢ = ρ Z₀ + √(1 − ρ²) Zᵢ`.

**No tail dependence.** For a standard bivariate normal pair with correlation `r`, `r² < 1`, the
sum `X + Y` is normal with variance `2 + 2r < 4`, so
`N₂(t, t; r) ≤ P(X + Y ≤ 2t) = Φ(a t)` with `a = 2/√(2 + 2r) > 1`. Since `Φ(a t)/Φ(t) → 0` as
`t → −∞`, given that one name is extreme, the probability that the other is too tends to `0`. The
lower and the upper tail coefficient of the copula both reduce to this limit.

**The loading.** The latent vector is continuous in `ρ` and its margins have no atoms, so the
distribution function of the copula is continuous in the loading on `[−1, 1]`, at every point. The
limits at `ρ = 0` and `ρ = ±1` are the independence and the comonotonicity copula.

**Equicorrelation.** A Gaussian law on `ℝⁿ` with standardized coordinates and one common
correlation `r ∈ [0, 1]` is the law of the latent vector at loading `√r`: a common correlation is a
common factor.

## Main results

* `tendsto_bivariateNormalCDF_diag_div_Phi`: `N₂(t, t; r)/Φ(t) → 0` as `t → −∞`, for `r² < 1`.
* `tendsto_gaussianFactorCopula_lowerTail`, `tendsto_gaussianFactorCopula_upperTail`: both tail
  dependence coefficients of a pair of names are `0` for `ρ² < 1`.
* `gaussianFactorCopula_real_pair_le`: two names are both at most `q` with probability
  `N₂(Φ⁻¹(q), Φ⁻¹(q); ρ²)`.
* `continuousOn_gaussianFactorCopula_real_Iic`: `ρ ↦ C_ρ(u)` is continuous on `[−1, 1]`.
* `tendsto_gaussianFactorCopula_real_Iic_zero`, `tendsto_gaussianFactorCopula_real_Iic_one`,
  `tendsto_gaussianFactorCopula_real_Iic_neg_one`: its limits at `0`, `1` and `−1`.
* `ext_of_isGaussian_of_covariance_eval`: a Gaussian law on `ℝⁿ` is determined by the means and
  covariances of its coordinates.
* `eq_map_gaussianFactorVec_of_equicorrelated`, `copulaOf_eq_gaussianFactorCopula`: the
  equicorrelated Gaussian law, and the copula of an equicorrelated Gaussian vector.

The limits in `ρ` are pointwise in `u`. For negative `r` an equicorrelated Gaussian law exists when
`r ≥ −1/(n − 1)`, but it has no one-factor form with equal loadings, whose correlations are `ρ²`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18, Definition 18.3 and
  Theorem 18.4 (the Gaussian half), whose proof uses the conditional law of one coordinate given the
  other; Example 18.1 (the independent and the comonotone pair). The chapter states no limits in the
  correlation.
* [J. C. Hull, *Options, Futures, and Other Derivatives*, lecture slides][HullOFOD11eSlides],
  ch. 24, slides 48 and 50: the one-factor form with correlations `aᵢaⱼ`, and `aᵢ = √ρ` for one
  common correlation `ρ`

## Tags

Gaussian copula, tail dependence, one-factor model, factor loading, equicorrelation,
independence copula, comonotonicity, MSC 62H05, MSC 60E15, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {n : ℕ} {ρ r : ℝ}

/-! ### No tail dependence -/

/-- On the diagonal, `N₂(t, t; r) ≤ Φ(2t/√(2 + 2r))`: both coordinates below `t` puts their sum,
which is `N(0, 2 + 2r)`, below `2t`. -/
private lemma bivariateNormalCDF_diag_le (hr : r ^ 2 < 1) (t : ℝ) :
    bivariateNormalCDF t t r ≤ Phi (2 / √(2 + 2 * r) * t) := by
  have hv : 0 < 2 + 2 * r := by nlinarith
  have hlaw := map_linear_bivariateNormalLaw hr.le 1 1
  rw [show (1 : ℝ) ^ 2 + 2 * 1 * 1 * r + 1 ^ 2 = 2 + 2 * r by ring] at hlaw
  rw [bivariateNormalCDF_eq_law]
  calc (bivariateNormalLaw r).real (Iic t ×ˢ Iic t)
      ≤ (bivariateNormalLaw r).real ((fun q ↦ 1 * q.1 + 1 * q.2) ⁻¹' Iic (2 * t)) :=
        measureReal_mono fun q hq ↦ by
          have h1 : q.1 ≤ t := hq.1
          have h2 : q.2 ≤ t := hq.2
          simp only [mem_preimage, mem_Iic]
          linarith
    _ = Phi (2 / √(2 + 2 * r) * t) := by
        rw [← map_measureReal_apply (by fun_prop) measurableSet_Iic, hlaw, measureReal_def,
          gaussianReal_Iic_eq_ofReal_Phi (by simpa using hv), ENNReal.toReal_ofReal (Phi_nonneg _),
          Real.coe_toNNReal _ hv.le]
        congr 1
        ring

/-- `Φ(a t)/Φ(t) → 0` as `t → −∞` for `a > 1`, by L'Hôpital: the ratio of the densities is
`a exp(−(a² − 1) t²/2)`. -/
private lemma tendsto_Phi_mul_div_Phi {a : ℝ} (ha : 1 < a) :
    Tendsto (fun t ↦ Phi (a * t) / Phi t) atBot (𝓝 0) := by
  have ha0 : 0 < a := one_pos.trans ha
  have hφ (t : ℝ) : gaussianPDFReal 0 1 t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  refine HasDerivAt.lhopital_zero_atBot (f' := fun t ↦ gaussianPDFReal 0 1 (a * t) * a)
    (.of_forall fun t ↦ (hasDerivAt_Phi (a * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul a))
    (.of_forall hasDerivAt_Phi) (.of_forall hφ)
    (tendsto_Phi_atBot.comp (tendsto_id.const_mul_atBot ha0)) tendsto_Phi_atBot ?_
  have hexp : Tendsto (fun t : ℝ ↦ a * Real.exp (-((a ^ 2 - 1) / 2 * t ^ 2))) atBot (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ (a ^ 2 - 1) / 2 * t ^ 2) atBot atTop :=
      (tendsto_pow_atTop two_ne_zero |>.comp tendsto_neg_atBot_atTop |>.congr fun t ↦ by
        simp).const_mul_atTop (by nlinarith)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul a
  refine hexp.congr fun t ↦ ?_
  rw [eq_div_iff (hφ t)]
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [show -(a * t) ^ 2 / 2 = -((a ^ 2 - 1) / 2 * t ^ 2) + -t ^ 2 / 2 by ring, Real.exp_add]
  ring

/-- **A bivariate normal pair has no tail dependence** (`BagariaFIDP`, ch. 18, Theorem 18.4): for
correlation `r` with `r² < 1`, `P(X ≤ t, Y ≤ t)/P(X ≤ t) = N₂(t, t; r)/Φ(t) → 0` as `t → −∞`.
At `r = 1` the ratio is `1`. -/
theorem tendsto_bivariateNormalCDF_diag_div_Phi (hr : r ^ 2 < 1) :
    Tendsto (fun t ↦ bivariateNormalCDF t t r / Phi t) atBot (𝓝 0) := by
  have hv : 0 < 2 + 2 * r := by nlinarith
  have ha : 1 < 2 / √(2 + 2 * r) := by
    rw [one_lt_div (Real.sqrt_pos.2 hv), Real.sqrt_lt' two_pos]
    nlinarith
  exact squeeze_zero (fun t ↦ div_nonneg measureReal_nonneg (Phi_nonneg t))
    (fun t ↦ div_le_div_of_nonneg_right (bivariateNormalCDF_diag_le hr t) (Phi_nonneg t))
    (tendsto_Phi_mul_div_Phi ha)

/-- Two names of the copula are both at most `q` with probability `N₂(Φ⁻¹(q), Φ⁻¹(q); ρ²)`. -/
theorem gaussianFactorCopula_real_pair_le (hρ : ρ ∈ Icc (-1) 1) {i j : Fin n} (hij : i ≠ j)
    {q : ℝ} (hq : q ∈ Ioo 0 1) :
    (gaussianFactorCopula n ρ).real {u | u i ≤ q ∧ u j ≤ q} =
      bivariateNormalCDF (PhiInv q) (PhiInv q) (ρ ^ 2) := by
  have hiff (x : ℝ) : Phi x ≤ q ↔ x ≤ PhiInv q := by
    rw [← strictMono_Phi.le_iff_le (b := PhiInv q), Phi_PhiInv hq]
  have hm : MeasurableSet {u : Fin n → ℝ | u i ≤ q ∧ u j ≤ q} :=
    (measurableSet_le (measurable_pi_apply i) measurable_const).inter
      (measurableSet_le (measurable_pi_apply j) measurable_const)
  rw [gaussianFactorCopula_eq_map hρ, map_measureReal_apply (by fun_prop) hm,
    ← measureReal_gaussianFactorVec_le hρ hij]
  congr 1
  ext z
  simp [hiff]

/-- **No lower tail dependence**: for `ρ² < 1` and two distinct names,
`P(Uᵢ ≤ q, Uⱼ ≤ q)/q → 0` as `q → 0⁺`. -/
theorem tendsto_gaussianFactorCopula_lowerTail (hρ : ρ ^ 2 < 1) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun q ↦ (gaussianFactorCopula n ρ).real {u | u i ≤ q ∧ u j ≤ q} / q)
      (𝓝[>] 0) (𝓝 0) := by
  have hρ' : ρ ∈ Icc (-1) 1 := abs_le.1 ((sq_lt_one_iff_abs_lt_one ρ).1 hρ).le
  refine ((tendsto_bivariateNormalCDF_diag_div_Phi (r := ρ ^ 2) (by nlinarith [sq_nonneg ρ])).comp
    tendsto_PhiInv_nhdsGT_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with q hq
  rw [gaussianFactorCopula_real_pair_le hρ' hij hq, Function.comp_apply, Phi_PhiInv hq]

/-- **No upper tail dependence** (`BagariaFIDP`, ch. 18, Definition 18.3 and Theorem 18.4): for
`ρ² < 1` and two distinct names, `P(Uᵢ > q, Uⱼ > q)/(1 − q) → 0` as `q → 1⁻`. At `ρ = ±1` the copula
is comonotone and the coefficient is `1`. -/
theorem tendsto_gaussianFactorCopula_upperTail (hρ : ρ ^ 2 < 1) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun q ↦ (gaussianFactorCopula n ρ).real {u | q < u i ∧ q < u j} / (1 - q))
      (𝓝[<] 1) (𝓝 0) := by
  have hρ' : ρ ∈ Icc (-1) 1 := abs_le.1 ((sq_lt_one_iff_abs_lt_one ρ).1 hρ).le
  have hC := isCopula_gaussianFactorCopula (n := n) hρ'
  have := hC.isProbabilityMeasure
  have hρ4 : (ρ ^ 2) ^ 2 < 1 := by nlinarith [sq_nonneg ρ]
  refine ((tendsto_bivariateNormalCDF_diag_div_Phi hρ4).comp
    (tendsto_neg_atTop_atBot.comp tendsto_PhiInv_nhdsLT_one)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with q hq
  have hm (k : Fin n) : MeasurableSet {u : Fin n → ℝ | u k ≤ q} :=
    measurableSet_le (measurable_pi_apply k) measurable_const
  have hcompl : {u : Fin n → ℝ | q < u i ∧ q < u j} = ({u | u i ≤ q} ∪ {u | u j ≤ q})ᶜ := by
    ext u
    simp
  have hunion := measureReal_union_add_inter (μ := gaussianFactorCopula n ρ)
    (s := {u | u i ≤ q}) (hm j)
  rw [hC.measureReal_coord_le i hq.1.le hq.2.le, hC.measureReal_coord_le j hq.1.le hq.2.le,
    show {u : Fin n → ℝ | u i ≤ q} ∩ {u | u j ≤ q} = {u | u i ≤ q ∧ u j ≤ q} from rfl,
    gaussianFactorCopula_real_pair_le hρ' hij hq] at hunion
  rw [hcompl, probReal_compl_eq_one_sub ((hm i).union (hm j)), Function.comp_apply,
    Function.comp_apply, bivariateNormalCDF_neg_neg _ _ hρ4.le, Phi_neg, Phi_PhiInv hq]
  congr 1
  linarith

/-! ### Continuity in the loading -/

/-- **The copula is continuous in the loading**: at every `u`, the distribution function
`C_ρ(u)` is a continuous function of `ρ ∈ [−1, 1]`. For fixed factors `Φ(Xᵢ)` is continuous in `ρ`,
and the event `Φ(Xᵢ) = uᵢ`, where the indicator could jump, is null because `Φ(Xᵢ)` is uniform. -/
theorem continuousOn_gaussianFactorCopula_real_Iic (u : Fin n → ℝ) :
    ContinuousOn (fun ρ ↦ (gaussianFactorCopula n ρ).real (Iic u)) (Icc (-1) 1) := by
  intro ρ₀ hρ₀
  have hset (ρ : ℝ) (hρ : ρ ∈ Icc (-1) 1) : (gaussianFactorCopula n ρ) (Iic u) =
      (stdNormalFactors n) {z | ∀ i, Phi (gaussianFactorVec ρ z i) ≤ u i} := by
    rw [gaussianFactorCopula_eq_map hρ, Measure.map_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hmeas (ρ : ℝ) :
      MeasurableSet {z : ℝ × (Fin n → ℝ) | ∀ i, Phi (gaussianFactorVec ρ z i) ≤ u i} := by
    rw [ofPred_forall]
    exact .iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have hne : ∀ᵐ z ∂stdNormalFactors n, ∀ i, Phi (gaussianFactorVec ρ₀ z i) ≠ u i := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hlaw : HasLaw (fun z ↦ Phi (gaussianFactorVec ρ₀ z i)) (volume.restrict (Ioo 0 1))
        (stdNormalFactors n) := by
      refine ⟨by fun_prop, ?_⟩
      rw [← map_Phi_gaussianReal, ← map_gaussianFactorVec hρ₀ i,
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    refine ae_of_ae_map (p := (· ≠ u i)) hlaw.aemeasurable ?_
    rw [hlaw.map_eq]
    exact Measure.ae_ne _ (u i)
  have key : Tendsto
      (fun ρ ↦ (stdNormalFactors n) {z | ∀ i, Phi (gaussianFactorVec ρ z i) ≤ u i}) (𝓝 ρ₀)
      (𝓝 ((stdNormalFactors n) {z | ∀ i, Phi (gaussianFactorVec ρ₀ z i) ≤ u i})) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (hmeas ρ₀) hmeas ?_
    filter_upwards [hne] with z hz
    have hcont (i : Fin n) : Continuous fun ρ ↦ Phi (gaussianFactorVec ρ z i) := by
      unfold gaussianFactorVec
      fun_prop
    have hev (i : Fin n) : ∀ᶠ ρ in 𝓝 ρ₀, Phi (gaussianFactorVec ρ z i) ≤ u i ↔
        Phi (gaussianFactorVec ρ₀ z i) ≤ u i := by
      rcases (hz i).lt_or_gt with h | h
      · filter_upwards [(hcont i).continuousAt.eventually_lt_const h] with ρ hρ
        exact iff_of_true hρ.le h.le
      · filter_upwards [(hcont i).continuousAt.eventually_const_lt h] with ρ hρ
        exact iff_of_false hρ.not_ge h.not_ge
    filter_upwards [eventually_all.2 hev] with ρ hρ
    exact forall_congr' hρ
  have := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (key.mono_left (nhdsWithin_le_nhds (s := Icc (-1) 1)))
  rw [← hset ρ₀ hρ₀] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [Function.comp_apply, ← hset ρ hρ, measureReal_def]

/-- **The independence limit**: `C_ρ(u) → Π(u)` as `ρ → 0`, for every `u`. -/
theorem tendsto_gaussianFactorCopula_real_Iic_zero (u : Fin n → ℝ) :
    Tendsto (fun ρ ↦ (gaussianFactorCopula n ρ).real (Iic u)) (𝓝 0)
      (𝓝 ((independenceCopula (Fin n)).real (Iic u))) := by
  rw [← gaussianFactorCopula_zero]
  exact (continuousOn_gaussianFactorCopula_real_Iic u).continuousAt
    (Icc_mem_nhds (by norm_num) one_pos)

/-- **The comonotone limit**: `C_ρ(u) → M(u)` as `ρ → 1⁻`, for every `u`. -/
theorem tendsto_gaussianFactorCopula_real_Iic_one (u : Fin n → ℝ) :
    Tendsto (fun ρ ↦ (gaussianFactorCopula n ρ).real (Iic u)) (𝓝[≤] 1)
      (𝓝 ((comonotoneCopula (Fin n)).real (Iic u))) := by
  rw [← gaussianFactorCopula_one, ← nhdsWithin_Icc_eq_nhdsLE (show (-1 : ℝ) < 1 by norm_num)]
  exact continuousOn_gaussianFactorCopula_real_Iic u 1 (by norm_num)

/-- **The comonotone limit at the other end**: `C_ρ(u) → M(u)` as `ρ → (−1)⁺`, for every `u`. The
copula depends on the loading through `ρ²` only, so the limit is not the countermonotone copula. -/
theorem tendsto_gaussianFactorCopula_real_Iic_neg_one (u : Fin n → ℝ) :
    Tendsto (fun ρ ↦ (gaussianFactorCopula n ρ).real (Iic u)) (𝓝[≥] (-1))
      (𝓝 ((comonotoneCopula (Fin n)).real (Iic u))) := by
  rw [← gaussianFactorCopula_one, ← gaussianFactorCopula_neg (by norm_num),
    ← nhdsWithin_Icc_eq_nhdsGE (show (-1 : ℝ) < 1 by norm_num)]
  exact continuousOn_gaussianFactorCopula_real_Iic u (-1) (by norm_num)

/-! ### Equicorrelated Gaussian vectors -/

/-- **A Gaussian law on `ℝⁿ` is determined by its coordinate means and covariances.** Mathlib's
`IsGaussian.ext_covarianceBilinDual`, read on the coordinate functionals, which span the dual. -/
theorem ext_of_isGaussian_of_covariance_eval {μ ν : Measure (Fin n → ℝ)} [IsGaussian μ]
    [IsGaussian ν] (hmean : ∀ i, ∫ x, x i ∂μ = ∫ x, x i ∂ν)
    (hcov : ∀ i j, cov[fun x ↦ x i, fun x ↦ x j; μ] = cov[fun x ↦ x i, fun x ↦ x j; ν]) :
    μ = ν := by
  refine IsGaussian.ext_covarianceBilinDual ?_ ?_
  · ext i
    rw [eval_integral fun i ↦ (IsGaussian.integrable_id (μ := μ)).eval i,
      eval_integral fun i ↦ (IsGaussian.integrable_id (μ := ν)).eval i]
    exact hmean i
  · have hL (L : StrongDual ℝ (Fin n → ℝ)) :
        L = ∑ i, L (Pi.single i 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    ext L L'
    rw [hL L, hL L']
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    exact hcov _ _

/-- The law of the latent vector is Gaussian: the vector is a continuous linear image of the
factors. -/
instance isGaussian_map_gaussianFactorVec (ρ : ℝ) :
    IsGaussian ((stdNormalFactors n).map (gaussianFactorVec ρ)) := by
  let L : ℝ × (Fin n → ℝ) →L[ℝ] Fin n → ℝ := ContinuousLinearMap.pi fun i ↦
    ρ • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) + √(1 - ρ ^ 2) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))
  have hL : ⇑L = gaussianFactorVec ρ := by
    ext z i
    simp [L, gaussianFactorVec]
  rw [← hL]
  infer_instance

/-- **An equicorrelated Gaussian law is a one-factor law**: a Gaussian law on `ℝⁿ` whose
coordinates are centred with unit variance and have one common correlation `r ∈ [0, 1]` is the law
of `√r Z₀ + √(1 − r) Zᵢ`, the latent vector at loading `√r`. -/
theorem eq_map_gaussianFactorVec_of_equicorrelated {μ : Measure (Fin n → ℝ)} [IsGaussian μ]
    (hr : r ∈ Icc 0 1) (hmean : ∀ i, ∫ x, x i ∂μ = 0) (hvar : ∀ i, Var[fun x ↦ x i; μ] = 1)
    (hcov : ∀ i j, i ≠ j → cov[fun x ↦ x i, fun x ↦ x j; μ] = r) :
    μ = (stdNormalFactors n).map (gaussianFactorVec √r) := by
  have hρ : √r ∈ Icc (-1) 1 :=
    ⟨by linarith [Real.sqrt_nonneg r], Real.sqrt_le_one.2 hr.2⟩
  refine ext_of_isGaussian_of_covariance_eval (fun i ↦ ?_) fun i j ↦ ?_
  · rw [hmean i, integral_map (measurable_gaussianFactorVec _).aemeasurable
      (measurable_pi_apply i).aestronglyMeasurable, integral_gaussianFactorVec hρ i]
  · rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable (by fun_prop)]
    obtain rfl | hij := eq_or_ne i j
    · rw [covariance_self (measurable_pi_apply i).aemeasurable, covariance_self (by fun_prop),
        hvar i, variance_gaussianFactorVec hρ i]
    · rw [hcov i j hij, covariance_gaussianFactorVec _ hij, Real.sq_sqrt hr.1]

/-- The copula of a random vector depends only on its law. -/
private lemma copulaOf_eq_copulaOf_map {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → Fin n → ℝ} (hX : AEMeasurable X P) :
    copulaOf X P = copulaOf (fun x : Fin n → ℝ ↦ x) (P.map X) := by
  have hi (i : Fin n) : (P.map X).map (fun x ↦ x i) = P.map fun ω ↦ X ω i :=
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX
  have hF : Measurable fun (x : Fin n → ℝ) i ↦ cdf (P.map fun ω ↦ X ω i) (x i) :=
    .of_eval fun i ↦ (monotone_cdf _).measurable.comp (measurable_pi_apply i)
  simp only [copulaOf, hi]
  exact (AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hX).symm

/-- **The copula of an equicorrelated Gaussian vector is the one-factor copula** at loading `√r`,
for a random vector on any probability space whose coordinates are jointly Gaussian, centred with
unit variance, and have one common correlation `r ∈ [0, 1]`. -/
theorem copulaOf_eq_gaussianFactorCopula {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → Fin n → ℝ} (hX : HasGaussianLaw X P) (hr : r ∈ Icc 0 1)
    (hmean : ∀ i, ∫ ω, X ω i ∂P = 0) (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = 1)
    (hcov : ∀ i j, i ≠ j → cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = r) :
    copulaOf X P = gaussianFactorCopula n √r := by
  have hXm := hX.aemeasurable
  have := hX.isGaussian_map
  have hlaw := eq_map_gaussianFactorVec_of_equicorrelated (μ := P.map X) hr
    (fun i ↦ by rw [integral_map hXm (measurable_pi_apply i).aestronglyMeasurable, hmean i])
    (fun i ↦ by rw [variance_map (measurable_pi_apply i).aemeasurable hXm]; exact hvar i)
    (fun i j hij ↦ by rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hXm, hcov i j hij])
  rw [gaussianFactorCopula, copulaOf_eq_copulaOf_map hXm,
    copulaOf_eq_copulaOf_map (measurable_gaussianFactorVec _).aemeasurable, hlaw]

end MathFinLib
