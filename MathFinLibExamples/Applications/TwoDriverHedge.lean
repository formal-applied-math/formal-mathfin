/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Hedging a claim on two correlated Bachelier stocks

Two stocks follow the Bachelier model under the pricing measure, with zero interest rate:

  `S¹_t = 100 + 2 B⁰_t`,  `S²_t = 100 + 3 B⁰_t + 4 B¹_t`,

where `(B⁰, B¹)` is a Brownian family with continuous paths and the information is its joint
natural filtration `𝒢`. This is the market of `vectorMarket` with the constant loading matrix
`!![2, 0; 3, 4]`, which is invertible. So every square-integrable `𝒢_T`-measurable claim is
replicated by holdings in the two stocks, and every pricing measure of the market agrees with
`μ` on `𝒢_T`. The holdings are `θ¹ = φ⁰/2 − 3 φ¹/8` and `θ² = φ¹/4`, where `φ` are the
integrands of the claim against the drivers.

The prices at `T` have covariance `6 T` and variances `4 T` and `25 T`, so their correlation is
`3/5`. The option to exchange stock 1 for stock 2 pays `(S²_T − S¹_T)⁺`. The spread
`S²_T − S¹_T` is Gaussian with mean zero and variance `17 T`, so every pricing measure of the
market values the option at `√(17 T / (2 π))`, about `1.645` at `T = 1`. This is the Bachelier
formula at the money.

If the second stock cannot be traded, the payoff `S²_T` is no longer replicated. The expected
squared error of any cash amount plus any predictable holding of the first stock is at least
`16 T`, and some holding with `100` in cash attains it. The holding may depend on the past of
both drivers. Its gain is `∫θ dS¹ = 2 ∫θ dB⁰`.
-/

@[expose] public section

namespace MathFinLib.Examples.TwoDriverHedge

open MeasureTheory ProbabilityTheory Filter
open MathFinLib MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT itoIntegralCLMT_norm)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM_terminal_eq)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hBmeas : ∀ j t, Measurable (B j t)}

/-- The loadings of the two stocks on the two drivers. -/
def loading : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 3, 4]

/-- The price of stock `i`, started at 100. -/
def price (B : Fin 2 → ℝ≥0 → Ω → ℝ) (i : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  100 + ∑ j, loading i j * B j t ω

variable (h : IsBrownianFamily B (jointNatFiltration hBmeas) μ) (T : ℝ≥0)

/-- The loading matrix as constant predictable integrands. -/
noncomputable def loadingLp (i j : Fin 2) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)) :=
  Lp.const 2 _ (loading i j)

lemma loadingLp_det_ne_zero :
    ∀ᵐ z ∂(trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
      (Matrix.of fun i j ↦ loadingLp (μ := μ) (hBmeas := hBmeas) T i j z).det ≠ 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    Lp.coeFn_const 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)) (loading i j)]
    with z hz
  have hm : (Matrix.of fun i j ↦ loadingLp (μ := μ) (hBmeas := hBmeas) T i j z) = loading :=
    Matrix.ext fun i j ↦ hz i j
  rw [hm, loading, Matrix.det_fin_two_of]
  norm_num

/-- The integral of the constant loading against driver `j` is the loading times `B^j_T`. -/
lemma itoIntegral_loadingLp (i j : Fin 2) :
    ⇑(itoIntegralCLMT (h.filtered j) T (loadingLp T i j))
      =ᵐ[μ] fun ω ↦ loading i j * B j T ω := by
  have hc : loadingLp (μ := μ) (hBmeas := hBmeas) T i j
      = loading i j • Lp.const 2 _ (1 : ℝ) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_const 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))
      (loading i j), Lp.coeFn_const 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))
      (1 : ℝ), Lp.coeFn_smul (loading i j)
        (Lp.const 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)) (1 : ℝ))] with z h1 h2 h3
    rw [loadingLp, h1, h3, Pi.smul_apply, h2]
    simp
  rw [hc, map_smul]
  filter_upwards [Lp.coeFn_smul (loading i j)
      (itoIntegralCLMT (h.filtered j) T (Lp.const 2 _ 1)),
    itoIntegralCLMT_const_one (h.filtered j) T] with ω h1 h2
  rw [h1, Pi.smul_apply, ← h2, smul_eq_mul]

/-- **The market's prices at `T` are the Bachelier prices.** -/
theorem vectorPrice_eq_price (i : Fin 2) :
    vectorPrice h T (loadingLp T) (fun _ ↦ 100) i T =ᵐ[μ] price B i T := by
  filter_upwards [vectorPrice_ae_eq h T (loadingLp T) (fun _ ↦ 100) i T,
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun j ↦ itoIntegralCLMT (h.filtered j) T (loadingLp T i j)),
    ae_all_iff.mpr (itoIntegral_loadingLp h T i)] with ω h1 h2 h3
  simp only [itoProcessCLM_terminal_eq] at h1
  rw [h1, h2, price]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ h3 j)

/-- **Both stocks traded: every claim is replicated**, with the holdings computed from the
integrands `φ` of the claim against the drivers. -/
theorem exists_replicating_holdings (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (F : Lp ℝ 2 μ) (hF : AEStronglyMeasurable[jointNatFiltration hBmeas T] (⇑F) μ) :
    ∃ (Δ : Fin 2 → ℝ≥0 × Ω → ℝ)
      (φ : Fin 2 → Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))),
      (⇑F) =ᵐ[μ] (fun ω ↦ (∫ x, F x ∂μ) + (∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) ω) ∧
      ∀ᵐ z ∂(trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
        Δ 0 z = φ 0 z / 2 - 3 * φ 1 z / 8 ∧ Δ 1 z = φ 1 z / 4 := by
  obtain ⟨Δ, φ, -, hφ, hrep, -⟩ := exists_replicating_holdings_ae_unique h T (loadingLp T) rfl
    hBcont (loadingLp_det_ne_zero T) F hF
  refine ⟨Δ, φ, hrep, ?_⟩
  filter_upwards [hφ 0, hφ 1, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    Lp.coeFn_const 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)) (loading i j)]
    with z h0 h1 hz
  have hz' (i j : Fin 2) : loadingLp (μ := μ) (hBmeas := hBmeas) T i j z = loading i j := hz i j
  simp only [Fin.sum_univ_two, hz', loading, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  constructor <;> linarith

/-- **The exchange option has one price.** Every pricing measure of the market gives the claim
`(S²_T − S¹_T)⁺` the mean it has under `μ`. -/
theorem integral_exchange_eq (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {Q : Measure Ω}
    (hQ : (vectorMarket h T (loadingLp T) fun _ ↦ 100).IsPricingMeasure T Q) :
    ∫ ω, max (price B 1 T ω - price B 0 T ω) 0 ∂Q
      = ∫ ω, max (price B 1 T ω - price B 0 T ω) 0 ∂μ := by
  have htrim := trim_eq_of_isPricingMeasure h T (loadingLp T) (fun _ ↦ 100) rfl hBcont
    (loadingLp_det_ne_zero T) hQ
  have hBm (j : Fin 2) : Measurable[jointNatFiltration hBmeas T] (B j T) :=
    (h.adapted j T).measurable
  have hpm (i : Fin 2) : Measurable[jointNatFiltration hBmeas T] (price B i T) :=
    measurable_const.add (Finset.measurable_sum _ fun j _ ↦ (hBm j).const_mul (loading i j))
  have hFm : StronglyMeasurable[jointNatFiltration hBmeas T]
      fun ω ↦ max (price B 1 T ω - price B 0 T ω) 0 :=
    (((hpm 1).sub (hpm 0)).max measurable_const).stronglyMeasurable
  exact hFm.integral_eq_of_trim_eq htrim

include h in
/-- The covariance of two prices at `T` is the product of their loadings times `T`. -/
theorem covariance_price (i k : Fin 2) :
    cov[price B i T, price B k T; μ] = (∑ j, loading i j * loading k j) * T := by
  have hmem (j : Fin 2) (c : ℝ) : MemLp (fun ω ↦ c * B j T ω) 2 μ :=
    (((h.law j).isGaussianProcess.hasGaussianLaw_eval T).memLp_two).const_mul c
  have hint (i : Fin 2) : Integrable (fun ω ↦ ∑ j, loading i j * B j T ω) μ :=
    integrable_finsetSum _ fun j _ ↦ (hmem j _).integrable one_le_two
  unfold price
  rw [covariance_const_add_left (hint i), covariance_const_add_right (hint k),
    covariance_fun_sum_fun_sum (fun j ↦ hmem j _) (fun j ↦ hmem j _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      (h.law j).covariance_eval T T, min_self, mul_assoc]
  · intro l _ hl
    have hi : IndepFun (B j T) (B l T) μ :=
      (h.indepFun_paths hl.symm).comp (measurable_pi_apply T) (measurable_pi_apply T)
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hi.covariance_eq_zero ((h.law j).isGaussianProcess.hasGaussianLaw_eval T).memLp_two
        ((h.law l).isGaussianProcess.hasGaussianLaw_eval T).memLp_two, mul_zero, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

include h in
/-- **The two prices have correlation `3/5`.** -/
theorem correlation_price :
    cov[price B 0 T, price B 1 T; μ]
      = 3 / 5 * (Real.sqrt (cov[price B 0 T, price B 0 T; μ])
        * Real.sqrt (cov[price B 1 T, price B 1 T; μ])) := by
  have hT' : (0 : ℝ) ≤ T := T.coe_nonneg
  simp only [covariance_price h T, Fin.sum_univ_two, loading, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show ((2 : ℝ) * 2 + 0 * 0) * T = 2 ^ 2 * T by ring,
    show ((3 : ℝ) * 3 + 4 * 4) * T = 5 ^ 2 * T by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
    Real.sqrt_sq (by norm_num)]
  linear_combination (-6 : ℝ) * Real.mul_self_sqrt hT'

/-- **The value of the exchange option.** Every pricing measure of the market values
`(S²_T − S¹_T)⁺` at `√(17 T / (2 π))`: the Bachelier call at the money, with volatility
`√17`. -/
theorem integral_exchange_eq_sqrt (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (hT : 0 < T) {Q : Measure Ω}
    (hQ : (vectorMarket h T (loadingLp T) fun _ ↦ 100).IsPricingMeasure T Q) :
    ∫ ω, max (price B 1 T ω - price B 0 T ω) 0 ∂Q = Real.sqrt (17 * T / (2 * Real.pi)) := by
  have h17 : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set c : Fin 2 → ℝ := ![1 / Real.sqrt 17, 4 / Real.sqrt 17] with hc_def
  have hc : ∑ j, c j ^ 2 = 1 := by
    simp only [hc_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]
    norm_num
  have hZ := scaled_isPreBrownian_eval_law _
    (h.linearCombination c hc).toIsPreBrownianReal hT'
  rw [Real.toNNReal_coe] at hZ
  have hcall := bachelier_call_formula (Q := μ) (S_0 := 100) (K := 100) (σ := Real.sqrt 17)
    (T := (T : ℝ)) ⟨by norm_num, h17, hT', hZ⟩
  have hpay : ∀ ω, max (price B 1 T ω - price B 0 T ω) 0
      = max (bachelierTerminal 100 (Real.sqrt 17) T
          ((∑ j, c j * B j T ω) / Real.sqrt T) - 100) 0 := by
    intro ω
    have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hT').ne'
    congr 1
    simp only [price, bachelierTerminal, hc_def, Fin.sum_univ_two, loading, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  rw [integral_exchange_eq h T hBcont hQ, integral_congr_ae (Eventually.of_forall hpay), hcall,
    bachelierD, sub_self, zero_mul, zero_add, zero_div, gaussianPDFReal,
    Real.sqrt_div (by positivity), Real.sqrt_mul (show (0 : ℝ) ≤ 17 by norm_num)]
  simp [div_eq_mul_inv]

/-- The holding `θ` of stock 1 alone gains `2 ∫θ dB⁰`; the error on the payoff `S²_T` then
splits into the unit integral against `B¹` and an integral against `B⁰`. -/
theorem residual_ae_eq
    {e : Fin 2 → Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))}
    (he : ∀ j, B j T =ᵐ[μ] ⇑(itoIntegralCLMT (h.filtered j) T (e j))) (a : ℝ)
    (θ : Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))) :
    (fun ω ↦ price B 1 T ω - a - ((2 : ℝ) • itoIntegralCLMT (h.filtered 0) T θ : Lp ℝ 2 μ) ω)
      =ᵐ[μ] ⇑(itoIntegralCLMT (h.filtered 1) T ((4 : ℝ) • e 1)
        - (Lp.const 2 μ (a - 100) + ∑ j ∈ ({0} : Finset (Fin 2)),
            itoIntegralCLMT (h.filtered j) T ((2 : ℝ) • θ - (3 : ℝ) • e 0))) := by
  rw [Finset.sum_singleton, map_smul (itoIntegralCLMT (h.filtered 1) T),
    map_sub (itoIntegralCLMT (h.filtered 0) T), map_smul (itoIntegralCLMT (h.filtered 0) T),
    map_smul (itoIntegralCLMT (h.filtered 0) T)]
  set I0 := itoIntegralCLMT (h.filtered 0) T θ
  set E0 := itoIntegralCLMT (h.filtered 0) T (e 0) with hE0
  set E1 := itoIntegralCLMT (h.filtered 1) T (e 1) with hE1
  filter_upwards [he 0, he 1, Lp.coeFn_smul (2 : ℝ) I0, Lp.coeFn_smul (4 : ℝ) E1,
    Lp.coeFn_smul (3 : ℝ) E0, Lp.coeFn_sub ((2 : ℝ) • I0) ((3 : ℝ) • E0),
    Lp.coeFn_const 2 μ (a - 100),
    Lp.coeFn_add (Lp.const 2 μ (a - 100)) ((2 : ℝ) • I0 - (3 : ℝ) • E0),
    Lp.coeFn_sub ((4 : ℝ) • E1) (Lp.const 2 μ (a - 100) + ((2 : ℝ) • I0 - (3 : ℝ) • E0))]
    with ω h0 h1 h2 h4 h3 h23 hc hadd hsub
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hc, h23, Pi.sub_apply, h2, h3, h4]
  simp only [Function.const_apply, Pi.smul_apply, smul_eq_mul, price, loading, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [h0, h1]
  ring

/-- **Stock 1 alone: the residual variance is at least `16 T`.** No cash amount and no
predictable holding of the first stock brings the expected squared error on `S²_T` below
`16 T`. -/
theorem sixteen_mul_le_integral_sq_residual (a : ℝ)
    (θ : Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas))) :
    16 * (T : ℝ) ≤ ∫ ω, (price B 1 T ω - a
      - ((2 : ℝ) • itoIntegralCLMT (h.filtered 0) T θ : Lp ℝ 2 μ) ω) ^ 2 ∂μ := by
  let e : Fin 2 → Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)) :=
    fun _ ↦ Lp.const 2 _ 1
  have he (j : Fin 2) : B j T =ᵐ[μ] ⇑(itoIntegralCLMT (h.filtered j) T (e j)) :=
    itoIntegralCLMT_const_one (h.filtered j) T
  have hnorm (j : Fin 2) : ‖e j‖ ^ 2 = T := norm_sq_const_one (h.filtered j) T
  have hbound := h.norm_le_norm_itoIntegral_sub T (k := 1) (S := {0}) (by decide) (a - 100)
    ((4 : ℝ) • e 1) fun _ ↦ (2 : ℝ) • θ - (3 : ℝ) • e 0
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [norm_smul, mul_pow, hnorm 1, Real.norm_ofNat, lp_two_norm_sq] at hsq
  refine (le_of_eq (by norm_num)).trans (hsq.trans_eq (integral_congr_ae ?_))
  filter_upwards [residual_ae_eq h T he a θ] with ω hω
  rw [hω]

/-- **The bound is attained**: 100 in cash with a suitable holding of stock 1 (`3/2` of the
integrand of `B⁰_T`) leaves an expected squared error of exactly `16 T`. -/
theorem exists_holding_integral_sq_residual_eq :
    ∃ θ : Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
      ∫ ω, (price B 1 T ω - 100
        - ((2 : ℝ) • itoIntegralCLMT (h.filtered 0) T θ : Lp ℝ 2 μ) ω) ^ 2 ∂μ = 16 * (T : ℝ) := by
  let e : Fin 2 → Lp ℝ 2 (trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)) :=
    fun _ ↦ Lp.const 2 _ 1
  have he (j : Fin 2) : B j T =ᵐ[μ] ⇑(itoIntegralCLMT (h.filtered j) T (e j)) :=
    itoIntegralCLMT_const_one (h.filtered j) T
  have hnorm (j : Fin 2) : ‖e j‖ ^ 2 = T := norm_sq_const_one (h.filtered j) T
  refine ⟨(3 / 2 : ℝ) • e 0, ?_⟩
  have hres : (fun ω ↦ price B 1 T ω - 100
        - ((2 : ℝ) • itoIntegralCLMT (h.filtered 0) T ((3 / 2 : ℝ) • e 0) : Lp ℝ 2 μ) ω)
      =ᵐ[μ] ⇑(itoIntegralCLMT (h.filtered 1) T ((4 : ℝ) • e 1)) := by
    refine (residual_ae_eq h T he 100 _).trans (Eventually.of_forall fun ω ↦ ?_)
    rw [show (2 : ℝ) • (3 / 2 : ℝ) • e 0 - (3 : ℝ) • e 0 = 0 by module]
    simp
  rw [integral_congr_ae (g := fun ω ↦
      itoIntegralCLMT (h.filtered 1) T ((4 : ℝ) • e 1) ω ^ 2)
    (by filter_upwards [hres] with ω hω; rw [hω]), ← lp_two_norm_sq, itoIntegralCLMT_norm,
    norm_smul, mul_pow, hnorm 1, Real.norm_ofNat]
  norm_num

end MathFinLib.Examples.TwoDriverHedge
