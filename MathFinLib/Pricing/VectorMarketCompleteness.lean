/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.VectorMartingaleLaw
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoGradient
public import MathFinLib.Pricing.FTAP.Continuous.DensityTest

/-!
# Completeness of a market driven by several Brownian motions

Take as many assets as drivers. In units of the numéraire asset `i` has the price
`Sⁱ = S0ⁱ + ∑ⱼ ∫ Λᵢⱼ dBʲ`, where the drivers `Bʲ` are independent Brownian motions under `μ`,
the information is their joint natural filtration, and the loading matrix `Λ` is predictable,
square integrable and invertible almost everywhere. The law `μ` is the pricing law of the model:
the prices carry no drift.

Every square-integrable claim `H` known at `T` is `E[H]` plus gains `∑ⱼ ∫(∑ᵢ Δᵢ Λᵢⱼ) dBʲ` of
predictable holdings `Δ`, whose exposures `φⱼ = ∑ᵢ Δᵢ Λᵢⱼ` to the drivers are square integrable.
The holdings solve `Λᵀ Δ = φ` and are unique almost everywhere. "Gains" means these driver
integrals. For bounded simple holdings they are the trading gains of `Δ` in the prices
(`ae_sum_gain_vectorPrice_eq`). For other holdings no integral of `Δ` against the prices is
defined here. Every pricing measure of the market agrees with `μ` on the information at `T`.

The uniqueness of the pricing law holds beyond this market. Let any family of martingales of
the joint filtration have increments `∑ⱼ ∫ψᵢⱼ dBʲ`, and let the only vector of integrands
orthogonal to all the `ψᵢ` be zero. Then every law `Q ≪ μ` making them martingales up to `T`
agrees with `μ` on the information at `T`. The square market is the case of as many assets as
drivers with `ψ = Λ` invertible.

A physical law with a drift, and the change of measure that removes it, are not treated here; nor
is the converse, that completeness forces `Λ` to be invertible.

## Main definitions

* `vectorPrice`: the adapted version of the price of each asset.
* `vectorMarket`: the library's `Market` with these prices and the unit numéraire.

## Main results

* `vectorPrice_martingale`, `isPricingMeasure_vectorMarket`: `μ` is a pricing measure.
* `ae_sum_gain_vectorPrice_eq`: the gains of simple holdings are driver integrals.
* `exists_replicating_holdings_ae_unique`: replication by holdings unique almost everywhere.
* `trim_eq_of_vectorMartingales_of_orthogonal_eq_zero`: one martingale law for a family of
  martingales whose integrands leave no nonzero orthogonal vector.
* `trim_eq_of_martingale_vectorPrice`, `trim_eq_of_isPricingMeasure`,
  `existsUnique_trim_pricingLaw`: the pricing law of the market is unique on the information
  at `T`.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

market completeness, replication, several Brownian motions, volatility matrix, pricing measure,
JEL G13, MSC 60H05, MSC 91G20
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Matrix ItoLocalMartingale
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT ae_fst_mem_Ioc_trimMeasureT TBoundedSP)
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} [Fintype J]

variable (h : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
  (Λ : J → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (S0 : J → ℝ)

/-- The price of asset `i` in units of the numéraire, as the conditional expectation of its
value at `T`: an adapted version of `S0ⁱ + ∑ⱼ ∫₀ᵗ Λᵢⱼ dBʲ`. -/
def vectorPrice (i : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  S0 i + (μ[⇑(vectorItoIsometry h T (WithLp.toLp 2 (Λ i))) | ℱ t]) ω

/-- At each date the price is its constant plus the integral processes against the drivers. -/
theorem vectorPrice_ae_eq (i : J) (t : ℝ≥0) :
    vectorPrice h T Λ S0 i t =ᵐ[μ]
      fun ω ↦ S0 i + (∑ j, itoProcessCLM (h.filtered j) T t (Λ i j)) ω := by
  have hproj : (condExpL2 ℝ ℝ (ℱ.le t) (vectorItoIsometry h T (WithLp.toLp 2 (Λ i))) : Lp ℝ 2 μ)
      = ∑ j, itoProcessCLM (h.filtered j) T t (Λ i j) := by
    rw [vectorItoIsometry_apply, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      (CommonProcessGeneral.itoProcessCLM_eq_condExpL2 (h.filtered j) T t (Λ i j)).symm
  have hce := (Lp.memLp (vectorItoIsometry h T (WithLp.toLp 2 (Λ i)))).condExpL2_ae_eq_condExp
    (𝕜 := ℝ) (ℱ.le t)
  rw [Lp.toLp_coeFn, hproj] at hce
  filter_upwards [hce] with ω hω
  rw [vectorPrice, hω]

/-- Each price is a `μ`-martingale. -/
theorem vectorPrice_martingale (i : J) : Martingale (vectorPrice h T Λ S0 i) ℱ μ :=
  (martingale_const ℱ μ (S0 i)).add (martingale_condExp _ ℱ μ)

/-- The market with these prices and the unit numéraire. Its reference law is `μ`. -/
def vectorMarket : Market J Ω :=
  ⟨μ, ℱ, vectorPrice h T Λ S0, fun _ _ ↦ 1, fun _ _ ↦ one_pos,
    fun i ↦ (vectorPrice_martingale h T Λ S0 i).stronglyAdapted, stronglyAdapted_const _ 1⟩

/-- With the unit numéraire the deflated price is the price. -/
@[simp] lemma vectorMarket_deflated (i : J) :
    (vectorMarket h T Λ S0).deflated i = vectorPrice h T Λ S0 i :=
  funext₂ fun _ _ ↦ div_one _

/-- The reference law is a pricing measure of the market. -/
theorem isPricingMeasure_vectorMarket : (vectorMarket h T Λ S0).IsPricingMeasure T μ := by
  refine .of_isEquivProbMeasure ⟨inferInstance, .rfl, .rfl⟩ fun i ↦ ?_
  rw [vectorMarket_deflated]
  exact martingale_min_of_martingale (vectorPrice_martingale h T Λ S0 i) T

/-- The increment of a price over `[0,T]` is the sum of the integrals of its loadings. -/
theorem vectorPrice_sub_ae_eq (i : J) :
    (fun ω ↦ vectorPrice h T Λ S0 i T ω - vectorPrice h T Λ S0 i 0 ω)
      =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (Λ i j)) := by
  have h0 : ∑ j, itoProcessCLM (h.filtered j) T 0 (Λ i j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      CommonProcessGeneral.itoProcessCLM_zero_time (h.filtered j) T (Λ i j)
  filter_upwards [vectorPrice_ae_eq h T Λ S0 i T, vectorPrice_ae_eq h T Λ S0 i 0,
    Lp.coeFn_zero ℝ 2 μ] with ω h1 h2 h3
  rw [h0, h3, Pi.zero_apply, add_zero] at h2
  simp only [CommonProcessGeneral.itoProcessCLM_terminal_eq] at h1
  rw [h1, h2, add_sub_cancel_left]

/-- **The gains of simple holdings are driver integrals.** Hold `Vᵢ`, a bounded predictable
simple process on `[0,T]`, of asset `i`. The total trading gain
`∑ᵢ ∑ v (Sⁱ_b − Sⁱ_a)` over the bands `(a,b]` of `Vᵢ` is `∑ⱼ ∫₀ᵀ φⱼ dBʲ`, where
`φⱼ = ∑ᵢ Vᵢ Λᵢⱼ` is the exposure to driver `j`. -/
theorem ae_sum_gain_vectorPrice_eq (V : J → TBoundedSP T ℱ)
    (φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : ∀ j, φ j =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ ∑ i, (V i).val z.1 z.2 * Λ i j z) :
    (fun ω ↦ ∑ i, (V i).val.value.sum fun p v ↦
        v ω * (vectorPrice h T Λ S0 i p.2 ω - vectorPrice h T Λ S0 i p.1 ω))
      =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) := by
  have hband (i : J) (p : (V i).val.value.support) (j : J) :
      ∃ χ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
        ⇑χ =ᵐ[trimMeasureT (μ := μ) T ℱ] (fun z ↦ (Set.Ioc p.1.1 p.1.2).indicator
          (fun _ ↦ (V i).val.value p.1 z.2 * Λ i j z) z.1) ∧
        ⇑(itoIntegralCLMT (h.filtered j) T χ) =ᵐ[μ] fun ω ↦ (V i).val.value p.1 ω
          * (itoProcessCLM (h.filtered j) T p.1.2 (Λ i j) ω
            - itoProcessCLM (h.filtered j) T p.1.1 (Λ i j) ω) := by
    obtain ⟨C, hC⟩ := (V i).val.bounded_value
    exact exists_rectIntegrand (h.filtered j) T (Λ i j)
      ((V i).val.le_of_mem_support_value p.1 p.2) ((V i).property p.1 p.2)
      ((V i).val.measurable_value p.1) (C := C)
      fun ω ↦ by simpa [Real.norm_eq_abs] using hC p.1 p.2 ω
  choose χ hχ hIχ using hband
  have hφχ (j : J) : φ j = ∑ i, ∑ p, χ i p j := by
    refine Lp.ext ?_
    have hsum : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
        (∑ i, ∑ p, χ i p j : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) z = ∑ i, ∑ p, χ i p j z := by
      have h1 := ae_all_iff.mpr fun i ↦
        Lp.coeFn_fun_finsetSum Finset.univ (fun p ↦ χ i p j)
      filter_upwards [h1, Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ ∑ p, χ i p j)]
        with z e1 e2
      rw [e2]
      exact Finset.sum_congr rfl fun i _ ↦ e1 i
    filter_upwards [hφ j, hsum, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun p ↦ hχ i p j,
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with z h1 h2 h3 hz
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hV : (V i).val z.1 z.2 = ∑ p : (V i).val.value.support,
        (Set.Ioc p.1.1 p.1.2).indicator (fun _ ↦ (V i).val.value p.1 z.2) z.1 := by
      rw [SimpleProcess.apply_eq, Set.indicator_of_notMem (show z.1 ∉ ({⊥} : Set ℝ≥0) from
        fun hb ↦ hz.1.ne' hb), zero_add]
      exact (Finset.sum_coe_sort (V i).val.value.support fun p ↦
        (Set.Ioc p.1 p.2).indicator (fun _ ↦ (V i).val.value p z.2) z.1).symm
    rw [hV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [h3 i p]
    exact (Set.indicator_mul_left _ _ fun _ ↦ Λ i j z).symm
  have hterm (i : J) (p : (V i).val.value.support) :
      (fun ω ↦ (V i).val.value p.1 ω
          * (vectorPrice h T Λ S0 i p.1.2 ω - vectorPrice h T Λ S0 i p.1.1 ω))
        =ᵐ[μ] fun ω ↦ ∑ j, itoIntegralCLMT (h.filtered j) T (χ i p j) ω := by
    filter_upwards [ae_all_iff.mpr (hIχ i p), vectorPrice_ae_eq h T Λ S0 i p.1.2,
      vectorPrice_ae_eq h T Λ S0 i p.1.1,
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun j ↦ itoProcessCLM (h.filtered j) T p.1.2 (Λ i j)),
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun j ↦ itoProcessCLM (h.filtered j) T p.1.1 (Λ i j))] with ω h1 h2 h3 h4 h5
    simp only [h1]
    rw [h2, h3, h4, h5, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have htot : ∑ j, itoIntegralCLMT (h.filtered j) T (φ j)
      = ∑ i, ∑ p, ∑ j, itoIntegralCLMT (h.filtered j) T (χ i p j) := by
    simp only [hφχ, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hcoe : ∀ᵐ ω ∂μ,
      (∑ i, ∑ p, ∑ j, itoIntegralCLMT (h.filtered j) T (χ i p j) : Lp ℝ 2 μ) ω
        = ∑ i, ∑ p, ∑ j, itoIntegralCLMT (h.filtered j) T (χ i p j) ω := by
    have h1 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun p ↦
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun j ↦ itoIntegralCLMT (h.filtered j) T (χ i p j))
    have h2 := ae_all_iff.mpr fun i ↦ Lp.coeFn_fun_finsetSum Finset.univ
      (fun p ↦ ∑ j, itoIntegralCLMT (h.filtered j) T (χ i p j))
    filter_upwards [h1, h2, Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ ∑ p, ∑ j, itoIntegralCLMT (h.filtered j) T (χ i p j))] with ω e1 e2 e3
    rw [e3]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e2 i]
    exact Finset.sum_congr rfl fun p _ ↦ e1 i p
  rw [htot]
  filter_upwards [hcoe, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hterm i)] with ω h1 h2
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun p _ ↦ h2 i p

/-! ### Replication -/

/-- **Completeness.** With `Λ` invertible almost everywhere, a square-integrable claim `H` known
at `T` is `E[H]` plus the integrals of the exposures `φⱼ = ∑ᵢ Δᵢ Λᵢⱼ` of predictable holdings
`Δ`. Any constant and holdings replicating `H` in this way are `E[H]` and `Δ`. -/
theorem exists_replicating_holdings_ae_unique [DecidableEq J]
    {hBmeas : ∀ j t, Measurable (B j t)} (hℱ : ℱ = jointNatFiltration hBmeas)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (hΛ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), (Matrix.of fun i j ↦ Λ i j z).det ≠ 0)
    (H : Lp ℝ 2 μ) (hH : AEStronglyMeasurable[ℱ T] (⇑H) μ) :
    ∃ (Δ : J → ℝ≥0 × Ω → ℝ) (φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)),
      (∀ i, Measurable[ℱ.predictable] (Δ i)) ∧
      (∀ j, φ j =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ∑ i, Δ i z * Λ i j z) ∧
      (⇑H) =ᵐ[μ] (fun ω ↦ (∫ x, H x ∂μ) + (∑ j, itoIntegralCLMT (h.filtered j) T (φ j)) ω) ∧
      ∀ (d : ℝ) (Δ' : J → ℝ≥0 × Ω → ℝ) (φ' : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)),
        (∀ j, φ' j =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ ∑ i, Δ' i z * Λ i j z) →
        (⇑H) =ᵐ[μ] (fun ω ↦ d + (∑ j, itoIntegralCLMT (h.filtered j) T (φ' j)) ω) →
        d = (∫ x, H x ∂μ) ∧
          ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ i, Δ' i z = Δ i z := by
  subst hℱ
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_sum_itoIntegral_representation h hBcont T H hH
  let A : ℝ≥0 × Ω → Matrix J J ℝ := fun z ↦ Matrix.of fun i j ↦ Λ i j z
  let Δ : J → ℝ≥0 × Ω → ℝ := fun i z ↦ ((fun j ↦ φ j z) ᵥ* (A z)⁻¹) i
  have hsolve : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
      (fun i ↦ Δ i z) ᵥ* A z = fun j ↦ φ j z := by
    filter_upwards [hΛ] with z hz
    change ((fun j ↦ φ j z) ᵥ* (A z)⁻¹) ᵥ* A z = _
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz), vecMul_one]
  refine ⟨Δ, φ, fun i ↦ ?_, fun j ↦ ?_, hφ, fun d Δ' φ' hφ' hrep ↦ ?_⟩
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := (jointNatFiltration hBmeas).predictable
    have hA : Measurable fun z (i j : J) ↦ Λ i j z :=
      .of_eval fun i ↦ .of_eval fun j ↦ (Lp.stronglyMeasurable (Λ i j)).measurable
    have hdet : Continuous fun a : J → J → ℝ ↦ (Matrix.of a).det :=
      Continuous.matrix_det (A := fun a : J → J → ℝ ↦ Matrix.of a) continuous_id
    have hadj (j k : J) : Continuous fun a : J → J → ℝ ↦ (Matrix.of a).adjugate j k :=
      (Continuous.matrix_adjugate (A := fun a : J → J → ℝ ↦ Matrix.of a)
        continuous_id).matrix_elem j k
    have hinv (j k : J) : Measurable fun z ↦ (A z)⁻¹ j k := by
      have he : (fun z ↦ (A z)⁻¹ j k) = fun z ↦ (A z).det⁻¹ * (A z).adjugate j k := by
        funext z
        rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rw [he]
      exact (hdet.measurable.comp hA).inv.mul ((hadj j k).measurable.comp hA)
    exact Finset.measurable_sum _ fun j _ ↦
      (Lp.stronglyMeasurable (φ j)).measurable.mul (hinv j i)
  · filter_upwards [hsolve] with z hz
    exact (congrFun hz j).symm
  · have hrep' : (⇑H) =ᵐ[μ]
        fun ω ↦ d + (vectorItoIsometry h T (WithLp.toLp 2 φ')) ω := by
      rw [vectorItoIsometry_apply]
      exact hrep
    have hd : d = ∫ x, H x ∂μ := by
      rw [integral_congr_ae hrep', integral_add (integrable_const d)
        ((Lp.memLp _).integrable one_le_two), integral_vectorItoIsometry, integral_const]
      simp
    have hφφ : φ' = φ := huniq φ' (hd ▸ hrep)
    refine ⟨hd, ?_⟩
    have hall : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (jointNatFiltration hBmeas)),
        ∀ j, φ j z = ∑ i, Δ' i z * Λ i j z :=
      ae_all_iff.mpr fun j ↦ hφφ ▸ hφ' j
    filter_upwards [hall, hsolve, hΛ] with z h1 h2 hz i
    have hunit : IsUnit (A z) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)
    have heq : (fun i ↦ Δ' i z) ᵥ* A z = (fun i ↦ Δ i z) ᵥ* A z := by
      rw [h2]
      exact funext fun j ↦ (h1 j).symm
    exact congrFun (vecMul_injective_of_isUnit hunit heq) i

/-! ### The pricing law -/

omit Λ S0 in
/-- **One martingale law when no nonzero vector is orthogonal to the integrands.** Let `Xⁱ` be
martingales of the joint natural filtration with `Xⁱ_T − Xⁱ_0 = ∑ⱼ ∫₀ᵀ ψᵢⱼ dBʲ`, such that the
only vector `φ` of integrands with `∑ⱼ φⱼ ψᵢⱼ = 0` for every `i` is zero. Every probability
`Q ≪ μ` under which all the `Xⁱ`, stopped at `T`, are martingales agrees with `μ` on `ℱ T`. -/
theorem trim_eq_of_vectorMartingales_of_orthogonal_eq_zero
    {hBmeas : ∀ j t, Measurable (B j t)} (hℱ : ℱ = jointNatFiltration hBmeas)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    {ι : Type*} {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, Martingale (X i) ℱ μ)
    (ψ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hψ : ∀ i, (fun ω ↦ X i T ω - X i 0 ω)
      =ᵐ[μ] ⇑(∑ j, itoIntegralCLMT (h.filtered j) T (ψ i j)))
    (horth : ∀ φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (∀ i, (fun z ↦ ∑ j, φ j z * ψ i j z) =ᵐ[trimMeasureT (μ := μ) T ℱ] 0) → φ = 0)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : Q ≪ μ)
    (hmart : ∀ i, Martingale (fun t ↦ X i (min t T)) ℱ Q) :
    Q.trim (ℱ.le T) = μ.trim (ℱ.le T) := by
  -- continuous versions of the martingales, adapted to the null augmentation
  have hversion (i : ι) : ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted (nullAugmentation ℱ μ) Y ∧
      (∀ ω, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T)) ∧
      ∀ t ≤ T, Y t =ᵐ[μ] X i t := by
    choose Z hZa hZc hZe using fun j ↦
      CommonIto.exists_continuous_version_itoContinuousMod (h.filtered j) (hBcont j) (ψ i j)
    refine ⟨fun t ω ↦ X i 0 ω + ∑ j, Z j t ω, fun t ↦ ?_, fun ω ↦ ?_, fun t ht ↦ ?_⟩
    · have hX0 : StronglyMeasurable[nullAugmentation ℱ μ t] (X i 0) :=
        ((hX i).stronglyAdapted 0).mono ((ℱ.mono zero_le).trans le_sup_left)
      exact hX0.add (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ hZa j t)
    · exact (continuous_const.add (continuous_finsetSum _ fun j _ ↦ hZc j ω)).continuousOn
    · filter_upwards [ae_sum_itoProcessCLM_eq_of_martingale h T (hX i) (ψ i) (hψ i) ht,
        Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ itoProcessCLM (h.filtered j) T t (ψ i j)),
        ae_all_iff.mpr hZe, ae_all_iff.mpr fun j ↦
          CommonContinuous.itoContinuousMod_modification (h.filtered j) T
            (h.filtered j).measurable_eval (hBcont j) (ψ i j) ht] with ω h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun j _ ↦ (h3 j t ht).trans (h4 j), ← h2, h1, add_sub_cancel]
  choose Y hYa hYc hYe using hversion
  exact trim_eq_of_martingales_of_continuous_versions (X := X) (Y := Y) hX hYa hYc hYe 2
    (fun R hR D hD hRD hmR ↦
      have := hR
      trim_eq_of_vectorMartingales_withDensity h hℱ hBcont T hX ψ hψ horth D hD hRD hmR)
    hQ hmart

/-- **The pricing law is unique on the information at `T`.** With `Λ` invertible almost
everywhere, every probability `Q ≪ μ` under which the prices stopped at `T` are martingales
agrees with `μ` on `ℱ T`. -/
theorem trim_eq_of_martingale_vectorPrice [DecidableEq J]
    {hBmeas : ∀ j t, Measurable (B j t)} (hℱ : ℱ = jointNatFiltration hBmeas)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (hΛ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), (Matrix.of fun i j ↦ Λ i j z).det ≠ 0)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : Q ≪ μ)
    (hmart : ∀ i, Martingale (fun t ↦ vectorPrice h T Λ S0 i (min t T)) ℱ Q) :
    Q.trim (ℱ.le T) = μ.trim (ℱ.le T) := by
  refine trim_eq_of_vectorMartingales_of_orthogonal_eq_zero h T hℱ hBcont
    (vectorPrice_martingale h T Λ S0) Λ (vectorPrice_sub_ae_eq h T Λ S0) (fun φ hφ ↦ ?_) hQ hmart
  have h0 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ j, φ j z = 0 := by
    filter_upwards [hΛ, ae_all_iff.mpr hφ] with z hz h1
    have hv : (Matrix.of fun i j ↦ Λ i j z) *ᵥ (fun j ↦ φ j z) = 0 :=
      funext fun i ↦ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans (h1 i)
    exact congrFun (eq_zero_of_mulVec_eq_zero hz hv)
  funext j
  exact Lp.eq_zero_iff_ae_eq_zero.2 (h0.mono fun z hz ↦ hz j)

/-- Every pricing measure of the market agrees with `μ` on `ℱ T`. -/
theorem trim_eq_of_isPricingMeasure [DecidableEq J]
    {hBmeas : ∀ j t, Measurable (B j t)} (hℱ : ℱ = jointNatFiltration hBmeas)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (hΛ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), (Matrix.of fun i j ↦ Λ i j z).det ≠ 0)
    {Q : Measure Ω} (hQ : (vectorMarket h T Λ S0).IsPricingMeasure T Q) :
    Q.trim (ℱ.le T) = μ.trim (ℱ.le T) := by
  have : IsFiniteMeasure (vectorMarket h T Λ S0).P := inferInstanceAs (IsFiniteMeasure μ)
  obtain ⟨Q', hQ', hQ'M, htrim⟩ := hQ.exists_isEquivProbMeasure
  have := hQ'.isProb
  refine htrim.symm.trans
    (trim_eq_of_martingale_vectorPrice h T Λ S0 hℱ hBcont hΛ hQ'.ac fun i ↦ ?_)
  rw [← vectorMarket_deflated h T Λ S0 i]
  exact hQ'M.martingale i

/-- **One pricing law.** There is exactly one law on the information at `T` that extends to a
pricing measure of the market. -/
theorem existsUnique_trim_pricingLaw [DecidableEq J]
    {hBmeas : ∀ j t, Measurable (B j t)} (hℱ : ℱ = jointNatFiltration hBmeas)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (hΛ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), (Matrix.of fun i j ↦ Λ i j z).det ≠ 0) :
    ∃! ν, ∃ Q : Measure Ω, (vectorMarket h T Λ S0).IsPricingMeasure T Q ∧
      Q.trim (ℱ.le T) = ν := by
  refine ⟨_, ⟨μ, isPricingMeasure_vectorMarket h T Λ S0, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact trim_eq_of_isPricingMeasure h T Λ S0 hℱ hBcont hΛ hQ

end MathFinLib
