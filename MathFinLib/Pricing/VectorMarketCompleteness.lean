/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.VectorMartingaleRepresentation
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonContinuous
public import MathFinLib.Pricing.FTAP.Continuous.DensityTest

/-!
# Completeness of a market driven by several Brownian motions

Take as many assets as drivers. In units of the numéraire asset `i` has the price
`Sⁱ = S0ⁱ + ∑ⱼ ∫ Λᵢⱼ dBʲ`, where the drivers `Bʲ` are independent Brownian motions under `μ`,
the information is their joint natural filtration, and the loading matrix `Λ` is predictable,
square integrable and invertible almost everywhere. The law `μ` is the pricing law of the model:
the prices carry no drift.

Every square-integrable claim `H` known at `T` is `E[H]` plus the gains of predictable holdings
`Δ`, whose exposures `φⱼ = ∑ᵢ Δᵢ Λᵢⱼ` to the drivers are square integrable. The holdings solve
`Λᵀ Δ = φ` and are unique almost everywhere. Every pricing measure of the market agrees with `μ`
on the information at `T`.

A physical law with a drift, and the change of measure that removes it, are not treated here; nor
is the converse, that completeness forces `Λ` to be invertible.

## Main definitions

* `vectorPrice`: the adapted version of the price of each asset.
* `vectorMarket`: the library's `Market` with these prices and the unit numéraire.

## Main results

* `vectorPrice_martingale`, `isPricingMeasure_vectorMarket`: `μ` is a pricing measure.
* `exists_unique_replicating_holdings`: replication by unique holdings.
* `trim_eq_of_martingale_vectorPrice`, `trim_eq_of_isPricingMeasure`,
  `existsUnique_trim_pricingLaw`: the pricing law is unique on the information at `T`.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

market completeness, replication, several Brownian motions, volatility matrix, pricing measure,
JEL G13, MSC 60H05, MSC 91G20
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Matrix ItoLocalMartingale
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT predictableRect
  generateFrom_predictableRect isPiSystem_predictableRect ae_fst_mem_Ioc_trimMeasureT)
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)
open scoped NNReal ENNReal InnerProductSpace

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} [Fintype J]

omit [IsProbabilityMeasure μ] in
/-- Multiplying a square-integrable kernel by a bounded predictable one. -/
lemma memLp_bounded_mul {T : ℝ≥0} {g : ℝ≥0 × Ω → ℝ} (hg : Measurable[ℱ.predictable] g)
    {C : ℝ} (hgC : ∀ z, ‖g z‖ ≤ C) (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    MemLp (fun z ↦ g z * f z) 2 (trimMeasureT (μ := μ) T ℱ) := by
  refine (Lp.memLp f).of_le_mul (c := C)
    (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hgC z) (norm_nonneg _)

/-- Dominated convergence for a bounded sequence of multipliers of one square-integrable kernel. -/
lemma tendsto_toLp_bounded_mul {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) {g : ℕ → α → ℝ} {g₀ : α → ℝ} {C : ℝ}
    (hg : ∀ n, MemLp (fun z ↦ g n z * f z) 2 ν) (hg₀ : MemLp (fun z ↦ g₀ z * f z) 2 ν)
    (hgC : ∀ n z, ‖g n z‖ ≤ C) (hlim : ∀ z, Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z))) :
    Tendsto (fun n ↦ (hg n).toLp _) atTop (𝓝 (hg₀.toLp _)) := by
  have hg₀C (z : α) : ‖g₀ z‖ ≤ C := le_of_tendsto' (hlim z).norm fun n ↦ hgC n z
  have hsq (n : ℕ) : ‖(hg n).toLp _ - hg₀.toLp _‖ ^ 2
      = ∫ z, (g n z * f z - g₀ z * f z) ^ 2 ∂ν := by
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((hg n).sub hg₀).coeFn_toLp] with z hz
    rw [hz]
    simp [pow_two]
  have h0 : Tendsto (fun n ↦ ∫ z, (g n z * f z - g₀ z * f z) ^ 2 ∂ν) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ (2 * C) ^ 2 * f z ^ 2)
      (fun n ↦ (((hg n).sub hg₀).aestronglyMeasurable.pow 2))
      (hf.integrable_sq.const_mul _) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sub_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs, ← Real.norm_eq_abs]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      linarith [hgC n z, hg₀C z]
    · simpa using (((hlim z).sub_const (g₀ z)).mul_const (f z)).pow 2
      |>.congr fun n ↦ by rw [sub_mul]
  rw [integral_zero] at h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (h0.congr fun n ↦ (hsq n).symm).sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this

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

@[simp] lemma vectorMarket_deflated (i : J) (t : ℝ≥0) (ω : Ω) :
    (vectorMarket h T Λ S0).deflated i t ω = vectorPrice h T Λ S0 i t ω := div_one _

/-- The reference law is a pricing measure of the market. -/
theorem isPricingMeasure_vectorMarket : (vectorMarket h T Λ S0).IsPricingMeasure T μ := by
  refine .of_isEquivProbMeasure ⟨inferInstance, .rfl, .rfl⟩ fun i ↦ ?_
  simp only [show (vectorMarket h T Λ S0).deflated i = vectorPrice h T Λ S0 i from
    funext₂ (vectorMarket_deflated h T Λ S0 i)]
  exact martingale_min_of_martingale (vectorPrice_martingale h T Λ S0 i) T

/-! ### Replication -/

/-- **Completeness.** With `Λ` invertible almost everywhere, a square-integrable claim `H` known
at `T` is `E[H]` plus the integrals of the exposures `φⱼ = ∑ᵢ Δᵢ Λᵢⱼ` of predictable holdings
`Δ`. Any constant and holdings replicating `H` in this way are `E[H]` and `Δ`. -/
theorem exists_unique_replicating_holdings [DecidableEq J]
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
  obtain ⟨φ, hφ, huniq⟩ := exists_unique_sum_itoIntegral_representation h hBcont T H hH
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

/-- The gain from holding the bounded predictable position `g` in asset `i`. -/
private def gain (i : J) (g : ℝ≥0 × Ω → ℝ)
    (hg : ∀ j, MemLp (fun z ↦ g z * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ)) : Lp ℝ 2 μ :=
  ∑ j, itoIntegralCLMT (h.filtered j) T ((hg j).toLp _)

/-- Under a law with a square-integrable density that makes the stopped price a martingale, a
bounded predictable position in one asset has zero expected gain: the case of one predictable
rectangle. -/
private lemma inner_gain_rectangle (_hBmeas : ∀ j t, Measurable (B j t))
    {D : Lp ℝ 2 μ} (hD : ∀ᵐ ω ∂μ, 0 ≤ D ω) {R : Measure Ω} [IsProbabilityMeasure R]
    (hR : R = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω)) (i : J)
    (hm : Martingale (fun t ↦ vectorPrice h T Λ S0 i (min t T)) ℱ R)
    {a b : ℝ≥0} (hab : a ≤ b) {F : Set Ω} (hF : MeasurableSet[ℱ a] F)
    (hg : ∀ j, MemLp (fun z ↦ (Set.Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) z * Λ i j z) 2
      (trimMeasureT (μ := μ) T ℱ)) :
    ⟪D, gain h T Λ i _ hg⟫_ℝ = 0 := by
  have hRμ : R ≪ μ := hR ▸ withDensity_absolutelyContinuous _ _
  rcases lt_or_ge T a with hTa | haT
  · have h0 (j : J) : (hg j).toLp _ = 0 := by
      refine Lp.ext ?_
      filter_upwards [(hg j).coeFn_toLp, ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ,
        Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := μ) T ℱ)] with z h1 h2 h3
      rw [h1, h3, Set.indicator_of_notMem (fun hz ↦ ?_), zero_mul, Pi.zero_apply]
      exact (hTa.trans hz.1.1).not_ge h2.2
    rw [gain, Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, map_zero], inner_zero_right]
  set b' := min b T with hb'
  have hab' : a ≤ b' := le_min hab haT
  have hb'T : b' ≤ T := min_le_right _ _
  set Z : Ω → ℝ := F.indicator fun _ ↦ 1 with hZ
  have hZm : Measurable[ℱ a] Z := measurable_const.indicator hF
  have hZb (ω : Ω) : |Z ω| ≤ 1 := by
    by_cases hω : ω ∈ F <;> simp [hZ, hω]
  have hj (j : J) : ⇑(itoIntegralCLMT (h.filtered j) T ((hg j).toLp _)) =ᵐ[μ]
      fun ω ↦ Z ω * (itoProcessCLM (h.filtered j) T b' (Λ i j) ω
        - itoProcessCLM (h.filtered j) T a (Λ i j) ω) := by
    have hWm := (h.filtered j).measurable_eval
    set ψ := CommonLocality.restrictAfterCLM T a hWm (Λ i j)
      - CommonLocality.restrictAfterCLM T b' hWm (Λ i j) with hψ
    have hψc : ⇑ψ =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun z ↦ (if a < z.1 then Λ i j z else 0) - (if b' < z.1 then Λ i j z else 0) := by
      filter_upwards [Lp.coeFn_sub (CommonLocality.restrictAfterCLM T a hWm (Λ i j))
          (CommonLocality.restrictAfterCLM T b' hWm (Λ i j)),
        CommonLocality.coeFn_restrictAfterCLM T a hWm (Λ i j),
        CommonLocality.coeFn_restrictAfterCLM T b' hWm (Λ i j)] with z h1 h2 h3
      rw [hψ, h1, Pi.sub_apply, h2, h3]
    have hψ0 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ≤ a → ψ z = 0 := by
      filter_upwards [hψc] with z hz hza
      rw [hz, ite_eq_right (not_lt.mpr hza), ite_eq_right (not_lt.mpr (hza.trans hab')),
        sub_self]
    have hker : (hg j).toLp _ = CommonLocality.smulAdapted T a hWm Z hZm 1 hZb ψ := by
      refine Lp.ext ?_
      filter_upwards [(hg j).coeFn_toLp, hψc, ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ,
        CommonLocality.coeFn_smulAdapted T a hWm Z hZm 1 hZb ψ hψ0] with z h1 h2 h3 h4
      rw [h1, h4, h2]
      have hbz : z.1 ≤ b' ↔ z.1 ≤ b := ⟨fun hz ↦ hz.trans (min_le_left _ _),
        fun hz ↦ le_min hz h3.2⟩
      by_cases ha : a < z.1
      · by_cases hb : z.1 ≤ b
        · rw [ite_eq_left ha, ite_eq_right (not_lt.mpr (hbz.mpr hb)), sub_zero]
          by_cases hω : z.2 ∈ F
          · rw [Set.indicator_of_mem (show z ∈ Set.Ioc a b ×ˢ F from ⟨⟨ha, hb⟩, hω⟩), hZ,
              Set.indicator_of_mem hω]
          · rw [Set.indicator_of_notMem (show z ∉ Set.Ioc a b ×ˢ F from fun hz ↦ hω hz.2), hZ,
              Set.indicator_of_notMem hω]
        · rw [ite_eq_left ha, ite_eq_left (not_le.mp (mt hbz.mp hb)), sub_self, mul_zero,
            Set.indicator_of_notMem (show z ∉ Set.Ioc a b ×ˢ F from fun hz ↦ hb hz.1.2),
            zero_mul]
      · rw [ite_eq_right ha, ite_eq_right (fun hz ↦ ha (hab'.trans_lt hz)), sub_self, mul_zero,
          Set.indicator_of_notMem (show z ∉ Set.Ioc a b ×ˢ F from fun hz ↦ ha hz.1.1),
          zero_mul]
    have hI : itoIntegralCLMT (h.filtered j) T ψ
        = itoProcessCLM (h.filtered j) T b' (Λ i j)
          - itoProcessCLM (h.filtered j) T a (Λ i j) := by
      rw [hψ, map_sub,
        CommonLocality.itoIntegralCLMT_restrictAfterCLM (h.filtered j) T a haT hWm,
        CommonLocality.itoIntegralCLMT_restrictAfterCLM (h.filtered j) T b' hb'T hWm]
      abel
    rw [hker]
    refine (CommonLocality.itoIntegralCLMT_smulAdapted (h.filtered j) T a hWm Z hZm 1 hZb ψ
      hψ0).trans ?_
    rw [hI]
    filter_upwards [Lp.coeFn_sub (itoProcessCLM (h.filtered j) T b' (Λ i j))
      (itoProcessCLM (h.filtered j) T a (Λ i j))] with ω hω
    rw [hω, Pi.sub_apply]
  have hsum : ⇑(gain h T Λ i _ hg) =ᵐ[μ]
      fun ω ↦ Z ω * (vectorPrice h T Λ S0 i b' ω - vectorPrice h T Λ S0 i a ω) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun j ↦ itoIntegralCLMT (h.filtered j) T ((hg j).toLp _)), ae_all_iff.mpr hj,
      vectorPrice_ae_eq h T Λ S0 i b', vectorPrice_ae_eq h T Λ S0 i a,
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun j ↦ itoProcessCLM (h.filtered j) T b' (Λ i j)),
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun j ↦ itoProcessCLM (h.filtered j) T a (Λ i j))] with ω h1 h2 h3 h4 h5 h6
    rw [gain, h1, h3, h4, h5, h6, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hmart := hm.setIntegral_eq hab' hF
  simp only [min_eq_left haT, min_eq_left hb'T] at hmart
  have hint (t : ℝ≥0) (ht : t ≤ T) : Integrable (vectorPrice h T Λ S0 i t) R := by
    simpa only [min_eq_left ht] using hm.integrable t
  rw [← PricingMeasureL2Density.integral_eq_inner_density hD hR,
    integral_congr_ae (hRμ.ae_le hsum),
    show (fun ω ↦ Z ω * (vectorPrice h T Λ S0 i b' ω - vectorPrice h T Λ S0 i a ω))
      = F.indicator (fun ω ↦ vectorPrice h T Λ S0 i b' ω - vectorPrice h T Λ S0 i a ω) from
      funext fun ω ↦ by by_cases hω : ω ∈ F <;> simp [hZ, hω],
    integral_indicator (ℱ.le a _ hF), integral_sub (hint _ hb'T).integrableOn
      (hint _ haT).integrableOn, hmart, sub_self]

/-- Under such a law every bounded predictable position in one asset has zero expected gain. -/
private lemma inner_gain_eq_zero (hBmeas : ∀ j t, Measurable (B j t))
    {D : Lp ℝ 2 μ} (hD : ∀ᵐ ω ∂μ, 0 ≤ D ω) {R : Measure Ω} [IsProbabilityMeasure R]
    (hR : R = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω)) (i : J)
    (hm : Martingale (fun t ↦ vectorPrice h T Λ S0 i (min t T)) ℱ R)
    {g : ℝ≥0 × Ω → ℝ} (hgm : Measurable[ℱ.predictable] g) {C : ℝ} (hgC : ∀ z, ‖g z‖ ≤ C) :
    ⟪D, gain h T Λ i g fun j ↦ memLp_bounded_mul hgm hgC (Λ i j)⟫_ℝ = 0 := by
  let P (g : ℝ≥0 × Ω → ℝ) : Prop :=
    ∀ hg : ∀ j, MemLp (fun z ↦ g z * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ),
      ⟪D, gain h T Λ i g hg⟫_ℝ = 0
  -- `P` passes to bounded pointwise limits
  have hlim (g : ℕ → ℝ≥0 × Ω → ℝ) (g₀ : ℝ≥0 × Ω → ℝ) (C : ℝ)
      (hgm : ∀ n, Measurable[ℱ.predictable] (g n)) (hgC : ∀ n z, ‖g n z‖ ≤ C)
      (hg : ∀ z, Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z))) (hP : ∀ n, P (g n)) : P g₀ := by
    intro hg₀
    have hgn (n : ℕ) (j : J) := memLp_bounded_mul (μ := μ) (T := T) (hgm n) (hgC n) (Λ i j)
    have hc : Tendsto (fun n ↦ gain h T Λ i (g n) (hgn n)) atTop (𝓝 (gain h T Λ i g₀ hg₀)) :=
      tendsto_finsetSum _ fun j _ ↦ ((itoIntegralCLMT (h.filtered j) T).continuous.tendsto _).comp
        (tendsto_toLp_bounded_mul (Lp.memLp (Λ i j)) (fun n ↦ hgn n j) (hg₀ j) hgC hg)
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hc)
      (tendsto_const_nhds.congr fun n ↦ (hP n (hgn n)).symm)
  -- `P` is linear
  have hadd (g₁ g₂ : ℝ≥0 × Ω → ℝ)
      (h₁ : ∀ j, MemLp (fun z ↦ g₁ z * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ))
      (h₂ : ∀ j, MemLp (fun z ↦ g₂ z * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ))
      (hP₁ : P g₁) (hP₂ : P g₂) : P (g₁ + g₂) := by
    intro hg
    have he : gain h T Λ i (g₁ + g₂) hg = gain h T Λ i g₁ h₁ + gain h T Λ i g₂ h₂ := by
      rw [gain, gain, gain, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_add, ← MemLp.toLp_add]
      exact congrArg _ (MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ add_mul _ _ _))
    rw [he, inner_add_right, hP₁ h₁, hP₂ h₂, add_zero]
  have hsmul (c : ℝ) (g : ℝ≥0 × Ω → ℝ)
      (h₁ : ∀ j, MemLp (fun z ↦ g z * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ))
      (hP : P g) : P fun z ↦ c * g z := by
    intro hg
    have he : gain h T Λ i (fun z ↦ c * g z) hg = c • gain h T Λ i g h₁ := by
      rw [gain, gain, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_smul, ← MemLp.toLp_const_smul]
      exact congrArg _ (MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ mul_assoc _ _ _))
    rw [he, inner_smul_right, hP h₁, mul_zero]
  -- indicators of predictable sets
  have hbdd {E : Set (ℝ≥0 × Ω)} (hE : MeasurableSet[ℱ.predictable] E) (c : ℝ) (j : J) :
      MemLp (fun z ↦ E.indicator (fun _ ↦ c) z * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ) :=
    memLp_bounded_mul (measurable_const.indicator hE) (C := ‖c‖)
      (fun z ↦ norm_indicator_le_norm_self (fun _ ↦ c) z) (Λ i j)
  have hone (j : J) : MemLp (fun z ↦ (1 : ℝ) * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ) :=
    memLp_bounded_mul measurable_const (C := 1) (fun _ ↦ norm_one.le) (Λ i j)
  have hall : P fun _ ↦ 1 := by
    intro hg
    have hband := hbdd (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ) 1
    have he : gain h T Λ i (fun _ ↦ 1) hg = gain h T Λ i _ hband := by
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (MemLp.toLp_congr _ _ ?_)
      filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with z hz
      rw [Set.indicator_of_mem (show z ∈ Set.Ioc 0 T ×ˢ Set.univ from ⟨hz, Set.mem_univ _⟩)]
    rw [he]
    exact inner_gain_rectangle h T Λ S0 hBmeas hD hR i hm zero_le MeasurableSet.univ hband
  have hsets (E : Set (ℝ≥0 × Ω)) (hE : MeasurableSet[ℱ.predictable] E) :
      P (E.indicator fun _ ↦ (1 : ℝ)) := by
    refine MeasurableSpace.induction_on_inter (m := ℱ.predictable)
      (C := fun E _ ↦ P (E.indicator fun _ ↦ (1 : ℝ)))
      (generateFrom_predictableRect ℱ).symm (isPiSystem_predictableRect ℱ)
      ?_ ?_ ?_ ?_ E hE
    · intro hg
      have h0 (j : J) : (hg j).toLp _ = 0 := by
        refine Lp.ext ?_
        filter_upwards [(hg j).coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := μ) T ℱ)] with z h1 h2
        rw [h1, h2, Set.indicator_empty, zero_mul, Pi.zero_apply]
      rw [gain, Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, map_zero], inner_zero_right]
    · rintro S (⟨F₀, hF₀, rfl⟩ | ⟨a, b, hab, F, hF, rfl⟩) hg
      · have h0 (j : J) : (hg j).toLp _ = 0 := by
          refine Lp.ext ?_
          filter_upwards [(hg j).coeFn_toLp, ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ,
            Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := μ) T ℱ)] with z h1 h2 h3
          rw [h1, h3, Set.indicator_of_notMem (fun hz ↦ ?_), zero_mul, Pi.zero_apply]
          exact h2.1.ne' (le_antisymm hz.1.le zero_le)
        rw [gain, Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, map_zero], inner_zero_right]
      · exact inner_gain_rectangle h T Λ S0 hBmeas hD hR i hm hab.le hF hg
    · intro E hE hP
      have he : (Eᶜ).indicator (fun _ ↦ (1 : ℝ))
          = (fun _ ↦ 1) + fun z ↦ -1 * E.indicator (fun _ ↦ (1 : ℝ)) z := by
        funext z
        by_cases hz : z ∈ E <;> simp [hz]
      have hneg (j : J) : MemLp (fun z ↦ -1 * E.indicator (fun _ ↦ (1 : ℝ)) z * Λ i j z) 2
          (trimMeasureT (μ := μ) T ℱ) :=
        memLp_bounded_mul ((measurable_const.indicator hE).const_mul _) (C := 1)
          (fun z ↦ by by_cases hz : z ∈ E <;> simp [hz]) (Λ i j)
      rw [he]
      exact hadd _ _ hone hneg hall (hsmul (-1) _ (hbdd hE 1) hP)
    · intro f hdisj hf hP
      have hU (n : ℕ) : MeasurableSet[ℱ.predictable] (⋃ k ∈ Finset.range n, f k) :=
        Finset.measurableSet_biUnion _ fun k _ ↦ hf k
      have hpart (n : ℕ) : P ((⋃ k ∈ Finset.range n, f k).indicator fun _ ↦ (1 : ℝ)) := by
        induction n with
        | zero =>
          have he : (⋃ k ∈ Finset.range 0, f k).indicator (fun _ ↦ (1 : ℝ))
              = fun _ ↦ 0 * 1 := by
            funext z
            simp
          rw [he]
          exact hsmul 0 _ hone hall
        | succ n ih =>
          have hd : Disjoint (f n) (⋃ k ∈ Finset.range n, f k) := by
            rw [Set.disjoint_iUnion₂_right]
            exact fun k hk ↦ hdisj (Finset.mem_range.mp hk).ne'
          have he : (⋃ k ∈ Finset.range (n + 1), f k).indicator (fun _ ↦ (1 : ℝ))
              = (f n).indicator (fun _ ↦ 1)
                + (⋃ k ∈ Finset.range n, f k).indicator fun _ ↦ 1 := by
            rw [Finset.range_add_one, Finset.set_biUnion_insert]
            exact Set.indicator_union_of_disjoint hd _
          rw [he]
          exact hadd _ _ (hbdd (hf n) 1) (hbdd (hU n) 1) (hP n) ih
      refine hlim (fun n ↦ (⋃ k ∈ Finset.range n, f k).indicator fun _ ↦ 1) _ 1
        (fun n ↦ measurable_const.indicator (hU n))
        (fun n z ↦ (norm_indicator_le_norm_self _ _).trans norm_one.le) (fun z ↦ ?_) hpart
      refine tendsto_const_nhds.congr' ?_
      by_cases hz : z ∈ ⋃ k, f k
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
        filter_upwards [eventually_gt_atTop k] with n hn
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem]
        exact Set.mem_biUnion (Finset.mem_range.mpr hn) hk
      · refine Eventually.of_forall fun n ↦ ?_
        dsimp only
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem]
        intro hmem
        obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hmem
        exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
  -- simple functions, then bounded limits
  have hsimple (s : @SimpleFunc (ℝ≥0 × Ω) ℱ.predictable ℝ) :
      P s ∧ ∀ j, MemLp (fun z ↦ s z * Λ i j z) 2 (trimMeasureT (μ := μ) T ℱ) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    induction s using SimpleFunc.induction with
    | @const c E hE =>
      have he : ⇑(SimpleFunc.piecewise E hE (SimpleFunc.const _ c) (SimpleFunc.const _ 0))
          = fun z ↦ c * E.indicator (fun _ ↦ (1 : ℝ)) z := by
        funext z
        by_cases hz : z ∈ E <;> simp [hz]
      rw [he]
      refine ⟨hsmul c _ (hbdd hE 1) (hsets E hE), fun j ↦ ?_⟩
      refine memLp_bounded_mul ((measurable_const.indicator hE).const_mul c) (C := ‖c‖)
        (fun z ↦ ?_) (Λ i j)
      by_cases hz : z ∈ E <;> simp [hz]
    | @add f g _ hf hg =>
      refine ⟨hadd _ _ hf.2 hg.2 hf.1 hg.1, fun j ↦ ?_⟩
      exact ((hf.2 j).add (hg.2 j)).ae_eq (Eventually.of_forall fun z ↦ (add_mul _ _ _).symm)
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hsm : StronglyMeasurable g := hgm.stronglyMeasurable
  have hC (z : ℝ≥0 × Ω) : ‖g z‖ ≤ max C 0 := (hgC z).trans (le_max_left _ _)
  exact hlim (fun n ↦ hsm.approxBounded (max C 0) n) g (max C 0)
    (fun n ↦ (hsm.approxBounded (max C 0) n).measurable)
    (fun n z ↦ hsm.norm_approxBounded_le (le_max_right _ _) n z)
    (fun z ↦ hsm.tendsto_approxBounded_of_norm_le (hC z))
    (fun n ↦ (hsimple _).1) _

/-- A square-integrable density that makes every stopped price a martingale agrees with `μ` on
the information at `T`. -/
private lemma trim_eq_of_withDensity [DecidableEq J]
    {hBmeas : ∀ j t, Measurable (B j t)} (hℱ : ℱ = jointNatFiltration hBmeas)
    (hBcont : ∀ j ω, Continuous fun u : ℝ≥0 ↦ B j u ω)
    (hΛ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), (Matrix.of fun i j ↦ Λ i j z).det ≠ 0)
    {D : Lp ℝ 2 μ} (hD : ∀ᵐ ω ∂μ, 0 ≤ D ω) {R : Measure Ω} [IsProbabilityMeasure R]
    (hR : R = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω))
    (hm : ∀ i, Martingale (fun t ↦ vectorPrice h T Λ S0 i (min t T)) ℱ R) :
    R.trim (ℱ.le T) = μ.trim (ℱ.le T) := by
  have hRμ : R ≪ μ := hR ▸ withDensity_absolutelyContinuous _ _
  refine @Measure.ext _ (ℱ T) _ _ fun E hE ↦ ?_
  rw [trim_measurableSet_eq _ hE, trim_measurableSet_eq _ hE]
  have hEm : MeasurableSet E := ℱ.le T _ hE
  set H : Lp ℝ 2 μ := indicatorConstLp 2 hEm (measure_ne_top μ E) (1 : ℝ) with hH
  have hHm : AEStronglyMeasurable[ℱ T] (⇑H) μ :=
    ⟨E.indicator fun _ ↦ 1, stronglyMeasurable_const.indicator hE, indicatorConstLp_coeFn⟩
  obtain ⟨Δ, φ, hΔ, hφ, hrep, -⟩ :=
    exists_unique_replicating_holdings h T Λ hℱ hBcont hΛ H hHm
  -- truncate the holdings; their gains converge to those of the claim
  let E' : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ {z | ∀ i, ‖Δ i z‖ ≤ n}
  have hE' (n : ℕ) : MeasurableSet[ℱ.predictable] (E' n) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have : E' n = ⋂ i, {z | ‖Δ i z‖ ≤ n} := by
      ext z
      simp [E']
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hΔ i).norm measurable_const
  let g : ℕ → J → ℝ≥0 × Ω → ℝ := fun n i ↦ (E' n).indicator (Δ i)
  have hgm (n : ℕ) (i : J) : Measurable[ℱ.predictable] (g n i) := (hΔ i).indicator (hE' n)
  have hgC (n : ℕ) (i : J) (z : ℝ≥0 × Ω) : ‖g n i z‖ ≤ n := by
    by_cases hz : z ∈ E' n
    · rw [show g n i z = Δ i z from Set.indicator_of_mem hz _]
      exact hz i
    · rw [show g n i z = 0 from Set.indicator_of_notMem hz _, norm_zero]
      exact Nat.cast_nonneg n
  have hzero (n : ℕ) :
      ∑ i, ⟪D, gain h T Λ i (g n i) fun j ↦ memLp_bounded_mul (hgm n i) (hgC n i) (Λ i j)⟫_ℝ
        = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      inner_gain_eq_zero h T Λ S0 hBmeas hD hR i (hm i) (hgm n i) (hgC n i)
  have hmemφ (n : ℕ) (j : J) :
      MemLp ((E' n).indicator fun z ↦ φ j z) 2 (trimMeasureT (μ := μ) T ℱ) :=
    (Lp.memLp (φ j)).indicator (hE' n).nullMeasurableSet
  have hgain (n : ℕ) :
      ∑ i, gain h T Λ i (g n i) (fun j ↦ memLp_bounded_mul (hgm n i) (hgC n i) (Λ i j))
        = ∑ j, itoIntegralCLMT (h.filtered j) T ((hmemφ n j).toLp _) := by
    simp only [gain]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_sum]
    refine congrArg _ (Lp.ext ?_)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦
        (memLp_bounded_mul (μ := μ) (T := T) (hgm n i) (hgC n i) (Λ i j)).toLp _),
      ae_all_iff.mpr fun i ↦
        (memLp_bounded_mul (μ := μ) (T := T) (hgm n i) (hgC n i) (Λ i j)).coeFn_toLp,
      (hmemφ n j).coeFn_toLp, hφ j] with z h1 h2 h3 h4
    rw [h1, h3, Finset.sum_congr rfl fun i _ ↦ h2 i]
    by_cases hz : z ∈ E' n
    · simp only [g, Set.indicator_of_mem hz, h4]
    · simp only [g, Set.indicator_of_notMem hz, zero_mul, Finset.sum_const_zero]
  have hconv (j : J) : Tendsto (fun n ↦ (hmemφ n j).toLp _) atTop (𝓝 (φ j)) := by
    have h1 (n : ℕ) : MemLp (fun z ↦ (E' n).indicator (fun _ ↦ (1 : ℝ)) z * φ j z) 2
        (trimMeasureT (μ := μ) T ℱ) :=
      memLp_bounded_mul (measurable_const.indicator (hE' n)) (C := 1)
        (fun z ↦ (norm_indicator_le_norm_self _ _).trans norm_one.le) (φ j)
    have h0 : MemLp (fun z ↦ (1 : ℝ) * φ j z) 2 (trimMeasureT (μ := μ) T ℱ) :=
      memLp_bounded_mul measurable_const (C := 1) (fun _ ↦ norm_one.le) (φ j)
    have ht := tendsto_toLp_bounded_mul (g₀ := fun _ ↦ 1) (C := 1) (Lp.memLp (φ j)) h1 h0
      (fun n z ↦ (norm_indicator_le_norm_self _ _).trans norm_one.le) fun z ↦ by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, ‖Δ i z‖)
        filter_upwards [eventually_ge_atTop N] with n hn
        refine (Set.indicator_of_mem (show z ∈ E' n from fun i ↦ ?_) fun _ ↦ (1 : ℝ)).symm
        exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (Δ k z)) (Finset.mem_univ i)).trans
          (hN.trans (Nat.cast_le.mpr hn))
    have h2 : h0.toLp _ = φ j :=
      (MemLp.toLp_congr h0 (Lp.memLp (φ j))
        (Eventually.of_forall fun z ↦ one_mul _)).trans (Lp.toLp_coeFn _ _)
    rw [h2] at ht
    refine ht.congr fun n ↦ MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ E' n <;> simp [hz]
  have hlim : ⟪D, ∑ j, itoIntegralCLMT (h.filtered j) T (φ j)⟫_ℝ = 0 := by
    have hc : Tendsto (fun n ↦ ∑ j, itoIntegralCLMT (h.filtered j) T ((hmemφ n j).toLp _))
        atTop (𝓝 (∑ j, itoIntegralCLMT (h.filtered j) T (φ j))) :=
      tendsto_finsetSum _ fun j _ ↦
        ((itoIntegralCLMT (h.filtered j) T).continuous.tendsto _).comp (hconv j)
    refine tendsto_nhds_unique (tendsto_const_nhds.inner hc)
      (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [← hgain n, inner_sum]
    exact (hzero n).symm
  -- read the identity under `R`
  have hval : ∫ ω, H ω ∂R = ∫ ω, H ω ∂μ := by
    have hsumint : Integrable
        (⇑(∑ j, itoIntegralCLMT (h.filtered j) T (φ j) : Lp ℝ 2 μ)) R :=
      PricingMeasureL2Density.integrable_of_density hD hR _
    rw [integral_congr_ae (hRμ.ae_le hrep), integral_add (integrable_const _) hsumint,
      PricingMeasureL2Density.integral_eq_inner_density hD hR, hlim, add_zero, integral_const]
    simp
  have hreal (ν : Measure Ω) (hν : ν ≪ μ) : ∫ ω, H ω ∂ν = ν.real E := by
    rw [integral_congr_ae (hν.ae_le (indicatorConstLp_coeFn (hs := hEm)
      (hμs := measure_ne_top μ E) (c := (1 : ℝ)) (p := 2))), integral_indicator_const _ hEm,
      smul_eq_mul, mul_one]
  rw [hreal R hRμ, hreal μ .rfl] at hval
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hval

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
  -- continuous versions of the prices, adapted to the null augmentation
  have hversion (i : J) : ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted (nullAugmentation ℱ μ) Y ∧
      (∀ ω, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T)) ∧
      ∀ t ≤ T, Y t =ᵐ[μ] vectorPrice h T Λ S0 i t := by
    have hWm (j : J) := (h.filtered j).measurable_eval
    have hWc (j : J) : ∀ ω, Continuous fun u : ℝ≥0 ↦ B j u ω := hBcont j
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
      ∑ j, CommonContinuous.itoContinuousMod T (hWm j) (Λ i j) t ω
    obtain ⟨G, hGm, hG0, hG⟩ := exists_nullsAlg_of_ae
      (μ := μ) (p := fun ω ↦ ∀ j : J,
        (∀ t : ℝ≥0, t ≤ T → Tendsto (fun n ↦ CommonProcess.itoSimpleProcess (hWm j)
            ((CommonContinuous.approxSeq T (hWm j) (Λ i j)).choose n).val t ω) atTop
          (𝓝 (CommonContinuous.itoContinuousMod T (hWm j) (Λ i j) t ω)))
        ∧ ContinuousOn (fun t ↦ CommonContinuous.itoContinuousMod T (hWm j) (Λ i j) t ω)
          (Set.Icc 0 T)) <| ae_all_iff.mpr fun j ↦ by
      filter_upwards [CommonContinuous.itoContinuousMod_tendsto (h.filtered j) T (hWm j) (hWc j)
          (Λ i j), CommonContinuous.itoContinuousMod_continuousOn (h.filtered j) T (hWm j)
          (hWc j) (Λ i j)] with ω h1 h2 using ⟨h1, h2⟩
    refine ⟨fun t ω ↦ S0 i + G.indicator (X (min t T)) ω, fun t ↦ ?_, fun ω ↦ ?_,
      fun t ht ↦ ?_⟩
    · refine stronglyMeasurable_const.add (stronglyMeasurable_of_tendsto atTop
        (f := fun n ↦ G.indicator fun ω ↦ ∑ j, CommonProcess.itoSimpleProcess (hWm j)
          ((CommonContinuous.approxSeq T (hWm j) (Λ i j)).choose n).val (min t T) ω)
        (fun n ↦ ?_) ?_)
      · refine StronglyMeasurable.indicator ?_
          ((le_sup_right : nullsAlg mΩ μ ≤ nullAugmentation ℱ μ t) _ hGm)
        refine Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        exact ((CommonProcess.itoSimpleProcess_isMartingale (h.filtered j) (hWm j) _).1
          (min t T)).mono ((ℱ.mono (min_le_left t T)).trans le_sup_left)
      · refine tendsto_pi_nhds.mpr fun ω ↦ ?_
        by_cases hω : ω ∈ G
        · simp only [Set.indicator_of_mem hω]
          exact tendsto_finsetSum _ fun j _ ↦ ((hG ω hω) j).1 _ (min_le_right t T)
        · simp only [Set.indicator_of_notMem hω]
          exact tendsto_const_nhds
    · refine continuousOn_const.add ?_
      by_cases hω : ω ∈ G
      · simp only [Set.indicator_of_mem hω]
        have hX : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) :=
          continuousOn_finsetSum _ fun j _ ↦ ((hG ω hω) j).2
        exact hX.congr fun t ht ↦ by rw [min_eq_left ht.2]
      · simp only [Set.indicator_of_notMem hω]
        exact continuousOn_const
    · have hGae : ∀ᵐ ω ∂μ, ω ∈ G := mem_ae_iff.mpr hG0
      filter_upwards [hGae, vectorPrice_ae_eq h T Λ S0 i t,
        Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ itoProcessCLM (h.filtered j) T t (Λ i j)),
        ae_all_iff.mpr fun j ↦ CommonContinuous.itoContinuousMod_modification (h.filtered j) T
          (hWm j) (hWc j) (Λ i j) ht] with ω hω h1 h2 h3
      rw [h1, h2, Set.indicator_of_mem hω, min_eq_left ht]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ h3 j)
  choose Y hYa hYc hYe using hversion
  exact trim_eq_of_martingales_of_continuous_versions
    (X := vectorPrice h T Λ S0) (Y := Y) (vectorPrice_martingale h T Λ S0) hYa hYc hYe 2
    (fun R hR D hD hRD hmR ↦
      have := hR
      trim_eq_of_withDensity h T Λ S0 hℱ hBcont hΛ hD hRD hmR)
    hQ hmart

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
  have := hQ'M.martingale i
  simp only [show (vectorMarket h T Λ S0).deflated i = vectorPrice h T Λ S0 i from
    funext₂ (vectorMarket_deflated h T Λ S0 i)] at this
  exact this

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
