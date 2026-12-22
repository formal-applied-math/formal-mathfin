/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.MarketCompletenessInPrice
public import MathFinLib.Probability.Brownian.MartingaleMeasureUniqueness
public import MathFinLib.Pricing.FTAP.Continuous.PricingLaw
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral

/-!
# A nondegenerate Brownian price determines the terminal law

Suppose the traded price is a version of a constant plus a Brownian Itô
integral whose volatility is nonzero almost everywhere. The version need
only agree at each fixed date. Under any probability absolutely continuous
with respect to the Brownian law, making this price a martingale through
maturity determines the law on the information at maturity. Hence the
terminal Brownian Itô gains are integrable and have zero mean under it.

For the comparison we use a continuous version on the null augmentation.
The bounded-change test reduces uniqueness to the square-integrable
density theorem there. Each comparison with a density returns to the
original filtration before applying the Brownian argument.

## Main results

* `trim_eq_of_martingales_of_continuous_versions` removes a density restriction
  when continuous adapted versions are available on the null augmentation.
* `trim_eq_of_martingales_of_trivial_common_kernel` treats common martingale laws when
  no nonzero Brownian exposure vanishes against every volatility.
* `trim_eq_of_martingale_of_pricePath` identifies the terminal Brownian law.
* `pricesGainsAtZero_of_martingale_of_pricePath` derives the gains condition.
* `martingale_iff_pricesGainsAtZero_of_pricePath` characterizes martingale laws
  for this stock among dominated probabilities.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

pricing measure, Brownian filtration, martingale representation, JEL G13, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib

open ItoLocalMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] {T : ℝ≥0}

/-- **Transferring a uniqueness test across modifications.** Fix martingales `X`
and continuous versions on the null augmentation up to `T`. If every
martingale probability with a density in `Lp` agrees on `𝓕 T`, so does every
absolutely continuous martingale probability, with no bound on the density. -/
theorem trim_eq_of_martingales_of_continuous_versions
    {𝓕 : Filtration ℝ≥0 m} {J : Type*} {X Y : J → ℝ≥0 → Ω → ℝ}
    (hx : ∀ j, Martingale (X j) 𝓕 μ)
    (hy : ∀ j, StronglyAdapted (nullAugmentation 𝓕 μ) (Y j))
    (hc : ∀ j ω, ContinuousOn (fun t ↦ Y j t ω) (Icc 0 T))
    (he : ∀ j, ∀ t ≤ T, Y j t =ᵐ[μ] X j t) (p : ℝ≥0∞)
    (hu : ∀ R : Measure Ω, IsProbabilityMeasure R → ∀ D : Lp ℝ p μ, (∀ᵐ ω ∂μ, 0 ≤ D ω) →
      R = μ.withDensity (fun ω ↦ ENNReal.ofReal (D ω)) →
      (∀ j, Martingale (fun t ↦ X j (min t T)) 𝓕 R) → R.trim (𝓕.le T) = μ.trim (𝓕.le T))
    (hQ : Q ≪ μ) (hm : ∀ j, Martingale (fun t ↦ X j (min t T)) 𝓕 Q) :
    Q.trim (𝓕.le T) = μ.trim (𝓕.le T) := by
  let M : Market J Ω :=
    ⟨μ, nullAugmentation 𝓕 μ, Y, fun _ _ ↦ 1, fun _ _ ↦ one_pos,
      hy, stronglyAdapted_const _ 1⟩
  have hd (i : J) (t) (ω) : M.deflated i t ω = Y i t ω := div_one _
  have hmc (i : J) (ω) : ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T) := by
    simp only [hd]
    exact hc i ω
  have hev (i : J) (t) : M.deflated i (min t T) =ᵐ[μ] X i (min t T) :=
    (he i _ (min_le_right t T)).mono fun ω hω ↦ (hd i _ ω).trans hω
  have liftLaw {R : Measure Ω} [IsProbabilityMeasure R] (hr : R ≪ μ)
      (h : ∀ j, Martingale (fun t ↦ X j (min t T)) 𝓕 R) (i : J) :
      Martingale (fun t ↦ M.deflated i (min t T)) M.𝓕 R :=
    (martingale_nullAugmentation_of_ac hr (h i)).congr_ae
      (fun t ↦ (M.stronglyAdapted_deflated i _).mono (M.𝓕.mono (min_le_left _ _)))
      (fun t ↦ hr.ae_eq (hev i t).symm)
  have hxT (i) := martingale_min_of_martingale (hx i) T
  have hμ : IsEquivProbMeasure M.P μ := ⟨inferInstance, .rfl, .rfl⟩
  have hM : M.IsPricingMeasure T μ := .of_isEquivProbMeasure hμ (liftLaw .rfl hxT)
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  refine Market.trim_eq_of_unique_localPricingLaw hmc ?_ hQ .rfl
    (liftLaw hQ hm) hM.martingale
  refine hM.existsUnique_localPricingLaw_of_withDensity hmc hμ p ?_
  intro R hR D hD hRD
  have := hR.isProb
  have hr : R ≪ μ := by rw [hRD]; exact withDensity_absolutelyContinuous _ _
  have hle : 𝓕 ≤ M.𝓕 := le_sup_left
  apply hu R hR.isProb D hD hRD
  intro i
  exact martingale_smaller_filtration hle ((hR.martingale i).congr_ae
    (fun t ↦ ((hxT i).stronglyAdapted t).mono (hle t)) (fun t ↦ hr.ae_eq (hev i t)))
    (hxT i).stronglyAdapted

open FilteredIto.CommonPredictable (trimMeasureT)
open ItoIntegralL2 (natFiltration)
open ItoIntegralProcessLocalMartingaleGeneral MarketCompletenessInPrice

open ItoIntegralCLM ItoIntegralProcessGeneral

/-- When the only predictable `L²` kernel with zero product against each
volatility is zero, the terminal law is determined by the martingales.
Each product may vanish outside its own null set. -/
theorem trim_eq_of_martingales_of_trivial_common_kernel
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {J : Type*} {X : J → ℝ≥0 → Ω → ℝ}
    (hx : ∀ j, Martingale (X j) (natFiltration hBmeas) μ)
    (σ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hs : ∀ j, (fun ω ↦ X j T ω - X j 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas (σ j))
    (hσ : ∀ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (∀ j, (fun z ↦ φ z * σ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0) →
      φ = 0)
    (hQ : Q ≪ μ) (hm : ∀ j, Martingale (fun t ↦ X j (min t T)) (natFiltration hBmeas) Q) :
    Q.trim ((natFiltration hBmeas).le T) = μ.trim ((natFiltration hBmeas).le T) := by
  choose Y hy hc _ ha using fun j ↦
    exists_continuous_localMartingale_modification hB T hBmeas hBc (σ j)
  refine trim_eq_of_martingales_of_continuous_versions (T := T)
    (Y := fun j t ω ↦ X j 0 ω + Y j t ω) hx ?_ ?_ ?_ 2 ?_ hQ hm
  · intro j t
    have hle : natFiltration hBmeas ≤ nullAugmentation (natFiltration hBmeas) μ := le_sup_left
    exact (((hx j).stronglyAdapted 0).mono
      (((natFiltration hBmeas).mono zero_le).trans (hle t))).add (ha j t)
  · exact fun j ω ↦ (continuous_const.add (hc j ω)).continuousOn
  · intro j t ht
    filter_upwards [hy j t ht, itoProcessCLM_ae_eq_of_martingale hB hBmeas T (hx j)
      (σ j) (hs j) ht] with ω h₁ h₂
    exact (congrArg (X j 0 ω + ·) (h₁.trans h₂)).trans (add_sub_cancel _ _)
  · intro R hR D hD hr hmr
    exact trim_eq_of_martingales_withDensity hB hBmeas hBc T hx σ hs hσ D hD hr hmr

/-- A version of the Itô price has the prescribed terminal increment. -/
lemma pricePath_increment {B S : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {S₀ : ℝ}
    (σ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hs : ∀ t ≤ T, S t =ᵐ[μ] pricePath hB T hBmeas S₀ σ t) :
    (fun ω ↦ S T ω - S 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas σ := by
  filter_upwards [hs T le_rfl, hs 0 zero_le, Lp.coeFn_zero ℝ 2 μ] with ω hT h0 hz
  rw [hT, h0, pricePath_sub, itoProcessCLM_terminal_eq, itoProcessCLM_zero_time, hz,
    Pi.zero_apply, sub_zero]

variable {B S : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {S₀ : ℝ} (σ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hσ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), σ z ≠ 0)
    (hs : ∀ t ≤ T, S t =ᵐ[μ] pricePath hB T hBmeas S₀ σ t)

include hBc hσ hs

/-- **A nondegenerate Brownian price fixes the terminal law.** The traded
price can be any adapted version of the Itô price up to maturity. The
competing probability is only assumed absolutely continuous and to make
the price stopped at maturity a martingale. -/
theorem trim_eq_of_martingale_of_pricePath (hQ : Q ≪ μ)
    (hm : Martingale (fun t ↦ S (min t T)) (natFiltration hBmeas) Q) :
    Q.trim ((natFiltration hBmeas).le T) = μ.trim ((natFiltration hBmeas).le T) := by
  let X := pricePathCondExp hB T hBmeas S₀ σ
  have hx := pricePathCondExp_isMartingale (hB := hB) T hBmeas S₀ σ
  have he := pricePathCondExp_ae_eq (hB := hB) T hBmeas S₀ σ
  refine trim_eq_of_martingales_of_trivial_common_kernel hB hBmeas hBc
    (X := fun _ : Unit ↦ X) (fun _ ↦ hx) (fun _ ↦ σ)
    (fun _ ↦ pricePath_increment hB hBmeas σ fun t _ ↦ he t) ?_ hQ ?_
  · intro φ h
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [h (), hσ] with z h1 h2
    simpa [h2] using h1
  · exact fun _ ↦ hm.congr_ae (martingale_min_of_martingale hx T).stronglyAdapted
      (fun t ↦ hQ.ae_eq ((hs _ (min_le_right t T)).trans (he _).symm))

/-- All Brownian Itô gains have zero value under any dominated law making
the nondegenerate price a martingale through maturity. -/
theorem pricesGainsAtZero_of_martingale_of_pricePath (hQ : Q ≪ μ)
    (hm : Martingale (fun t ↦ S (min t T)) (natFiltration hBmeas) Q) :
    PricesGainsAtZero hB T hBmeas Q :=
  pricesGainsAtZero_of_trim_eq hB T hBmeas hQ
    (trim_eq_of_martingale_of_pricePath hB hBmeas hBc σ hσ hs hQ hm)

/-- For an adapted version, the single stock martingale condition is
equivalent to zero valuation of every terminal Brownian Itô gain. -/
theorem martingale_iff_pricesGainsAtZero_of_pricePath (hQ : Q ≪ μ)
    (ha : StronglyAdapted (natFiltration hBmeas) (fun t ↦ S (min t T))) :
    Martingale (fun t ↦ S (min t T)) (natFiltration hBmeas) Q ↔
      PricesGainsAtZero hB T hBmeas Q := by
  refine ⟨pricesGainsAtZero_of_martingale_of_pricePath hB hBmeas hBc σ hσ hs hQ, fun hg ↦ ?_⟩
  have he : μ.trim ((natFiltration hBmeas).le T) = Q.trim ((natFiltration hBmeas).le T) := by
    refine @Measure.ext _ (natFiltration hBmeas T) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA]
    exact (measure_eq_of_pricesGainsAtZero hB hBmeas hBc T hQ hg hA).symm
  apply martingale_min_of_trim_eq he
  have hx := pricePathCondExp_isMartingale (hB := hB) T hBmeas S₀ σ
  exact (martingale_min_of_martingale hx T).congr_ae ha fun t ↦
    (pricePathCondExp_ae_eq (hB := hB) T hBmeas S₀ σ _).trans (hs _ (min_le_right t T)).symm

end MathFinLib
