/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.MarketCompletenessInPrice
public import MathFinLib.Probability.Brownian.MartingaleMeasureUniqueness
public import MathFinLib.Pricing.FTAP.Continuous.DensityTest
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

* `trim_eq_of_martingales_of_orthogonal_eq_zero` treats common martingale laws when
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

open FilteredIto.CommonPredictable (trimMeasureT)
open ItoIntegralL2 (natFiltration)
open ItoIntegralProcessLocalMartingaleGeneral MarketCompletenessInPrice

open ItoIntegralCLM ItoIntegralProcessGeneral

/-- **One martingale law with one driver.** Let the increments of the martingales `Xʲ` up to `T` be
the integrals of `σⱼ`, and let zero be the only integrand `φ` with `φ σⱼ = 0` almost everywhere for
every `j`. Every `Q ≪ μ` under which the `Xʲ`, stopped at `T`, are martingales agrees with `μ` on
the information at `T`. The null set may depend on `j`. -/
theorem trim_eq_of_martingales_of_orthogonal_eq_zero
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
  have h : FilteredIto.CommonNoise.IsBrownianFamily (fun _ : Unit ↦ B) (natFiltration hBmeas) μ :=
    .singleton (hB.isFilteredPreBrownian hBmeas)
  refine trim_eq_of_vectorMartingales_of_orthogonal_eq_zero (hBmeas := fun _ ↦ hBmeas) h T
    (jointNatFiltration_of_unique (B := fun _ : Unit ↦ B) fun _ ↦ hBmeas).symm (fun _ ↦ hBc) hx
    (fun j _ ↦ σ j) (fun j ↦ ?_) (fun φ hφ ↦ ?_) hQ hm
  · rw [Fintype.sum_unique]
    exact hs j
  · funext u
    exact hσ (φ u) fun j ↦ by simpa only [Fintype.sum_unique] using hφ j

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
  -- the market with one asset and the single loading `σ`
  have key (ℱ : Filtration ℝ≥0 m)
      (hℱ : ℱ = jointNatFiltration (B := fun _ : Unit ↦ B) fun _ ↦ hBmeas)
      (hW : IsFilteredPreBrownian B ℱ μ) (v : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
      (hv : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), v z ≠ 0)
      (hm' : Martingale (fun t ↦ vectorPrice (FilteredIto.CommonNoise.IsBrownianFamily.singleton
        hW) T (fun _ _ ↦ v) (fun _ ↦ S₀) () (min t T)) ℱ Q) :
      Q.trim (ℱ.le T) = μ.trim (ℱ.le T) :=
    trim_eq_of_martingale_vectorPrice _ T _ _ hℱ (fun _ ↦ hBc)
      (by simpa only [Matrix.det_unique, Matrix.of_apply] using hv) hQ fun _ ↦ hm'
  have hunique := jointNatFiltration_of_unique (B := fun _ : Unit ↦ B) fun _ ↦ hBmeas
  have hW := hB.isFilteredPreBrownian hBmeas
  refine key _ hunique.symm hW σ hσ ?_
  -- the market's price is a version of `S`
  have hprice (t : ℝ≥0) : vectorPrice (FilteredIto.CommonNoise.IsBrownianFamily.singleton hW) T
      (fun _ _ ↦ σ) (fun _ ↦ S₀) () t =ᵐ[μ] pricePath hB T hBmeas S₀ σ t := by
    filter_upwards [vectorPrice_ae_eq (FilteredIto.CommonNoise.IsBrownianFamily.singleton hW) T
      (fun _ _ ↦ σ) (fun _ ↦ S₀) () t] with ω hω
    rw [hω, Finset.univ_unique, Finset.sum_singleton]
    rfl
  exact hm.congr_ae (fun t ↦ ((vectorPrice_martingale _ T _ _ ()).stronglyAdapted _).mono
      ((natFiltration hBmeas).mono (min_le_left _ _)))
    fun t ↦ hQ.ae_eq ((hs _ (min_le_right t T)).trans (hprice _).symm)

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
