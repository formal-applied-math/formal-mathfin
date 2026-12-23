/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.MartingaleRepresentation
public import MathFinLib.Probability.Brownian.VectorMartingaleLaw
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovPredictableTheta

/-!
# Uniqueness of the martingale measure on the Brownian filtration

Let `X` be a `μ`-martingale of the Brownian filtration whose increment is an Itô integral,
`X_T − X_0 = ∫₀ᵀ ψ dB`, with an integrand `ψ` that never vanishes (the discounted geometric
Brownian motion: `ψ = σX`). A second measure `Q = D·μ` with a square-integrable density that
makes `X` a martingale agrees with `μ` on `𝓕_T`. This is the uniqueness half of market
completeness, in the direction that needs the density in `L²(μ)`.

Both theorems are the case of one driver of `trim_eq_of_vectorMartingales_withDensity`, where
the argument is given.

## Main results

* `MathFinLib.itoProcessCLM_ae_eq_of_martingale`: the integral process of the terminal kernel
  of a martingale is the martingale, less its initial value.
* `MathFinLib.integral_rectangle_eq_setIntegral_itoIntegral_mul_increment` computes the pairing
  of a Brownian integral with an increment on an event.
* `MathFinLib.trim_eq_of_martingales_withDensity` handles an arbitrary family of martingales
  with no common orthogonal exposure.
* `MathFinLib.trim_eq_of_martingale_withDensity`: a probability measure with an `L²(μ)` density that
  makes `X` a martingale equals `μ` on `𝓕_T`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.4
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4

## Tags

martingale measure, uniqueness of the risk-neutral measure, martingale representation theorem,
Itô integral, market completeness, MSC 60H05, MSC 60G44, MSC 91G20
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open ItoIntegralCLM ItoIntegralL2 ItoIntegralProcessGeneral
open ItoIntegralCovariation
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  {X : ℝ≥0 → Ω → ℝ}

/-- **The integral process of a martingale increment is the martingale.** If the terminal integral
of `ψ` is `X_T − X_0` for a martingale `X` of the Brownian filtration, the integral process is
`(ψ●B)_t = X_t − X_0` for `t ≤ T`. -/
lemma itoProcessCLM_ae_eq_of_martingale (T : ℝ≥0) (hX : Martingale X (natFiltration hBmeas) μ)
    (ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas ψ) {t : ℝ≥0} (ht : t ≤ T) :
    itoProcessCLM hB T t hBmeas ψ =ᵐ[μ] fun ω ↦ X t ω - X 0 ω := by
  have h := (Lp.memLp (itoIntegralCLM hB T hBmeas ψ)).condExpL2_ae_eq_condExp
    (𝕜 := ℝ) ((natFiltration hBmeas).le t)
  rw [Lp.toLp_coeFn] at h
  rw [itoProcessCLM_eq_condExpL2 hB T t hBmeas ψ]
  refine h.trans ((condExp_congr_ae hψ.symm).trans ?_)
  refine (condExp_sub (hX.integrable T) (hX.integrable 0) _).trans ?_
  rw [condExp_of_stronglyMeasurable ((natFiltration hBmeas).le t)
    ((hX.stronglyAdapted 0).mono ((natFiltration hBmeas).mono zero_le)) (hX.integrable 0)]
  filter_upwards [hX.condExp_ae_eq ht] with ω hω
  rw [Pi.sub_apply, hω]

/-- The covariance of a Brownian integral with an event-restricted martingale
increment is the integral of the two kernels' product over the corresponding
predictable rectangle. -/
theorem integral_rectangle_eq_setIntegral_itoIntegral_mul_increment (T : ℝ≥0)
    (hX : Martingale X (natFiltration hBmeas) μ)
    (ψ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas ψ)
    {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T)
    {A : Set Ω} (hA : MeasurableSet[natFiltration hBmeas s] A) :
    (∫ z in Set.Ioc s u ×ˢ A, φ z * ψ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas))) =
      ∫ ω in A, itoIntegralCLM hB T hBmeas φ ω * (X u ω - X s ω) ∂μ := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hBmeas).predictable
  have hZm : Measurable[natFiltration hBmeas s] (A.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator hA
  have hZb (ω : Ω) : |A.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
    by_cases hω : ω ∈ A <;> simp [hω]
  obtain ⟨χ, hχ, hIχ⟩ :=
    exists_rectIntegrand (hB.isFilteredPreBrownian hBmeas) T ψ hsu huT hZm hZb
  replace hIχ : ⇑(itoIntegralCLM hB T hBmeas χ) =ᵐ[μ]
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω
        * (itoProcessCLM hB T u hBmeas ψ ω - itoProcessCLM hB T s hBmeas ψ ω) := hIχ
  have hRpred : MeasurableSet[(natFiltration hBmeas).predictable] (Set.Ioc s u ×ˢ A) :=
    MeasureTheory.measurableSet_predictable_Ioc_prod (𝓕 := natFiltration hBmeas) s u hA
  have hAm : MeasurableSet A := (natFiltration hBmeas).le s A hA
  calc ∫ z in Set.Ioc s u ×ˢ A, φ z * ψ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas))
      = ∫ z, φ z * χ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
        rw [← integral_indicator hRpred]
        refine integral_congr_ae ?_
        filter_upwards [hχ] with z hz
        rw [hz]
        by_cases hzs : z.1 ∈ Set.Ioc s u
        · by_cases hzA : z.2 ∈ A
          · rw [Set.indicator_of_mem (show z ∈ Set.Ioc s u ×ˢ A from ⟨hzs, hzA⟩),
              Set.indicator_of_mem hzs, Set.indicator_of_mem hzA, one_mul]
            rfl
          · rw [Set.indicator_of_notMem (show z ∉ Set.Ioc s u ×ˢ A from fun h ↦ hzA h.2),
              Set.indicator_of_mem hzs, Set.indicator_of_notMem hzA, zero_mul, mul_zero]
        · rw [Set.indicator_of_notMem (show z ∉ Set.Ioc s u ×ˢ A from fun h ↦ hzs h.1),
            Set.indicator_of_notMem hzs, mul_zero]
    _ = ⟪φ, χ⟫_ℝ := (inner_eq_integral_mul φ χ).symm
    _ = ∫ ω, itoIntegralCLM hB T hBmeas φ ω * itoIntegralCLM hB T hBmeas χ ω ∂μ :=
        (covariation_itoIntegralCLM hB T hBmeas φ χ).symm
    _ = ∫ ω in A, itoIntegralCLM hB T hBmeas φ ω * (X u ω - X s ω) ∂μ := by
        rw [← integral_indicator hAm]
        refine integral_congr_ae ?_
        filter_upwards [hIχ, itoProcessCLM_ae_eq_of_martingale hB hBmeas T hX ψ hψ huT,
          itoProcessCLM_ae_eq_of_martingale hB hBmeas T hX ψ hψ (hsu.trans huT)]
          with ω h1 h2 h3
        rw [h1, h2, h3]
        by_cases hωA : ω ∈ A <;> simp [Set.indicator, hωA]

/-- **Uniqueness for a family with no common orthogonal exposure.** Each
martingale's terminal increment is a Brownian integral. If only the zero
kernel vanishes against every volatility, a common martingale probability
with a square-integrable density must agree at maturity. The null set in the
product test may depend on the asset. -/
theorem trim_eq_of_martingales_withDensity (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (T : ℝ≥0) {J : Type*} {Y : J → ℝ≥0 → Ω → ℝ}
    (hX : ∀ j, Martingale (Y j) (natFiltration hBmeas) μ)
    (ψ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hψ : ∀ j, (fun ω ↦ Y j T ω - Y j 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas (ψ j))
    (hψ0 : ∀ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (∀ j, (fun z ↦ φ z * ψ j z) =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] 0) →
      φ = 0)
    (D : Lp ℝ 2 μ) (hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQD : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω))
    (hQ : ∀ j, Martingale (fun t ↦ Y j (min t T)) (natFiltration hBmeas) Q) :
    Q.trim ((natFiltration hBmeas).le T) = μ.trim ((natFiltration hBmeas).le T) := by
  have h : IsBrownianFamily (fun _ : Unit ↦ B) (natFiltration hBmeas) μ :=
    IsBrownianFamily.singleton (hB.isFilteredPreBrownian hBmeas)
  refine trim_eq_of_vectorMartingales_withDensity (hBmeas := fun _ ↦ hBmeas) h
    (jointNatFiltration_of_unique (B := fun _ : Unit ↦ B) fun _ ↦ hBmeas).symm
    (fun _ ↦ hBcont) T hX (fun i _ ↦ ψ i) (fun i ↦ ?_) (fun φ hφ ↦ ?_) D hD0 hQD hQ
  · rw [Fintype.sum_unique]
    exact hψ i
  · funext u
    exact hψ0 (φ u) fun i ↦ by simpa only [Fintype.sum_unique] using hφ i

/-- **Uniqueness of the martingale measure with a square-integrable density.** Let `X` be a
martingale of the Brownian filtration with `X_T − X_0 = ∫₀ᵀ ψ dB` and `ψ ≠ 0` almost
everywhere. A probability measure `Q = D·μ` with `D ∈ L²(μ)` nonnegative under which `X`,
frozen at `T`, is a martingale of the Brownian filtration agrees with `μ` on `𝓕_T`. -/
theorem trim_eq_of_martingale_withDensity (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (T : ℝ≥0) (hX : Martingale X (natFiltration hBmeas) μ)
    (ψ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas ψ)
    (hψ0 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), ψ z ≠ 0)
    (D : Lp ℝ 2 μ) (hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQD : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω))
    (hQ : Martingale (fun t ↦ X (min t T)) (natFiltration hBmeas) Q) :
    Q.trim ((natFiltration hBmeas).le T) = μ.trim ((natFiltration hBmeas).le T) :=
  trim_eq_of_martingales_withDensity hB hBmeas hBcont T (J := Unit) (Y := fun _ ↦ X)
    (fun _ ↦ hX) (fun _ ↦ ψ) (fun _ ↦ hψ)
    (fun φ hφ ↦ Lp.eq_zero_iff_ae_eq_zero.2 <| by
      filter_upwards [hφ (), hψ0] with z h1 h2
      simpa [h2] using h1)
    D hD0 hQD fun _ ↦ hQ

end MathFinLib
