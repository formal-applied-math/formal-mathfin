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

The two lemmas on the integral process and on predictable rectangles, and the theorems
`trim_eq_of_martingales_withDensity` and `trim_eq_of_martingale_withDensity`, are the case of
one driver of the results of `VectorMartingaleLaw`, where the arguments are given.

## Main results

* `MathFinLib.itoProcessCLM_ae_eq_of_martingale`: the integral process of the terminal
  integrand of a martingale is the martingale, less its initial value.
* `MathFinLib.integral_rectangle_eq_setIntegral_itoIntegral_mul_increment` computes the pairing
  of a Brownian integral with an increment on an event.
* `MathFinLib.trim_eq_of_martingales_withDensity` handles an arbitrary family of martingales
  such that the only integrand orthogonal
  to all of theirs is zero.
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
  have h := ae_sum_itoProcessCLM_eq_of_martingale
    (IsBrownianFamily.singleton (hB.isFilteredPreBrownian hBmeas)) T hX (fun _ : Unit ↦ ψ)
    (by rw [Fintype.sum_unique]; exact hψ) ht
  rw [Fintype.sum_unique] at h
  exact h

/-- The covariance of a Brownian integral with an event-restricted martingale
increment is the integral of the two integrands' product over the corresponding
predictable rectangle. -/
theorem integral_rectangle_eq_setIntegral_itoIntegral_mul_increment (T : ℝ≥0)
    (hX : Martingale X (natFiltration hBmeas) μ)
    (ψ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] itoIntegralCLM hB T hBmeas ψ)
    {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T)
    {A : Set Ω} (hA : MeasurableSet[natFiltration hBmeas s] A) :
    (∫ z in Set.Ioc s u ×ˢ A, φ z * ψ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas))) =
      ∫ ω in A, itoIntegralCLM hB T hBmeas φ ω * (X u ω - X s ω) ∂μ := by
  have h := setIntegral_sum_mul_eq_setIntegral_mul_increment
    (IsBrownianFamily.singleton (hB.isFilteredPreBrownian hBmeas)) T hX (fun _ : Unit ↦ ψ)
    (fun _ ↦ φ) (by rw [Fintype.sum_unique]; exact hψ) hsu huT hA
  simp only [Fintype.sum_unique] at h
  exact h

/-- **Uniqueness for a family with no common orthogonal integrand.** Each
martingale's terminal increment is a Brownian integral. If only the zero
integrand has zero product with every volatility, a common martingale probability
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
