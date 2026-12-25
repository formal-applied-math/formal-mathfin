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
# A martingale of the Brownian filtration and its integrand

Let `X` be a martingale of the Brownian filtration whose increment is an Itô integral,
`X_T − X_0 = ∫₀ᵀ ψ dB`. The integral process of `ψ` is then `X_t − X_0` for every `t ≤ T`, and the
integral of `φ ψ` over a predictable rectangle is the covariance of `∫₀ᵀ φ dB` with an increment of
`X` on an event. These are the two facts behind the uniqueness of the martingale measure, which is
`trim_eq_of_vectorMartingales_of_orthogonal_eq_zero` for several drivers and
`trim_eq_of_martingales_of_orthogonal_eq_zero` for one. They are the case of one driver of the
results of `VectorMartingaleLaw`, where the arguments are given.

## Main results

* `MathFinLib.itoProcessCLM_ae_eq_of_martingale`: the integral process of the terminal
  integrand of a martingale is the martingale, less its initial value.
* `MathFinLib.integral_rectangle_eq_setIntegral_itoIntegral_mul_increment` computes the pairing
  of a Brownian integral with an increment on an event.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.4
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4

## Tags

martingale representation theorem, Itô integral, predictable rectangle, Itô isometry, martingale
measure, MSC 60H05, MSC 60G44, MSC 91G20
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open ItoIntegralL2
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
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T ψ)
    {t : ℝ≥0} (ht : t ≤ T) :
    itoProcessCLM (hB.isFilteredPreBrownian hBmeas) T t ψ =ᵐ[μ] fun ω ↦ X t ω - X 0 ω := by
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
    (hψ : (fun ω ↦ X T ω - X 0 ω) =ᵐ[μ] itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T ψ)
    {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T)
    {A : Set Ω} (hA : MeasurableSet[natFiltration hBmeas s] A) :
    (∫ z in Set.Ioc s u ×ˢ A, φ z * ψ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas))) =
      ∫ ω in A, itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω * (X u ω - X s ω) ∂μ := by
  have h := setIntegral_sum_mul_eq_setIntegral_mul_increment
    (IsBrownianFamily.singleton (hB.isFilteredPreBrownian hBmeas)) T hX (fun _ : Unit ↦ ψ)
    (fun _ ↦ φ) (by rw [Fintype.sum_unique]; exact hψ) hsu huT hA
  simp only [Fintype.sum_unique] at h
  exact h

end MathFinLib
