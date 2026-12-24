/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Can the correlation of the volatility factor move a book on the stock alone?

A desk prices a book on one stock with a local volatility function that is affine in the discounted
price `F`:

`dF = 0.2 · (½ F + ½ · 100) dW`, `F₀ = 100`, and `S = e^{rt} F`.

The equity engine simulates `W` as one Brownian motion. The hybrid engine simulates two independent
ones: `Y` drives a volatility factor that other books need, and the stock is driven by
`ρ Y + √(1 - ρ²) Z`. The two engines differ on the book. Is `ρ` a parameter of this book, to be
calibrated and reserved for, or is the difference an error?

It is an error, of the simulation or of the code. The two stocks are weak solutions of one equation
with Lipschitz coefficients, so they have one law of the path, whatever `ρ` is, and every contract
that pays at fixed dates and reads only the stock has one price (`same_price`). This covers calls,
forward starts, and barriers that are watched on a list of dates.

**Illustrative.** The level `100`, the volatility of 20% and the weight `½` of the level.

**Assumed.** Each engine uses a pricing measure, `Q` and `Q'`, with a constant rate `r`, and samples
the exact solution of the equation. The existence of the two solutions (`exists_price`) also uses
that the filtrations contain the null sets.

**Limits.** A contract that is paid at the hitting time of a barrier is not covered by the pricing
theorem that is used here. Nothing is said about a contract that also reads the volatility factor:
there `ρ` can matter. The volatility does not depend on the factor; if it did, the equation of the
stock alone would not be closed. In this model the price may fall below zero, as in every displaced
diffusion.
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.TwoEngines

open MeasureTheory ProbabilityTheory MathFinLib.Contracts
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

/-- The discounted price has no drift. -/
def drift (_ : ℝ≥0) (_ : Unit → ℝ) (_ : Unit) : ℝ := 0

/-- The volatility of the discounted price in currency units: `0.2 · (½ F + ½ · 100)`. -/
def vol (_ : ℝ≥0) (F : Unit → ℝ) (_ _ : Unit) : ℝ := 1 / 5 * (F () / 2 + 50)

lemma isLipschitzCoeff : IsLipschitzCoeff drift vol :=
  isLipschitzCoeff_scalar (b := fun _ ↦ 0) (σ := fun x _ ↦ 1 / 5 * (x / 2 + 50))
    (LipschitzWith.const 0) (Lσ := 1 / 10) fun _ ↦ .of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show 1 / 5 * (x / 2 + 50) - 1 / 5 * (y / 2 + 50) = 1 / 10 * (x - y) by ring, abs_mul]
      norm_num

section Existence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The discounted price exists for each driver. -/
theorem exists_price (h0 : nullsAlg mΩ Q ≤ ℱ 0) (hB : IsBrownianFamily B ℱ Q)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ F, SolvesSDE hB drift vol F ∧ ∀ᵐ ω ∂Q, F ω 0 = fun _ ↦ 100 :=
  isLipschitzCoeff.exists_solvesSDE h0 hB hBc measurable_const

end Existence

/-- The driver of the stock in the hybrid engine is a Brownian motion, for each correlation. -/
theorem isBrownianFamily_hybrid {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Y Z : ℝ≥0 → Ω → ℝ} (h : IsBrownianFamily ![Y, Z] ℱ Q) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) : IsBrownianFamily (fun _ : Unit ↦ correlatedNoise ρ Y Z) ℱ Q :=
  .singleton (h.correlated_brownian hρ)

variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {Q : Measure Ω}
  {Q' : Measure Ω'} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {ℱ : Filtration ℝ≥0 mΩ}
  {ℱ' : Filtration ℝ≥0 mΩ'} {W : ℝ≥0 → Ω → ℝ} {Y Z : ℝ≥0 → Ω' → ℝ}

/-- **The two engines give one price** for every contract that pays at fixed dates and reads only
the stock, and for every correlation `ρ` of the stock with the volatility factor. -/
theorem same_price (hW : IsBrownianFamily (fun _ : Unit ↦ W) ℱ Q)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hYZ : IsBrownianFamily ![Y, Z] ℱ' Q')
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) {F : Ω → C(ℝ≥0, Unit → ℝ)} (hF : SolvesSDE hW drift vol F)
    (hF0 : ∀ᵐ ω ∂Q, F ω 0 = fun _ ↦ 100) {F' : Ω' → C(ℝ≥0, Unit → ℝ)}
    (hF' : SolvesSDE (isBrownianFamily_hybrid hYZ hρ) drift vol F')
    (hF'0 : ∀ᵐ ω ∂Q', F' ω 0 = fun _ ↦ 100) {r : ℝ} {M : Market Unit Ω} {M' : Market Unit Ω'}
    (hN : M.IsMoneyMarket r) (hN' : M'.IsMoneyMarket r)
    (hS : ∀ t, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (r * t) * F ω t ())
    (hS' : ∀ t, M'.asset () t =ᵐ[Q'] fun ω ↦ Real.exp (r * t) * F' ω t ())
    {c : Contract Unit} (hc : c.FixedDated) : M.price Q c = M'.price Q' c := by
  refine Market.price_eq_of_sdeUniqueInLawOn isLipschitzCoeff.sdeUniqueInLaw
    isLipschitzCoeff.isPathIntegrableCoeff .univ
    (fun _ ↦ hWc) hF (ae_of_all _ fun _ ↦ Set.mem_univ _)
    (fun _ ω ↦ ((hYc ω).const_mul ρ).add ((hZc ω).const_mul _)) hF'
    (ae_of_all _ fun _ ↦ Set.mem_univ _) ?_ (S := fun _ t x ↦ Real.exp (r * t) * x t ())
    (N := fun t _ ↦ Real.exp (r * t)) (fun _ t ↦ ?_) (fun _ ↦ measurable_const) (fun _ ↦ hS)
    (fun t ↦ ae_of_all _ (hN.numeraire_eq t)) (fun _ ↦ hS')
    (fun t ↦ ae_of_all _ (hN'.numeraire_eq t)) hc
  · rw [Measure.map_congr hF0, Measure.map_congr hF'0]
    simp
  · exact ((measurable_pi_apply ()).comp (ContinuousMap.measurable_eval t)).const_mul _

end MathFinLib.Examples.TwoEngines
