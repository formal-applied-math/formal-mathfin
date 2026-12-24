/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Do two desks that run the same Heston model quote the same prices?

Two desks agree on the Heston model and on its parameters: reversion at speed `2` to the variance
`0.04`, volatility of variance `0.5`, correlation `-0.7`, a rate of 3% and no dividends. The asset
is at 100 and its variance is `0.09`. Each desk builds the model on its own probability space, with
its own Brownian motions. Do they quote the same price for a European claim?

They do, for every measurable payoff of the asset price at a date `T` (`price_eq`). The
characteristic function of the log-price is a function of the parameters and of the start, so the
two log-prices have one law. The comparison needs no simulation and no formula for the price.

The parameters break the Feller condition, `2 κ θ = 0.16 < 0.25 = ξ²`. The model still exists for
them (`exists_state`), and nothing here asks for the condition.

## Scope

The claim pays at one date a function of the price at that date. A claim on the path is not covered.
A payoff without a finite mean has the value `0` in both integrals.

## What the library supplies

* `MathFinLib.Heston.IsHestonState.map_logPrice_eq`: the law of the log-price depends only on the
  parameters and the start.
* `MathFinLib.Heston.exists_isHestonState`: the model exists on every filtration that contains the
  null sets.
* `MathFinLib.FilteredIto.CommonNoise.exists_isBrownianFamily`: a space with two independent
  Brownian motions.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.HestonTwoDesks

open MeasureTheory ProbabilityTheory MathFinLib.Heston
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

/-- The parameters on which the desks agree. -/
def params : Parameters where
  kappa := 2
  theta := 0.04
  xi := 0.5
  rho := -0.7
  r := 0.03
  q := 0

/-- The state of the model on `[0, T]`: the asset starts at 100 and the variance at `0.09`. -/
abbrev IsState {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ P) (T : ℝ≥0)
    (X V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsHestonState hB T params (Real.log 100) 0.09 X V

/-- The price at time zero of the claim that pays `g S_T` at `T`, for the log-price `X`. -/
def price {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ)
    (T : ℝ≥0) : ℝ :=
  ∫ ω, Real.exp (-(0.03 * T)) * g (Real.exp (X T ω)) ∂P

/-- **The two desks quote one price**, for every measurable payoff `g`. -/
theorem price_eq {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB : IsBrownianFamily B ℱ P} {hB' : IsBrownianFamily B' ℱ' P'}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    {T : ℝ≥0} {X V : ℝ≥0 → Ω → ℝ} {X' V' : ℝ≥0 → Ω' → ℝ} (h : IsState hB T X V)
    (h' : IsState hB' T X' V') {g : ℝ → ℝ} (hg : Measurable g) :
    price P X g T = price P' X' g T := by
  have hlaw : P.map (X T) = P'.map (X' T) := h.map_logPrice_eq hBc hBc' h'
    (by norm_num [params]) (by norm_num [params, abs_le]) (by norm_num [params])
    (by norm_num [params]) (by norm_num)
  have hf : Measurable fun x ↦ Real.exp (-(0.03 * T)) * g (Real.exp x) :=
    (hg.comp Real.measurable_exp).const_mul _
  rw [price, price,
    ← integral_map ((h.measurable_logPrice T).mono (ℱ.le T) le_rfl).aemeasurable
      hf.aestronglyMeasurable, hlaw,
    integral_map ((h'.measurable_logPrice T).mono (ℱ'.le T) le_rfl).aemeasurable
      hf.aestronglyMeasurable]

/-- **The model exists** for these parameters, on some space and for all horizons at once. -/
theorem exists_state : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B ℱ P) (X V : ℝ≥0 → Ω → ℝ),
    (∀ j ω, Continuous fun t ↦ B j t ω) ∧ ∀ T, IsState hB T X V := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, hBc, -⟩ := exists_isBrownianFamily (Fin 2)
  obtain ⟨X, V, h⟩ :=
    exists_isHestonState le_sup_right hB.nullAugmentation hBc params (Real.log 100) 0.09
  exact ⟨Ω, _, P, _, _, B, hB.nullAugmentation, X, V, hBc, h⟩

end MathFinLib.Examples.HestonTwoDesks
