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
its own Brownian motions. Do they quote the same prices?

They do, for every contract that pays at fixed dates and reads the asset only (`same_price`): calls
and puts, Asian options, forward starts, barriers that are watched on a list of dates. The Heston
equation has uniqueness in law, so the two paths of log-price and variance have one law, and the
price is an integral over that law. The comparison needs no simulation and no formula for a price.

The parameters break the Feller condition, `2 κ θ = 0.16 < 0.25 = ξ²`. The model still exists for
them (`exists_state`), and nothing here asks for the condition.

## Scope

Each desk takes the expectation under the measure for which the state solves the equation, read as
its pricing measure. That the discounted asset is a martingale under it is not proved here. A
contract that is paid at the hitting time of a barrier is not covered. A payoff without a finite
mean has the value `0` on both desks.

## What the library supplies

* `MathFinLib.Heston.sdeUniqueInLaw`: uniqueness in law for the Heston equation, for all parameters.
* `MathFinLib.Market.price_eq_of_sdeUniqueInLawOn`: with it, a contract that pays at fixed dates has
  one price in two markets whose states solve one equation.
* `MathFinLib.Heston.exists_solvesSDE`: the model exists on every filtration that contains the null
  sets at time zero.
* `MathFinLib.FilteredIto.CommonNoise.exists_isBrownianFamily`: a space with two independent
  Brownian motions.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.HestonTwoDesks

open MeasureTheory ProbabilityTheory MathFinLib.Contracts MathFinLib.Heston
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

/-- The parameters on which the desks agree. -/
def params : Parameters where
  kappa := 2
  theta := 0.04
  xi := 0.5
  rho := -0.7
  r := 0.03
  q := 0

/-- `Z` is the state of the model at all times, the pair of log-price and variance: the asset starts
at 100 and the variance at `0.09`. -/
def IsState {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ Q)
    (Z : Ω → C(ℝ≥0, Fin 2 → ℝ)) : Prop :=
  SolvesSDE hB (fun _ ↦ hestonDrift params) (fun _ ↦ hestonDiffusion params) Z ∧
    ∀ᵐ ω ∂Q, Z ω 0 = ![Real.log 100, 0.09]

/-- **The two desks quote one price** for every contract that pays at fixed dates and reads the
asset only. -/
theorem same_price {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB : IsBrownianFamily B ℱ Q} {hB' : IsBrownianFamily B' ℱ' Q'}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)} {Z' : Ω' → C(ℝ≥0, Fin 2 → ℝ)} (hZ : IsState hB Z)
    (hZ' : IsState hB' Z') {M : Market Unit Ω} {M' : Market Unit Ω'} (hN : M.IsMoneyMarket 0.03)
    (hN' : M'.IsMoneyMarket 0.03) (hS : ∀ t, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (Z ω t 0))
    (hS' : ∀ t, M'.asset () t =ᵐ[Q'] fun ω ↦ Real.exp (Z' ω t 0)) {c : Contract Unit}
    (hc : c.FixedDated) : M.price Q c = M'.price Q' c := by
  refine Market.price_eq_of_sdeUniqueInLawOn (sdeUniqueInLaw params)
    (isPathIntegrableCoeff_heston params) .univ hBc hZ.1 (ae_of_all _ fun _ ↦ Set.mem_univ _)
    hBc' hZ'.1 (ae_of_all _ fun _ ↦ Set.mem_univ _) ?_ (S := fun _ t x ↦ Real.exp (x t 0))
    (N := fun t _ ↦ Real.exp (0.03 * t)) (fun _ t ↦ ?_) (fun _ ↦ measurable_const) (fun _ ↦ hS)
    (fun t ↦ ae_of_all _ (hN.numeraire_eq t)) (fun _ ↦ hS')
    (fun t ↦ ae_of_all _ (hN'.numeraire_eq t)) hc
  · rw [Measure.map_congr hZ.2, Measure.map_congr hZ'.2, Measure.map_const, Measure.map_const,
      measure_univ, measure_univ]
  · exact Real.measurable_exp.comp
      ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval t))

/-- **The model exists** for these parameters, on some space and for all times at once. -/
theorem exists_state : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
    (_ : IsProbabilityMeasure Q) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsBrownianFamily B ℱ Q) (Z : Ω → C(ℝ≥0, Fin 2 → ℝ)),
    (∀ j ω, Continuous fun t ↦ B j t ω) ∧ IsState hB Z := by
  obtain ⟨Ω, _, Q, _, ℱ, B, hB, hBc, -⟩ := exists_isBrownianFamily (Fin 2)
  obtain ⟨Z, hZ⟩ := exists_solvesSDE le_sup_right hB.nullAugmentation hBc params
    (y := fun _ ↦ ![Real.log 100, 0.09]) measurable_const
  exact ⟨Ω, _, Q, _, _, B, hB.nullAugmentation, Z, hBc, hZ⟩

end MathFinLib.Examples.HestonTwoDesks
