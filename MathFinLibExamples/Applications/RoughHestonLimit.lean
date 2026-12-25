/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Does a rough Heston pricer return the Heston price when the roughness is switched off?

A desk replaces its Heston model by a rough one. The variance now solves a Volterra equation with
the fractional kernel `K(t) = t ^ (H - 1/2) / Γ(H + 1/2)`, where `0 < H < 1/2`, while the log-price
keeps its equation. Before the new code is used, it is run with `H = 1/2` and its prices are
compared with those of the old Heston code. Must the two agree, or does the Volterra equation have
solutions that the Heston equation does not have?

They must agree (`same_price`), for every contract that pays at fixed dates and reads the asset
only. With `H = 1/2` the kernel is `1`, a solution of the Volterra equation is a solution of the
Heston equation (`isRoughState_one_half_iff`), and that equation has uniqueness in law. So a
difference between the two codes on this test comes from a code, by a mistake or by its numerical
error, and not from the model.

The parameters are illustrative: reversion at speed `2` to the variance `0.04`, volatility of
variance `0.5`, correlation `-0.7`, a rate of 3% and no dividends, the asset at 100 with the
variance `0.09`.

## Scope

Nothing is said about the model with `H < 1/2`: neither that a solution exists nor that it is
unique. Each desk takes the expectation under the measure for which its state solves the equation;
that the discounted asset is a martingale under it is not proved here. A payoff without a finite
mean has the value `0` on both desks.

## What the library supplies

* `MathFinLib.FilteredIto.IsVolterraSolution`: the notion of a solution of a Volterra equation, with
  coefficients that may have another kernel for each component.
* `MathFinLib.FilteredIto.isVolterraSolution_const_iff`: without the first time in the coefficients
  its solutions are those of the stochastic differential equation.
* `MathFinLib.Heston.sdeUniqueInLaw`, `MathFinLib.Market.price_eq_of_sdeUniqueInLawOn`: uniqueness
  in law for the Heston equation, and the equality of prices that follows from it.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Section 7
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.RoughHestonLimit

open MeasureTheory ProbabilityTheory MathFinLib.Contracts MathFinLib.Heston
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

/-- The parameters of the test. -/
def params : Parameters where
  kappa := 2
  theta := 0.04
  xi := 0.5
  rho := -0.7
  r := 0.03
  q := 0

/-- The kernels of the rough model: `1` for the log-price, `t ^ (H - 1/2) / Γ(H + 1/2)` for the
variance. -/
def kernel (H : ℝ) (t : ℝ≥0) : Fin 2 → ℝ :=
  ![1, (t : ℝ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2)]

/-- `Z` is the state of the rough Heston model with the parameter `H`, the pair of log-price and
variance: the asset starts at 100 and the variance at `0.09`. The rough model is the case
`0 < H < 1/2`. -/
def IsRoughState (H : ℝ) {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ Q) (Z : Ω → C(ℝ≥0, Fin 2 → ℝ)) : Prop :=
  ∀ T, IsVolterraSolution hB (fun t s x i ↦ kernel H (t - s) i * hestonDrift params x i)
    (fun t s x i j ↦ kernel H (t - s) i * hestonDiffusion params x i j) T
    (fun _ _ ↦ ![Real.log 100, 0.09]) fun t ω ↦ Z ω t

/-- With `H = 1/2` both kernels are `1`. -/
theorem kernel_one_half (t : ℝ≥0) : kernel (1 / 2) t = 1 := by
  funext i
  fin_cases i <;> norm_num [kernel]

section Limit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ Q}
  {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)}

/-- **With `H = 1/2` the rough model is the Heston model**: the states are the solutions of the
Heston equation from the same start. -/
theorem isRoughState_one_half_iff (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    IsRoughState (1 / 2) hB Z ↔
      SolvesSDE hB (fun _ ↦ hestonDrift params) (fun _ ↦ hestonDiffusion params) Z ∧
        ∀ᵐ ω ∂Q, Z ω 0 = ![Real.log 100, 0.09] := by
  simp only [IsRoughState, kernel_one_half, Pi.one_apply, one_mul]
  rw [← forall_isSDESolution_iff hBc]
  exact forall_congr' fun T ↦ isVolterraSolution_const_iff hBc

end Limit

/-- **The test of the desk.** The rough code with `H = 1/2` and the Heston code give one price to
every contract that pays at fixed dates and reads the asset only. -/
theorem same_price {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB : IsBrownianFamily B ℱ Q} {hB' : IsBrownianFamily B' ℱ' Q'}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)} {Z' : Ω' → C(ℝ≥0, Fin 2 → ℝ)} (hZ : IsRoughState (1 / 2) hB Z)
    (hZ' : SolvesSDE hB' (fun _ ↦ hestonDrift params) (fun _ ↦ hestonDiffusion params) Z')
    (hZ0 : ∀ᵐ ω ∂Q', Z' ω 0 = ![Real.log 100, 0.09])
    {M : Market Unit Ω} {M' : Market Unit Ω'} (hN : M.IsMoneyMarket 0.03)
    (hN' : M'.IsMoneyMarket 0.03) (hS : ∀ t, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (Z ω t 0))
    (hS' : ∀ t, M'.asset () t =ᵐ[Q'] fun ω ↦ Real.exp (Z' ω t 0)) {c : Contract Unit}
    (hc : c.FixedDated) : M.price Q c = M'.price Q' c := by
  obtain ⟨hX, hX0⟩ := (isRoughState_one_half_iff hBc).1 hZ
  refine Market.price_eq_of_sdeUniqueInLawOn (sdeUniqueInLaw params)
    (isPathIntegrableCoeff_heston params) .univ hBc hX (ae_of_all _ fun _ ↦ Set.mem_univ _)
    hBc' hZ' (ae_of_all _ fun _ ↦ Set.mem_univ _) ?_ (S := fun _ t x ↦ Real.exp (x t 0))
    (N := fun t _ ↦ Real.exp (0.03 * t)) (fun _ t ↦ ?_) (fun _ ↦ measurable_const) (fun _ ↦ hS)
    (fun t ↦ ae_of_all _ (hN.numeraire_eq t)) (fun _ ↦ hS')
    (fun t ↦ ae_of_all _ (hN'.numeraire_eq t)) hc
  · rw [Measure.map_congr hX0, Measure.map_congr hZ0, Measure.map_const, Measure.map_const,
      measure_univ, measure_univ]
  · exact Real.measurable_exp.comp
      ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval t))

end MathFinLib.Examples.RoughHestonLimit
