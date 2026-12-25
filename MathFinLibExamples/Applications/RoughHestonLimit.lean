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

The parameters are those of `HestonTwoDesks`: reversion at speed `2` to the variance `0.04`,
volatility of variance `0.5`, correlation `-0.7`, a rate of 3% and no dividends, the asset at 100
with the variance `0.09`.

For every `H > 0`, and so for the rough model, the kernels are square integrable and the
coefficients of the Volterra equation are path-integrable (`pathIntegrableCoeff_rough`): every
continuous adapted process has admissible integrands, and only the equation has to be checked.

## Scope

Nothing is said about the model with `H < 1/2`: neither that a solution exists nor that it is
unique. Each desk takes the expectation under the measure for which its state solves the equation;
that the discounted asset is a martingale under it is not proved here. A payoff without a finite
mean has the value `0` on both desks.

## What the library supplies

* `MathFinLib.FilteredIto.IsVolterraSolution`: the notion of a solution of a Volterra equation, with
  coefficients that may have another kernel for each component.
* `MathFinLib.FilteredIto.PathIntegrableCoeff.of_kernels`: square-integrable kernels, one for each
  component, give path-integrable coefficients.
* `MathFinLib.FilteredIto.isVolterraSolution_const_iff`: without the first time in the coefficients
  its solutions are those of the stochastic differential equation.
* `MathFinLib.Heston.price_eq_of_solvesSDE`: a contract that pays at fixed dates has one price in two
  markets whose assets follow the Heston equation with the same parameters and the same start.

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
open MathFinLib.ItoIntegralL2 (timeMeasure integrableOn_Ioc_of_continuousOn)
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

section Kernel

variable {H : ℝ}

/-- The kernels are measurable in time. -/
theorem measurable_kernel (H : ℝ) : Measurable (kernel H) := by
  refine measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · change Measurable fun _ : ℝ≥0 ↦ (1 : ℝ)
    exact measurable_const
  · change Measurable fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2)
    exact (measurable_coe_nnreal_real.pow_const _).div_const _

/-- Both kernels are square integrable on bounded intervals for `H > 0`. -/
theorem integrableOn_sq_kernel (hH : 0 < H) (T : ℝ≥0) :
    ∀ i, IntegrableOn (fun s ↦ kernel H s i ^ 2) (Set.Ioc 0 T) timeMeasure := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ) ^ 2) (Set.Ioc 0 T) timeMeasure
    exact integrableOn_Ioc_of_continuousOn continuousOn_const
  · refine (integrableOn_sq_rpow_kernel hH (Real.Gamma (H + 1 / 2))⁻¹ T).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioc
    change ((Real.Gamma (H + 1 / 2))⁻¹ * (s : ℝ) ^ (H - 1 / 2)) ^ 2
      = ((s : ℝ) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2)) ^ 2
    rw [inv_mul_eq_div]

/-- **The rough coefficients are admissible** for `H > 0`: for each `t ≤ T` the coefficients of the
Volterra equation read at `t` are path-integrable on `[0, t]`. -/
theorem pathIntegrableCoeff_rough (hH : 0 < H) {t T : ℝ≥0} (ht : t ≤ T) :
    PathIntegrableCoeff (fun s x i ↦ kernel H (t - s) i * hestonDrift params x i)
      (fun s x i j ↦ kernel H (t - s) i * hestonDiffusion params x i j) t := by
  have hbd (R : ℝ≥0) : ∃ C : ℝ, ∀ t ≤ T, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ R →
      ‖hestonDrift params x‖ ≤ C ∧ ‖hestonDiffusion params x‖ ≤ C := by
    obtain ⟨C₁, h1⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
      (continuous_hestonDrift params).continuousOn
    obtain ⟨C₂, h2⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
      (continuous_hestonDiffusion params).continuousOn
    refine ⟨max C₁ C₂, fun _ _ x hx ↦ ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := mem_closedBall_zero_iff.2 hx
    exact ⟨(h1 x hx').trans (le_max_left _ _), (h2 x hx').trans (le_max_right _ _)⟩
  exact .of_kernels (b := fun _ ↦ hestonDrift params) (σ := fun _ ↦ hestonDiffusion params)
    (measurable_kernel H) (integrableOn_sq_kernel hH T)
    ((continuous_hestonDrift params).measurable.comp measurable_snd)
    ((continuous_hestonDiffusion params).measurable.comp measurable_snd) hbd ht

end Kernel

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
    (hc : c.FixedDated) : M.price Q c = M'.price Q' c :=
  have h := (isRoughState_one_half_iff hBc).1 hZ
  price_eq_of_solvesSDE params hBc hBc' h.1 h.2 hZ' hZ0 hN hN' hS hS' hc

end MathFinLib.Examples.RoughHestonLimit
