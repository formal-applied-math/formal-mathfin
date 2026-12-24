/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Models.StochVol.Heston.CommonYamada
public import MathFinLib.Models.StochVol.Heston.CommonHestonState
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear

/-!
# The Heston state as a three-dimensional Itô process

The clock `t`, the log-price `X` and the variance `V` form an `ItoProc` on `Fin 3` driven by
the independent pair `(B, Z)`: the integral against the correlated price noise
`W = ρ B + √(1 - ρ²) Z` is rotated into its `B`- and `Z`-components, simultaneously for all
times.

## Main definitions

* `hestonDiff`
* `hestonKer`

## Main results

* `hestonItoProc`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Heston
open MathFinLib.FilteredIto
namespace CommonHestonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
      MathFinLib.FilteredIto.CommonIntegral
  MathFinLib.FilteredIto.CommonProcessGeneral MathFinLib.FilteredIto.CommonContinuous
        MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.CommonHorizon
        MathFinLib.FilteredIto.CommonIto MathFinLib.Heston.CommonYamada
            MathFinLib.FilteredIto.CommonClock
open scoped NNReal ENNReal

local notation "leb" => MathFinLib.ItoIntegralL2.timeMeasure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B Z W : ℝ≥0 → Ω → ℝ}

/-! ### Elementary processes -/

omit [IsProbabilityMeasure μ] in
lemma contProcess_const_mul_sqrt {T : ℝ≥0} (c : ℝ) {V : ℝ≥0 → Ω → ℝ}
    (hV : ContProcess ℱ μ T V) : ContProcess ℱ μ T (fun s ω ↦ c * Real.sqrt (V s ω)) where
  adapted s := (Real.continuous_sqrt.measurable.comp (hV.adapted s)).const_mul c
  pred := (Real.continuous_sqrt.measurable.comp hV.pred).const_mul c
  cont := by
    filter_upwards [hV.cont] with ω hω
    exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hω)

/-! ### The Heston state as an `ItoProc` on `Fin 3` -/

/-- The clock–log-price–variance state `(t, X_t, V_t)`. -/
def hestonY (X V : ℝ≥0 → Ω → ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ := ![fun t _ ↦ (t : ℝ), X, V]

/-- Initial state `(0, x₀, v₀)`. -/
def hestonY0 (x₀ v₀ : ℝ) : Fin 3 → ℝ := ![0, x₀, v₀]

/-- Drift coefficients `(1, r - q - V/2, κ(θ - V))`. -/
def hestonDrift (p : Parameters) (V : ℝ≥0 → Ω → ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ :=
  ![fun _ _ ↦ 1, fun s ω ↦ (p.r - p.q) - (1 / 2 : ℝ) * V s ω,
    fun s ω ↦ p.kappa * (p.theta - V s ω)]

/-- Diffusion matrix of the Heston state: row `i` holds the coefficients of the `(B, Z)`
drivers, `(0, 0)` for the clock, `(ρ √V, √(1 - ρ²) √V)` for the log-price and `(ξ √V, 0)` for the
variance. -/
def hestonDiff (p : Parameters) (V : ℝ≥0 → Ω → ℝ) : Fin 3 → Fin 2 → ℝ≥0 → Ω → ℝ :=
  ![![fun _ _ ↦ 0, fun _ _ ↦ 0],
    ![fun s ω ↦ p.rho * Real.sqrt (V s ω), fun s ω ↦ orthogonalWeight p.rho * Real.sqrt (V s ω)],
    ![fun s ω ↦ p.xi * Real.sqrt (V s ω), fun _ _ ↦ 0]]

/-- `L²` kernels of the integrals against `(B, Z)`, row by row as `hestonDiff`. -/
def hestonKer (p : Parameters) {T : ℝ≥0} (Hv Hx : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    Fin 3 → Fin 2 → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) :=
  ![![0, 0], ![p.rho • Hx, orthogonalWeight p.rho • Hx], ![Hv, 0]]

/-- **The Heston state is a three-dimensional Itô process** driven by `(B, Z)`. -/
theorem hestonItoProc (hP : IsBrownianFamily ![B, Z] ℱ μ)
    (hBc : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω) (hZc : ∀ ω, Continuous fun u : ℝ≥0 ↦ Z u ω)
    {T : ℝ≥0} (p : Parameters) (hρ : |p.rho| ≤ 1) {x₀ v₀ : ℝ}
    {X V : ℝ≥0 → Ω → ℝ} {Hv Hx : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hpX : IsStronglyPredictable ℱ X) (hpV : IsStronglyPredictable ℱ V)
    (hcX : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    (hcV : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ V t ω) (Set.Icc 0 T))
    (hHv : ⇑Hv =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ p.xi * Real.sqrt (V z.1 z.2))
    (hHx : ⇑Hx =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ Real.sqrt (V z.1 z.2))
    (heqV : ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω = v₀
      + (∫ s in Set.Ioc 0 t, p.kappa * (p.theta - V s ω) ∂leb)
      + itoContinuousMod T hP.left.measurable_eval Hv t ω)
    (heqX : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = x₀
      + (∫ s in Set.Ioc 0 t, (p.r - p.q) - (1 / 2 : ℝ) * V s ω ∂leb)
      + itoContinuousMod T (hP.correlated_brownian hρ).measurable_eval Hx t ω) :
    ItoProc hP T (hestonY X V) (fun i _ ↦ hestonY0 x₀ v₀ i) (hestonDrift p V)
      (hestonDiff p V) (hestonKer p Hv Hx) where
  proc i := by
    fin_cases i
    · exact contProcess_time T
    · exact contProcess_of_predictable hpX hcX
    · exact contProcess_of_predictable hpV hcV
  drift := by
    filter_upwards [hcV] with ω hω i
    fin_cases i
    · exact continuousOn_const
    · exact continuousOn_const.sub (continuousOn_const.mul hω)
    · exact continuousOn_const.mul (continuousOn_const.sub hω)
  diff i j := by
    have hV := contProcess_of_predictable hpV hcV
    fin_cases i <;> fin_cases j
    · exact contProcess_zero T
    · exact contProcess_zero T
    · exact contProcess_const_mul_sqrt p.rho hV
    · exact contProcess_const_mul_sqrt (orthogonalWeight p.rho) hV
    · exact contProcess_const_mul_sqrt p.xi hV
    · exact contProcess_zero T
  ker i j := by
    fin_cases i <;> fin_cases j
    · exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := trimMeasureT (μ := μ) T ℱ)
    · exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := trimMeasureT (μ := μ) T ℱ)
    · show ⇑(p.rho • Hx) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun z ↦ p.rho * Real.sqrt (V z.1 z.2)
      filter_upwards [Lp.coeFn_smul p.rho Hx, hHx] with z h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · show ⇑(orthogonalWeight p.rho • Hx) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun z ↦ orthogonalWeight p.rho * Real.sqrt (V z.1 z.2)
      filter_upwards [Lp.coeFn_smul (orthogonalWeight p.rho) Hx, hHx] with z h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · exact hHv
    · exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := trimMeasureT (μ := μ) T ℱ)
  eq := by
    filter_upwards [heqX, heqV, itoContinuousMod_zero_kernel hP.left hBc T,
      itoContinuousMod_zero_kernel hP.right hZc T,
      itoContinuousMod_correlated hP hBc hZc hρ Hx,
      itoContinuousMod_smul_ae hP.left hBc p.rho Hx,
      itoContinuousMod_smul_ae hP.right hZc (orthogonalWeight p.rho) Hx]
      with ω hX hV h0B h0Z hW hsB hsZ i t ht
    rw [itoFamilyMod_pair hP]
    fin_cases i
    · show (t : ℝ) = 0 + ∫ s in Set.Ioc 0 t, (1 : ℝ) ∂leb
        + (itoContinuousMod T hP.left.measurable_eval
          (0 : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) t ω
        + itoContinuousMod T hP.right.measurable_eval
          (0 : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) t ω)
      rw [h0B t ht, h0Z t ht, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        MathFinLib.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
      ring
    · show X t ω = x₀ + ∫ s in Set.Ioc 0 t, ((p.r - p.q) - (1 / 2 : ℝ) * V s ω) ∂leb
        + (itoContinuousMod T hP.left.measurable_eval (p.rho • Hx) t ω
        + itoContinuousMod T hP.right.measurable_eval (orthogonalWeight p.rho • Hx) t ω)
      rw [hX t ht, hW t ht, hsB t ht, hsZ t ht]
    · show V t ω = v₀ + ∫ s in Set.Ioc 0 t, p.kappa * (p.theta - V s ω) ∂leb
        + (itoContinuousMod T hP.left.measurable_eval Hv t ω
        + itoContinuousMod T hP.right.measurable_eval
          (0 : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) t ω)
      rw [hV t ht, h0Z t ht]
      ring

end CommonHestonIto
end MathFinLib.Heston
