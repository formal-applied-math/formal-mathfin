/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# The credit spread of a name with a Cox–Ingersoll–Ross default intensity

A corporate zero-coupon bond pays `1` at `T` if the issuer has not defaulted, and nothing otherwise.
The short rate is a constant `r`, and the default intensity is the square-root process
`dV = κ(θ − V) dt + ξ√V dB`, `V₀ = v₀`. Given a Brownian motion with continuous paths, on any
probability space, everything else is constructed: the intensity, and the default time from an
exponential clock attached to the space. The bond is worth `e^{−rT} exp(A(T) − B(T) v₀)`, so its
yield exceeds `r` by the spread

`(B(T) v₀ − A(T)) / T`,

in closed form and affine in the current intensity `v₀`. No condition keeps the intensity away from
zero: the formula holds when `2κθ < ξ²` as well.
-/

@[expose] public section

namespace MathFinLib.Examples.DefaultableBondCIR

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts MathFinLib.Cox
open MathFinLib.AdaptedDrift MathFinLib.FilteredIto MathFinLib.Heston MathFinLib.Rates
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.ItoIntegralL2 (natFiltration)
open scoped NNReal

/-- One unit paid at `T`, on no asset. -/
def unitAt (T : ℝ≥0) : TerminalClaim Empty := ⟨T, fun _ ↦ 1, measurable_const⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The value at time `0` of the corporate bond of maturity `T`, at the constant short rate `r`,
when the issuer defaults with intensity `V`. -/
noncomputable def bondValue (μ : Measure Ω) (r : ℝ) (V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ :=
  HasCashflows.value (μ.prod (expMeasure 1)) (shortRateDiscount fun t _ ↦ r * t)
    (withDefault (defaultTime (fun t q ↦ driftPath V t q.1) Prod.snd)
      fun i : Empty ↦ i.elim)
    (defaultable (unitAt T))

/-- **The corporate bond with a CIR intensity.** For `κ, θ, v₀ ≥ 0` and `ξ ≠ 0` there is a CIR
intensity, one process for all maturities, under which the bond of every maturity `T` is worth
`e^{−rT} exp(A(T) − B(T) v₀)`. -/
theorem exists_bondValue_eq (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (p : Parameters) (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta)
    (hξ : p.xi ≠ 0) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) (r : ℝ) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      (∀ T : ℝ≥0, ∃ H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBm)),
        IsLipschitzSDESolution T hBm (cirDrift p) (cirDiffusion p) v₀ V H) ∧
      ∀ T, bondValue μ r V T
        = Real.exp (-(r * T)) * cirBondFormula p.kappa p.theta p.xi v₀ T := by
  obtain ⟨V, hV⟩ := exists_cir_solution_all_horizons (μ := μ) hB hBm hBc p hκ hθ hv₀
  refine ⟨V, hV, fun T ↦ ?_⟩
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hΛ := (isIntensity_cir hB hBc hκ hθ hv₀ hV).isHazardProcess
  rw [bondValue, (hΛ.prod (ν := expMeasure 1)).value_defaultable hasLaw_clock (unitAt T)
    (indep_clock_marketHistory T) measurable_const fun i ↦ i.elim,
    ← cirBondPrice_eq hB hBc hκ hθ hξ hv₀ (hV T).choose_spec, ← integral_const_mul]
  simp only [HasCashflows.value, HasCashflows.valueOf, TerminalClaim.pathPV_eq, shortRateDiscount,
    unitAt, mul_one, neg_add, Real.exp_add]
  exact (integral_fun_fst (μ := μ) (ν := expMeasure 1)
    fun ω ↦ Real.exp (-(r * T)) * Real.exp (-driftPath V T ω)).trans (by simp)

/-- **The credit spread** of such a bond, its yield less the short rate, is `(B(T) v₀ − A(T)) / T`:
affine in the current intensity. -/
theorem spread_eq {p : Parameters} {v₀ r y : ℝ} {T : ℝ≥0} (hT : T ≠ 0)
    (hy : Real.exp (-(y * T))
      = Real.exp (-(r * T)) * cirBondFormula p.kappa p.theta p.xi v₀ T) :
    y - r = (cirBondB p.kappa p.xi T * v₀ - cirBondA p.kappa p.theta p.xi T) / T := by
  have hT' : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hT
  rw [cirBondFormula, ← Real.exp_add, Real.exp_eq_exp] at hy
  rw [eq_div_iff hT']
  linarith

end MathFinLib.Examples.DefaultableBondCIR
