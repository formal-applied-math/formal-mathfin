/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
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
yield differs from `r` by the spread

`(B(T) v₀ − A(T)) / T`,

in closed form and affine in the current intensity `v₀`. No condition keeps the intensity away from
zero: the formula holds when `2κθ < ξ²` as well. The issuer survives `T` with the probability
`exp(A(T) − B(T) v₀)` (`survival_eq`), so without recovery the bond is worth the riskless discount
factor times the survival probability. The intensity is adapted to the history of the
Brownian motion with the null sets added.
-/

@[expose] public section

namespace MathFinLib.Examples.DefaultableBondCIR

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts MathFinLib.Cox
open MathFinLib.AdaptedDrift MathFinLib.FilteredIto MathFinLib.Rates
open MathFinLib.FilteredIto.CommonNoise (isBrownianFamily_natFiltration)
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

/-- **The corporate bond with a CIR intensity.** For `κθ, v₀ ≥ 0` and `ξ ≠ 0` there is a CIR
intensity, one process for all maturities, under which the bond of every maturity `T` is worth
`e^{−rT} exp(A(T) − B(T) v₀)`. -/
theorem exists_bondValue_eq (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {κ θ ξ v₀ : ℝ} (hκθ : 0 ≤ κ * θ) (hξ : ξ ≠ 0)
    (hv₀ : 0 ≤ v₀) (r : ℝ) :
    ∃ V : ℝ≥0 → Ω → ℝ,
      (∀ T, IsSquareRootDiffusion (isBrownianFamily_natFiltration hB hBm).nullAugmentation κ θ
        (fun _ ↦ ξ) T (fun _ ↦ v₀) V) ∧
      ∀ T, bondValue μ r V T = Real.exp (-(r * T)) * cirBondFormula κ θ ξ v₀ T := by
  have hBc' : ∀ (_ : Unit) ω, Continuous fun t ↦ B t ω := fun _ ↦ hBc
  obtain ⟨V, hV⟩ := exists_isSquareRootDiffusion le_sup_right
    (isBrownianFamily_natFiltration hB hBm).nullAugmentation hBc' κ θ (fun _ ↦ ξ)
    (y := fun _ ↦ v₀) measurable_const
  refine ⟨V, hV, fun T ↦ ?_⟩
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hΛ := (isIntensity_cir hBc' hκθ hv₀ hV).isHazardProcess
  rw [bondValue, (hΛ.prod (ν := expMeasure 1)).value_defaultable hasLaw_clock (unitAt T)
    (indep_clock_marketHistory T) measurable_const fun i ↦ i.elim,
    ← cirBondPrice_eq hBc' (by simp) hξ hκθ hv₀ (hV T), ← integral_const_mul]
  simp only [HasCashflows.value, HasCashflows.valueOf, TerminalClaim.pathPV_eq, shortRateDiscount,
    unitAt, mul_one, neg_add, Real.exp_add]
  exact (integral_fun_fst (μ := μ) (ν := expMeasure 1)
    fun ω ↦ Real.exp (-(r * T)) * Real.exp (-driftPath V T ω)).trans (by simp)

/-- **The survival probability of the issuer** up to `T` is `exp(A(T) − B(T) v₀)`. With
`exists_bondValue_eq` the value of the bond is `e^{−rT}` times this probability. -/
theorem survival_eq (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {κ θ ξ v₀ : ℝ} (hκθ : 0 ≤ κ * θ) (hξ : ξ ≠ 0)
    (hv₀ : 0 ≤ v₀) {V : ℝ≥0 → Ω → ℝ}
    (hV : ∀ T, IsSquareRootDiffusion (isBrownianFamily_natFiltration hB hBm).nullAugmentation κ θ
      (fun _ ↦ ξ) T (fun _ ↦ v₀) V) (T : ℝ≥0) :
    (μ.prod (expMeasure 1))
        {q | (T : WithTop ℝ≥0) < defaultTime (fun t q ↦ driftPath V t q.1) Prod.snd q}
      = ENNReal.ofReal (cirBondFormula κ θ ξ v₀ T) :=
  cir_survival_prod (fun _ ↦ hBc) hκθ hv₀ hV (by simp) hξ T

omit [IsProbabilityMeasure μ] in
/-- **The credit spread** of a bond with the value of `exists_bondValue_eq`, its yield `y` less the
short rate, is `(B(T) v₀ − A(T)) / T`: affine in the current intensity. The yield is the rate at
which the value is `e^{−yT}`. -/
theorem spread_eq {κ θ ξ v₀ r y : ℝ} {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : T ≠ 0)
    (hV : bondValue μ r V T = Real.exp (-(r * T)) * cirBondFormula κ θ ξ v₀ T)
    (hy : bondValue μ r V T = Real.exp (-(y * T))) :
    y - r = (cirBondB κ ξ T * v₀ - cirBondA κ θ ξ T) / T := by
  have hT' : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hT
  rw [hy, cirBondFormula, ← Real.exp_add, Real.exp_eq_exp] at hV
  rw [eq_div_iff hT']
  linarith

end MathFinLib.Examples.DefaultableBondCIR
