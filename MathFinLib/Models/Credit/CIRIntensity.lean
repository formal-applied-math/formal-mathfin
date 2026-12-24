/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Models.Credit.CoxConstruction
public import MathFinLib.Models.Rates.CIRBondPrice
public import MathFinLib.Probability.Analysis.MixingJensen

/-!
# Default with a Cox–Ingersoll–Ross intensity

When the default intensity is the square-root diffusion `dV = κ(θ − V) dt + ξ√V dB`, `V₀ = v₀`,
with `κθ, v₀ ≥ 0` and `ξ ≠ 0`, the survival probability of the Cox default time is the bond price
of the CIR short rate:

`P(τ > t) = exp(A(t) − B(t) v₀)`   (`cir_survival`),

and a name alive at `s` survives to `t` with probability `exp(A(t − s) − B(t − s) V_s)`, given the
market and the default history up to `s` (`cir_condExp_survival`). These are the default time of
`Models/Credit/CoxConstruction.lean` and the bond price of `Models/Rates/CIRBondPrice.lean` put
together: survival is the mean of `exp(−∫ V)`, and that mean is the bond price.

The Feller condition is not assumed: `V` may reach zero, and with `θ = 0` it stays there and the
name may never default.

## Main results

* `isIntensity_cir`: the CIR process is a default intensity.
* `cir_survival`: the survival probability is the CIR bond formula at `v₀`.
* `cir_condExp_survival`: conditional survival is the CIR bond formula at the current intensity.
* `cir_survival_prod`: the same for the default time built on the product with an exponential clock,
  where nothing about a clock is assumed.

## References

* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]
* [D. Lando, *Credit Risk Modeling: Theory and Applications*][Lando2004]

## Tags

credit risk, Cox process, doubly stochastic default time, CIR intensity, survival probability,
affine intensity, MSC 91G40, MSC 60J60, JEL G12, JEL G33
-/

@[expose] public section

namespace MathFinLib.Cox

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.AdaptedDrift MathFinLib.Rates
open MathFinLib.FilteredIto.CommonNoise
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {κ θ ξ v₀ : ℝ} {β : J → ℝ} {V : ℝ≥0 → Ω → ℝ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
  (hκθ : 0 ≤ κ * θ) (hv₀ : 0 ≤ v₀)
  (hV : ∀ T, IsSquareRootDiffusion hB κ θ β T (fun _ ↦ v₀) V)
include hBc hκθ hv₀ hV

/-- **The CIR process is a default intensity**: for `κθ, v₀ ≥ 0` and any `β`, a process solving
`dV = κ(θ − V) dt + √V ∑ⱼ βⱼ dBʲ`, `V₀ = v₀`, on every horizon is progressive, almost surely
nonnegative and integrable up to every date. -/
theorem isIntensity_cir : IsIntensity μ ℱ V where
  progressive := (hV 0).isStronglyPredictable.isStronglyProgressive
  nonneg := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦
      (hV n).ae_forall_nonneg hBc hκθ (ae_of_all _ fun _ ↦ hv₀)] with ω h t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact h n t hn
  integrableOn := ae_of_all _ fun ω t ↦ (hV 0).integrableOn t ω

private theorem integrable_exp_neg_driftPath_cir (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (-driftPath V t ω)) μ :=
  have hΛ := (isIntensity_cir hBc hκθ hv₀ hV).isHazardProcess
  MixingJensen.integrable_exp_neg_of_nonneg ((hΛ.adapted t).mono (ℱ.le t)).aestronglyMeasurable
    (hΛ.nonneg.mono fun _ h ↦ h t)

variable (hβ : ∑ j, β j ^ 2 = ξ ^ 2) (hξ : ξ ≠ 0) {ζ : Ω → ℝ}
include hβ hξ

private theorem lintegral_exp_neg_driftPath_cir (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-driftPath V t ω)) ∂μ
      = ENNReal.ofReal (cirBondFormula κ θ ξ v₀ t) := by
  rw [← cirBondPrice_eq hBc hβ hξ hκθ hv₀ (hV t), ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_driftPath_cir hBc hκθ hv₀ hV t) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

/-- **Survival with a CIR intensity is the CIR bond price**: with the intensity `V` and a unit
exponential clock independent of the information at `t`, `P(τ > t) = exp(A(t) − B(t) v₀)`, for
`κθ, v₀ ≥ 0` and `∑ⱼ βⱼ² = ξ² ≠ 0`. -/
theorem cir_survival (hζ : HasLaw ζ (expMeasure 1) μ) {t : ℝ≥0}
    (hi : Indep (MeasurableSpace.comap ζ inferInstance) (ℱ t) μ) :
    μ {ω | (t : WithTop ℝ≥0) < defaultTime (driftPath V) ζ ω}
      = ENNReal.ofReal (cirBondFormula κ θ ξ v₀ t) :=
  ((isIntensity_cir hBc hκθ hv₀ hV).isHazardProcess.measure_lt_defaultTime hζ hi).trans
    (lintegral_exp_neg_driftPath_cir hBc hκθ hv₀ hV hβ hξ t)

/-- **Survival with a CIR intensity on the product space**: on `Ω × ℝ` with the measure
`μ ⊗ Exp(1)`, the default time with intensity `V` and the second coordinate as its clock survives
`t` with probability `exp(A(t) − B(t) v₀)`. -/
theorem cir_survival_prod (t : ℝ≥0) :
    (μ.prod (expMeasure 1))
        {q | (t : WithTop ℝ≥0) < defaultTime (fun s q ↦ driftPath V s q.1) Prod.snd q}
      = ENNReal.ofReal (cirBondFormula κ θ ξ v₀ t) :=
  (measure_lt_defaultTime_prod (isIntensity_cir hBc hκθ hv₀ hV).isHazardProcess t).trans
    (lintegral_exp_neg_driftPath_cir hBc hκθ hv₀ hV hβ hξ t)

/-- **Conditional survival with a CIR intensity**: for `s ≤ t`, given the market information at `s`
and the default history up to `s`,
`P(τ > t | ℱ_s ∨ ℋ_s) = 1{τ > s} · exp(A(t − s) − B(t − s) V_s)` almost surely. `τ` is any
measurable version of the default time with intensity `V`, and the clock is independent of the
information at `t`. -/
theorem cir_condExp_survival (hζ : HasLaw ζ (expMeasure 1) μ) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) (hτζ : τ =ᵐ[μ] defaultTime (driftPath V) ζ) {s t : ℝ≥0} (hst : s ≤ t)
    (hi : Indep (MeasurableSpace.comap ζ inferInstance) (ℱ t) μ) :
    μ⟦{ω | (t : WithTop ℝ≥0) < τ ω} | ℱ s ⊔ defaultHistory τ hτ s⟧
      =ᵐ[μ] {ω | (s : WithTop ℝ≥0) < τ ω}.indicator fun ω ↦
        cirBondFormula κ θ ξ (V s ω) (t - s : ℝ≥0) := by
  have hΛ := (isIntensity_cir hBc hκθ hv₀ hV).isHazardProcess
  have hint : Integrable (fun ω ↦ Real.exp (-driftPath V t ω) * 1) μ := by
    simpa only [mul_one] using integrable_exp_neg_driftPath_cir hBc hκθ hv₀ hV t
  refine (hΛ.condExp_survival_sup_defaultHistory hζ hτ hτζ le_rfl hst hi measurable_const
    hint).trans (EventuallyEq.indicator ?_)
  filter_upwards [cirBondPrice_condExp hBc hβ hξ hκθ (hV t) (ae_of_all _ fun _ ↦ hv₀) hst] with ω h
  simp only [mul_one]
  rw [h, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end MathFinLib.Cox
