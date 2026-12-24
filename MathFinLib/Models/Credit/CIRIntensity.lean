/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Credit.CoxConstruction
public import MathFinLib.Models.Rates.CIRBondPrice

/-!
# Default with a Cox–Ingersoll–Ross intensity

When the default intensity is the strong solution `V` of `dV = κ(θ − V) dt + ξ√V dB`, `V₀ = v₀`,
with `κ, θ, v₀ ≥ 0` and `ξ ≠ 0`, the survival probability of the Cox default time is the bond price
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
open MathFinLib.AdaptedDrift MathFinLib.FilteredIto MathFinLib.Heston MathFinLib.Rates
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B V : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) {hBm : ∀ t, Measurable (B t)}
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) {p : Parameters} (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta)
  {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
  (hV : ∀ T : ℝ≥0, ∃ H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBm)),
    IsLipschitzSDESolution T hBm (cirDrift p) (cirDiffusion p) v₀ V H)
include hB hBc hκ hθ hv₀ hV

/-- **The CIR process is a default intensity**: for `κ, θ, v₀ ≥ 0` and any `ξ`, a process solving
`dV = κ(θ − V) dt + ξ√V dB`, `V₀ = v₀`, on every horizon is progressive, almost surely nonnegative
and almost surely integrable up to every date. -/
theorem isIntensity_cir : IsIntensity μ (natFiltration hBm) V where
  progressive := (hV 0).choose_spec.predictable.isStronglyProgressive
  nonneg := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦
      cir_solution_nonneg hB n hBm hBc p hκ hθ hv₀ (hV n).choose_spec] with ω h t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact h n t hn
  integrableOn := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦
      cir_solution_continuousOn hB n hBm hBc p (hV n).choose_spec] with ω h t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ((h n).integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hn))

variable (hξ : p.xi ≠ 0) {ζ : Ω → ℝ}
include hξ

private theorem lintegral_exp_neg_driftPath_cir (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-driftPath V t ω)) ∂μ
      = ENNReal.ofReal (cirBondFormula p.kappa p.theta p.xi v₀ t) := by
  have h := cirBondPrice_eq hB hBc hκ hθ hξ hv₀ (hV t).choose_spec
  rw [← h, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (h.trans_ne (Real.exp_pos _).ne'))
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

/-- **Survival with a CIR intensity is the CIR bond price**: with the intensity `V` and a unit
exponential clock independent of the information at `t`, `P(τ > t) = exp(A(t) − B(t) v₀)`, for
`κ, θ, v₀ ≥ 0` and `ξ ≠ 0`. -/
theorem cir_survival (hζ : HasLaw ζ (expMeasure 1) μ) {t : ℝ≥0}
    (hi : Indep (MeasurableSpace.comap ζ inferInstance) (natFiltration hBm t) μ) :
    μ {ω | (t : WithTop ℝ≥0) < defaultTime (driftPath V) ζ ω}
      = ENNReal.ofReal (cirBondFormula p.kappa p.theta p.xi v₀ t) :=
  ((isIntensity_cir hB hBc hκ hθ hv₀ hV).isHazardProcess.measure_lt_defaultTime hζ hi).trans
    (lintegral_exp_neg_driftPath_cir hB hBc hκ hθ hv₀ hV hξ t)

/-- **Survival with a CIR intensity on the product space**: on `Ω × ℝ` with the measure
`μ ⊗ Exp(1)`, the default time with intensity `V` and the second coordinate as its clock survives
`t` with probability `exp(A(t) − B(t) v₀)`. -/
theorem cir_survival_prod (t : ℝ≥0) :
    (μ.prod (expMeasure 1))
        {q | (t : WithTop ℝ≥0) < defaultTime (fun s q ↦ driftPath V s q.1) Prod.snd q}
      = ENNReal.ofReal (cirBondFormula p.kappa p.theta p.xi v₀ t) :=
  (measure_lt_defaultTime_prod (isIntensity_cir hB hBc hκ hθ hv₀ hV).isHazardProcess t).trans
    (lintegral_exp_neg_driftPath_cir hB hBc hκ hθ hv₀ hV hξ t)

/-- **Conditional survival with a CIR intensity**: for `s ≤ t`, given the market information at `s`
and the default history up to `s`,
`P(τ > t | 𝓕_s ∨ ℋ_s) = 1{τ > s} · exp(A(t − s) − B(t − s) V_s)` almost surely. `τ` is any
measurable version of the default time with intensity `V`, and the clock is independent of the
information at `t`. -/
theorem cir_condExp_survival (hζ : HasLaw ζ (expMeasure 1) μ) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) (hτζ : τ =ᵐ[μ] defaultTime (driftPath V) ζ) {s t : ℝ≥0} (hst : s ≤ t)
    (hi : Indep (MeasurableSpace.comap ζ inferInstance) (natFiltration hBm t) μ) :
    μ⟦{ω | (t : WithTop ℝ≥0) < τ ω} | natFiltration hBm s ⊔ defaultHistory τ hτ s⟧
      =ᵐ[μ] {ω | (s : WithTop ℝ≥0) < τ ω}.indicator fun ω ↦
        cirBondFormula p.kappa p.theta p.xi (V s ω) (t - s : ℝ≥0) := by
  have hΛ := (isIntensity_cir hB hBc hκ hθ hv₀ hV).isHazardProcess
  have hint : Integrable (fun ω ↦ Real.exp (-driftPath V t ω) * 1) μ := by
    simpa only [mul_one] using Integrable.of_integral_ne_zero
      ((cirBondPrice_eq hB hBc hκ hθ hξ hv₀ (hV t).choose_spec).trans_ne (Real.exp_pos _).ne')
  refine (hΛ.condExp_survival_sup_defaultHistory hζ hτ hτζ le_rfl hst hi measurable_const
    hint).trans (EventuallyEq.indicator ?_)
  filter_upwards [cirBondPrice_condExp hB hBc hκ hθ hξ hv₀ (hV t).choose_spec hst] with ω h
  simp only [mul_one]
  rw [h, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end MathFinLib.Cox
