/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.Mortality
public import MathFinLib.Insurance.SurvivalForce
public import MathFinLib.Insurance.SurvivalModel
public import MathFinLib.Models.Credit.HazardCurve
public import MathFinLib.Models.Credit.DefaultDensity
public import MathFinLib.Probability.Dependence.MarshallOlkin

/-!
# Actuarial survival ≡ reduced-form credit survival

The actuarial survival function built from a force of mortality `μ` (`survivalFromForce`,
`Insurance/Mortality.lean`) and the reduced-form credit survival curve built from a hazard rate `h`
(`hazardSurvival`, `Models/Credit/HazardCurve.lean`) are both *defined* as
`survivalFromIntensity = exp(−∫₀ᵗ ·)` (`Probability/Analysis/ExponentialDiscount.lean`), so
`survivalFromForce_eq_hazardSurvival` is `rfl`: it records that the two names denote one function,
not a theorem about either.

The probabilistic content is the link to a random lifetime. The survival model of
`Insurance/SurvivalModel.lean` starts from an age-at-death random variable `X` and its survival
function `S_X(t) = P(X > t)`. Take for `X` a random time `τ` whose law has the hazard `h`, in the
form the credit layer uses: `P(τ ≤ a) = 1 − exp(−∫₀ᵃ h)` for `a ≥ 0` (the hypothesis of
`DefaultDensity.map_eq_withDensity`), with `h` continuous and nonnegative. Then

* `survivalFunction_eq_hazardSurvival`: `S_τ(t) = hazardSurvival h t` for `t ≥ 0`;
* `survive_eq_exp_neg_integral`: `ₜpₓ = P(τ > x + t ∣ τ > x) = exp(−∫ₓ^{x+t} h)` for `x, t ≥ 0`;
* `hasDerivAt_survivalFunction`: `S_τ' = −h · S_τ` on `t > 0`, so `h` is the force of mortality
  `−S_τ'/S_τ` of the lifetime;
* `forceOfMortality_eq_hazard`: the force of mortality of `Insurance/SurvivalForce.lean`, read off
  the random lifetime as `−(log S_τ)'`, is `h` at every age `t > 0`;
* `marshallOlkin_firstToDefault_survivalFunction`: the first-to-default time of two names under a
  Marshall–Olkin common shock has survival function `hazardSurvival` of the constant hazard
  `λ₁ + λ₂ + λ₃`;
* `survive_coxDefaultTime`: the hypotheses hold for the Cox default time of `Models/Credit/Cox.lean`
  (a unit-exponential clock inverted through `∫₀ᵗ h`, for `h` continuous and positive with
  `∫₀ᵗ h → ∞`), so they are satisfiable.

The single exponential holds for a deterministic intensity only. With a stochastic intensity `Λ`
the survival probability is the mixture `E[exp(−Λ_t)]` (`Cox.cox_mixing_survival`), which is not
`exp(−E[Λ_t])` in general; that case is not covered here.

## Main results

* `survivalFromForce_eq_hazardSurvival`: `survivalFromForce μ t = hazardSurvival μ t`, by `rfl`;
  the two names denote one function.
* `gompertz_cumHazard`: for `c ≠ 0`, the cumulative hazard of `u ↦ B * exp (c * u)` is
  `(B/c) * (exp (c * t) - 1)`.
* `survivalFunction_eq_hazardSurvival`: if a measurable lifetime `τ` has
  `P(τ ≤ a) = 1 - hazardSurvival h a` for `a ≥ 0` with `h ≥ 0`, its actuarial survival function
  equals `hazardSurvival h` for `t ≥ 0`.
* `measure_le_of_hasLaw_expMeasure`: a lifetime with law `expMeasure h₀`, `h₀ > 0`, has
  `P(τ ≤ a) = 1 − e^{−h₀ a}` for `a ≥ 0`.
* `survivalFunction_div_eq_survivalProbability`, `survive_eq_survivalProbability`: for a lifetime
  with law `expMeasure h₀`, `h₀ > 0`, the ratio `S_τ(T) / S_τ(t)` is the credit layer's
  `survivalProbability h₀ t T` for `t, T ≥ 0`, and for `0 ≤ t ≤ T` it is `_{T−t}p_t`.
* `forceOfMortality_eq_hazard`: under those hypotheses and `h` continuous, the force of mortality
  of `τ` (`forceOfMortality P τ`, `−(log S_τ)'`) is `h t` at every `t > 0`.
* `survive_eq_exp_neg_integral`: under those hypotheses and `h` continuous, `ₜpₓ` of `τ` is
  `exp (-∫ s in x..x + t, h s)` for `x, t ≥ 0`.
* `hasDerivAt_survivalFunction`: under the same hypotheses, the survival function has derivative
  `-(h t * survivalFunction P τ t)` at `t > 0`.
* `survive_coxDefaultTime`: for `h` continuous and positive with cumulative hazard tending to
  `∞`, and `ξ` unit exponential, the Cox default time has `ₜpₓ = exp (-∫ s in x..x + t, h s)`.

* `marshallOlkin_firstToDefault_survivalFunction`: for independent exponential clocks
  `T₁, T₂, T₃` of rates `λ₁, λ₂, λ₃`, the survival function of `min(min(T₁, T₃), min(T₂, T₃))` is
  `hazardSurvival (fun _ ↦ λ₁ + λ₂ + λ₃)` for `t ≥ 0`.

## References

* [Y. Ito, *AFP Actuarial Mathematics*][ItoAFPActuarial], theory `Survival_Model`
* [D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life Contingent
  Risks*][DicksonHardyWaters2013], §§2.3–2.4

## Tags

force of mortality, hazard rate, survival function, reduced-form credit, Cox default time,
life table, MSC 91G40, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology

/-- **The two survival curves are one definition.** The actuarial `survivalFromForce` and the
credit `hazardSurvival` both unfold to `survivalFromIntensity`, so this is `rfl`: it identifies two
names, and it says nothing about a random lifetime (see `survivalFunction_eq_hazardSurvival`). -/
theorem survivalFromForce_eq_hazardSurvival (μ : ℝ → ℝ) (t : ℝ) :
    survivalFromForce μ t = hazardSurvival μ t := rfl

/-- **Gompertz law as a credit hazard curve.** A Gompertz-shaped intensity
`h(u) = B · e^{c u}` has cumulative hazard `(B/c) · (e^{c t} − 1)` — the actuarial
Gompertz cumulative force, reused as a reduced-form credit term structure. -/
theorem gompertz_cumHazard (B c t : ℝ) (hc : c ≠ 0) :
    cumHazard (fun u ↦ B * Real.exp (c * u)) t = (B / c) * (Real.exp (c * t) - 1) := by
  unfold cumHazard
  exact gompertz_cumulative_force B c t hc

/-! ### A lifetime with a hazard rate -/

section Lifetime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : ℝ → ℝ} {τ : Ω → ℝ}

/-- **The actuarial survival function of a lifetime with hazard `h` is the credit survival
curve**: if `P(τ ≤ a) = 1 − exp(−∫₀ᵃ h)` for `a ≥ 0`, with `h ≥ 0`, then
`S_τ(t) = P(τ > t) = hazardSurvival h t` for `t ≥ 0`. -/
theorem survivalFunction_eq_hazardSurvival (hnn : ∀ s, 0 ≤ h s) (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (hazardSurvival h a)) {t : ℝ}
    (ht : 0 ≤ t) : SurvivalModel.survivalFunction P τ t = hazardSurvival h t := by
  have hQ : hazardSurvival h t ≤ 1 := by
    change Real.exp (-∫ u in (0 : ℝ)..t, h u) ≤ 1
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg ht fun s _ ↦ hnn s))
  have hcompl : SurvivalModel.alive τ t = {ω | τ ω ≤ t}ᶜ := by
    ext ω
    simp [SurvivalModel.alive]
  rw [SurvivalModel.survivalFunction, hcompl,
    measure_compl (measurableSet_le hτ measurable_const) (measure_ne_top _ _), measure_univ,
    hcdf t ht, ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 hQ),
    ENNReal.toReal_ofReal (hazardSurvival_pos h t).le]

/-- **The force of mortality of a lifetime with hazard `h` is `h`**: if `P(τ ≤ a) = 1 − exp(−∫₀ᵃ h)`
for `a ≥ 0`, with `h` continuous and nonnegative, then `−(log S_τ)'(t) = h t` for `t > 0`. The
probabilistic force of mortality of `Insurance/SurvivalForce.lean` meets the credit hazard rate. -/
theorem forceOfMortality_eq_hazard (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s) (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (hazardSurvival h a)) {t : ℝ}
    (ht : 0 < t) : forceOfMortality P τ t = h t :=
  forceOfMortality_eq_of_survivalFunction_eq hh
    (fun _ hs ↦ survivalFunction_eq_hazardSurvival hnn hτ hcdf hs) ht

omit [IsProbabilityMeasure P] in
/-- **The exponential law has the constant-hazard distribution function**: a lifetime `τ` with law
`expMeasure h₀`, `h₀ > 0`, has `P(τ ≤ a) = 1 − e^{−h₀ a}` for `a ≥ 0`
(`expMeasure_Ioi`, the survival function). -/
theorem measure_le_of_hasLaw_expMeasure {h₀ : ℝ} (hh : 0 < h₀) (hlaw : HasLaw τ (expMeasure h₀) P)
    {a : ℝ} (ha : 0 ≤ a) :
    P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (Real.exp (-(h₀ * a))) := by
  have := isProbabilityMeasure_expMeasure hh
  rw [← expMeasure_Ioi h₀ hh ha, ← prob_compl_eq_one_sub measurableSet_Ioi, Set.compl_Ioi,
    ← hlaw.map_eq]
  exact (Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic).symm

/-- **The constant-hazard survival curve is the survival ratio of an exponential lifetime**
(memorylessness): if a measurable lifetime `τ` has the exponential law `expMeasure h₀`, `h₀ > 0`,
then for `t, T ≥ 0` the ratio `S_τ(T) / S_τ(t)` of its survival function is the credit layer's
`survivalProbability h₀ t T = e^{−h₀(T−t)}`, a function of `T − t` alone. For `T ≥ t` it is the
probability `_{T−t}p_t` of surviving from `t` to `T` (`survive_eq_survivalProbability`). -/
theorem survivalFunction_div_eq_survivalProbability {h₀ : ℝ} (hh : 0 < h₀) (hτ : Measurable τ)
    (hlaw : HasLaw τ (expMeasure h₀) P) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T) :
    SurvivalModel.survivalFunction P τ T / SurvivalModel.survivalFunction P τ t =
      survivalProbability h₀ t T := by
  have hcdf' (a : ℝ) (ha : 0 ≤ a) :
      P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (hazardSurvival (fun _ ↦ h₀) a) := by
    rw [hazardSurvival_eq_const_survival, measure_le_of_hasLaw_expMeasure hh hlaw ha,
      survivalProbability, constantRateFactor, sub_zero]
  rw [survivalFunction_eq_hazardSurvival (fun _ ↦ hh.le) hτ hcdf' hT,
    survivalFunction_eq_hazardSurvival (fun _ ↦ hh.le) hτ hcdf' ht,
    hazardSurvival_eq_const_survival, hazardSurvival_eq_const_survival, survivalProbability,
    survivalProbability, survivalProbability, constantRateFactor, constantRateFactor,
    constantRateFactor, ← Real.exp_sub]
  congr 1
  ring

/-- **The actuarial survival probability of an exponential lifetime**: under the hypotheses of
`survivalFunction_div_eq_survivalProbability`, for `0 ≤ t ≤ T` a life aged `t` survives to `T`
with probability `_{T−t}p_t = survivalProbability h₀ t T = e^{−h₀(T−t)}`. -/
theorem survive_eq_survivalProbability {h₀ : ℝ} (hh : 0 < h₀) (hτ : Measurable τ)
    (hlaw : HasLaw τ (expMeasure h₀) P) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    SurvivalModel.survive P τ (T - t) t = survivalProbability h₀ t T := by
  rw [SurvivalModel.survive_eq_survivalFunction_div hτ t (sub_nonneg.2 htT), add_sub_cancel,
    survivalFunction_div_eq_survivalProbability hh hτ hlaw ht (ht.trans htT)]

/-- **The actuarial `ₜpₓ` of a lifetime with hazard `h`**: under the hypotheses of
`survivalFunction_eq_hazardSurvival` with `h` continuous, a life aged `x ≥ 0` survives a further
`t ≥ 0` years with probability `ₜpₓ = exp(−∫ₓ^{x+t} h)`. -/
theorem survive_eq_exp_neg_integral (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s) (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (hazardSurvival h a)) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) :
    SurvivalModel.survive P τ t x = Real.exp (-∫ s in x..x + t, h s) := by
  rw [SurvivalModel.survive_eq_survivalFunction_div hτ x ht,
    survivalFunction_eq_hazardSurvival hnn hτ hcdf (add_nonneg hx ht),
    survivalFunction_eq_hazardSurvival hnn hτ hcdf hx]
  simp only [hazardSurvival, survivalFromIntensity, cumulativeIntensity]
  rw [← Real.exp_sub]
  congr 1
  rw [← intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable 0 (x + t))
    (hh.intervalIntegrable 0 x)]
  ring

/-- **The hazard is the force of mortality of the lifetime**: under the hypotheses of
`survivalFunction_eq_hazardSurvival` with `h` continuous, `S_τ' = −h · S_τ` at every `t > 0`,
that is `h(t) = −S_τ'(t) / S_τ(t)`. -/
theorem hasDerivAt_survivalFunction (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s) (hτ : Measurable τ)
    (hcdf : ∀ a, 0 ≤ a → P {ω | τ ω ≤ a} = 1 - ENNReal.ofReal (hazardSurvival h a)) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (SurvivalModel.survivalFunction P τ)
      (-(h t * SurvivalModel.survivalFunction P τ t)) t := by
  have hev : SurvivalModel.survivalFunction P τ =ᶠ[𝓝 t] hazardSurvival h :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      survivalFunction_eq_hazardSurvival hnn hτ hcdf (le_of_lt hs)
  rw [survivalFunction_eq_hazardSurvival hnn hτ hcdf ht.le]
  exact (DefaultDensity.hasDerivAt_hazardSurvival hh.locallyIntegrable
    hh.continuousAt).congr_of_eventuallyEq hev

/-- **The Cox default time is a lifetime with hazard `h`**: for `h` continuous and positive with
`∫₀ᵗ h → ∞`, and `τ` the unit-exponential clock `ξ` inverted through `∫₀ᵗ h`
(`Cox.coxDefaultTime`), `ₜpₓ = exp(−∫ₓ^{x+t} h)` for `x, t ≥ 0`. -/
theorem survive_coxDefaultTime (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Tendsto (cumHazard h) atTop atTop) {ξ : Ω → ℝ} (hξmeas : Measurable ξ)
    (hξlaw : P.map ξ = expMeasure 1) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    SurvivalModel.survive P (Cox.coxDefaultTime h ξ) t x = Real.exp (-∫ s in x..x + t, h s) :=
  survive_eq_exp_neg_integral hh (fun s ↦ (hpos s).le)
    (Cox.measurable_coxDefaultTime hh hpos hξmeas)
    (fun _ ha ↦ Cox.cox_cdf_timeVarying hh hpos hdiv hξmeas hξlaw ha) hx ht

end Lifetime

/-! ### First to default under a common shock -/

section MarshallOlkin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Fin 3 → Ω → ℝ} {rate : Fin 3 → ℝ}

/-- **The first-to-default time under a common shock has a constant credit hazard.** For
independent exponential clocks `T₁, T₂, T₃` of positive rates, the first-to-default time
`min(min(T₁, T₃), min(T₂, T₃))` of the Marshall–Olkin pair has actuarial survival function
`S(t) = hazardSurvival (λ₁ + λ₂ + λ₃) t` for `t ≥ 0`. -/
theorem marshallOlkin_firstToDefault_survivalFunction (hrate : ∀ i, 0 < rate i)
    (hT : ∀ i, HasLaw (T i) (expMeasure (rate i)) P) (hind : iIndepFun T P) {t : ℝ}
    (ht : 0 ≤ t) :
    SurvivalModel.survivalFunction P
        (fun ω ↦ min (min (T 0 ω) (T 2 ω)) (min (T 1 ω) (T 2 ω))) t
      = hazardSurvival (fun _ ↦ rate 0 + rate 1 + rate 2) t := by
  rw [hazardSurvival, survivalFromIntensity,
    show cumulativeIntensity (fun _ ↦ rate 0 + rate 1 + rate 2) t
      = (rate 0 + rate 1 + rate 2) * t from cumHazard_const _ t]
  exact marshallOlkin_firstToDefault_survival hrate hT hind ht

end MarshallOlkin

end MathFinLib
