/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.Mortality
public import MathFinLib.Insurance.SurvivalModel

/-!
# The force of mortality of a lifetime

The analytic mortality layer of `Insurance/Mortality.lean` builds a survival function from a force
of mortality, `survivalFromIntensity μ t = exp(−∫₀ᵗ μ)`. The probabilistic layer of
`Insurance/SurvivalModel.lean` starts from the age-at-death random variable `X` and its survival
function `S_X(t) = P(X > t)`. This file is the seam between them: the force of mortality of the
lifetime `X` is `μ(u) = −d/du log S_X(u)` (`forceOfMortality`), and the survival function of `X`
is rebuilt from it, `S_X = survivalFromIntensity μ`, on the interval where it is positive and
differentiable (`survivalFunction_eq_survivalFromIntensity_forceOfMortality`). Hence the survival
probability of a life aged `x` is the exponential of the integrated force,
`tpₓ = exp(−∫ₓ^{x+t} μ)` (`survive_eq_exp_neg_integral_force`).

The hypotheses are the classical regularity ones, and they say what a force of mortality needs:
`S_X` continuous on `[0, t]` (no atom of the lifetime in `[0, t]`), differentiable inside,
positive at `t`, with an integrable force. The direction from the force to the lifetime is
`forceOfMortality_eq_of_survivalFunction_eq`: a lifetime whose survival function is
`survivalFromIntensity μ` has the force `μ`. The Gompertz law is the instance
`survive_gompertz`, `forceOfMortality_gompertz`. The probabilistic instance
`forceOfMortality_eq_hazard` of `Insurance/SurvivalUnification.lean` shows that the hypotheses
are met by a lifetime with a hazard rate, for example the Cox default time.

The statements follow the identities `ccdfTx_ccdfX` and the force-of-mortality calculus of the AFP
entry *Actuarial Mathematics* of Yosuke Ito (theory `Survival_Model`); the proofs are written
here from the mathematics.

## Main definitions

* `forceOfMortality`: the force of mortality `μ(u) = −d/du log S_X(u)` of a lifetime.

## Main results

* `survivalFunction_eq_survivalFromIntensity_forceOfMortality`:
  `S_X(t) = survivalFromIntensity μ t`, the survival function rebuilt from its force.
* `survive_eq_exp_neg_integral_force`: `tpₓ = exp(−∫ₓ^{x+t} μ)`.
* `forceOfMortality_eq_of_survivalFunction_eq`: a lifetime whose survival function is
  `survivalFromIntensity μ` has the force `μ`.
* `survive_gompertz`, `forceOfMortality_gompertz`: the Gompertz instance.

## References

* [Y. Ito, *AFP Actuarial Mathematics*][ItoAFPActuarial], theory `Survival_Model`
* [D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life
  Contingent Risks*][DicksonHardyWaters2013], §§2.3–2.4
* [N. L. Bowers et al., *Actuarial Mathematics*][BowersEtAl], for the law of Gompertz

## Tags

force of mortality, survival function, hazard rate, Gompertz law, life-contingent,
MSC 91G05, MSC 62P05, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory SurvivalModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The **force of mortality** of a lifetime `X` at age `u`: `μ(u) = −d/du log S_X(u)`, the
negative log-derivative of its survival function `S_X(t) = P(X > t)`. -/
noncomputable def forceOfMortality (P : Measure Ω) (X : Ω → ℝ) (u : ℝ) : ℝ :=
  -deriv (fun s ↦ Real.log (survivalFunction P X s)) u

/-- **The survival function is rebuilt from the force of mortality of the lifetime**: if `S_X` is
continuous on `[0, t]`, differentiable on `(0, t)` and positive at `t`, and the force
`μ = −(log S_X)'` is integrable on `[0, t]`, then `S_X(t) = exp(−∫₀ᵗ μ) = survivalFromIntensity μ
t`.
The age at death is positive almost surely, so `S_X(0) = 1`. -/
theorem survivalFunction_eq_survivalFromIntensity_forceOfMortality [IsProbabilityMeasure P]
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) {t : ℝ} (ht : 0 ≤ t) (hSt : 0 < survivalFunction P X t)
    (hcont : ContinuousOn (survivalFunction P X) (Set.Icc 0 t))
    (hdiff : ∀ s ∈ Set.Ioo 0 t, DifferentiableAt ℝ (survivalFunction P X) s)
    (hint : IntervalIntegrable (forceOfMortality P X) volume 0 t) :
    survivalFunction P X t = survivalFromIntensity (forceOfMortality P X) t := by
  have hSpos (s : ℝ) (hs : s ∈ Set.Icc 0 t) : 0 < survivalFunction P X s :=
    lt_of_lt_of_le hSt (survivalFunction_antitone hs.2)
  have hlogcont : ContinuousOn (fun s ↦ Real.log (survivalFunction P X s)) (Set.Icc 0 t) :=
    hcont.log fun s hs ↦ (hSpos s hs).ne'
  have hderiv (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      HasDerivAt (fun s ↦ Real.log (survivalFunction P X s)) (-forceOfMortality P X s) s :=
    ((hdiff s hs).log (hSpos s ⟨hs.1.le, hs.2.le⟩).ne').hasDerivAt.congr_deriv
      (by rw [forceOfMortality, neg_neg])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hlogcont hderiv hint.neg
  rw [intervalIntegral.integral_neg, survivalFunction_zero hpos, Real.log_one, sub_zero] at hFTC
  rw [survivalFromIntensity, cumulativeIntensity, hFTC, Real.exp_log hSt]

/-- **The survival probability is the exponential of the integrated force of mortality**:
`tpₓ = exp(−∫ₓ^{x+t} μ)` for `x, t ≥ 0`, when the survival function of the lifetime is continuous
on `[0, x+t]`, differentiable inside and positive at `x + t`, and the force `μ` is integrable
there. -/
theorem survive_eq_exp_neg_integral_force [IsProbabilityMeasure P] (hX : Measurable X)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hSxt : 0 < survivalFunction P X (x + t))
    (hcont : ContinuousOn (survivalFunction P X) (Set.Icc 0 (x + t)))
    (hdiff : ∀ s ∈ Set.Ioo 0 (x + t), DifferentiableAt ℝ (survivalFunction P X) s)
    (hint : IntervalIntegrable (forceOfMortality P X) volume 0 (x + t)) :
    survive P X t x = Real.exp (-∫ s in x..x + t, forceOfMortality P X s) := by
  have hxt : x ≤ x + t := le_add_of_nonneg_right ht
  have hSx : 0 < survivalFunction P X x := lt_of_lt_of_le hSxt (survivalFunction_antitone hxt)
  have hint_x : IntervalIntegrable (forceOfMortality P X) volume 0 x :=
    hint.mono_set (by
      rw [Set.uIcc_of_le hx, Set.uIcc_of_le (hx.trans hxt)]
      exact Set.Icc_subset_Icc le_rfl hxt)
  have h1 := survivalFunction_eq_survivalFromIntensity_forceOfMortality hpos (hx.trans hxt) hSxt
    hcont hdiff hint
  have h2 := survivalFunction_eq_survivalFromIntensity_forceOfMortality hpos hx hSx
    (hcont.mono (Set.Icc_subset_Icc le_rfl hxt))
    (fun s hs ↦ hdiff s ⟨hs.1, hs.2.trans_le hxt⟩) hint_x
  rw [survive_eq_survivalFunction_div hX x ht, h1, h2]
  simp only [survivalFromIntensity, cumulativeIntensity]
  rw [← Real.exp_sub]
  congr 1
  rw [← intervalIntegral.integral_interval_sub_left hint hint_x]
  ring

/-- **A lifetime whose survival function is `survivalFromIntensity μ` has the force of mortality
`μ`**: if `S_X(s) = exp(−∫₀ˢ μ)` for `s ≥ 0`, with `μ` continuous, then
`−(log S_X)'(u) = μ(u)` at every age `u > 0`. -/
theorem forceOfMortality_eq_of_survivalFunction_eq {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hS : ∀ s, 0 ≤ s → survivalFunction P X s = survivalFromIntensity μ s) {u : ℝ} (hu : 0 < u) :
    forceOfMortality P X u = μ u := by
  have hev : (fun s ↦ Real.log (survivalFunction P X s))
      =ᶠ[nhds u] fun s ↦ Real.log (survivalFromIntensity μ s) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hu) fun s hs ↦ by
      simp only [hS s (le_of_lt (show 0 < s from hs))]
  have h : HasDerivAt (fun s ↦ Real.log (survivalFromIntensity μ s)) (-μ u) u := by
    convert (hasDerivAt_neg_log_survivalFromIntensity hμ u).neg using 1
    funext s
    simp
  rw [forceOfMortality, hev.deriv_eq, h.deriv, neg_neg]

/-- **Gompertz law as a survival model**: for a lifetime whose survival function is the Gompertz
survival `exp(−∫₀ˢ B e^{cu} du)` on `s ≥ 0`, a life aged `x ≥ 0` survives `t ≥ 0` more years with
probability `exp(−(B/c)(e^{c(x+t)} − e^{cx}))`, `c ≠ 0`. -/
theorem survive_gompertz (hX : Measurable X) {B c : ℝ} (hc : c ≠ 0)
    (hS : ∀ s, 0 ≤ s →
      survivalFunction P X s = survivalFromIntensity (fun u ↦ B * Real.exp (c * u)) s)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    survive P X t x = Real.exp (-((B / c) * (Real.exp (c * (x + t)) - Real.exp (c * x)))) := by
  rw [survive_eq_survivalFunction_div hX x ht, hS (x + t) (add_nonneg hx ht), hS x hx]
  simp only [survivalFromIntensity, cumulativeIntensity]
  rw [gompertz_cumulative_force B c (x + t) hc, gompertz_cumulative_force B c x hc,
    ← Real.exp_sub]
  congr 1
  ring

/-- **The force of mortality of a Gompertz lifetime is Gompertz**: if the survival function of the
lifetime is the Gompertz survival of `u ↦ B e^{cu}` on `s ≥ 0`, its force of mortality is
`B e^{cu}` at every age `u > 0`. -/
theorem forceOfMortality_gompertz {B c : ℝ}
    (hS : ∀ s, 0 ≤ s →
      survivalFunction P X s = survivalFromIntensity (fun u ↦ B * Real.exp (c * u)) s)
    {u : ℝ} (hu : 0 < u) : forceOfMortality P X u = B * Real.exp (c * u) :=
  forceOfMortality_eq_of_survivalFunction_eq (by fun_prop) hS hu

end MathFinLib
