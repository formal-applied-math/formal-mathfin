/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Credit.Credit
public import MathFinLib.Probability.Analysis.ExponentialDiscount

/-!
# Time-varying hazard credit curve

Extension of `Credit.lean` to a deterministic time-varying hazard `h : ℝ → ℝ`.
The cumulative hazard is `H(t) = ∫₀^t h(u) du` and survival is

  `S(t) = exp(-H(t))`.

When `h` is constant we recover the constant-hazard model. When `h` is
integrable the term-structure of credit spreads is the time-averaged hazard:

  `c(T) = -log(S(T)) / T = H(T) / T = (1/T) · ∫₀^T h(u) du`.

## Main definitions

* `cumHazard`: the cumulative hazard `H(t) = ∫₀^t h(u) du` of a deterministic hazard function `h`.
* `hazardSurvival`: the survival probability `S(t) = exp(-H(t))` under a time-varying hazard.

## Main results

* `hazardSurvival_at_zero`: `S(0) = 1`.
* `hazardSurvival_pos`: positive.
* `cumHazard_const`, `hazardSurvival_const`: `H(t) = h₀ · t` and `S(t) = exp(-h₀ t)` for constant
  `h`.
* `tendsto_cumHazard_const`: a positive constant hazard accumulates without bound.
* `hazardSurvival_eq_const_survival`: matches `survivalProbability` for
  constant `h`.
* `creditSpread_eq_time_avg_hazard`: `c(T) = H(T) / T`.

## References

* [D. Lando, *Credit Risk Modeling*][Lando2004]

## Tags

hazard curve, cumulative hazard, survival probability, time-varying intensity,
credit spread term structure, default intensity, MSC 91G40, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Real MeasureTheory intervalIntegral

/-- Cumulative hazard `H(t) = ∫₀^t h(u) du` for a deterministic hazard
function `h`. -/
noncomputable def cumHazard (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  cumulativeIntensity h t

/-- Survival probability with time-varying hazard `S(t) = exp(-H(t))` — the credit
instance of the shared `survivalFromIntensity` (`Probability/Analysis/ExponentialDiscount`).
The same calculus as `Actuarial.survivalFromForce`. -/
noncomputable def hazardSurvival (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  survivalFromIntensity h t

/-- `S(0) = 1`. -/
lemma hazardSurvival_at_zero (h : ℝ → ℝ) : hazardSurvival h 0 = 1 :=
  survivalFromIntensity_zero h

/-- Hazard survival is strictly positive (an instance of the
`ExponentialDiscount` principle `discount_pos`; holds regardless of hazard
sign / integrability). -/
lemma hazardSurvival_pos (h : ℝ → ℝ) (t : ℝ) : 0 < hazardSurvival h t :=
  discount_pos _

/-- **Hazard intensity as the negative log-derivative of survival** — the
recovery direction `h(t) = −d/dt log S(t)`: for continuous `h`, the credit instance of
`hasDerivAt_neg_log_survivalFromIntensity`, as `force_eq_neg_log_deriv_survival` in
`Insurance/Mortality.lean` is the actuarial one. -/
theorem hazard_eq_neg_log_deriv_survival {h : ℝ → ℝ} (t : ℝ)
    (hh : Continuous h) :
    HasDerivAt (fun s ↦ -(Real.log (hazardSurvival h s))) (h t) t :=
  hasDerivAt_neg_log_survivalFromIntensity hh t

/-- For a constant hazard `h_0`, `H(t) = h_0 · t`. -/
lemma cumHazard_const (h_0 t : ℝ) :
    cumHazard (fun _ ↦ h_0) t = h_0 * t := by
  unfold cumHazard cumulativeIntensity
  rw [intervalIntegral.integral_const]
  simp [mul_comm]

/-- At a positive constant hazard the cumulative hazard tends to infinity. -/
lemma tendsto_cumHazard_const {h_0 : ℝ} (h : 0 < h_0) :
    Filter.Tendsto (cumHazard fun _ ↦ h_0) Filter.atTop Filter.atTop := by
  rw [show cumHazard (fun _ ↦ h_0) = fun t ↦ h_0 * t from funext (cumHazard_const h_0)]
  exact Filter.tendsto_id.const_mul_atTop h

/-- Survival at a constant hazard is exponential: `S(t) = exp(-h_0 t)`. -/
lemma hazardSurvival_const (h_0 t : ℝ) :
    hazardSurvival (fun _ ↦ h_0) t = Real.exp (-(h_0 * t)) := by
  rw [← cumHazard_const h_0 t]
  rfl

/-- The time-varying model collapses to the constant-hazard `survivalProbability`
under `t = 0` and constant hazard. -/
lemma hazardSurvival_eq_const_survival (h_0 T : ℝ) :
    hazardSurvival (fun _ ↦ h_0) T = survivalProbability h_0 0 T := by
  unfold hazardSurvival survivalFromIntensity survivalProbability constantRateFactor
  rw [show cumulativeIntensity (fun _ ↦ h_0) T = h_0 * T from cumHazard_const h_0 T]
  congr 1; ring

/-- **Credit spread as time-averaged hazard**: for `T > 0`,
`c(T) = -log(S(T)) / T = H(T) / T = (1/T) · ∫₀^T h(u) du`. -/
lemma creditSpread_eq_time_avg_hazard {h : ℝ → ℝ} {T : ℝ} (_hT : 0 < T) :
    -Real.log (hazardSurvival h T) / T = cumHazard h T / T := by
  unfold hazardSurvival survivalFromIntensity cumHazard
  rw [Real.log_exp, neg_neg]

end MathFinLib
