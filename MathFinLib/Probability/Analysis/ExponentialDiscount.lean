/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

/-!
# The exponential-discount / cumulative-rate principle

Five apparently distinct quantities in this library share *one* structural
identity:

  *quantity*  =  `exp(−H(t))`,        where `H(t) = ∫₀^t rate(u) du`.

The instances:

| object | rate `r(u)` | quantity |
|---|---|---|
| Zero-coupon bond | risk-free rate `r` | `P(t) = exp(−r·(T−t))` |
| Hazard credit | hazard intensity `h` | `S(t) = exp(−h·(T−t))` |
| Survival w/ curve | hazard function `h(u)` | `S(t) = exp(−∫₀^t h(u) du)`  (`HazardCurve`) |
| Force of mortality | force `μ(u)` | survival = `exp(−∫₀^t μ(u) du)` (`Mortality`) |
| Vasicek deterministic | drift toward `θ` | `r(t) = θ + (r₀−θ)·exp(−κt)` (no integral) |

## The dual identity: rate as negative-log-derivative

Given a *quantity* `Q(t) = exp(−H(t))`, the rate can be *recovered*:

  `−d/dt log Q(t) = d/dt H(t) = rate(t)`.

This is the conceptual content of every "rate from term-structure" formula:

* **Forward rate from spot rate**: `f(T) = −d/dT log P(T)` where
  `P(T) = exp(−T · R(T))`. (`ForwardRate.lean`)
* **Force of mortality from survival**: `μ(t) = −d/dt log S(t)`. (`Mortality.lean`)
* **Hazard intensity from survival**: `h(t) = −d/dt log S(t)`. (`HazardCurve.lean`)

The proof is one step: `log(exp(x)) = x` (Mathlib `Real.log_exp`). The
derivative-of-`H` hypothesis carries through unchanged. We record this
identity as `rate_eq_neg_log_deriv` below.

## Main definitions

* `constantRateFactor`: `exp(−r (T − t))`, the flat-rate discount factor and the flat-hazard
  survival probability.
* `cumulativeIntensity`: the cumulative `∫₀ᵗ r(u) du` of a rate `r : ℝ → ℝ`.
* `survivalFromIntensity`: `S(t) = exp(−∫₀ᵗ r(u) du)`, the survival (or discount) factor of a
  rate.

## Main results

* `rate_eq_neg_log_deriv`: if `H` has derivative `H'(t)` at `t`, then
  `-d/dt log(exp(-H(t))) = H'(t)` at `t`. This is the universal
  "rate from quantity" recovery.
* `survivalFromIntensity_zero`, `hasDerivAt_neg_log_survivalFromIntensity`: the survival of an
  intensity starts at `1` and the intensity is its negative log-derivative.
* `constantRateFactor_self`, `constantRateFactor_pos`, `neg_log_constantRateFactor_div`: the
  constant-rate factor is `1` over no time, positive, and has yield (spread) equal to its rate;
  `survivalFromIntensity_const`: it is the survival of a constant intensity.
* `intervalIntegral_exp_neg_mul`: `∫₀ᵗ e^{−κs} ds = (1 − e^{−κt})/κ`.
* `hasDerivAt_exp_neg_mul_add_integral`: the solution of `y' = f − κ y` by an integrating factor.
* `discount_pos`: `exp(-H) > 0` always (so all five discount/survival
  quantities are positive).

## Tags

discount factor, hazard rate, force of mortality, survival probability, forward rate,
cumulative rate, MSC 91G30, JEL E43, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Real MeasureTheory intervalIntegral

/-- **The universal rate-recovery identity**: if `H` is differentiable at
`t` with derivative `H'`, then `−d/dt log(exp(−H(t))) = H'(t)` at `t`.

This is the conceptual reason `forward rate = −d/dT log P` (`ZCB`, `ForwardRate`),
`force of mortality = −d/dt log S` (`Mortality`), and `hazard = −d/dt log S`
(`HazardCurve`) are all *the same identity*: each computes the rate from
the discount/survival, the difference is only in what `H` represents.

The proof: `log(exp(−H s)) = −H s` (logs and exps are inverses), so
`−log(exp(−H s)) = H s`, and the derivative of the LHS equals `H'(t)` by
hypothesis. -/
theorem rate_eq_neg_log_deriv {H : ℝ → ℝ} {H' t : ℝ}
    (hH : HasDerivAt H H' t) :
    HasDerivAt (fun s ↦ -(Real.log (Real.exp (-H s)))) H' t := by
  have h_eq : (fun s : ℝ ↦ -(Real.log (Real.exp (-H s)))) = H := by
    funext s; rw [Real.log_exp, neg_neg]
  rw [h_eq]
  exact hH

/-- Universal discount/survival positivity: `0 < exp(−H)` for any `H`.

Underpins `survival_pos` (constant-hazard credit), `hazardSurvival_pos`
(time-varying hazard), `survivalFromForce_pos` (mortality), and the
implicit positivity of the BS discount factor `exp(−rT)`. -/
lemma discount_pos (H : ℝ) : 0 < Real.exp (-H) := Real.exp_pos _

/-- **Cumulative intensity** `∫₀ᵗ r(u) du` — the domain-neutral cumulative of a
rate/intensity/force. The single definition that the actuarial cumulative force
(`Mortality.forceCumulative`) and the credit cumulative hazard
(`FixedIncome.HazardCurve.cumHazard`) share. -/
noncomputable def cumulativeIntensity (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, r u

/-- **The constant-rate factor** `exp(−r (T − t))`: the discount factor of a flat short rate `r`
over `[t, T]` and the survival probability of a flat hazard `r`, the instance of
`survivalFromIntensity` at a constant intensity (`survivalFromIntensity_const`). `zcbPrice` and
`survivalProbability` are defined as this function. -/
noncomputable def constantRateFactor (r t T : ℝ) : ℝ := Real.exp (-(r * (T - t)))

/-- Nothing accrues over `[T, T]`: the constant-rate factor is `1`. -/
lemma constantRateFactor_self (r T : ℝ) : constantRateFactor r T T = 1 := by
  rw [constantRateFactor, sub_self, mul_zero, neg_zero, Real.exp_zero]

/-- The constant-rate factor is positive. -/
lemma constantRateFactor_pos (r t T : ℝ) : 0 < constantRateFactor r t T := Real.exp_pos _

/-- **The rate is the negative log of the factor per unit time**: over a nontrivial interval
`−log (exp(−r (T − t))) / (T − t) = r`. It is the yield of a zero-coupon bond at a flat rate and
the credit spread of a flat hazard. -/
lemma neg_log_constantRateFactor_div {r t T : ℝ} (htT : t < T) :
    -Real.log (constantRateFactor r t T) / (T - t) = r := by
  rw [constantRateFactor, Real.log_exp, neg_neg]
  exact mul_div_cancel_right₀ r (sub_ne_zero.mpr htT.ne')

/-- **Survival from an intensity** `S(t) = exp(−∫₀ᵗ r(u) du)` — the domain-neutral
survival function. The single definition shared by the actuarial survival
(`Mortality.survivalFromForce`) and the credit survival
(`FixedIncome.HazardCurve.hazardSurvival`): one calculus, two domains. -/
noncomputable def survivalFromIntensity (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(cumulativeIntensity r t))

/-- `S(0) = 1`: nothing accrues before time `0`. -/
lemma survivalFromIntensity_zero (r : ℝ → ℝ) : survivalFromIntensity r 0 = 1 := by
  rw [survivalFromIntensity, cumulativeIntensity, integral_same, neg_zero, Real.exp_zero]

/-- **The accumulated exponential at a constant rate**: `∫₀ᵗ e^{−κs} ds = (1 − e^{−κt})/κ` for
`κ ≠ 0`, the discounted-annuity integral of a flat rate. The Vasicek coefficient `B`
(`vasicekBondB`, the integrated diffusion kernel) and the risky annuity at constant intensity
(`riskyAnnuity_eq`, at the rate `r + λ`) are two instances. -/
lemma intervalIntegral_exp_neg_mul {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(κ * s)) = (1 - Real.exp (-(κ * t))) / κ := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) Real.exp (neg_ne_zero.2 hκ)
  simp only [neg_mul, mul_zero, neg_zero, smul_eq_mul, integral_exp, Real.exp_zero] at h
  rw [h, inv_neg]
  ring

/-- **The solution of the linear equation `y' = f - κ y`** with `y 0 = y₀` and `f` continuous, by an
integrating factor: `y t = e^{-κt} (y₀ + ∫₀ᵗ e^{κs} f s ds)`. -/
theorem hasDerivAt_exp_neg_mul_add_integral {f : ℝ → ℝ} (hf : Continuous f) (κ y₀ t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-(κ * t)) * (y₀ + ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * f s))
      (f t - κ * (Real.exp (-(κ * t)) * (y₀ + ∫ s in (0 : ℝ)..t, Real.exp (κ * s) * f s))) t := by
  have hc : Continuous fun s : ℝ ↦ Real.exp (κ * s) * f s := by fun_prop
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(κ * x))) (Real.exp (-(κ * t)) * -κ) t := by
    simpa using ((hasDerivAt_id t).const_mul κ).neg.exp
  refine (h1.mul ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y₀)).congr_deriv ?_
  have h2 : Real.exp (-(κ * t)) * Real.exp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination f t * h2

/-- **A constant intensity has the constant-rate factor as its survival**:
`S(T) = exp(−r T)`. -/
lemma survivalFromIntensity_const (r T : ℝ) :
    survivalFromIntensity (fun _ ↦ r) T = constantRateFactor r 0 T := by
  simp only [survivalFromIntensity, cumulativeIntensity, constantRateFactor,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [mul_comm]

/-- **An intensity is the negative log-derivative of its survival**: for continuous `r`,
`−d/dt log S(t) = r(t)` — the fundamental theorem of calculus for `cumulativeIntensity`
followed by `rate_eq_neg_log_deriv`. -/
theorem hasDerivAt_neg_log_survivalFromIntensity {r : ℝ → ℝ} (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun s ↦ -(Real.log (survivalFromIntensity r s))) (r t) t :=
  rate_eq_neg_log_deriv (H := cumulativeIntensity r)
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 t)
      (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt)

end MathFinLib
