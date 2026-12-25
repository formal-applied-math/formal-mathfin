/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What the log-return of a price with jumps consists of

A price `S` stays positive and may jump, as at a default scare or a takeover bid. A risk report
splits its log-return into three parts: the return of the price itself, `∫ dS / S₋`, a correction
for the continuous variation, `−½ ∫ d[S, S]ᶜ / S₋²`, and, for each jump, the difference between the
logarithmic and the simple return, `log (S_s / S_{s−}) − ΔS_s / S_{s−}`. The sum over the jumps
converges absolutely. This is Itô's formula with jumps for the logarithm.

## Main results

* `log_return`: the three parts, almost surely at all times at once.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

Itô formula, jumps, semimartingale, log-return, variance drag, MSC 60H05, JEL G17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib
open scoped NNReal

namespace MathFinLib.Examples.LogReturnWithJumps

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] {S : ℝ≥0 → Ω → ℝ}
  {I L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-- Let `S` be an adapted càdlàg price with the integral operator `I`, let `L` be an integral
operator of the continuous part of its quadratic variation, and let `S` and its left limits be
positive. Then `log S` is its initial value, plus `∫ dS / S₋`, minus half of `∫ d[S, S]ᶜ / S₋²`,
plus the sum over the jumps of the logarithmic less the simple return. -/
theorem log_return (hI : IsIntegralOperator 𝓕 P S I) (hS : StronglyAdapted 𝓕 S)
    (hSc : ∀ ω, IsCadlag (S · ω))
    (hL : IsIntegralOperator 𝓕 P (covariationContinuousPart I I S S) L)
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < S t ω ∧ 0 < leftProcess S (t, ω)) : ∀ᵐ ω ∂P, ∀ t,
    Summable (fun s : Ioc 0 t ↦ Real.log (S s ω) - Real.log (leftProcess S (s, ω))
        - (leftProcess S (s, ω))⁻¹ * (S s ω - leftProcess S (s, ω))) ∧
      Real.log (S t ω) = Real.log (S 0 ω) + I (fun z ↦ (leftProcess S z)⁻¹) t ω
        + (1 / 2) * L (fun z ↦ -(leftProcess S z ^ 2)⁻¹) t ω
        + ∑' s : Ioc 0 t, (Real.log (S s ω) - Real.log (leftProcess S (s, ω))
          - (leftProcess S (s, ω))⁻¹ * (S s ω - leftProcess S (s, ω))) := by
  have hlog : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun x (hx : 0 < x) ↦ hx.ne'
  have h := ito_formula_cadlag_real hI hS hSc hL isOpen_Ioi hlog hpos
  have e1 : deriv Real.log = fun x : ℝ ↦ x⁻¹ := Real.deriv_log'
  have e2 : deriv (fun x : ℝ ↦ x⁻¹) = fun x ↦ -(x ^ 2)⁻¹ := deriv_inv'
  simp only [e1, e2] at h
  exact h

end MathFinLib.Examples.LogReturnWithJumps
