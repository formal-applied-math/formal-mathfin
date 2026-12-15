/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.JetTransfer
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Analyticity of a polynomial ODE expression

If a function is real analytic on all positive times, so is the expression obtained by
evaluating a polynomial ODE at its jets. This lets an ODE holding on an interval propagate to
all positive times.

## Main results

* `analytic_odeValue`: if `f` is analytic on `(0, ∞)`, so is `odeValue d f Q`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

polynomial differential equation, analytic continuation, asymptotics, hypertranscendence,
MSC 12H05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Filter MvPolynomial
open scoped Topology

variable {m d : ℕ} {f : ℝ → ℂ} {Q : ℕ → MvPolynomial (Fin m) ℂ}

private theorem analytic_jet_eval {x : ℝ} (hf : AnalyticAt ℝ f x)
    (P : MvPolynomial (Fin m) ℂ) :
    AnalyticAt ℝ (fun t => eval (fun i : Fin m => iteratedDeriv i.val f t) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    have hi : AnalyticAt ℝ (iteratedDeriv i.val f) x := by
      rw [iteratedDeriv_eq_iterate]
      exact hf.iterated_deriv i.val
    exact hp.mul hi

/-- Jet polynomial identities extend analytically on the maturity axis. -/
theorem analytic_odeValue (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) (d : ℕ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) :
    AnalyticOnNhd ℝ (odeValue d f Q) (Set.Ioi 0) := by
  intro t ht
  unfold odeValue
  apply Finset.analyticAt_sum
  intro i _
  exact ((Complex.ofRealCLM.analyticAt t).pow i).mul (analytic_jet_eval (hf t ht) (Q i))

end MathFin.BlackScholes.AmericanPut.Hyper
