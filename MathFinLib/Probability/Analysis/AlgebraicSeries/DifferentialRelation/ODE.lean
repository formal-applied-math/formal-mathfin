/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.DifferentialRelation.JetTransfer
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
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

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Filter MvPolynomial
open scoped Topology

variable {m d : ℕ} {f : ℝ → ℂ} {Q : ℕ → MvPolynomial (Fin m) ℂ}

/-- Jet polynomial identities extend analytically on the maturity axis. -/
theorem analytic_odeValue (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) (d : ℕ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) :
    AnalyticOnNhd ℝ (odeValue d f Q) (Set.Ioi 0) := by
  intro t ht
  unfold odeValue
  apply Finset.analyticAt_sum
  intro i _
  have hj (j : Fin m) : AnalyticAt ℝ (iteratedDeriv j.val f) t := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf t ht).iterated_deriv j.val
  apply ((Complex.ofRealCLM.analyticAt t).pow i).mul
  simpa only [MvPolynomial.aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial hj (Q i)

/-- Complexification commutes with every iterated derivative of a real function. -/
theorem iteratedDeriv_ofReal (i : ℕ) (v : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv i (fun t => (v t:ℂ)) t = Complex.ofReal (iteratedDeriv i v t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,funext ih]
    by_cases hh : DifferentiableAt ℝ (iteratedDeriv i v) t
    · exact hh.hasDerivAt.ofReal_comp.deriv
    · have hn : ¬DifferentiableAt ℝ (fun t => Complex.ofReal (iteratedDeriv i v t)) t :=
        fun hd => hh ((Complex.differentiable_re _).comp t hd)
      rw [deriv_zero_of_not_differentiableAt hn,deriv_zero_of_not_differentiableAt hh,
        Complex.ofReal_zero]

end MathFinLib.BlackScholes.AmericanPut.Hyper
