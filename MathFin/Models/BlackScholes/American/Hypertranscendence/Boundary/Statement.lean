/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Boundary.PhysicalHyper
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Boundary.DividendSolution

/-! # Hypertranscendence of the American put exercise boundary

For strike `K > 0`, interest rate `r > 0`, volatility `σ > 0` and dividend yield `q ≥ 0`, let
`B τ = brownianUsualExerciseBoundary K r q σ τ.toNNReal` be the exercise boundary of the American
put on Wiener space, with `τ` the time to expiry. The value is the supremum of expected discounted
put payoffs over stopping times of the completed, right-continuous Brownian filtration, and the
boundary is the supremum of the spots at which immediate exercise attains the value. Nothing
about the boundary is assumed.

On `(0, ∞)` the boundary lies strictly between `0` and `K`, and both `B` and `log (B / K)` are real
analytic. Neither satisfies an algebraic differential equation: for a nonzero complex polynomial
`P` in time and the derivatives of orders `0` to `n` of the observable, the function
`τ ↦ P (τ, f τ, f' τ, …, f⁽ⁿ⁾ τ)` has finitely many zeros on each compact subset of `(0, ∞)`.
Clearing denominators gives the same obstruction over `ℂ(τ)`. The case `q = 0`, `2 r = σ ^ 2` is
the exercise-boundary assertion of Yan's Conjecture 8.2.

## Main definitions

* `derivativeJet n f t`: the arguments of a polynomial in time and the derivatives of orders `0`
  to `n` of `f`, evaluated at `t` as complex numbers.

## Main results

* `brownianUsualExerciseBoundary_finite_zeros`: for `f` the boundary or its logarithm relative to
  the strike, a nonzero polynomial in time and the derivatives of `f` has finitely many zeros on
  each compact subset of `(0, ∞)`.
* `brownianUsualExerciseBoundary_hypertranscendental`: the boundary lies in `(0, K)`, the boundary
  and its logarithm are analytic on `(0, ∞)`, and both satisfy the finite-zero statement.

## References

* [C. Yan, *The American Put Boundary as a Fixed Point of Inverse First
  Passage*][YanInverseFirstPassage], Conj. 8.2
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
* [H. Hedenmalm, *On the asymptotic free boundary for the American put option
  problem*][Hedenmalm2006]

## Tags

American put, exercise boundary, hypertranscendence, algebraic differential equation, analytic
free boundary, MSC 35R35, MSC 12H05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Set Filter MvPolynomial Stopping Geometry
open scoped Topology

/-- The arguments of a polynomial in time and the derivatives of orders `0` to `n` of `f` at
`t`: the variable `none` is the time `t` and `some i` is the `i`-th derivative of `f` at `t`,
both as complex numbers. -/
noncomputable def derivativeJet (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (index : Option (Fin (n + 1))) : ℂ :=
  Option.elim index (t : ℂ) fun i => ((iteratedDeriv i.val f t : ℝ) : ℂ)

/-- For `f` the exercise boundary or its logarithm relative to the strike, a nonzero complex
polynomial in time and the derivatives of orders `0` to `n` of `f` vanishes at only finitely many
points of each compact subset of `(0, ∞)`. -/
theorem brownianUsualExerciseBoundary_finite_zeros {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) {f : ℝ → ℝ}
    (hf : f = (fun τ : ℝ => brownianUsualExerciseBoundary K r q σ τ.toNNReal) ∨
      f = fun τ : ℝ => Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal / K))
    {n : ℕ} (P : MvPolynomial (Option (Fin (n + 1))) ℂ) (hP : P ≠ 0)
    {S : Set ℝ} (hS : IsCompact S) (hS0 : S ⊆ Ioi 0) :
    {t ∈ S | eval (derivativeJet n f t) P = 0}.Finite := by
  have hv : f = physicalLog K r q σ ∨ f = physicalStock K r q σ := hf.symm
  let Q := optionEquivLeft ℂ (Fin (n + 1)) P
  have hQ : Q ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℂ (Fin (n + 1))).injective).mpr hP
  have hn : ∃ j ≤ Q.natDegree, Q.coeff j ≠ 0 :=
    ⟨_, le_rfl, by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ⟩
  refine (physical_finite_zeros hK hr hq hσ Q.coeff hn hS hS0 f hv).subset ?_
  rintro t ⟨ht, he⟩
  refine ⟨ht, ?_⟩
  unfold derivativeJet at he
  rw [optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at he
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans he

/-- **Hypertranscendence of the American put exercise boundary.** On `(0, ∞)` the boundary lies
strictly between `0` and the strike; the boundary and its logarithm relative to the strike are
real analytic; and for either of them a nonzero complex polynomial in time and finitely many
derivatives vanishes at only finitely many points of each compact subset of `(0, ∞)`. -/
theorem brownianUsualExerciseBoundary_hypertranscendental {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    (∀ τ : ℝ, 0 < τ → 0 < brownianUsualExerciseBoundary K r q σ τ.toNNReal ∧
      brownianUsualExerciseBoundary K r q σ τ.toNNReal < K) ∧
    ∀ f : ℝ → ℝ, (f = (fun τ : ℝ => brownianUsualExerciseBoundary K r q σ τ.toNNReal) ∨
        f = fun τ : ℝ => Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal / K)) →
      AnalyticOnNhd ℝ f (Ioi 0) ∧
      ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n + 1))) ℂ), P ≠ 0 →
        ∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 →
          {t ∈ S | eval (derivativeJet n f t) P = 0}.Finite := by
  refine ⟨fun τ hτ => ?_, fun f hf => ⟨?_, fun _ P hP _ hS hS0 =>
    brownianUsualExerciseBoundary_finite_zeros hK hr hq hσ hf P hP hS hS0⟩⟩
  · constructor
    · rw [physical_normalization hK hr hq hσ hτ]
      exact mul_pos hK (Real.exp_pos _)
    · rw [physical_stock_normalization hK hr hq hσ hτ]
      exact mul_lt_of_lt_one_right hK (canonicalStockBoundary_lt_one
        (Boundary.normalizedRate_pos hr hσ).le (by positivity))
  · obtain ⟨hl, hb⟩ := physical_analytic hK hr hq hσ
    rcases hf with rfl | rfl
    · exact fun t ht => (Complex.reCLM.analyticAt _).comp (hb t ht)
    · exact fun t ht => (Complex.reCLM.analyticAt _).comp (hl t ht)

end MathFin.BlackScholes.AmericanPut.Hyper
