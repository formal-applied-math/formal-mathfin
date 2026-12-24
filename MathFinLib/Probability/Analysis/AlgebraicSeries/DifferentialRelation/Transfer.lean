/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.FieldEscape
public import MathFinLib.Probability.Analysis.AlgebraicSeries.DifferentialRelation.Multiply
public import MathFinLib.Probability.Analysis.AlgebraicSeries.DifferentialRelation.Translate
public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.StockSeries
public import MathFinLib.Probability.Analysis.AlgebraicSeries.CutRecurrence.Obstruction
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Local hypertranscendence and coefficient fields

A function `f` is locally hypertranscendental when no polynomial differential equation with
polynomial time coefficients, not all zero, holds on an open interval of positive times. A power
series escapes finite fields when its coefficients lie in no field `ℚ(S)` with `S` finite. This
module shows that for a series `a` satisfying the cut recurrence, the formal exponential
`exp a` and the shifted exponential `s (exp a - 1)` with `s ≠ 0` escape finite fields.

## Main definitions

* `LocallyHypertranscendental f`: no such differential equation holds on any `(l, b)` with
  `0 ≤ l < b`.
* `EscapesFiniteFields a`: for every finite `S ⊆ ℂ` some coefficient of `a` is outside `ℚ(S)`.
* `stockGapSeries s a`: the series `s (exp a - 1)`.

## Main results

* `CutRecurrence.stock_escapes`, `CutRecurrence.stock_gap_escapes`: under the cut recurrence,
  `exp a` and, for `s ≠ 0`, `s (exp a - 1)` escape finite fields.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, hypertranscendence, algebraic differential equation,
power series, coefficient field, MSC 35R35, MSC 12H05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter PowerSeries MvPolynomial
open scoped Topology

/-- Time and the first `m` derivatives of a complex-valued function. -/
noncomputable def differentialJet {m : ℕ} (f : ℝ → ℂ) (t : ℝ)
    (index : Option (Fin m)) : ℂ :=
  Option.elim index (t : ℂ) fun i => iteratedDeriv i.val f t

/-- The arguments of a polynomial in time and the derivatives of orders `0` to `n` of `f` at
`t`: the variable `none` is the time `t` and `some i` is the `i`-th derivative of `f` at `t`,
both as complex numbers. -/
noncomputable def derivativeJet (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (index : Option (Fin (n + 1))) : ℂ :=
  Option.elim index (t : ℂ) fun i => ((iteratedDeriv i.val f t : ℝ) : ℂ)

/-- A nonzero polynomial in time and derivatives cannot vanish on a positive-time
open interval. Time is the variable `none`. -/
def LocallyHypertranscendental (f : ℝ → ℂ) : Prop :=
  ∀ {m : ℕ} (P : MvPolynomial (Option (Fin m)) ℂ), P ≠ 0 →
    ∀ {l b : ℝ}, 0 ≤ l → l < b → ¬ ∀ t ∈ Set.Ioo l b, eval (differentialJet f t) P = 0

/-- Evaluate the polynomial by collecting its coefficients in the time variable. -/
theorem eval_differentialJet {m : ℕ} (f : ℝ → ℂ) (t : ℝ)
    (P : MvPolynomial (Option (Fin m)) ℂ) :
    eval (differentialJet f t) P =
      odeValue (optionEquivLeft ℂ (Fin m) P).natDegree f
        (optionEquivLeft ℂ (Fin m) P).coeff t := by
  unfold differentialJet
  rw [optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, odeValue_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- It suffices to rule out vanishing coefficient sums on every positive-time interval. -/
theorem LocallyHypertranscendental.of_coefficients {f : ℝ → ℂ}
    (h : ∀ {m d : ℕ} (Q : ℕ → MvPolynomial (Fin m) ℂ), (∃ j ≤ d, Q j ≠ 0) →
      ∀ {l b : ℝ}, 0 ≤ l → l < b → ¬ ∀ t ∈ Set.Ioo l b, odeValue d f Q t = 0) :
    LocallyHypertranscendental f := by
  intro m P hP l b hl hb hzero
  let Q := optionEquivLeft ℂ (Fin m) P
  have hQ : Q ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℂ (Fin m)).injective).mpr hP
  have hn : ∃ j ≤ Q.natDegree, Q.coeff j ≠ 0 := by
    refine ⟨_, le_rfl, ?_⟩
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  exact h Q.coeff hn hl hb (fun t ht => (eval_differentialJet f t P).symm.trans (hzero t ht))


variable {v γ r : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ} {f : ℝ → ℂ}

theorem CutRecurrence.stock_escapes (h : CutRecurrence v γ u a) :
    EscapesFiniteFields (stockSeries a) := by
  intro S
  by_contra! hs
  obtain ⟨T,hT⟩ := stock_coeff_field h.zero
    (by rw [stockSeries_coeff_zero h.zero]; exact one_ne_zero)
    (stockSeries_derivative h.zero) ⟨S,hs⟩
  obtain ⟨j,hj⟩ := h.escapes T
  exact hj (hT j)

/-- The series `s (exp a - 1)` of the observable `s exp (F) - s`. The constant coefficient must
be removed *before* taking products of jets. -/
noncomputable def stockGapSeries (s : ℂ) (a : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.C s * (stockSeries a - 1)

theorem CutRecurrence.stock_gap_escapes (h : CutRecurrence v γ u a) {s : ℂ} (hs : s ≠ 0) :
    EscapesFiniteFields (stockGapSeries s a) := by
  classical
  intro S
  let K := IntermediateField.adjoin ℚ ((insert s S : Finset ℂ) : Set ℂ)
  have hle : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ K :=
    IntermediateField.adjoin.mono _ _ _ (by
      intro x hx
      exact Finset.mem_insert_of_mem (show x ∈ S from hx))
  have hsk : s ∈ K := IntermediateField.subset_adjoin ℚ _ (Finset.mem_insert_self s S)
  obtain ⟨j,hj⟩ := h.stock_escapes (insert s S)
  refine ⟨j, fun hm => hj ?_⟩
  have he := hle hm
  rw [stockGapSeries, PowerSeries.coeff_C_mul, map_sub] at he
  have hone : coeff j (1 : PowerSeries ℂ) ∈ K := by
    rw [PowerSeries.coeff_one]
    split
    · exact K.one_mem
    · exact K.zero_mem
  simpa only [mul_div_cancel_left₀ _ hs, sub_add_cancel] using
    K.add_mem (K.div_mem he hsk) hone

end MathFinLib.BlackScholes.AmericanPut.Hyper
