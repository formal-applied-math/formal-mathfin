/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.DifferentialRelation.JetTransfer
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Translation from the gap to the logarithmic boundary

Adding a constant `c` to `f` changes only the order-zero jet. The corresponding substitution
`X₀ ↦ X₀ + c` on jet polynomials has an inverse, and evaluating a translated polynomial at the
jets of `f` gives the original polynomial evaluated at the jets of `f + c`.

## Main definitions

* `jetTranslate c`: the algebra map substituting `X₀ + c` for `X₀` and fixing the other jets.

## Main results

* `jetTranslate_inverse`, `jetTranslate_ne_zero`: `jetTranslate (-c)` inverts `jetTranslate c`,
  which therefore maps nonzero polynomials to nonzero polynomials.
* `eval_jetTranslate`: evaluating `jetTranslate c P` at the jets of `f` evaluates `P` at the
  jets of `f + c`.
* `odeValue_translate`: the translated equation for `f` equals the original one for `f + c`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

algebraic differential equation, jets, translation, polynomial substitution,
MSC 12H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open MvPolynomial

variable {m d : ℕ} {f : ℝ → ℂ} {Q : ℕ → MvPolynomial (Fin m) ℂ}
variable {a b : ℝ} {c : ℂ}

/-- Substitute X₀+c at the zeroth jet, fixing the positive-order jets. -/
noncomputable def jetTranslate (c : ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval fun i : Fin m => if i.val = 0 then X i + C c else X i

theorem jetTranslate_inverse (c : ℂ) (P : MvPolynomial (Fin m) ℂ) :
    jetTranslate (-c) (jetTranslate c P) = P := by
  unfold jetTranslate
  rw [comp_aeval_apply]
  refine Eq.trans ?_ (aeval_X_left_apply P)
  congr 2
  funext i
  by_cases h : i.val = 0
  · simp only [h, ↓reduceIte, map_add, aeval_X, aeval_C]
    change X i + C (-c) + C c = (X i : MvPolynomial (Fin m) ℂ)
    rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
  · simp only [h, ↓reduceIte, aeval_X]

theorem jetTranslate_ne_zero (c : ℂ) {P : MvPolynomial (Fin m) ℂ} (h : P ≠ 0) :
    jetTranslate c P ≠ 0 := by
  intro he
  apply h
  rw [← jetTranslate_inverse c P, he, map_zero]

theorem eval_jetTranslate (c : ℂ) (f : ℝ → ℂ) (P : MvPolynomial (Fin m) ℂ) (t : ℝ) :
    eval (fun i : Fin m => iteratedDeriv i.val f t) (jetTranslate c P) =
      eval (fun i : Fin m => iteratedDeriv i.val (fun x => f x + c) t) P := by
  rw [← aeval_eq_eval, ← aeval_eq_eval, jetTranslate, comp_aeval_apply]
  congr 2
  funext i
  by_cases h : i.val = 0
  · simp only [h, ↓reduceIte, map_add, aeval_X, aeval_C, iteratedDeriv_zero]
    rfl
  · simp only [h, ↓reduceIte, aeval_X]
    rw [show (fun x => f x + c) = (fun x => c + f x) from funext fun x => add_comm _ _,
      iteratedDeriv_const_add (Nat.pos_of_ne_zero h)]

theorem odeValue_translate (d : ℕ) (c : ℂ) (f : ℝ → ℂ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (t : ℝ) :
    odeValue d f (fun l => jetTranslate c (Q l)) t =
      odeValue d (fun x => f x + c) Q t := by
  simp only [odeValue_apply, eval_jetTranslate]

end MathFinLib.BlackScholes.AmericanPut.Hyper
