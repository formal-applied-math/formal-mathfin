/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.DifferentialRelation.ODE
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# A reduction independent of jet decay

Multiplying a polynomial ODE by the dependent variable, placed in a fresh jet slot, makes its
highest nonzero time coefficient a nonconstant polynomial. This works even if the original
equation involves only time, and it needs no decay of the jets.

## Main results

* `ode_multiply_tail`: if some `Q j` with `j ≤ d` is nonzero and `odeValue d f Q` vanishes
  eventually, there are `e` and `P` in `m + 1` jet variables with `P e` nonconstant and
  `odeValue e f P` vanishing eventually.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

polynomial differential equation, analytic continuation, reduction, hypertranscendence,
MSC 12H05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter MvPolynomial
open scoped Topology

variable {f : ℝ → ℂ} {m d : ℕ} {Q : ℕ → MvPolynomial (Fin m) ℂ}

theorem ode_multiply_tail (hne : ∃ j ≤ d, Q j ≠ 0)
    (hz : ∀ᶠ t in atTop, odeValue d f Q t = 0) :
    ∃ e : ℕ, ∃ P : ℕ → MvPolynomial (Fin (m+1)) ℂ,
      (P e).totalDegree ≠ 0 ∧ ∀ᶠ t in atTop, odeValue e f P t = 0 := by
  classical
  obtain ⟨j,hj,hQ⟩ := hne
  let e := Nat.findGreatest (fun i => Q i ≠ 0) d
  have htop : Q e ≠ 0 := Nat.findGreatest_spec (P := fun i => Q i ≠ 0) hj hQ
  have htrunc : odeValue e f Q = odeValue d f Q := by
    unfold odeValue
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.findGreatest_le d)))
    intro i hi hi'
    have hi₁ : e < i := by simp only [Finset.mem_range] at *; omega
    have hi₂ : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hz' := not_not.mp (Nat.findGreatest_is_greatest (P := fun i => Q i ≠ 0) hi₁ hi₂)
    funext t
    simp [jetTerm,hz']
  let P : ℕ → MvPolynomial (Fin (m+1)) ℂ :=
    fun i => X 0 * rename Fin.castSucc (Q i)
  refine ⟨e,P,?_,?_⟩
  · have hi : rename Fin.castSucc (Q e) ≠ 0 := by
      exact (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective m))).mpr htop
    unfold P
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) hi,totalDegree_X]
    omega
  filter_upwards [hz] with t ht
  have hval : odeValue e f P t = f t * odeValue e f Q t := by
    rw [odeValue_apply,odeValue_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P,map_mul,eval_X,eval_rename,Function.comp_def,Fin.val_castSucc,Fin.val_zero,
      iteratedDeriv_zero]
    ring
  rw [hval,htrunc,ht,mul_zero]

end MathFinLib.BlackScholes.AmericanPut.Hyper
