/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.SurvivalModel
public import MathFinLib.Risk.Credit.CreditMetrics

/-!
# The default time of a rating chain as a life table

A rating transition matrix `P` with an absorbing default state `d` gives, for an obligor rated
`i ≠ d`, the probability `(P^k) i d` of default within `k` periods. It is nondecreasing in `k`
(`monotone_pow_apply_absorbing`), so `k ↦ 1 − (P^k) i d` is a life table. The law of that life
table has this function as its survival function at the observed dates: the multi-period default
probabilities of the chain are the distribution function of a default time.

## Main results

* `survivalFunction_lifeTable_rating`: the survival function of the life table of a rating at an
  observed date `m ≤ n` is `1 − (P^m) i d`.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Section 11.1
* [*CreditMetrics Technical Document*][CreditMetrics1997], ch. 6, for the absorbing default state

## Tags

rating migration, default time, survival function, life table, absorbing state, CreditMetrics,
MSC 91G40, MSC 60J10, JEL G32, JEL G33
-/

@[expose] public section

namespace MathFinLib

open Matrix SurvivalModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The default time of a rating chain.** Let `d` be absorbing for the transition matrix `P` and
`i ≠ d`. The life table `l k = 1 − (P^k) i d` has, at every date `m ≤ n`, the survival function
`1 − (P^m) i d`: the probability that the default time of the life table exceeds `m` is the
probability that the chain started at `i` has not defaulted within `m` periods. -/
theorem survivalFunction_lifeTable_rating {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {d : ι}
    (hd : P d d = 1) {i : ι} (hi : i ≠ d) {n m : ℕ} (hm : m ≤ n) :
    survivalFunction (lifeTableMeasure n fun k ↦ 1 - (P ^ k) i d) (lifeTableLifetime n) m
      = 1 - (P ^ m) i d := by
  have h0 : 1 - (P ^ 0) i d = 1 := by rw [pow_zero, Matrix.one_apply_ne hi, sub_zero]
  rw [survivalFunction_lifeTable n (fun k ↦ 1 - (P ^ k) i d) (by rw [h0]; exact one_pos)
    (fun k _ ↦ sub_le_sub_left (monotone_pow_apply_absorbing hP hd i k.le_succ) 1)
    (fun k _ ↦ sub_nonneg.2 (le_one_of_mem_rowStochastic (pow_mem hP k))) hm, h0, div_one]

end MathFinLib
