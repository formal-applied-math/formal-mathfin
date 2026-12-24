/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# One large loss raises the forecast of the next

A desk counts the days on which its loss exceeds a limit. The market is in one of two regimes,
which the desk does not see. A calm day brings a large loss with probability 1/100, a turbulent day
with probability 1/10. The market turns turbulent with probability 1/50 a day and calms down with
probability 1/10. The regime starts in its stationary law, turbulent with probability 1/6. Before
anything is observed, the probability of a large loss on the second day is 1/40.

After a first day with a large loss, the regime is turbulent with probability 2/3, and the
probability of a large loss on the next day is 323/5000, or 6.46%. That is more than twice the
stationary rate of 2.5%, although the law of each day's loss depends on that day's regime alone.

The numbers are illustrative and are not estimated from data. The switching and loss probabilities
are taken as known.

## Main definitions

* `twoPoint`: a law on two points.
* `switch`, `loss`, `prior`: the regime chain, the loss probabilities and the stationary law.

## Main results

* `predict_prior`: the prior is stationary.
* `loss_rate`: with no observation, a large loss on the second day has probability 1/40.
* `turbulent_after_loss`: after a large loss the regime is turbulent with probability 2/3.
* `loss_after_loss`: the probability of a second large loss is 323/5000.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 21 §21.3

## Tags

regime switching, filtering, loss clustering, forecast, worked example, MSC 60J10, MSC 91G70
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib.RegimeFilter
open scoped NNReal ENNReal

namespace MathFinLib.Examples.RegimeAlarm

/-- The law on `Bool` with the masses `a` of `true` and `b` of `false`. -/
noncomputable def twoPoint (a b : ℝ≥0) (h : a + b = 1) : PMF Bool :=
  PMF.ofFintype (fun s ↦ ((if s then a else b : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, ← ENNReal.coe_add]
    exact congrArg _ h)

/-- The law of tomorrow's regime, `true` for turbulent, given today's. -/
noncomputable def switch (s : Bool) : PMF Bool :=
  if s then twoPoint (9 / 10) (1 / 10) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  else twoPoint (1 / 50) (49 / 50) (by rw [← NNReal.coe_inj]; push_cast; norm_num)

/-- The law of a large loss, `true` when it happens, in each regime. -/
noncomputable def loss (s : Bool) : PMF Bool :=
  if s then twoPoint (1 / 10) (9 / 10) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  else twoPoint (1 / 100) (99 / 100) (by rw [← NNReal.coe_inj]; push_cast; norm_num)

/-- The regime is turbulent on the first day with probability 1/6. -/
noncomputable def prior : PMF Bool :=
  twoPoint (1 / 6) (5 / 6) (by rw [← NNReal.coe_inj]; push_cast; norm_num)

private lemma prior_true : prior true = (1 / 6 : ℝ≥0) := rfl

private lemma prior_false : prior false = (5 / 6 : ℝ≥0) := rfl

private lemma switch_true (s : Bool) :
    switch s true = ((if s then 9 / 10 else 1 / 50 : ℝ≥0) : ℝ≥0∞) := by cases s <;> rfl

private lemma switch_false (s : Bool) :
    switch s false = ((if s then 1 / 10 else 49 / 50 : ℝ≥0) : ℝ≥0∞) := by cases s <;> rfl

private lemma loss_true (s : Bool) :
    loss s true = ((if s then 1 / 10 else 1 / 100 : ℝ≥0) : ℝ≥0∞) := by cases s <;> rfl

private lemma loss_false (s : Bool) :
    loss s false = ((if s then 9 / 10 else 99 / 100 : ℝ≥0) : ℝ≥0∞) := by cases s <;> rfl

/-- The prior is the stationary law: the switching probabilities leave it unchanged
(`isStationary_transitionMatrix_iff`). -/
theorem predict_prior : predict switch prior = prior := by
  have hs : switch false true + switch true false = (3 / 25 : ℝ≥0) := by
    rw [switch_true, switch_false, ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast
    norm_num
  have h0 : (3 / 25 : ℝ≥0) ≠ 0 := by positivity
  rw [predict_eq_self_iff (by rw [hs]; exact ENNReal.coe_ne_zero.2 h0), hs, switch_true,
    prior_true, ← ENNReal.coe_div h0, ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  norm_num

private lemma sum_prior_mul_loss : ∑ s, prior s * loss s true = (1 / 40 : ℝ≥0) := by
  rw [Fintype.sum_bool, prior_true, prior_false, loss_true, loss_true, ← ENNReal.coe_mul,
    ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  norm_num

/-- With no observation, a large loss on the second day has probability 1/40. -/
theorem loss_rate : pathLaw prior switch loss {ω | (ω 1).2 = true} = (1 / 40 : ℝ≥0) := by
  have hU : {ω : ℕ → Bool × Bool | (ω 1).2 = true}
      = ⋃ x ∈ (Finset.univ : Finset ((Bool × Bool) × Bool)), stepCylinder x.1 (x.2, true) := by
    ext ω
    simp [mem_stepCylinder, Prod.ext_iff]
  have hd : (↑(Finset.univ : Finset ((Bool × Bool) × Bool)) : Set _).PairwiseDisjoint
      fun x : (Bool × Bool) × Bool ↦ stepCylinder x.1 (x.2, true) := by
    refine fun x _ x' _ hne ↦ Set.disjoint_left.2 fun ω h h' ↦ ?_
    rw [mem_stepCylinder] at h h'
    exact hne (Prod.ext (h.1.symm.trans h'.1) (congrArg Prod.fst (h.2.symm.trans h'.2)))
  have hc (a b : Bool × Bool) : pathLaw prior switch loss (stepCylinder a b)
      = prior a.1 * loss a.1 a.2 * (switch a.1 b.1 * loss b.1 b.2) := by
    obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    rw [pathLaw, stepCylinder, markovPathMeasure_cylinder]
    simp [emissionLaw_apply]
  rw [hU, measure_biUnion_finset hd fun x _ ↦ measurableSet_stepCylinder _ _]
  simp only [hc, Fintype.sum_prod_type, Fintype.sum_bool, prior_true, prior_false, switch_true,
    switch_false, loss_true, loss_false, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  rw [ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  norm_num

private lemma posterior_loss (s : Bool) :
    posterior prior switch loss (fun _ ↦ true) 0 s
      = ((if s then 2 / 3 else 1 / 3 : ℝ≥0) : ℝ≥0∞) := by
  have h0 : (1 / 40 : ℝ≥0) ≠ 0 := by positivity
  rw [posterior, update, sum_prior_mul_loss, loss_true]
  cases s
  all_goals
    simp only [prior_true, prior_false]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_div h0, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast
    norm_num

/-- After a first day with a large loss the regime is turbulent with probability 2/3. -/
theorem turbulent_after_loss :
    (pathLaw prior switch loss)[{ω | (ω 0).1 = true} | observed (fun _ ↦ true) 0]
      = (2 / 3 : ℝ≥0) := by
  rw [← posterior_eq_cond, posterior_loss]
  rfl

/-- **One large loss raises the forecast of the next.** After a first day with a large loss, the
probability of a large loss on the next day is 323/5000. -/
theorem loss_after_loss :
    (pathLaw prior switch loss)[{ω | (ω 1).2 = true} | observed (fun _ ↦ true) 0]
      = (323 / 5000 : ℝ≥0) := by
  have h := cond_next_observation prior switch loss (fun _ ↦ true) 0 true
  rw [zero_add] at h
  rw [h, Fintype.sum_bool]
  simp only [predict, Fintype.sum_bool, posterior_loss, switch_true, switch_false,
    loss_true, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  rw [ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  norm_num

end MathFinLib.Examples.RegimeAlarm
