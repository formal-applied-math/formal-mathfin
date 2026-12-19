/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.MartingaleCashFlows
public import MathFinLib.Probability.Discrete.FiniteProductPaths
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic

/-!
# Recombining trinomial cash-flow martingale

Problem 1.5 of Kruschwitz and Löffler, *Stochastic Discounted Cash Flow*.
The three independent moves have equal probabilities. Recombination requires
u*d = m², and the martingale condition is u+m+d = 3. For strictly ordered
positive factors the middle factor must lie strictly between zero and one.

The process starts at one, as in the tree of the exercise. The conditional
expectation calculation holds at every date, in particular at date one.
## Main definitions

* `coordinateLaw` and `law` give independent uniform three-state moves.
* `factor` and `cashFlow` define the multiplicative tree; `up` and `down` give
  the factors parameterized by the middle factor.

## Main results

* `cashFlow_martingale` proves the martingale property under the sum restriction.
* `solution` and `solution_exists` characterize the ordered positive recombining factors.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MathFinLib.DCF.TrinomialExample

/-- The three possible moves at each date. -/
abbrev State := Fin 3
/-- Infinite sequences of three-state moves. -/
abbrev Path := ℕ → State

/-- The uniform probability measure on the three moves. -/
noncomputable def coordinateLaw : Measure State :=
  (PMF.ofFintype (fun _ : State => ENNReal.ofReal (1/3 : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
    norm_num [Fin.sum_univ_three])).toMeasure

instance : IsProbabilityMeasure coordinateLaw := by
  unfold coordinateLaw
  infer_instance

private theorem mass (b : State) : coordinateLaw.real {b} = 1/3 := by
  rw [measureReal_def]
  simp [coordinateLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/3)]

/-- The product law of independent uniform three-state moves. -/
noncomputable def law : Measure Path := Measure.infinitePi fun _ : ℕ => coordinateLaw
instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The multiplier attached to the upper, middle, or lower move. -/
def factor (u m d : ℝ) (b : State) : ℝ :=
  if b = 0 then u else if b = 1 then m else d

/-- Cash flows along the tree, starting at one. -/
def cashFlow (u m d : ℝ) : ℕ → Path → ℝ
  | 0, _ => 1
  | n+1, ω => cashFlow u m d n ω * factor u m d (ω n)

theorem adapted (u m d : ℝ) (n : ℕ) : PathAdaptedAt n (cashFlow u m d n) := by
  induction n with
  | zero => intro ω ω' h; rfl
  | succ n ih =>
    intro ω ω' h
    simp only [cashFlow]
    rw [ih ω ω' (fun i hi => h i (by omega)), h n (by omega)]

theorem cashFlow_pos {u m d : ℝ} (hd : 0 < d) (hdm : d < m) (hmu : m < u)
    (n : ℕ) (ω : Path) : 0 < cashFlow u m d n ω := by
  induction n with
  | zero => norm_num [cashFlow]
  | succ n ih =>
    apply mul_pos ih
    unfold factor
    split_ifs <;> linarith

/-- Averaging the possible next moves multiplies the current cash flow by the mean factor. -/
private theorem cashFlow_average (u m d : ℝ) (n : ℕ) (ω : Path) :
    (∑ b : State, coordinateLaw.real {b} * cashFlow u m d (n + 1) (Function.update ω n b))
      = ((u + m + d) / 3) * cashFlow u m d n ω := by
  have hf (b : State) : cashFlow u m d n (Function.update ω n b) = cashFlow u m d n ω :=
    adapted u m d n _ _ (fun i hi => Function.update_of_ne (by omega) _ _)
  simp only [cashFlow, hf, Function.update_self, mass, factor, Fin.sum_univ_three]
  norm_num <;> ring

/-- The expected next cash flow is its current realization times mean growth. -/
theorem conditional_cashFlow (u m d : ℝ) (n : ℕ) :
    law[cashFlow u m d (n+1) | flipFiltration n] =ᵐ[law]
      fun ω => ((u+m+d)/3) * cashFlow u m d n ω :=
  (condExp_infinitePi_flipFiltration_succ coordinateLaw (adapted u m d (n + 1))).trans
    (ae_of_all _ (cashFlow_average u m d n))

/-- The exercise's date-one condition is equivalent to the sum restriction. -/
theorem martingale_step_iff {u m d : ℝ} (hd : 0 < d) (hdm : d < m) (hmu : m < u)
    (n : ℕ) :
    (law[cashFlow u m d (n+1) | flipFiltration n] =ᵐ[law] cashFlow u m d n)
      ↔ u+m+d = 3 := by
  constructor
  · intro h
    have he := (conditional_cashFlow u m d n).symm.trans h
    have he' : ∀ᵐ ω ∂law, ((u+m+d)/3)*cashFlow u m d n ω = cashFlow u m d n ω := he
    have hex := he'.exists
    obtain ⟨ω, hw⟩ := hex
    have hc := cashFlow_pos hd hdm hmu n ω
    have hh : (u+m+d)/3 = 1 := by
      apply mul_right_cancel₀ hc.ne'
      simpa using hw
    linarith
  · intro h
    simpa [h] using conditional_cashFlow u m d n

/-- The entire cash-flow process is a martingale under the sum restriction. -/
theorem cashFlow_martingale (u m d : ℝ) (h : u+m+d = 3) :
    Martingale (cashFlow u m d) flipFiltration law := by
  apply martingale_infinitePi_of_oneStep coordinateLaw (adapted u m d)
  intro n ω
  rw [cashFlow_average, h]
  norm_num

/-- Explicit upper and lower factors. -/
noncomputable def up (m : ℝ) : ℝ := (3-m+Real.sqrt (3*(1-m)*(m+3)))/2
/-- The lower factor in the explicit recombining-tree solution. -/
noncomputable def down (m : ℝ) : ℝ := (3-m-Real.sqrt (3*(1-m)*(m+3)))/2

/-- Necessity of the middle-factor restriction and the formulas in Solution 1.5. -/
theorem solution {u m d : ℝ} (hd : 0 < d) (hdm : d < m) (hmu : m < u)
    (hs : u+m+d = 3) (hr : u*d = m^2) :
    0 < m ∧ m < 1 ∧ u = up m ∧ d = down m := by
  have hm : 0 < m := lt_trans hd hdm
  have hsquare : (u-d)^2 = 3*(1-m)*(m+3) := by
    nlinarith [congrArg (fun x : ℝ => x^2) (show u+d = 3-m by linarith)]
  have hp : 0 < (u-d)^2 := pow_pos (sub_pos.mpr (lt_trans hdm hmu)) 2
  have hm1 : m < 1 := by
    by_contra hn
    have hneg : 3*(1-m)*(m+3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hroot : Real.sqrt (3*(1-m)*(m+3)) = u-d := by
    rw [← hsquare, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  exact ⟨hm, hm1, by unfold up; rw [hroot]; linarith,
    by unfold down; rw [hroot]; linarith⟩

/-- Every middle factor strictly between zero and one yields a valid tree. -/
theorem solution_exists (m : ℝ) (hm : 0 < m) (hm1 : m < 1) :
    0 < down m ∧ down m < m ∧ m < up m ∧
      up m+m+down m = 3 ∧ up m*down m = m^2 := by
  have hrad : 0 ≤ 3*(1-m)*(m+3) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hm1.le)) (by linarith)
  have hs := Real.sq_sqrt hrad
  have hnon := Real.sqrt_nonneg (3*(1-m)*(m+3))
  have hlt : Real.sqrt (3*(1-m)*(m+3)) < 3-m := by
    by_contra hn
    have hprod := mul_nonneg (show 0 ≤ Real.sqrt (3*(1-m)*(m+3))-(3-m) by linarith)
      (show 0 ≤ Real.sqrt (3*(1-m)*(m+3))+(3-m) by linarith)
    nlinarith [mul_pos hm hm]
  have hgt : 3-3*m < Real.sqrt (3*(1-m)*(m+3)) := by
    by_contra hn
    have hprod := mul_nonneg (show 0 ≤ 3-3*m-Real.sqrt (3*(1-m)*(m+3)) by linarith)
      (show 0 ≤ 3-3*m+Real.sqrt (3*(1-m)*(m+3)) by linarith)
    nlinarith [mul_pos hm (sub_pos.mpr hm1)]
  unfold up down
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
  nlinarith [hs]

/-- The explicit positive recombining factors give a cash-flow martingale. -/
theorem recombining_cashFlow_martingale {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    Martingale (cashFlow (up m) m (down m)) flipFiltration law :=
  cashFlow_martingale _ _ _ (solution_exists m hm hm1).2.2.2.1

end MathFinLib.DCF.TrinomialExample
