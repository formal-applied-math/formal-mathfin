/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler, Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.GordonGrowth
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-!
# Positive martingale cash flows on a countable exit tree

All expectations below are computed on the atoms
of the information partition, by limits of finite sums of real masses.
No assumed moment equations or transversality hypotheses. This does not
invoke Mathlib's general conditional expectation operator.

## Main definitions

* `Path` records when the firm leaves the initial regime and which cash flow it pays
  thereafter. `mass` gives the probability of each path under P or Q.
* `C` is the cash flow, `V` the ex-dividend firm value and `H` their difference, V minus C.
* `E` computes conditional expectations on the observed atoms. `discounted` discounts
  the conditional expectation of the future firm value to the valuation date.

## Main results

* `martingale` and `pricing_both`: the conditional identities on the atoms.
* `first_payment` and `counterexample`: the payment values and the two limits.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Chapter 1 (background for this extension).

## Tags

discounted cash flow, transversality, valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open Filter
open scoped Topology
namespace MathFinLib.DCF.PositiveDCFExample
noncomputable section

/-- Probability under P of a high exit in the next period when the excess value is `h`. -/
noncomputable def p (h : ℝ) : ℝ := 1 / (6 + 8 * h)

theorem weights (h : ℝ) (hh : 0 < h) :
    0 < p h ∧ 0 < 1 / 2 - p h ∧ 1 / 2 + p h + (1 / 2 - p h) = 1 := by
  unfold p
  refine ⟨by positivity, sub_pos.mpr ?_, by ring⟩
  apply (div_lt_iff₀ (by positivity : 0 < 6 + 8 * h)).mpr
  linarith

theorem moments (h : ℝ) (hh : 0 < h) :
    (1 / 2 + p h * (2 + 2 * h) + (1 / 2 - p h) * (1 / 2) = 1) ∧
    (1 / 4 + 1 / 4 * (2 + 2 * h) + 1 / 2 * (1 / 2) = 1 + h / 2) ∧
    (1 / 2 * (4 * h) = 2 * h) ∧ (1 / 4 * (4 * h) = h) := by
  have hd : 6 + 8 * h ≠ 0 := by positivity
  refine ⟨?_, by ring, by ring, by ring⟩
  unfold p
  field_simp [hd]
  ring

theorem limits (c h : ℝ) :
    Tendsto (fun n : ℕ => (c + h * 2 ^ n) / 2 ^ n) atTop (𝓝 h) ∧
    Tendsto (fun n : ℕ => (c + (n : ℝ) * h / 2 + h) / 2 ^ n) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one (1 : ℕ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  constructor
  · have eq : (fun n : ℕ => (c + h * 2 ^ n) / 2 ^ n) =
        fun n : ℕ => c * (1 / 2 : ℝ) ^ n + h := by
      funext n
      rw [div_pow, one_pow]
      field_simp
    rw [eq]
    simpa using (hz.const_mul c).add_const h
  · have eq : (fun n : ℕ => (c + (n : ℝ) * h / 2 + h) / 2 ^ n) =
        fun n : ℕ => (c + h) * (1 / 2 : ℝ) ^ n + h / 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by
      funext n
      rw [div_pow, one_pow]
      field_simp
      ring
    rw [eq]
    simpa using (hz.const_mul (c + h)).add (hn.const_mul (h / 2))

/-- (m,b) means exit at date m+1, with true denoting High. -/
abbrev Path := ℕ × Bool
/-- One-period survival probability under P (`false`) or Q (`true`). -/
def r (q : Bool) : ℝ := if q then 1 / 4 else 1 / 2
/-- Probability of a high exit at `t + 1`, conditional on survival through `t`. -/
def hi (q : Bool) (t : ℕ) : ℝ := if q then 1 / 4 else p (4^t)
/-- Probability of a low exit at `t + 1`, conditional on survival through `t`. -/
def lo (q : Bool) (t : ℕ) : ℝ := if q then 1 / 2 else 1 / 2 - p (4^t)
/-- Probability of an exit path, including survival up to the exit period. -/
def mass (q : Bool) (w : Path) : ℝ :=
  r q ^ w.1 * (if w.2 then hi q w.1 else lo q w.1)

theorem mass_pos (q : Bool) (w : Path) : 0 < mass q w := by
  obtain ⟨m,b⟩ := w
  have hw := weights (4^m) (by positivity)
  have hr : 0 < r q := by cases q <;> norm_num [r]
  unfold mass
  apply mul_pos (pow_pos hr m)
  cases q <;> cases b
  · exact hw.2.1
  · exact hw.1
  · norm_num [lo]
  · norm_num [hi]

/-- On a countable space a set is null iff every singleton in it is null. -/
theorem same_null_sets (s : Set Path) :
    (∀ w ∈ s, mass false w = 0) ↔ (∀ w ∈ s, mass true w = 0) := by
  constructor
  · intro h w hw
    exact ((mass_pos false w).ne' (h w hw)).elim
  · intro h w hw
    exact ((mass_pos true w).ne' (h w hw)).elim

/-- The active atom at t contains all exits with index at least t. -/
def sums (q : Bool) (t : ℕ) (f : Path → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (mass q (t+i,true) * f (t+i,true) +
    mass q (t+i,false) * f (t+i,false))

theorem tail (q : Bool) (t : ℕ) (f : Path → ℝ) (a : ℝ)
    (hf : ∀ w : Path, t ≤ w.1 → f w = a) :
    Tendsto (sums q t f) atTop (𝓝 (r q ^ t * a)) := by
  have he (N : ℕ) : sums q t f N = r q ^ t * a - r q ^ (t+N) * a := by
    induction N with
    | zero => simp [sums]
    | succ N ih =>
      unfold sums at ih ⊢
      rw [Finset.sum_range_succ, ih, hf (t + N,true) (by simp),
        hf (t + N,false) (by simp), ← Nat.add_assoc, pow_succ]
      cases q <;> simp [mass, hi, lo, r] <;> ring
  have hz : Tendsto (fun n : ℕ => r q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by cases q <;> norm_num [r])
      (by cases q <;> norm_num [r])
  rw [show sums q t f = (fun n => r q ^ t * a - r q ^ (t + n) * a) from funext he]
  simp only [pow_add]
  have hc : Tendsto (fun _ : ℕ => r q ^ t * a) atTop (𝓝 (r q ^ t * a)) :=
    tendsto_const_nhds
  simpa using hc.sub ((hz.const_mul (r q ^ t)).mul_const a)

theorem normalized (q : Bool) :
    Tendsto (sums q 0 (fun _ => 1)) atTop (𝓝 1) := by
  simpa using tail q 0 (fun _ => 1) 1 (by intros; rfl)

theorem step (q : Bool) (t : ℕ) (f : Path → ℝ) (a : ℝ)
    (h : Tendsto (sums q (t + 1) f) atTop (𝓝 a)) :
    Tendsto (sums q t f) atTop
      (𝓝 (mass q (t,true) * f (t,true) + mass q (t,false) * f (t,false) + a)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have he (n : ℕ) : sums q t f (n + 1) =
      (mass q (t,true) * f (t,true) + mass q (t,false) * f (t,false)) +
        sums q (t+1) f n := by
    unfold sums
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    exact add_comm _ _
  refine (h.const_add (mass q (t,true) * f (t,true) + mass q (t,false) * f (t,false))).congr ?_
  intro n
  exact (he n).symm

/-- Strictly positive cash flow at date `t`, constant after exit. -/
def C (t : ℕ) (w : Path) : ℝ :=
  if t ≤ w.1 then 1 else if w.2 then 2 + 2 * 4 ^ w.1 else 1 / 2
/-- Excess of firm value over the current cash flow. It vanishes at exit. -/
def H (t : ℕ) (w : Path) : ℝ := if t ≤ w.1 then 4 ^ t else 0
/-- Ex-dividend firm value at date `t`. -/
def V (t : ℕ) (w : Path) : ℝ := C t w + H t w

theorem positive (t : ℕ) (w : Path) : 0 < C t w ∧ 0 < V t w := by
  have hc : 0 < C t w := by unfold C; split_ifs <;> positivity
  have hh : 0 ≤ H t w := by unfold H; split_ifs <;> positivity
  exact ⟨hc, add_pos_of_pos_of_nonneg hc hh⟩

/-- The partition distinguishes exited paths individually, all others form one atom. -/
def observed (t : ℕ) (w : Path) : Option Path := if t ≤ w.1 then none else some w

theorem adapted (t : ℕ) (w v : Path) (h : observed t w = observed t v) :
    C t w = C t v ∧ V t w = V t v := by
  by_cases hw : t ≤ w.1
  · have hv : t ≤ v.1 := by
      by_contra hn
      simp [observed, hw, hn] at h
    simp [C, V, H, hw, hv]
  · have hv : ¬ t ≤ v.1 := by
      intro hv
      simp [observed, hw, hv] at h
    have he : w = v := Option.some.inj (by
      simpa only [observed, ite_eq_right hw, ite_eq_right hv] using h)
    rw [he]
    exact ⟨rfl, rfl⟩

/-- Linear combination of the cash flow and the excess value at date `t`. -/
def payoff (a b : ℝ) (t : ℕ) (w : Path) : ℝ := a * C t w + b * H t w
/-- Coefficient of the current excess value in the expected payoff `n` periods ahead. -/
def coeff (q : Bool) (a b : ℝ) (n : ℕ) : ℝ :=
  if q then a * n / 2 + b else b * 2 ^ n

/-- Conditional numerators calculated directly from the exit masses. -/
theorem active (q : Bool) (a b : ℝ) (t n : ℕ) :
    Tendsto (sums q t (payoff a b (t + n))) atTop
      (𝓝 (r q ^ t * (a + coeff q a b n * 4 ^ t))) := by
  induction n generalizing t with
  | zero =>
    apply tail
    intro w hw
    simp [payoff, C, H, hw, coeff]
  | succ n ih =>
    have h := step q t (payoff a b (t + (n + 1)))
      (r q ^ (t+1) * (a + coeff q a b n * 4 ^ (t+1)))
      (by rw [show t + (n + 1) = t + 1 + n by omega]; exact ih (t + 1))
    have hx (x : Bool) : payoff a b (t + (n + 1)) (t,x) =
        a * (if x then 2 + 2 * 4 ^ t else 1/2) := by
      simp [payoff, C, H, show ¬ t + (n + 1) ≤ t by omega]
    rw [hx true, hx false] at h
    suffices he : r q ^ t * (a + coeff q a b (n + 1) * 4 ^ t) =
        mass q (t,true) * (a * (if true = true then 2 + 2 * 4 ^ t else 1 / 2)) +
        mass q (t,false) * (a * (if false = true then 2 + 2 * 4 ^ t else 1 / 2)) +
        r q ^ (t+1) * (a + coeff q a b n * 4 ^ (t+1)) by
      rw [he]
      exact h
    cases q
    · have hp := (moments (4^t) (by positivity)).1
      simp only [mass, r, hi, lo, coeff, Bool.false_eq_true, ite_false, ite_true,
        pow_succ]
      linear_combination - (1 / 2 : ℝ)^t * a * hp
    · simp [mass, r, hi, lo, coeff, pow_succ]
      ring

/-- On an exited atom the payoff is known. On the active atom divide the
sum by its probability, computed by tail with the constant function one. -/
def E (q : Bool) (t : ℕ) (f : Path → ℝ) (w : Path) : ℝ :=
  if t ≤ w.1 then limUnder atTop (sums q t f) / r q ^ t else f w

theorem expectation (q : Bool) (a b : ℝ) (t n : ℕ) (w : Path) :
    E q t (payoff a b (t+n)) w =
      a * C t w + coeff q a b n * H t w := by
  by_cases hw : t ≤ w.1
  · have hr : r q ^ t ≠ 0 := by apply pow_ne_zero; cases q <;> norm_num [r]
    simp only [E, C, H, hw, ↓reduceIte, (active q a b t n).limUnder_eq]
    field_simp
  · have hn : ¬ t+n ≤ w.1 := by omega
    simp [E, hw, payoff, C, H, hn]

theorem martingale (t : ℕ) (w : Path) :
    E false t (C (t+1)) w = C t w := by
  have he : payoff 1 0 (t+1) = C (t+1) := by funext v; simp [payoff]
  simpa [he, coeff] using expectation false 1 0 t 1 w

theorem pricing_both (q : Bool) (t : ℕ) (w : Path) :
    E q t (fun v => C (t+1) v + V (t+1) v) w = 2 * V t w := by
  have he : payoff 2 1 (t+1) = fun v => C (t+1) v + V (t+1) v := by
    funext v; unfold payoff V; ring
  rw [← he, expectation]
  cases q <;> norm_num [coeff, V] <;> ring

theorem first_payment (w : Path) :
    E false 0 (C 1) w / 2 = 1/2 ∧ E true 0 (C 1) w / 2 = 3/4 := by
  have he : payoff 1 0 (0+1) = C 1 := by funext v; simp [payoff]
  have hp := expectation false 1 0 0 1 w
  have hq := expectation true 1 0 0 1 w
  rw [he] at hp hq
  rw [hp, hq]
  norm_num [coeff,C,H]

/-- Conditional expected firm value `n` periods ahead discounted to `t` at rate one. -/
def discounted (q : Bool) (t : ℕ) (w : Path) (n : ℕ) : ℝ :=
  E q t (V (t + n)) w / discountDenom (fun _ => 1) t (t + n)

/-- At the constant net rate one, the denominator is two to the power n. -/
theorem discounted_eq_pow (q : Bool) (t : ℕ) (w : Path) (n : ℕ) :
    discounted q t w n =
      E q t (V (t+n)) w / 2^n := by
  rw [discounted, discountDenom_const_add]
  norm_num

theorem both_limits (t : ℕ) (w : Path) :
    Tendsto (discounted false t w) atTop (𝓝 (H t w)) ∧
    Tendsto (discounted true t w) atTop (𝓝 0) := by
  have he (n : ℕ) : V (t+n) = payoff 1 1 (t+n) := by
    funext v; simp [V, payoff]
  obtain ⟨hp,hq⟩ := limits (C t w) (H t w)
  constructor
  · refine hp.congr (fun n => ?_)
    rw [discounted_eq_pow, he, expectation]
    simp [coeff, mul_comm]
  · refine hq.congr (fun n => ?_)
    rw [discounted_eq_pow, he, expectation]
    simp [coeff]
    ring

theorem counterexample :
    (∀ t w, Tendsto (discounted true t w) atTop (𝓝 0)) ∧
    (∀ w, ¬ Tendsto (discounted false 0 w) atTop (𝓝 0)) := by
  refine ⟨fun t w => (both_limits t w).2, ?_⟩
  intro w h
  have bad := tendsto_nhds_unique (both_limits 0 w).1 h
  norm_num [H] at bad

end
end MathFinLib.DCF.PositiveDCFExample
