/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.SurvivalModel
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Survival relations and the curtate future lifetime

The algebra of the survival probabilities `tpₓ`, `tqₓ` of `Insurance/SurvivalModel.lean`, and the
curtate future lifetime `K(x) = ⌊T(x)⌋`, on the age-at-death random variable `X` of a probability
space `(Ω, P)`. The statements are the classical ones, for which the AFP entry *Actuarial
Mathematics* by Yosuke Ito (theory `Survival_Model`: `survive`, `die`, `die_defer`,
`curt_life_expect`) is a source; the proofs are written here from the mathematics.

A life aged `x` is conditioned on `alive x = {X > x}`; where that event is null there is nothing to
condition on, and the statements which need a probability measure assume `P (alive X x) ≠ 0`.

* **Survival composes.** `(s+t)pₓ = ₛpₓ · tp_{x+s}` (`survive_add_eq_mul`): the multiplicative
  law, with no hypothesis beyond measurability, since both sides vanish when `S_X(x+s) = 0`.
* **Complementary events.** `tqₓ = P(X ≤ x+t ∣ X > x)` (`die_eq_real_cond`), so
  `tpₓ + tqₓ = 1` (`survive_add_die`) is the complement of one conditional probability.
* **Deferred mortality.** `f|t qₓ = P(x+f < X ≤ x+f+t ∣ X > x)` (`dieDeferred`) is
  `fpₓ · t q_{x+f}` (`dieDeferred_eq_mul`) and `(f+t)qₓ − f qₓ` (`dieDeferred_eq_die_sub`).
  The one-year abbreviations are `pₓ = survive P X 1 x` and `qₓ = die P X 1 x`.
* **Curtate future lifetime.** `K(x) = ⌊T(x)⌋` (`curtateLifetime`) has, for a lifetime without
  atoms, the tail `P(K(x) ≥ k ∣ X > x) = kpₓ` (`cond_curtate_ge`) and the mass function
  `P(K(x) = k ∣ X > x) = k|qₓ = kpₓ · q_{x+k}` (`cond_curtate_eq`, `cond_curtate_eq_mul`), which
  sums to `1` (`hasSum_cond_curtate`). The no-atom hypothesis `P(X = a) = 0` is the textbook
  continuous lifetime: with an atom at `x + k` the event `K(x) ≥ k` is `X ≥ x + k`, whose
  probability is no longer the survival function.

## Main definitions

* `dieDeferred`: the deferred mortality probability `f|t qₓ = P(f < T(x) ≤ f + t)`.
* `curtateLifetime`: the curtate future lifetime `K(x) = ⌊T(x)⌋₊`.

## Main results

* `survive_add_eq_mul`: `(s+t)pₓ = ₛpₓ · tp_{x+s}`.
* `die_eq_real_cond`: `tqₓ` is the conditional probability of dying within `t` years.
* `dieDeferred_eq_mul`, `dieDeferred_eq_die_sub`: `f|t qₓ = fpₓ · t q_{x+f} = (f+t)qₓ − f qₓ`.
* `cond_curtate_ge`: `P(K(x) ≥ k) = kpₓ`.
* `cond_curtate_eq_mul`: `P(K(x) = k) = kpₓ · q_{x+k}`.
* `hasSum_cond_curtate`: `∑ₖ P(K(x) = k) = 1`.

## References

* [Y. Ito, *AFP Actuarial Mathematics*][ItoAFPActuarial], theory `Survival_Model`
* [D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life
  Contingent Risks*][DicksonHardyWaters2013], §§2.2–2.5

## Tags

survival probability, deferred mortality, curtate future lifetime, multiplicative law,
life-contingent, MSC 91G05, MSC 62P05, JEL G22
-/

@[expose] public section

namespace MathFinLib.SurvivalModel

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-! ### The multiplicative law and the death probabilities -/

/-- **Survival composes**: `(s+t)pₓ = ₛpₓ · tp_{x+s}` for `s, t ≥ 0`. Both sides are the survival
ratio `S_X(x+s+t) / S_X(x)` (`survive_eq_survivalFunction_div`), and both are `0` when
`S_X(x+s) = 0`. -/
lemma survive_add_eq_mul [IsProbabilityMeasure P] (hX : Measurable X) (x : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survive P X (s + t) x = survive P X s x * survive P X t (x + s) := by
  rw [survive_eq_survivalFunction_div hX x (add_nonneg hs ht),
    survive_eq_survivalFunction_div hX x hs, survive_eq_survivalFunction_div hX (x + s) ht,
    ← add_assoc]
  by_cases h : survivalFunction P X (x + s) = 0
  · have h2 : survivalFunction P X (x + s + t) = 0 :=
      le_antisymm ((survivalFunction_antitone (P := P) (X := X)
        (le_add_of_nonneg_right ht)).trans_eq h) (survivalFunction_nonneg _)
    simp [h, h2]
  · rw [div_mul_div_comm, mul_comm (survivalFunction P X (x + s)), mul_div_mul_right _ _ h]

/-- The one-step case of the multiplicative law at an integer number of years:
`(m+1)p_y = pᵧ · mp_{y+1}`. -/
lemma survive_natCast_succ [IsProbabilityMeasure P] (hX : Measurable X) (y : ℝ) (m : ℕ) :
    survive P X ((m + 1 : ℕ) : ℝ) y = survive P X 1 y * survive P X m (y + 1) := by
  rw [show ((m + 1 : ℕ) : ℝ) = 1 + m by push_cast; ring]
  exact survive_add_eq_mul hX y zero_le_one m.cast_nonneg

/-- **`tqₓ` is a conditional probability**: for a life that can reach age `x`,
`tqₓ = P(X ≤ x + t ∣ X > x)`, the complement of `tpₓ` under the conditional law. -/
lemma die_eq_real_cond [IsProbabilityMeasure P] (hX : Measurable X) {x : ℝ}
    (hx : P (alive X x) ≠ 0) (t : ℝ) :
    die P X t x = (P[|alive X x]).real {ω | X ω ≤ x + t} := by
  have : IsProbabilityMeasure (P[|alive X x]) := cond_isProbabilityMeasure hx
  have h : alive X (x + t) = {ω | X ω ≤ x + t}ᶜ := by
    ext ω
    simp [alive]
  rw [die, survive, h, ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_le hX measurable_const)]
  ring

/-! ### Deferred mortality -/

/-- **Deferred mortality** `f|t qₓ = P(x + f < X ≤ x + f + t ∣ X > x)`: the probability that a
life aged `x` survives `f` years and then dies within the next `t`. AFP: `die_defer`. -/
noncomputable def dieDeferred (P : Measure Ω) (X : Ω → ℝ) (f t x : ℝ) : ℝ :=
  ((P[|alive X x]) {ω | x + f < X ω ∧ X ω ≤ x + f + t}).toReal

/-- The deferred mortality probability is the difference of survival ratios,
`f|t qₓ = (S_X(x+f) − S_X(x+f+t)) / S_X(x)`, for `f, t ≥ 0`. -/
lemma dieDeferred_eq_div [IsProbabilityMeasure P] (hX : Measurable X) (x : ℝ) {f t : ℝ}
    (hf : 0 ≤ f) (ht : 0 ≤ t) :
    dieDeferred P X f t x = (survivalFunction P X (x + f) - survivalFunction P X (x + f + t))
      / survivalFunction P X x := by
  have hset : {ω | x + f < X ω ∧ X ω ≤ x + f + t} = alive X (x + f) \ alive X (x + f + t) := by
    ext ω
    simp [alive, not_lt]
  have hsub : alive X (x + f + t) ⊆ alive X (x + f) :=
    alive_subset_alive (le_add_of_nonneg_right ht)
  have hsub' : alive X (x + f) ⊆ alive X x := alive_subset_alive (le_add_of_nonneg_right hf)
  have hsd : alive X (x + f) \ alive X (x + f + t) ⊆ alive X x := fun ω h ↦ hsub' h.1
  rw [dieDeferred, hset, cond_apply (measurableSet_alive hX x),
    Set.inter_eq_self_of_subset_right hsd,
    measure_sdiff hsub (measurableSet_alive hX _).nullMeasurableSet (measure_ne_top P _),
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top P _)]
  simp only [survivalFunction]
  ring

/-- **Deferred mortality is a difference of death probabilities**:
`f|t qₓ = (f+t)qₓ − f qₓ`, for `f, t ≥ 0`. -/
lemma dieDeferred_eq_die_sub [IsProbabilityMeasure P] (hX : Measurable X) (x : ℝ) {f t : ℝ}
    (hf : 0 ≤ f) (ht : 0 ≤ t) :
    dieDeferred P X f t x = die P X (f + t) x - die P X f x := by
  rw [dieDeferred_eq_div hX x hf ht, die, die,
    survive_eq_survivalFunction_div hX x (add_nonneg hf ht),
    survive_eq_survivalFunction_div hX x hf, ← add_assoc]
  ring

/-- **Deferred mortality factors**: `f|t qₓ = fpₓ · t q_{x+f}` for `f, t ≥ 0`: survive `f` years,
then die within `t` more from age `x + f`. -/
lemma dieDeferred_eq_mul [IsProbabilityMeasure P] (hX : Measurable X) (x : ℝ) {f t : ℝ}
    (hf : 0 ≤ f) (ht : 0 ≤ t) :
    dieDeferred P X f t x = survive P X f x * die P X t (x + f) := by
  rw [dieDeferred_eq_div hX x hf ht, die, survive_eq_survivalFunction_div hX x hf,
    survive_eq_survivalFunction_div hX (x + f) ht]
  by_cases h : survivalFunction P X (x + f) = 0
  · have h2 : survivalFunction P X (x + f + t) = 0 :=
      le_antisymm ((survivalFunction_antitone (P := P) (X := X)
        (le_add_of_nonneg_right ht)).trans_eq h) (survivalFunction_nonneg _)
    simp [h, h2]
  · rw [sub_div, mul_sub, mul_one, div_mul_div_comm, mul_comm (survivalFunction P X x),
      mul_div_mul_left _ _ h]

/-! ### The curtate future lifetime -/

/-- The **curtate future lifetime** `K(x) = ⌊T(x)⌋₊`: the number of whole years a life aged `x`
completes. AFP: the floor of `futr_life` underlying `curt_life_expect`. -/
noncomputable def curtateLifetime (X : Ω → ℝ) (x : ℝ) (ω : Ω) : ℕ :=
  ⌊futureLifetime X x ω⌋₊

lemma measurable_curtateLifetime (hX : Measurable X) (x : ℝ) :
    Measurable (curtateLifetime X x) :=
  Nat.measurable_floor.comp (hX.sub_const x)

/-- Under the law of a life aged `x`, and for a lifetime without atoms, `K(x) ≥ k` is the event
`X > x + k` almost surely. -/
lemma ae_curtate_ge_iff (hX : Measurable X) (hna : ∀ a, P {ω | X ω = a} = 0) (x : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂(P[|alive X x]), (k ≤ curtateLifetime X x ω ↔ x + k < X ω) := by
  have hne : ∀ᵐ ω ∂P, X ω ≠ x + k := by
    rw [ae_iff]
    simpa using hna (x + k)
  filter_upwards [ae_cond_mem (measurableSet_alive hX x),
    Filter.Eventually.filter_mono (cond_absolutelyContinuous (μ := P) (s := alive X x)).ae_le hne]
    with ω hω hω'
  have hω0 : 0 ≤ X ω - x := (sub_pos.2 (show x < X ω from hω)).le
  simp only [curtateLifetime, futureLifetime]
  rw [Nat.le_floor_iff hω0]
  constructor
  · intro h
    exact lt_of_le_of_ne (by linarith) fun e ↦ hω' e.symm
  · intro h
    linarith

/-- **The tail of the curtate future lifetime**: `P(K(x) ≥ k ∣ X > x) = kpₓ`, for a lifetime
without atoms. -/
theorem cond_curtate_ge (hX : Measurable X) (hna : ∀ a, P {ω | X ω = a} = 0) (x : ℝ) (k : ℕ) :
    (P[|alive X x]).real {ω | k ≤ curtateLifetime X x ω} = survive P X k x := by
  have h : {ω | k ≤ curtateLifetime X x ω} =ᵐ[P[|alive X x]] alive X (x + k) :=
    Filter.eventuallyEqSet_iff.2 (ae_curtate_ge_iff hX hna x k)
  rw [survive, measureReal_def]
  exact congrArg ENNReal.toReal (measure_congr h)

/-- **The mass function of the curtate future lifetime** as a deferred mortality probability:
`P(K(x) = k ∣ X > x) = k|qₓ`, for a lifetime without atoms and a life that can reach age `x`. -/
theorem cond_curtate_eq [IsProbabilityMeasure P] (hX : Measurable X)
    (hna : ∀ a, P {ω | X ω = a} = 0) {x : ℝ} (hx : P (alive X x) ≠ 0) (k : ℕ) :
    (P[|alive X x]).real {ω | curtateLifetime X x ω = k} = dieDeferred P X k 1 x := by
  have : IsProbabilityMeasure (P[|alive X x]) := cond_isProbabilityMeasure hx
  have hK := measurable_curtateLifetime hX x
  have hset : {ω | curtateLifetime X x ω = k}
      = {ω | k ≤ curtateLifetime X x ω} \ {ω | k + 1 ≤ curtateLifetime X x ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_sdiff, not_le]
    omega
  have hsub : {ω | k + 1 ≤ curtateLifetime X x ω} ⊆ {ω | k ≤ curtateLifetime X x ω} :=
    fun ω h ↦ (Nat.le_succ k).trans h
  rw [hset, measureReal_sdiff hsub (measurableSet_le measurable_const hK),
    cond_curtate_ge hX hna x k, cond_curtate_ge hX hna x (k + 1),
    dieDeferred_eq_die_sub hX x k.cast_nonneg zero_le_one, die, die]
  push_cast
  ring

/-- **The mass function of the curtate future lifetime**: `P(K(x) = k ∣ X > x) = kpₓ · q_{x+k}`,
the probability of surviving `k` years and dying in the next one. -/
theorem cond_curtate_eq_mul [IsProbabilityMeasure P] (hX : Measurable X)
    (hna : ∀ a, P {ω | X ω = a} = 0) {x : ℝ} (hx : P (alive X x) ≠ 0) (k : ℕ) :
    (P[|alive X x]).real {ω | curtateLifetime X x ω = k}
      = survive P X k x * die P X 1 (x + k) := by
  rw [cond_curtate_eq hX hna hx, dieDeferred_eq_mul hX x k.cast_nonneg zero_le_one]

/-- **The curtate future lifetime has a mass function summing to one**: `∑ₖ P(K(x) = k ∣ X > x) = 1`
for a life that can reach age `x`. -/
theorem hasSum_cond_curtate [IsProbabilityMeasure P] (hX : Measurable X) {x : ℝ}
    (hx : P (alive X x) ≠ 0) :
    HasSum (fun k : ℕ ↦ (P[|alive X x]).real {ω | curtateLifetime X x ω = k}) 1 := by
  have : IsProbabilityMeasure (P[|alive X x]) := cond_isProbabilityMeasure hx
  have hK := measurable_curtateLifetime hX x
  have hmeas (k : ℕ) : MeasurableSet {ω | curtateLifetime X x ω = k} :=
    hK (measurableSet_singleton k)
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ {ω | curtateLifetime X x ω = k}) :=
    fun i j hij ↦ Set.disjoint_left.2
      fun ω (hi : curtateLifetime X x ω = i) (hj : curtateLifetime X x ω = j) ↦
        hij (hi.symm.trans hj)
  have htsum : ∑' k : ℕ, (P[|alive X x]) {ω | curtateLifetime X x ω = k} = 1 := by
    rw [← measure_iUnion hdisj hmeas,
      show (⋃ k : ℕ, {ω | curtateLifetime X x ω = k}) = Set.univ from
        Set.iUnion_eq_univ_iff.2 fun ω ↦ ⟨_, rfl⟩]
    exact measure_univ
  have hne : ∑' k : ℕ, (P[|alive X x]) {ω | curtateLifetime X x ω = k} ≠ ⊤ := by
    rw [htsum]
    exact ENNReal.one_ne_top
  have hs := ENNReal.summable_toReal hne
  have h1 : ∑' k : ℕ, ((P[|alive X x]) {ω | curtateLifetime X x ω = k}).toReal = 1 := by
    have := ENNReal.tsum_toReal_eq
      (f := fun k : ℕ ↦ (P[|alive X x]) {ω | curtateLifetime X x ω = k})
      fun _ ↦ measure_ne_top _ _
    simp only [htsum, ENNReal.toReal_one] at this
    exact this.symm
  have h := hs.hasSum
  rw [h1] at h
  exact h

/-- **The mass function of the curtate lifetime, as survival and death probabilities, sums to
one**: `∑ₖ kpₓ · q_{x+k} = 1`, for a lifetime without atoms and a life that can reach age `x`. -/
theorem hasSum_survive_mul_die [IsProbabilityMeasure P] (hX : Measurable X)
    (hna : ∀ a, P {ω | X ω = a} = 0) {x : ℝ} (hx : P (alive X x) ≠ 0) :
    HasSum (fun k : ℕ ↦ survive P X k x * die P X 1 (x + k)) 1 := by
  simpa only [cond_curtate_eq_mul hX hna hx] using hasSum_cond_curtate hX hx

end MathFinLib.SurvivalModel
