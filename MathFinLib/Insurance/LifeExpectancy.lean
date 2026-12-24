/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.SurvivalRelations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Expectation of life: complete, curtate and temporary

The expected future lifetime of a life aged `x`, in continuous and discrete time, as integrals and
series of the survival probabilities `tpₓ` of `Insurance/SurvivalModel.lean`. The classical
statements follow the AFP entry *Actuarial Mathematics* of Yosuke Ito (theory `Survival_Model`:
`life_expect`, `curt_life_expect`, `temp_life_expect`, `temp_curt_life_expect`); the proofs are
written here from the mathematics. The expectations are taken under the law of a life aged `x`,
the conditional measure `P[|alive x]`.

* The **complete expectation of life** `e̊ₓ = E[T(x)]` is `∫₀^∞ tpₓ dt`
  (`completeExpectation_eq_integral_survive`): the layer-cake formula of the future lifetime, whose
  tail `P(T(x) > t ∣ X > x)` is `tpₓ` by definition.
* The **temporary complete expectation** `e̊_{x:n} = E[min(T(x), n)]` is `∫₀ⁿ tpₓ dt`
  (`temporaryCompleteExpectation_eq`), for a life that can reach age `x`.
* The **temporary curtate expectation** `e_{x:n} = E[min(K(x), n)]` is `∑_{k=1}^{n} kpₓ`
  (`temporaryCurtateExpectation_eq`), and the **curtate expectation** `eₓ = E[K(x)]` is
  `∑_{k≥1} kpₓ` (`hasSum_survive_curtateExpectation`), the series being its limit. The two curtate
  statements are for a lifetime without atoms, as in `Insurance/SurvivalRelations.lean`.

The complete and curtate expectations are Bochner integrals, so the statements assume the
integrability of `T(x)` (resp. `K(x)`), that is, a finite expectation of life; the temporary
expectations are expectations of bounded variables and need no integrability.

## Main definitions

* `completeExpectation`: `e̊ₓ = E[T(x) ∣ X > x]`.
* `curtateExpectation`: `eₓ = E[K(x) ∣ X > x]`.
* `temporaryCompleteExpectation`: `e̊_{x:n} = E[min(T(x), n) ∣ X > x]`.
* `temporaryCurtateExpectation`: `e_{x:n} = E[min(K(x), n) ∣ X > x]`.

## Main results

* `completeExpectation_eq_integral_survive`: `e̊ₓ = ∫₀^∞ tpₓ dt`.
* `temporaryCompleteExpectation_eq`: `e̊_{x:n} = ∫₀ⁿ tpₓ dt`.
* `temporaryCurtateExpectation_eq`: `e_{x:n} = ∑_{k=1}^{n} kpₓ`.
* `hasSum_survive_curtateExpectation`: `eₓ = ∑_{k≥1} kpₓ`.

## References

* [Y. Ito, *AFP Actuarial Mathematics*][ItoAFPActuarial], theory `Survival_Model`
* [D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life
  Contingent Risks*][DicksonHardyWaters2013], §§2.4–2.5

## Tags

expectation of life, curtate expectation, temporary expectation, layer-cake formula,
life-contingent, MSC 91G05, MSC 62P05, JEL G22
-/

@[expose] public section

namespace MathFinLib.SurvivalModel

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The **complete expectation of life** `e̊ₓ = E[T(x)]`: the expected future lifetime of a life
aged `x`, under the conditional law `P[|alive x]`. AFP: `life_expect`. -/
noncomputable def completeExpectation (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, futureLifetime X x ω ∂(P[|alive X x])

/-- The **curtate expectation of life** `eₓ = E[K(x)]`: the expected number of whole years lived by
a life aged `x`. AFP: `curt_life_expect`. -/
noncomputable def curtateExpectation (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (curtateLifetime X x ω : ℝ) ∂(P[|alive X x])

/-- The **temporary complete expectation of life** `e̊_{x:n} = E[min(T(x), n)]`: the expected
number of years lived in the next `n` by a life aged `x`. AFP: `temp_life_expect`. -/
noncomputable def temporaryCompleteExpectation (P : Measure Ω) (X : Ω → ℝ) (x n : ℝ) : ℝ :=
  ∫ ω, min (futureLifetime X x ω) n ∂(P[|alive X x])

/-- The **temporary curtate expectation of life** `e_{x:n} = E[min(K(x), n)]`: the expected number
of whole years lived in the next `n` by a life aged `x`. AFP: `temp_curt_life_expect`. -/
noncomputable def temporaryCurtateExpectation (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, ((min (curtateLifetime X x ω) n : ℕ) : ℝ) ∂(P[|alive X x])

omit [MeasurableSpace Ω] in
/-- The event that the future lifetime exceeds `t` is the event that the life reaches age
`x + t`. -/
lemma setOf_lt_futureLifetime (X : Ω → ℝ) (x t : ℝ) :
    {ω | t < futureLifetime X x ω} = alive X (x + t) := by
  ext ω
  simp only [Set.mem_setOf_eq, futureLifetime, alive]
  constructor <;> intro h <;> linarith

/-- **The complete expectation of life is the integral of the survival function**:
`e̊ₓ = ∫₀^∞ tpₓ dt`, for a life with a finite expected future lifetime. -/
theorem completeExpectation_eq_integral_survive (hX : Measurable X) {x : ℝ}
    (hint : Integrable (futureLifetime X x) (P[|alive X x])) :
    completeExpectation P X x = ∫ t in Set.Ioi 0, survive P X t x := by
  have hnn : 0 ≤ᵐ[P[|alive X x]] futureLifetime X x := by
    filter_upwards [ae_cond_mem (measurableSet_alive hX x)] with ω hω
    exact (sub_pos.2 (show x < X ω from hω)).le
  rw [completeExpectation, hint.integral_eq_integral_meas_lt hnn]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  show (P[|alive X x]).real {a | t < futureLifetime X x a} = _
  rw [setOf_lt_futureLifetime]
  rfl

/-- **The temporary complete expectation of life is the integral of the survival function over
`[0, n]`**: `e̊_{x:n} = ∫₀ⁿ tpₓ dt`, for a life that can reach age `x` and `n ≥ 0`. -/
theorem temporaryCompleteExpectation_eq [IsProbabilityMeasure P] (hX : Measurable X) {x : ℝ}
    (hx : P (alive X x) ≠ 0) {n : ℝ} (hn : 0 ≤ n) :
    temporaryCompleteExpectation P X x n = ∫ t in (0 : ℝ)..n, survive P X t x := by
  have : IsProbabilityMeasure (P[|alive X x]) := cond_isProbabilityMeasure hx
  have hmeas : Measurable fun ω ↦ min (futureLifetime X x ω) n :=
    (hX.sub_const x).min measurable_const
  have hnn : 0 ≤ᵐ[P[|alive X x]] fun ω ↦ min (futureLifetime X x ω) n := by
    filter_upwards [ae_cond_mem (measurableSet_alive hX x)] with ω hω
    exact le_min (sub_pos.2 (show x < X ω from hω)).le hn
  have hint : Integrable (fun ω ↦ min (futureLifetime X x ω) n) (P[|alive X x]) := by
    refine Integrable.mono' (integrable_const n) hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_cond_mem (measurableSet_alive hX x)] with ω hω
    have h0 : 0 ≤ min (futureLifetime X x ω) n :=
      le_min (sub_pos.2 (show x < X ω from hω)).le hn
    show ‖min (futureLifetime X x ω) n‖ ≤ n
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact min_le_right _ _
  have hzero : ∀ t ∈ Set.Ioi (0 : ℝ) \ Set.Ioc 0 n,
      (P[|alive X x]).real {a | t < min (futureLifetime X x a) n} = 0 := by
    intro t ht
    have htn : n < t := by
      by_contra h
      exact ht.2 ⟨ht.1, not_lt.1 h⟩
    have hS : {a | t < min (futureLifetime X x a) n} = ∅ := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (min_le_right _ _).trans htn.le
    rw [hS, measureReal_empty]
  have hEq : Set.EqOn (fun t ↦ (P[|alive X x]).real {a | t < min (futureLifetime X x a) n})
      (fun t ↦ survive P X t x) (Set.Ioo 0 n) := by
    intro t ht
    have hS : {a | t < min (futureLifetime X x a) n} = {a | t < futureLifetime X x a} := by
      ext a
      simp only [Set.mem_setOf_eq, lt_min_iff, and_iff_left ht.2]
    show (P[|alive X x]).real {a | t < min (futureLifetime X x a) n} = _
    rw [hS, setOf_lt_futureLifetime]
    rfl
  calc temporaryCompleteExpectation P X x n
      = ∫ t in Set.Ioi 0, (P[|alive X x]).real {a | t < min (futureLifetime X x a) n} :=
        hint.integral_eq_integral_meas_lt hnn
    _ = ∫ t in Set.Ioc 0 n, (P[|alive X x]).real {a | t < min (futureLifetime X x a) n} :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Set.Ioc_subset_Ioi_self hzero
    _ = ∫ t in Set.Ioo 0 n, (P[|alive X x]).real {a | t < min (futureLifetime X x a) n} :=
        integral_Ioc_eq_integral_Ioo
    _ = ∫ t in Set.Ioo 0 n, survive P X t x := setIntegral_congr_fun measurableSet_Ioo hEq
    _ = ∫ t in Set.Ioc 0 n, survive P X t x := integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ t in (0 : ℝ)..n, survive P X t x := (intervalIntegral.integral_of_le hn).symm

/-- A natural number truncated at `n` is the number of the first `n` thresholds `k + 1` that it
reaches. -/
lemma natCast_min_eq_sum (m n : ℕ) :
    ((min m n : ℕ) : ℝ) = ∑ k ∈ Finset.range n, if k + 1 ≤ m then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : n + 1 ≤ m
    · rw [if_pos h, min_eq_right h, min_eq_right (Nat.le_of_succ_le h), Nat.cast_succ]
    · rw [if_neg h, min_eq_left (by omega : m ≤ n + 1), min_eq_left (by omega : m ≤ n), add_zero]

/-- **The temporary curtate expectation of life is the sum of the first `n` survival
probabilities**: `e_{x:n} = ∑_{k=1}^{n} kpₓ`, for a lifetime without atoms and a life that can
reach age `x`. -/
theorem temporaryCurtateExpectation_eq [IsProbabilityMeasure P] (hX : Measurable X)
    (hna : ∀ a, P {ω | X ω = a} = 0) {x : ℝ} (hx : P (alive X x) ≠ 0) (n : ℕ) :
    temporaryCurtateExpectation P X x n = ∑ k ∈ Finset.range n, survive P X (k + 1 : ℕ) x := by
  have : IsProbabilityMeasure (P[|alive X x]) := cond_isProbabilityMeasure hx
  have hK := measurable_curtateLifetime hX x
  have hset (k : ℕ) : MeasurableSet {ω | k + 1 ≤ curtateLifetime X x ω} :=
    measurableSet_le measurable_const hK
  have hpt (ω : Ω) : ((min (curtateLifetime X x ω) n : ℕ) : ℝ)
      = ∑ k ∈ Finset.range n,
          {ω | k + 1 ≤ curtateLifetime X x ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [natCast_min_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Set.indicator_apply]
  calc temporaryCurtateExpectation P X x n
      = ∫ ω, ∑ k ∈ Finset.range n,
          {ω | k + 1 ≤ curtateLifetime X x ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P[|alive X x]) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∑ k ∈ Finset.range n, ∫ ω,
          {ω | k + 1 ≤ curtateLifetime X x ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P[|alive X x]) :=
        integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hset k)
    _ = ∑ k ∈ Finset.range n, (P[|alive X x]).real {ω | k + 1 ≤ curtateLifetime X x ω} :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [integral_indicator_const _ (hset k), smul_eq_mul, mul_one]
    _ = ∑ k ∈ Finset.range n, survive P X (k + 1 : ℕ) x :=
        Finset.sum_congr rfl fun k _ ↦ cond_curtate_ge hX hna x (k + 1)

/-- **The curtate expectation of life is the sum of the survival probabilities**:
`eₓ = ∑_{k≥1} kpₓ`, for a lifetime without atoms and a life that can reach age `x` with a finite
expected curtate lifetime. The series converges, to the curtate expectation, because its partial
sums are the temporary expectations `e_{x:n}`, which increase to `E[K(x)]`. -/
theorem hasSum_survive_curtateExpectation [IsProbabilityMeasure P] (hX : Measurable X)
    (hna : ∀ a, P {ω | X ω = a} = 0) {x : ℝ} (hx : P (alive X x) ≠ 0)
    (hint : Integrable (fun ω ↦ (curtateLifetime X x ω : ℝ)) (P[|alive X x])) :
    HasSum (fun k : ℕ ↦ survive P X (k + 1 : ℕ) x) (curtateExpectation P X x) := by
  have hK := measurable_curtateLifetime hX x
  have hnn (k : ℕ) : 0 ≤ survive P X (k + 1 : ℕ) x := ENNReal.toReal_nonneg
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn,
    Filter.tendsto_congr fun n ↦ (temporaryCurtateExpectation_eq hX hna hx n).symm]
  show Filter.Tendsto
    (fun n : ℕ ↦ ∫ ω, ((min (curtateLifetime X x ω) n : ℕ) : ℝ) ∂(P[|alive X x]))
    Filter.atTop (nhds (∫ ω, (curtateLifetime X x ω : ℝ) ∂(P[|alive X x])))
  refine tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) ω ↦ ((min (curtateLifetime X x ω) n : ℕ) : ℝ))
    (f := fun ω ↦ (curtateLifetime X x ω : ℝ)) (fun ω ↦ (curtateLifetime X x ω : ℝ))
    (fun n ↦ ((measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp
      (hK.min (measurable_const (a := n)))).aestronglyMeasurable) hint
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const
      (i₀ := curtateLifetime X x ω) fun n hn ↦ ?_)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_left _ _
  · rw [min_eq_left hn]

end MathFinLib.SurvivalModel
