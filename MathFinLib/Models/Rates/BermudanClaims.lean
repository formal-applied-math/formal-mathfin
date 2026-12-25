/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.CMSContract
public import MathFinLib.Models.BlackScholes.American.Stopping.Grid.SampledRules

/-!
# Bermudan swaptions and callable bonds: contracts exercised along a schedule

An instrument exercised at one of finitely many dates `e 0 < ⋯ < e m` is a family of contracts
`c k`, what the holder receives on exercising at `e k` (`Contract`, with no choice node: the choice
is the optimal stopping problem, not part of the payoff language). Its discounted reward is
`exerciseReward`, the present value `(c k).pathPV` at the date `e k`. The value
`bermudanValue` is the stopping value of that reward over the stopping rules that stop only on the
schedule, and it is the expectation at `0` of the Snell envelope of the reward sampled along the
filtration `𝓕 (e k)` (`bermudanValue_eq_integral_snellEnvelope`, from the sampled-rule equivalence
of `Stopping/Grid/SampledRules.lean`). It is attained by the first contact (`exists_rule_eq`), it is
at least the value of every European exercise (`value_le_bermudanValue`), and no rule earns more
(`integral_le_bermudanValue`).

The party that **chooses to minimise**, the issuer of a callable bond, faces the same problem for
the negated claims: `callableValue` is `-bermudanValue` of `(-1) • c k`, the infimum of expected
cost, attained at the first contact of the Snell envelope of the negated reward and at most the
cost of every fixed exercise date.

* **Bermudan payer swaption.** Exercising at `T k` gives the payer swaption on the co-terminal
  swap with fixed dates `T (k + 1), …, T n` (`bermudanSwaptionExercise`, the contract
  `payerSwaption` of `Models/Rates/CMSContract.lean`), and `bermudanSwaption` is its value. Its
  value is at least that of each European exercise, which is the annuity-measure integral
  `value_payerSwaption` when the shifted data form a `SwapModel`.
* **Callable bond.** Calling at `t k` costs the issuer the coupons `cpn 0, …, cpn k` and the call
  price `call k` at `t k` (`callableBondCost`; `call m` is the redemption at maturity), and
  `callableBond` is the value of the issuer's cost. The cost of calling at `t k` is priced off
  the zero curve (`value_callableBondCost`). The decomposition "callable bond = straight bond less
  a Bermudan call" is the usual reading; it is not proved here.

## What is not here

The reward and the exercise dates are given; no short-rate lattice or term-structure model is
asserted (adaptedness and integrability of the exercise values are hypotheses, discharged here for
a deflator adapted to the filtration). The Snell envelope is the one of `Probability/Discrete`; a
Hull-White or Ho-Lee tree would supply the filtration. A swaption whose underlying swap starts after
the exercise date (a forward-start Bermudan) and a call price that depends on the path are not
covered.

## Main definitions

* `exerciseReward`, `sampledReward`: the discounted reward of an exercise schedule, and its trace
  on the exercise indices.
* `bermudanValue`: the value over the rules valued in the schedule.
* `callableValue`: the infimum of expected cost, as the negative of `bermudanValue` of the negated
  claims.
* `bermudanSwaptionExercise`, `bermudanSwaption`, `callableBondCost`, `callableBond`.

## Main results

* `bermudanValue_eq_integral_snellEnvelope`, `exists_rule_eq`, `integral_le_bermudanValue`,
  `value_le_bermudanValue`: the value of an exercise claim is the expected Snell envelope, attained,
  and at least every European value.
* `callableValue_eq_neg_integral_snellEnvelope`, `exists_rule_eq_callableValue`,
  `callableValue_le_integral`, `callableValue_le_value`: the same for the minimiser.
* `bermudanSwaption_eq_integral_snellEnvelope`, `value_payerSwaption_le_bermudanSwaption`.
* `callableBond_eq_neg_integral_snellEnvelope`, `exists_rule_eq_callableBond`,
  `callableBond_le_straight`.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  sections 1.4 and 6.12
* [D. Lamberton and B. Lapeyre, *Introduction to Stochastic Calculus Applied to
  Finance*][LambertonLapeyre2008], §2.2
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

Bermudan swaption, callable bond, optimal exercise, Snell envelope, exercise schedule,
interest rate options, MSC 91G30, MSC 60G40, JEL G13
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MathFinLib.Contracts

variable {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-! ### The discounted reward of an exercise schedule -/

/-- The **discounted reward** of an exercise schedule: at the exercise date `e k` it is the
present value of the contract `c k` along the outcome, `(c k).pathPV` under the deflator `D` and
the model `X`; at any other date it is `0`. -/
noncomputable def exerciseReward (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (e : Fin (m + 1) → ℝ≥0) (c : Fin (m + 1) → Contract ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, if e k = t then (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω) else 0

/-- The reward of an exercise schedule on the exercise indices `0, …, m` (constant at the last one
after it): exercising at index `n` earns `c n`. -/
noncomputable def sampledReward (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ)
    (c : Fin (m + 1) → Contract ι) (n : ℕ) (ω : Ω) : ℝ :=
  (c (Fin.clamp n m)).pathPV (fun s ↦ D s ω) (scenarioAt X ω)

variable {D : ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ} {e : Fin (m + 1) → ℝ≥0}
  {c : Fin (m + 1) → Contract ι}

omit [MeasurableSpace Ω] in
theorem exerciseReward_apply (he : Function.Injective e) (k : Fin (m + 1)) (ω : Ω) :
    exerciseReward D X e c (e k) ω = (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω) := by
  simp [exerciseReward, he.eq_iff]

omit [MeasurableSpace Ω] in
theorem exerciseReward_sampleTimes (he : Function.Injective e) (n : ℕ) (ω : Ω) :
    exerciseReward D X e c (sampleTimes e n) ω = sampledReward D X c n ω :=
  exerciseReward_apply he _ ω

omit [MeasurableSpace Ω] in
theorem exerciseReward_neg (t : ℝ≥0) (ω : Ω) :
    exerciseReward D X e (fun k ↦ (c k).scale (-1)) t ω = -exerciseReward D X e c t ω := by
  simp only [exerciseReward, Contract.pathPV_scale, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

omit [MeasurableSpace Ω] in
theorem sampledReward_neg (n : ℕ) (ω : Ω) :
    sampledReward D X (fun k ↦ (c k).scale (-1)) n ω = -sampledReward D X c n ω := by
  simp [sampledReward, Contract.pathPV_scale]

/-! ### The value of an exercise claim -/

variable {Q : Measure Ω} {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- The **value of a claim exercised along a schedule**: the stopping value of the discounted
reward over the stopping rules that stop only on the schedule `e`. -/
noncomputable def bermudanValue (Q : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (e : Fin (m + 1) → ℝ≥0)
    (c : Fin (m + 1) → Contract ι) : ℝ :=
  stoppingValue Q 𝓕 (exerciseReward D X e c) (e (Fin.last m))
    (StoppingRule.valuedIn 𝓕 (e (Fin.last m)) (range e))

section Value

variable [IsProbabilityMeasure Q]

theorem adapted_sampledReward (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) :
    Adapted (ContinuousMarket.sampledFiltration 𝓕 (monotone_sampleTimes he.monotone))
      fun n ω ↦ exerciseReward D X e c (sampleTimes e n) ω := fun n ↦ by
  have h : (fun ω ↦ exerciseReward D X e c (sampleTimes e n) ω)
      = fun ω ↦ (c (Fin.clamp n m)).pathPV (fun s ↦ D s ω) (scenarioAt X ω) :=
    funext fun ω ↦ exerciseReward_apply he.injective _ ω
  beta_reduce
  rw [h]
  exact hmeas _

omit [IsProbabilityMeasure Q] in
theorem integrable_sampledReward (he : StrictMono e)
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q) (n : ℕ) :
    Integrable (fun ω ↦ exerciseReward D X e c (sampleTimes e n) ω) Q := by
  have h : (fun ω ↦ exerciseReward D X e c (sampleTimes e n) ω)
      = fun ω ↦ (c (Fin.clamp n m)).pathPV (fun s ↦ D s ω) (scenarioAt X ω) :=
    funext fun ω ↦ exerciseReward_apply he.injective _ ω
  rw [h]
  exact hint _

/-- **The value of a claim exercised along a schedule is the expected Snell envelope.** For a
strictly increasing schedule `e`, a contract family `c` whose present values are
`𝓕 (e k)`-measurable and integrable, the stopping value over the rules that stop only on the
schedule is the expectation at `0` of the Snell envelope of the discounted reward, sampled along
the filtration `k ↦ 𝓕 (e k)` (horizon `m`, every date exercisable). -/
theorem bermudanValue_eq_integral_snellEnvelope (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q) :
    bermudanValue Q 𝓕 D X e c
      = ∫ ω, snellEnvelope Q (ContinuousMarket.sampledFiltration 𝓕
          (monotone_sampleTimes he.monotone)) univ (sampledReward D X c) m 0 ω ∂Q := by
  have h := stoppingValue_valuedIn_range_eq_integral_snellEnvelope
    (Q := Q) (Z := exerciseReward D X e c) he rfl (adapted_sampledReward he hmeas)
    (integrable_sampledReward he hint)
  rw [show (fun n ω ↦ exerciseReward D X e c (sampleTimes e n) ω) = sampledReward D X c from
    funext₂ fun n ω ↦ exerciseReward_sampleTimes he.injective n ω] at h
  exact h

/-- **The value of an exercise claim is attained**: some rule that stops only on the schedule, the
first contact of the Snell envelope read back in continuous time, has expected discounted reward
`bermudanValue`. -/
theorem exists_rule_eq (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q) :
    ∃ θ ∈ StoppingRule.valuedIn 𝓕 (e (Fin.last m)) (range e),
      ∫ ω, exerciseReward D X e c (θ.time ω) ω ∂Q = bermudanValue Q 𝓕 D X e c :=
  exists_mem_valuedIn_range_integral_eq_stoppingValue
    (Q := Q) (Z := exerciseReward D X e c) he rfl (adapted_sampledReward he hmeas)
    (integrable_sampledReward he hint)

/-- **No rule on the schedule earns more than the value**: the expected discounted reward of every
stopping rule valued in the schedule is at most `bermudanValue`. -/
theorem integral_le_bermudanValue (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q)
    {θ : StoppingRule 𝓕 (e (Fin.last m))}
    (hθ : θ ∈ StoppingRule.valuedIn 𝓕 (e (Fin.last m)) (range e)) :
    ∫ ω, exerciseReward D X e c (θ.time ω) ω ∂Q ≤ bermudanValue Q 𝓕 D X e c := by
  have ha := adapted_sampledReward he hmeas
  have hi := integrable_sampledReward he hint
  refine integral_le_stoppingValue (C := ∫ ω, snellEnvelope Q (ContinuousMarket.sampledFiltration 𝓕
    (monotone_sampleTimes he.monotone)) univ (fun n ω ↦ exerciseReward D X e c (sampleTimes e n) ω)
      m 0 ω ∂Q) (fun η hη ↦ ?_) hθ
  set η' := (sampledRuleEquiv 𝓕 he rfl).symm ⟨η, hη⟩
  have h := congrArg (fun θ' : StoppingRule 𝓕 (e (Fin.last m)) ↦
    ∫ ω, exerciseReward D X e c (θ'.time ω) ω ∂Q)
    (congrArg Subtype.val
      ((sampledRuleEquiv 𝓕 he rfl).apply_symm_apply ⟨η, hη⟩))
  rw [← h]
  exact expected_discrete_payoff_le_snellEnvelope ha hi η'.stopping η'.le_horizon
    fun _ ↦ .inl (Set.mem_univ _)

/-- **The value of exercising at a fixed date is at most the value of the claim**: each European
exercise `c k`, valued as a contract (`Contract.value`), is dominated by the Bermudan value. -/
theorem value_le_bermudanValue (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q)
    (k : Fin (m + 1)) : (c k).value Q D X ≤ bermudanValue Q 𝓕 D X e c := by
  have h := integral_le_bermudanValue he hmeas hint
    (θ := StoppingRule.constant 𝓕 (e (Fin.last m)) (e k) (he.monotone (Fin.le_last k)))
    fun _ ↦ ⟨k, rfl⟩
  simpa only [StoppingRule.constant, exerciseReward_apply he.injective,
    Contract.value_eq_integral] using h

/-! ### The party that chooses to minimise -/

end Value

/-- The **value to the party that chooses the exercise date to minimise its cost**, as the
negative of the value of the negated claims: the infimum over the rules on the schedule of the
expected discounted cost, that is `-sup E[-cost]` (`callableValue_le_integral`,
`exists_rule_eq_callableValue`). -/
noncomputable def callableValue (Q : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (e : Fin (m + 1) → ℝ≥0)
    (c : Fin (m + 1) → Contract ι) : ℝ :=
  -bermudanValue Q 𝓕 D X e fun k ↦ (c k).scale (-1)

section Callable

variable [IsProbabilityMeasure Q]

theorem measurable_neg_pathPV
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (k : Fin (m + 1)) :
    Measurable[𝓕 (e k)] fun ω ↦
      ((c k).scale (-1)).pathPV (fun s ↦ D s ω) (scenarioAt X ω) := by
  simp only [Contract.pathPV_scale]
  exact (hmeas k).const_mul _

omit [IsProbabilityMeasure Q] in
theorem integrable_neg_pathPV
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q)
    (k : Fin (m + 1)) :
    Integrable (fun ω ↦ ((c k).scale (-1)).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q := by
  simp only [Contract.pathPV_scale]
  exact (hint k).const_mul _

/-- **The minimiser's value is the negative expected Snell envelope of the negated reward**:
`callableValue = -𝔼[U₀]`, where `U` is the Snell envelope of `-sampledReward`. -/
theorem callableValue_eq_neg_integral_snellEnvelope (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q) :
    callableValue Q 𝓕 D X e c
      = -∫ ω, snellEnvelope Q (ContinuousMarket.sampledFiltration 𝓕
          (monotone_sampleTimes he.monotone)) univ (fun n ω ↦ -sampledReward D X c n ω) m 0 ω
          ∂Q := by
  rw [callableValue, bermudanValue_eq_integral_snellEnvelope he (measurable_neg_pathPV hmeas)
    (integrable_neg_pathPV hint),
    show sampledReward D X (fun k ↦ (c k).scale (-1)) = fun n ω ↦ -sampledReward D X c n ω from
      funext₂ fun n ω ↦ sampledReward_neg n ω]

/-- **The minimiser's value is attained**: some rule on the schedule has expected discounted cost
`callableValue`. -/
theorem exists_rule_eq_callableValue (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q) :
    ∃ θ ∈ StoppingRule.valuedIn 𝓕 (e (Fin.last m)) (range e),
      ∫ ω, exerciseReward D X e c (θ.time ω) ω ∂Q = callableValue Q 𝓕 D X e c := by
  obtain ⟨θ, hθ, h⟩ := exists_rule_eq he (measurable_neg_pathPV hmeas) (integrable_neg_pathPV hint)
  refine ⟨θ, hθ, ?_⟩
  simp only [exerciseReward_neg, integral_neg] at h
  rw [callableValue, ← h, neg_neg]

/-- **No rule on the schedule costs less than `callableValue`.** -/
theorem callableValue_le_integral (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q)
    {θ : StoppingRule 𝓕 (e (Fin.last m))}
    (hθ : θ ∈ StoppingRule.valuedIn 𝓕 (e (Fin.last m)) (range e)) :
    callableValue Q 𝓕 D X e c ≤ ∫ ω, exerciseReward D X e c (θ.time ω) ω ∂Q := by
  have h := integral_le_bermudanValue he (measurable_neg_pathPV hmeas)
    (integrable_neg_pathPV hint) hθ
  simp only [exerciseReward_neg, integral_neg] at h
  rw [callableValue]
  linarith

/-- **Calling at a fixed date costs at least `callableValue`**: the value of the cost contract
`c k` is at least the value of the callable claim. -/
theorem callableValue_le_value (he : StrictMono e)
    (hmeas : ∀ k, Measurable[𝓕 (e k)] fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω))
    (hint : ∀ k, Integrable (fun ω ↦ (c k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q)
    (k : Fin (m + 1)) : callableValue Q 𝓕 D X e c ≤ (c k).value Q D X := by
  have h := value_le_bermudanValue he (measurable_neg_pathPV hmeas) (integrable_neg_pathPV hint) k
  rw [Contract.value_scale] at h
  rw [callableValue]
  linarith

end Callable

/-! ### The Bermudan payer swaption -/

/-- The payoff contract of a **Bermudan payer swaption** exercised at index `k`: the payer
swaption (`payerSwaption`) at `T k` on the co-terminal swap with fixed dates `T (k + 1), …, T n`,
fixed rate `K` and accrual `δ`, where `b j` carries the bond maturing at `T j`. -/
noncomputable def bermudanSwaptionExercise (b : ℕ → ι) (T : ℕ → ℝ≥0) (n : ℕ) (δ K : ℝ) (k : ℕ) :
    Contract ι :=
  payerSwaption (fun j ↦ b (k + j)) (T k) (n - k) δ K

/-- The value of a **Bermudan payer swaption** with exercise dates `T 0 < ⋯ < T m`. -/
noncomputable def bermudanSwaption (Q : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (b : ℕ → ι) (T : ℕ → ℝ≥0) (n m : ℕ) (δ K : ℝ) : ℝ :=
  bermudanValue Q 𝓕 D X (fun k : Fin (m + 1) ↦ T k)
    fun k ↦ bermudanSwaptionExercise b T n δ K k

theorem obsList_obsSum (b : ℕ → ι) (t : ℝ≥0) (n : ℕ) :
    ∀ p ∈ (Payoff.obsSum b t n).obsList, p.2 = t := by
  induction n with
  | zero => simp [Payoff.obsSum, Payoff.obsList]
  | succ k ih =>
    intro p hp
    simp only [Payoff.obsSum, Payoff.obsList, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact ih p hp
    · rfl

theorem obsList_payerSwaption (b : ℕ → ι) (T₀ : ℝ≥0) (n : ℕ) (δ K : ℝ) :
    ∀ p ∈ (payerSwaption b T₀ n δ K).obsList, p.2 = T₀ := by
  intro p hp
  simp only [payerSwaption, Contract.obsList, Payoff.obsList, List.nil_append, List.append_nil,
    List.mem_append, List.mem_singleton] at hp
  rcases hp with rfl | hp
  · rfl
  · exact obsList_obsSum b T₀ n p hp

theorem measurable_pathPV_payerSwaption {u : ℝ≥0} (b : ℕ → ι) (n : ℕ) (δ K : ℝ)
    (hD : ∀ t, Measurable[𝓕 t] (D t)) (hX : ∀ i t, Measurable[𝓕 t] (X i t)) :
    Measurable[𝓕 u] fun ω ↦
      (payerSwaption b u n δ K).pathPV (fun s ↦ D s ω) (scenarioAt X ω) :=
  Contract.measurable_pathPV_of_le (c := payerSwaption b u n δ K) trivial hD hX
    (fun p hp ↦ (obsList_payerSwaption b u n δ K p hp).le)
    (fun t ht ↦ by simp [payerSwaption, Contract.dates] at ht; exact ht.le)

section Swaption

variable [IsProbabilityMeasure Q] {b : ℕ → ι} {T : ℕ → ℝ≥0} {n : ℕ} {δ K : ℝ}

/-- **The Bermudan payer swaption is the expected Snell envelope of its discounted exercise
values.** For a strictly increasing exercise schedule `T 0 < ⋯ < T m`, a deflator and bond prices
adapted to `𝓕`, and integrable deflated swaption payoffs, the value over the exercise rules is the
expectation at `0` of the Snell envelope, under the pricing measure `Q` and the filtration sampled
at the exercise dates, of the discounted payer-swaption payoffs. -/
theorem bermudanSwaption_eq_integral_snellEnvelope (hT : StrictMono fun k : Fin (m + 1) ↦ T k)
    (hD : ∀ t, Measurable[𝓕 t] (D t)) (hX : ∀ i t, Measurable[𝓕 t] (X i t))
    (hint : ∀ k : Fin (m + 1), Integrable (fun ω ↦
      (bermudanSwaptionExercise b T n δ K k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q) :
    bermudanSwaption Q 𝓕 D X b T n m δ K
      = ∫ ω, snellEnvelope Q (ContinuousMarket.sampledFiltration 𝓕
          (monotone_sampleTimes hT.monotone)) univ
          (sampledReward D X fun k : Fin (m + 1) ↦ bermudanSwaptionExercise b T n δ K k) m 0 ω
          ∂Q :=
  bermudanValue_eq_integral_snellEnvelope hT
    (fun k ↦ measurable_pathPV_payerSwaption _ _ _ _ hD hX) hint

/-- **A Bermudan payer swaption is worth at least each of its European exercises**: the European
payer swaption exercisable at `T k` alone (`Contract.value`) is at most the Bermudan value. -/
theorem value_payerSwaption_le_bermudanSwaption (hT : StrictMono fun k : Fin (m + 1) ↦ T k)
    (hD : ∀ t, Measurable[𝓕 t] (D t)) (hX : ∀ i t, Measurable[𝓕 t] (X i t))
    (hint : ∀ k : Fin (m + 1), Integrable (fun ω ↦
      (bermudanSwaptionExercise b T n δ K k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q)
    (k : Fin (m + 1)) :
    (payerSwaption (fun j ↦ b (k + j)) (T k) (n - k) δ K).value Q D X
      ≤ bermudanSwaption Q 𝓕 D X b T n m δ K :=
  value_le_bermudanValue hT (fun k ↦ measurable_pathPV_payerSwaption _ _ _ _ hD hX) hint k

/-- **A Bermudan payer swaption is worth at least its annuity-measure European values.** If the
swap on the dates `T (k + 1), …, T n` is a `SwapModel`, exercising at `T k` alone is worth
`A(0) 𝔼^A[(S − K)⁺]`, and that is at most the Bermudan value. -/
theorem annuity_call_le_bermudanSwaption (hT : StrictMono fun k : Fin (m + 1) ↦ T k)
    (hD : ∀ t, Measurable[𝓕 t] (D t)) (hX : ∀ i t, Measurable[𝓕 t] (X i t))
    (hint : ∀ k : Fin (m + 1), Integrable (fun ω ↦
      (bermudanSwaptionExercise b T n δ K k).pathPV (fun s ↦ D s ω) (scenarioAt X ω)) Q)
    (k : Fin (m + 1)) {σ : ι}
    (h : SwapModel Q 𝓕 D X σ (fun j ↦ b (k + j)) (fun j ↦ T (k + j)) (n - k) δ) :
    annuity δ (fun i ↦ zeroCurve Q D (T (k + i))) (Finset.Icc 1 (n - k))
        * ∫ ω, max (X σ (T k) ω - K) 0
          ∂(swapAnnuityMeasure Q D X (fun j ↦ b (k + j)) (fun j ↦ T (k + j)) (n - k) δ)
      ≤ bermudanSwaption Q 𝓕 D X b T n m δ K :=
  (value_payerSwaption h K).symm.le.trans
    (value_payerSwaption_le_bermudanSwaption hT hD hX hint k)

end Swaption

/-! ### The callable bond -/

/-- The **issuer's cost of calling a bond at index `k`**: the coupons `cpn 0, …, cpn k` paid at
`t 0, …, t k` and the call price `call k` paid at `t k`. The last call price `call m` is the
redemption at maturity, so exercising at `m` is holding the bond to maturity. -/
noncomputable def callableBondCost (t : ℕ → ℝ≥0) (cpn call : ℕ → ℝ) (k : ℕ) : Contract ι :=
  (fixedFlows t cpn (k + 1)).both (.pay (t k) (.const (call k)))

/-- The value of the **issuer's cost of a callable bond**: the infimum over the call rules valued
in the dates `t 0 < ⋯ < t m` of the expected discounted cost. The holder's callable bond is the
straight bond less the call option, `callableBond` being the issuer's side of that difference. -/
noncomputable def callableBond (Q : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (D : ℝ≥0 → Ω → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (cpn call : ℕ → ℝ) (m : ℕ) : ℝ :=
  callableValue Q 𝓕 D X (fun k : Fin (m + 1) ↦ t k) fun k ↦ callableBondCost t cpn call k

theorem obsList_fixedFlows (t : ℕ → ℝ≥0) (cpn : ℕ → ℝ) (n : ℕ) :
    (fixedFlows t cpn n : Contract ι).obsList = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fixedFlows, payFlows, Contract.obsList, Payoff.obsList] at ih ⊢; exact ih

theorem measurable_pathPV_callableBondCost {t : ℕ → ℝ≥0} {k : ℕ} (hk : ∀ i ≤ k, t i ≤ t k)
    (cpn call : ℕ → ℝ)
    (hD : ∀ s, Measurable[𝓕 s] (D s)) (hX : ∀ i s, Measurable[𝓕 s] (X i s)) :
    Measurable[𝓕 (t k)] fun ω ↦
      (callableBondCost t cpn call k : Contract ι).pathPV (fun s ↦ D s ω) (scenarioAt X ω) :=
  Contract.measurable_pathPV_of_le (c := callableBondCost t cpn call k)
    ⟨payFlows_fixedDated _ _ _, trivial⟩ hD hX
    (fun p hp ↦ by
      simp [callableBondCost, Contract.obsList, obsList_fixedFlows, Payoff.obsList] at hp)
    (fun s hs ↦ by
      simp only [callableBondCost, Contract.dates, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact dates_payFlows_le _ _ _ (fun i hi ↦ hk i (Nat.lt_succ_iff.1 hi)) s hs
      · exact le_rfl)

theorem integrable_pathPV_callableBondCost {t : ℕ → ℝ≥0}
    (cpn call : ℕ → ℝ) (k : ℕ)
    (hD : ∀ s, Integrable (D s) Q) :
    Integrable (fun ω ↦ (callableBondCost t cpn call k : Contract ι).pathPV (fun s ↦ D s ω)
      (scenarioAt X ω)) Q := by
  simp only [callableBondCost, Contract.pathPV_both]
  exact (Contract.integrable_pathPV_payFlows Q D X t _ (k + 1) fun i _ ↦
    (hD _).mul_const _).add (by simpa [Contract.pathPV_pay, Payoff.eval] using (hD _).mul_const _)

/-- **The cost of calling at `t k` is priced off the zero curve**: the coupons up to `k` and the
call price, each discounted by the zero-coupon price of its date,
`∑ P(0, tᵢ) cpnᵢ + P(0, tₖ) callₖ`. -/
theorem value_callableBondCost {t : ℕ → ℝ≥0}
    (cpn call : ℕ → ℝ) (k : ℕ)
    (hD : ∀ s, Integrable (D s) Q) :
    (callableBondCost t cpn call k : Contract ι).value Q D X
      = ∑ i ∈ Finset.range (k + 1), zeroCurve Q D (t i) * cpn i + zeroCurve Q D (t k) * call k := by
  rw [callableBondCost, Contract.value_both Q D X (fixedFlows t cpn (k + 1))
    (.pay (t k) (.const (call k)))
    (Contract.integrable_pathPV_payFlows Q D X t _ (k + 1) fun i _ ↦ (hD _).mul_const _)
    (by simpa [Contract.pathPV_pay, Payoff.eval] using (hD _).mul_const _),
    value_fixedFlows X t cpn (k + 1) fun i _ ↦ hD _, Contract.value_pay]
  simp [zeroCurve, Payoff.eval, integral_mul_const]

/-- On a monotone schedule `t 0 ≤ ⋯ ≤ t m`, the date `t i` is at most `t k` for `i ≤ k`. -/
theorem le_of_le_fin {t : ℕ → ℝ≥0} (ht : Monotone fun k : Fin (m + 1) ↦ t k) (k : Fin (m + 1))
    {i : ℕ} (hi : i ≤ k) : t i ≤ t k :=
  ht (show (⟨i, hi.trans_lt k.2⟩ : Fin (m + 1)) ≤ k from hi)

section CallableBond

variable [IsProbabilityMeasure Q] {t : ℕ → ℝ≥0} {cpn call : ℕ → ℝ}

/-- **A callable bond is the negative expected Snell envelope of the negated discounted cost.** For
strictly increasing call dates `t 0 < ⋯ < t m` and a deflator adapted to `𝓕` with integrable
discount factors, the issuer's optimal cost is `-𝔼[U₀]`, where `U` is the Snell envelope, for the
filtration sampled at the call dates, of the negated discounted cost of calling at each date. -/
theorem callableBond_eq_neg_integral_snellEnvelope (ht : StrictMono fun k : Fin (m + 1) ↦ t k)
    (hD : ∀ s, Measurable[𝓕 s] (D s)) (hX : ∀ i s, Measurable[𝓕 s] (X i s))
    (hDi : ∀ s, Integrable (D s) Q) :
    callableBond Q 𝓕 D X t cpn call m
      = -∫ ω, snellEnvelope Q (ContinuousMarket.sampledFiltration 𝓕
          (monotone_sampleTimes ht.monotone)) univ
          (fun n ω ↦ -sampledReward D X
            (fun k : Fin (m + 1) ↦ (callableBondCost t cpn call k : Contract ι)) n ω) m 0 ω ∂Q :=
  callableValue_eq_neg_integral_snellEnvelope ht
    (fun k ↦ measurable_pathPV_callableBondCost (t := t) (k := (k : ℕ))
      (fun i hi ↦ le_of_le_fin ht.monotone k hi) cpn call
      hD hX)
    fun k ↦ integrable_pathPV_callableBondCost cpn call k hDi

/-- **The issuer has an optimal call rule**: some stopping rule valued in the call dates has
expected discounted cost `callableBond`. -/
theorem exists_rule_eq_callableBond (ht : StrictMono fun k : Fin (m + 1) ↦ t k)
    (hD : ∀ s, Measurable[𝓕 s] (D s)) (hX : ∀ i s, Measurable[𝓕 s] (X i s))
    (hDi : ∀ s, Integrable (D s) Q) :
    ∃ θ ∈ StoppingRule.valuedIn 𝓕 (t m) (range fun k : Fin (m + 1) ↦ t k),
      ∫ ω, exerciseReward D X (fun k : Fin (m + 1) ↦ t k)
        (fun k ↦ (callableBondCost t cpn call k : Contract ι)) (θ.time ω) ω ∂Q
        = callableBond Q 𝓕 D X t cpn call m :=
  exists_rule_eq_callableValue ht
    (fun k ↦ measurable_pathPV_callableBondCost (t := t) (k := (k : ℕ))
      (fun i hi ↦ le_of_le_fin ht.monotone k hi) cpn call hD hX)
    fun k ↦ integrable_pathPV_callableBondCost cpn call k hDi

/-- **A callable bond costs the issuer at most the straight bond**: the optimal call cost is at
most the cost of holding to maturity, the coupons and the redemption priced off the zero curve. -/
theorem callableBond_le_straight (ht : StrictMono fun k : Fin (m + 1) ↦ t k)
    (hD : ∀ s, Measurable[𝓕 s] (D s)) (hX : ∀ i s, Measurable[𝓕 s] (X i s))
    (hDi : ∀ s, Integrable (D s) Q) :
    callableBond Q 𝓕 D X t cpn call m
      ≤ ∑ i ∈ Finset.range (m + 1), zeroCurve Q D (t i) * cpn i + zeroCurve Q D (t m) * call m := by
  have h := callableValue_le_value (X := X) (c := fun k : Fin (m + 1) ↦
    (callableBondCost t cpn call k : Contract ι)) (𝓕 := 𝓕) (Q := Q) (e := fun k : Fin (m + 1) ↦ t k)
    ht (fun k ↦ measurable_pathPV_callableBondCost (t := t) (k := (k : ℕ))
      (fun i hi ↦ le_of_le_fin ht.monotone k hi) cpn
      call hD hX)
    (fun k ↦ integrable_pathPV_callableBondCost cpn call k hDi) (Fin.last m)
  rw [Fin.val_last, value_callableBondCost cpn call m hDi] at h
  exact h

end CallableBond

end MathFinLib.Contracts
