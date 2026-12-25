/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A dynamic hedge for a call contingent on the first move

There are six states. The first observation is up or down, and the second has three outcomes.
The first asset starts at two, moves to three or one on the first date and then stays there.
The second asset stays at two through the first date and then takes the values one, two and
three. Cash is the unit of account. The claim pays the strike-two call on the second asset
if the first asset moved up.

`contingentCall_hedge` checks the hedge state by state. Start with one quarter in capital
and borrow one quarter to buy one quarter of the first asset. If it moves up, sell the holding
for three quarters and repay the loan. Use the remaining half and a new loan of one half to
buy one half of the second asset. If the first asset moves down, its sale covers the loan
and the hedge carries zero into the second period. The hedge has positive terminal wealth
at the middle outcome following an up move, where the payoff is zero.

`contingentCall_superhedgingPrice` checks optimality. A martingale law with no middle outcome
gives expectation one quarter. The terminal hedge bounds the price under every martingale
law through the martingale-transform identity. `contingentCall_buyAndHoldPrice` checks the
cost of hedging with fixed holdings. Buy one quarter of each asset for a total cost of one
using one half in capital and borrowing one half. The equal mixture of the all-up and
all-down states certifies that the initial capital is minimal.

The same market admits a reserve that pays a debit when the first asset moves up.
`reserveValue_has_consumption_hedge` applies optional decomposition to its discounted value,
using supermartingality under every equivalent martingale measure.

## What the library supplies

* `martingale_min_of_condExp_succ` and `martingale_euclidean_iff` for the pricing law.
* `dynamicSuperhedgingPrice_isLUB_martingale` for the least capital.
* `IsEMM.integral_martingaleTransform` for the zero price of the hedge's trading gains.
* `Convexity.StdSimplex.weights_mix_apply` and `superhedgingPrice_isLUB` for the
  fixed-portfolio price certificate.
* `exists_optionalDecomposition` for the reserve with withdrawals.

## Source

The two-asset price and payoff tables are illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.DynamicHedge

open MathFinLib MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

/-- The first move and the second observation. -/
abbrev State := Bool × Fin 3

/-- Record the observed coordinates, using `false` and `0` at the unrevealed coordinates. -/
def observed (n : ℕ) (ω : State) : State :=
  if n = 0 then (false, 0) else if n = 1 then (ω.1, 0) else ω

/-- Neither coordinate is known initially, the first is known at date one, and both are
known at date two. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace State) where
  seq n := MeasurableSpace.comap (observed n) inferInstance
  mono' j k hjk := by
    have h : observed j = observed j ∘ observed k := by
      funext ω
      simp only [Function.comp_apply, observed]
      split_ifs <;> simp_all
      omega
    dsimp only
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (measurable_of_finite _))
  le' n := (measurable_of_finite (observed n)).comap_le

/-- The vector of quotes as a function of the date and recorded observations. -/
noncomputable def quotes (n : ℕ) (ω : State) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if n = 0 then 2 else if ω.1 then 3 else 1,
    if n ≤ 1 then 2 else (ω.2.val : ℝ) + 1]

/-- The first asset moves at date one and the second asset moves at date two. -/
noncomputable def samplePrices (n : ℕ) (ω : State) : EuclideanSpace ℝ (Fin 2) :=
  quotes n (observed n ω)

/-- A strike-two call on the second asset, conditional on the first asset moving up. -/
noncomputable def contingentCall (ω : State) : ℝ := if ω.1 ∧ ω.2 = 2 then 1 else 0

private noncomputable def weights (a : ℝ) (ω : State) : ℝ :=
  if ω.2 = 1 then 1 / 2 - a else a / 2

private noncomputable def sampleLaw (a : ℝ) : Measure State :=
  Measure.ofWeights Finset.univ (weights a)

private theorem weights_nonneg {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (ω : State) :
    0 ≤ weights a ω := by
  unfold weights
  split_ifs <;> linarith

private theorem weights_sum (a : ℝ) : ∑ ω : State, weights a ω = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Fin.sum_univ_succ, weights]
  ring

private theorem sampleLaw_isProbabilityMeasure {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    IsProbabilityMeasure (sampleLaw a) :=
  Measure.isProbabilityMeasure_ofWeights (fun ω _ ↦ weights_nonneg ha ha' ω) (weights_sum a)

private theorem samplePrices_adapted (n : ℕ) :
    StronglyMeasurable[information n] (samplePrices n) := by
  change StronglyMeasurable[MeasurableSpace.comap (observed n) _] (quotes n ∘ observed n)
  exact ((measurable_of_finite (quotes n)).comp (comap_measurable (observed n))).stronglyMeasurable

private theorem sampleLaw_martingale {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    Martingale (fun n ↦ samplePrices (min n 2)) information (sampleLaw a) := by
  classical
  have := sampleLaw_isProbabilityMeasure ha ha'
  refine martingale_euclidean_iff.2 fun i ↦ martingale_min_of_condExp_succ
    (fun n _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
      (samplePrices_adapted n)) (fun _ _ ↦ Integrable.of_finite) fun n hn ↦ ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (information.le n) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) (fun A hA _ ↦ ?_)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
      (samplePrices_adapted n)).aestronglyMeasurable
  change MeasurableSet[MeasurableSpace.comap (observed n) _] A at hA
  obtain ⟨B, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  have hzero : ∫ ω in (observed n) ⁻¹' B,
      (samplePrices (n + 1) ω i - samplePrices n ω i) ∂sampleLaw a = 0 := by
    rw [← integral_indicator (information.le n _ hA), sampleLaw,
      Measure.integral_ofWeights _ (fun ω _ ↦ weights_nonneg ha ha' ω),
      Fintype.sum_prod_type, Fintype.sum_bool]
    interval_cases n <;> fin_cases i
    all_goals
      norm_num [Fin.sum_univ_succ, samplePrices, quotes, observed, weights, Set.indicator_apply]
    split_ifs <;> ring
  rw [integral_sub Integrable.of_finite Integrable.of_finite] at hzero
  exact (sub_eq_zero.1 hzero).symm

/-- Hold a quarter of the first asset in period one, then hold half of the second asset
in period two on the up branch only. -/
noncomputable def contingentCallHoldings (n : ℕ) (ω : State) : EuclideanSpace ℝ (Fin 2) :=
  if n = 1 then WithLp.toLp 2 ![1 / 4, 0]
  else if n = 2 then WithLp.toLp 2 ![0, if ω.1 then 1 / 2 else 0] else 0

/-- The position for the second period uses the first observation. -/
theorem contingentCallHoldings_predictable (n : ℕ) (hn : n < 2) :
    StronglyMeasurable[information n] (contingentCallHoldings (n + 1)) := by
  interval_cases n
  · change StronglyMeasurable[information 0]
      (fun _ ↦ (WithLp.toLp 2 ![1 / 4, 0] : EuclideanSpace ℝ (Fin 2)))
    exact stronglyMeasurable_const
  · let f (ω : State) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, if ω.1 then 1 / 2 else 0]
    change StronglyMeasurable[MeasurableSpace.comap (observed 1) _] (f ∘ observed 1)
    exact ((measurable_of_finite f).comp (comap_measurable (observed 1))).stronglyMeasurable

private theorem contingentCallHoldings_bounded :
    ∃ K : ℝ, ∀ n ≤ 2, ∀ ω, ‖contingentCallHoldings n ω‖ ≤ K := by
  let value (p : Fin 3 × State) := ‖contingentCallHoldings p.1 p.2‖
  obtain ⟨K, hK⟩ := (Set.finite_range value).bddAbove
  exact ⟨K, fun n hn ω ↦ hK (Set.mem_range_self (f := value) (⟨n, Nat.lt_succ_of_le hn⟩, ω))⟩

/-- With one quarter of initial cash, the strategy's terminal wealth dominates the
contingent call in every state. -/
theorem contingentCall_hedge :
    contingentCall ≤
      (fun ω ↦ 1 / 4 + martingaleTransform contingentCallHoldings samplePrices 2 ω) := by
  intro ω
  obtain ⟨b, j⟩ := ω
  cases b <;> fin_cases j <;>
    norm_num [contingentCall, contingentCallHoldings, samplePrices, quotes, observed,
      martingaleTransform, Finset.sum_range_succ, PiLp.inner_apply, Fin.sum_univ_succ,
      Real.inner_apply]

private theorem contingentCall_boundaryValue :
    (∫ ω, contingentCall ω ∂sampleLaw (1 / 2)) = 1 / 4 := by
  rw [sampleLaw,
    Measure.integral_ofWeights _ (fun ω _ ↦ weights_nonneg (by norm_num) le_rfl ω),
    Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Fin.sum_univ_succ, weights, contingentCall]

/-- The contingent call costs one quarter to superhedge by trading the two assets. -/
theorem contingentCall_superhedgingPrice :
    dynamicSuperhedgingPrice information samplePrices 2 contingentCall = 1 / 4 := by
  have hQ := sampleLaw_isProbabilityMeasure (a := 1 / 2) (by norm_num) le_rfl
  have hmart := sampleLaw_martingale (a := 1 / 2) (by norm_num) le_rfl
  have hLUB := dynamicSuperhedgingPrice_isLUB_martingale (fun n _ ↦ samplePrices_adapted n)
    ⟨_, hQ, hmart⟩ contingentCall
  refine le_antisymm (hLUB.2 ?_) (hLUB.1 ⟨_, ⟨hQ, hmart⟩, contingentCall_boundaryValue⟩)
  rintro v ⟨Q, ⟨hprob, hm⟩, hv⟩
  have hEMM : IsEMM information Q samplePrices 2 Q := ⟨⟨hprob, .rfl, .rfl⟩, hm⟩
  have hmean := hEMM.integral_martingaleTransform contingentCallHoldings_predictable
    contingentCallHoldings_bounded
  have hmono := integral_mono (μ := Q) Integrable.of_finite Integrable.of_finite
    contingentCall_hedge
  rw [← hv]
  exact hmono.trans_eq (by
    rw [integral_add (integrable_const (1 / 4 : ℝ)) Integrable.of_finite, hmean]
    simp)

/-- The terminal excess returns of a fixed holding of the two assets. -/
noncomputable def buyAndHoldReturns (i : Fin 2) (ω : State) : ℝ :=
  samplePrices 2 ω i - samplePrices 0 ω i

/-- Holding a quarter of each asset and borrowing one half attains the fixed-portfolio
superhedging price. The equal mixture of the all-up and all-down states certifies that price. -/
theorem contingentCall_buyAndHoldPrice :
    superhedgingPrice buyAndHoldReturns contingentCall = 1 / 2 := by
  classical
  let p : Convexity.StdSimplex ℝ State := Convexity.StdSimplex.mix (1 / 2)
    (by norm_num) (by norm_num) (.single (true, 2)) (.single (false, 0))
  have hp : (⇑p.weights : State → ℝ) ∈ martingaleProbVectors buyAndHoldReturns := by
    refine ⟨p.weights_nonneg, p.total_of_fintype, fun i ↦ ?_⟩
    fin_cases i <;> rw [Fintype.sum_prod_type, Fintype.sum_bool]
    all_goals
      simp only [p, Convexity.StdSimplex.weights_mix_apply]
      norm_num [Fin.sum_univ_succ, Finsupp.single_apply, buyAndHoldReturns, samplePrices,
        quotes, observed]
  refine le_antisymm (superhedgingPrice_le ⟨_, hp⟩ (θ := fun _ ↦ 1 / 4) ?_)
    ((superhedgingPrice_isLUB ⟨_, hp⟩ contingentCall).1 ⟨_, hp, ?_⟩)
  · intro ω
    obtain ⟨b, j⟩ := ω
    cases b <;> fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, buyAndHoldReturns,
        samplePrices, quotes, observed, contingentCall]
  · change ∑ ω, p.weights ω * contingentCall ω = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [p, Convexity.StdSimplex.weights_mix_apply]
    norm_num [Fin.sum_univ_succ, Finsupp.single_apply, contingentCall]

/-- The cumulative debit of one half on the up branch at date one. -/
noncomputable def reserveDebit (n : ℕ) (ω : State) : ℝ :=
  if n = 0 then 0 else if ω.1 then 1 / 2 else 0

/-- The reserve holds the value of the two assets less the cumulative debit. -/
noncomputable def reserveValue (n : ℕ) (ω : State) : ℝ :=
  samplePrices n ω 0 + samplePrices n ω 1 - reserveDebit n ω

private theorem reserveDebit_monotone (ω : State) : Monotone fun n ↦ reserveDebit n ω := by
  intro i j hij
  by_cases hi : i = 0
  · by_cases hj : j = 0 <;> cases h : ω.1 <;> norm_num [reserveDebit, hi, hj, h]
  · have hj : j ≠ 0 := by omega
    simp [reserveDebit, hi, hj]

private theorem neg_reserveDebit_adapted (n : ℕ) :
    StronglyMeasurable[information n] (fun ω ↦ -reserveDebit n ω) := by
  let f (ω : State) := -reserveDebit n ω
  have hf : StronglyMeasurable[information n] (f ∘ observed n) := by
    change StronglyMeasurable[MeasurableSpace.comap (observed n) _] _
    exact ((measurable_of_finite f).comp (comap_measurable (observed n))).stronglyMeasurable
  have heq : f ∘ observed n = f := by
    funext ω
    by_cases h₀ : n = 0 <;> by_cases h₁ : n = 1 <;> simp [f, reserveDebit, observed, h₀, h₁]
  rwa [heq] at hf

private theorem reserveValue_supermartingale {P Q : Measure State}
    (hQ : IsEMM information P samplePrices 2 Q) :
    Supermartingale (fun n ↦ reserveValue (min n 2)) information Q := by
  have := hQ.isProb
  let D (n : ℕ) (ω : State) := -reserveDebit (min n 2) ω
  have hD : StronglyAdapted information D := fun n ↦
    (neg_reserveDebit_adapted (min n 2)).mono (information.mono (min_le_left _ _))
  have hfees : Supermartingale D information Q := by
    refine supermartingale_nat hD (fun _ ↦ Integrable.of_finite) fun n ↦ ?_
    have hmono : D (n + 1) ≤ᵐ[Q] D n := ae_of_all _ fun ω ↦
      neg_le_neg (reserveDebit_monotone ω (min_le_min_right 2 n.le_succ))
    have hcond := condExp_mono (m := information n) Integrable.of_finite Integrable.of_finite hmono
    rwa [condExp_of_stronglyMeasurable (information.le n) (hD n) Integrable.of_finite] at hcond
  have hstocks := martingale_euclidean_iff.1 hQ.martingale
  let S₀ (n : ℕ) (ω : State) := samplePrices (min n 2) ω 0
  let S₁ (n : ℕ) (ω : State) := samplePrices (min n 2) ω 1
  have hvalue : (fun n ↦ reserveValue (min n 2)) = S₀ + S₁ + D := by
    funext n ω
    exact sub_eq_add_neg _ _
  rw [hvalue]
  exact (((show Martingale S₀ information Q from hstocks 0).add
    (show Martingale S₁ information Q from hstocks 1)).supermartingale.add hfees)

/-- The reserve has a bounded predictable financing strategy and adapted increasing
consumption, with the reserve's stated value at every date and in every state. -/
theorem reserveValue_has_consumption_hedge :
    ∃ (φ : ℕ → State → EuclideanSpace ℝ (Fin 2)) (C : ℕ → State → ℝ),
      (∀ n < 2, StronglyMeasurable[information n] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ 2, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      (∀ n ≤ 2, StronglyMeasurable[information n] (C n)) ∧ C 0 = 0 ∧
      (∀ n < 2, C n ≤ C (n + 1)) ∧
      ∀ n ≤ 2, reserveValue n = fun ω ↦
        reserveValue 0 ω + martingaleTransform φ samplePrices n ω - C n ω := by
  have hprob := sampleLaw_isProbabilityMeasure (a := 1 / 3) (by norm_num) (by norm_num)
  have hP (ω : State) : 0 < sampleLaw (1 / 3) {ω} := by
    rw [sampleLaw, Measure.ofWeights_singleton, ENNReal.ofReal_pos]
    unfold weights
    split_ifs <;> norm_num
  have hQ : IsEMM information (sampleLaw (1 / 3)) samplePrices 2 (sampleLaw (1 / 3)) :=
    ⟨⟨hprob, .rfl, .rfl⟩, sampleLaw_martingale (by norm_num) (by norm_num)⟩
  exact exists_optionalDecomposition hP hQ (fun _ hQ' ↦ reserveValue_supermartingale hQ')

end MathFinLib.Examples.DynamicHedge
