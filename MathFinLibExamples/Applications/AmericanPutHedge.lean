/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# An American put hedge in a two-step tree

The stock starts at six, moves by factors three halves and one half, and the cash account
grows by five quarters per step. The put strike is six. The risk-neutral up probability is
three quarters. At the down node of date one, exercise pays three immediately and waiting
is worth nine fifths. At the up node, waiting is worth three tenths and exercise pays zero.

`marketPrice_and_leastHedgingCapital` checks the price against the `Market` API and identifies
`39 / 50` as the least initial capital of a consuming hedge. `maturityOnly_price` gives
`27 / 50` when exercise is confined to maturity, and `maturityOnly_hedge` obtains a replicating
portfolio at that price with zero withdrawals. `bermudan_put_hedge` checks the schedule allowing
exercise at date one or two. It gives a hedge at `39 / 50` and shows that the gains portfolio pays
the exercise reward at the first permitted contact.

The two-state model at the end puts all mass on the state where the reward is zero.
Its complete market delivers the payoff almost surely from zero capital. Statewise
coverage costs at least one unit because the other state has a payoff of one.

## What the library supplies

* `americanPrice_isLeast_exerciseSuperhedge` and `americanPrice_market_europeanPutPayoff`.
* `bermudanPrice_hedgeWithConsumption`, `snellContactOn_spec` and the one-period Bellman equations.
* `IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket` for the maturity-only hedge.
* `IsEMM.exists_snellHedge_of_isCompleteMarket` for exercise under the point-mass law.

## Source

The two-step market and strike are illustrative. The American hedge follows Shreve,
*Stochastic Calculus for Finance I*, Theorems 4.4.2–4.4.5 and (4.4.14)–(4.4.15).
-/

@[expose] public section

namespace MathFinLibExamples.AmericanPutHedge

open MathFinLib MathFinLib.Contracts MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The per-step log growth rate of the cash account. -/
noncomputable def rate : ℝ := Real.log (5 / 4)

/-- The strike-six put's exercise payoff. -/
noncomputable def payoff (S : ℝ) : ℝ := max (6 - S) 0

private theorem upProbability_lt_one : (3 / 4 : ℝ≥0) < 1 := by norm_num

/-- The risk-neutral law of the two-step model, represented on flip paths. -/
noncomputable def law : Measure (ℕ → Bool) := coinFlipMeasure (3 / 4) (le_of_lt (by norm_num))

/-- The tree is interpreted as a market whose prices move at integer dates. -/
noncomputable def sampleMarket : Market Unit (ℕ → Bool) :=
  Binomial.market law 6 (3 / 2) (1 / 2) rate (h := 1) zero_le_one

private theorem exp_rate : Real.exp rate = 5 / 4 := Real.exp_log (by norm_num)

private theorem discount_rate : Real.exp (-rate) = 4 / 5 := by
  rw [Real.exp_neg, exp_rate]
  norm_num

private theorem sample_noArbitrage : BinomialNoArb (3 / 2) (1 / 2) rate := by
  constructor <;> norm_num [exp_rate]

private theorem sample_upProbability : crrUpProb (3 / 2) (1 / 2) rate = (3 / 4 : ℝ≥0) := by
  norm_num [crrUpProb, exp_rate]

private theorem sample_upProbability_real : crrUpProb (3 / 2) (1 / 2) rate = 3 / 4 := by
  exact_mod_cast sample_upProbability

/-- The two stock nodes give strict continuation and strict exercise, respectively. -/
theorem exercise_comparison :
    payoff 9 <
      binomialOptionPriceOnePeriod (3 / 2) (1 / 2) rate (payoff (27 / 2)) (payoff (9 / 2)) ∧
    binomialOptionPriceOnePeriod (3 / 2) (1 / 2) rate (payoff (9 / 2)) (payoff (3 / 2)) <
      payoff 3 := by
  norm_num [payoff, binomialOptionPriceOnePeriod_eq_formula, discount_rate,
    sample_upProbability_real, max_def]

private theorem american_treePrice : americanPrice (3 / 2) (1 / 2) rate payoff 2 6 = 39 / 50 := by
  rw [americanPrice_succ _ _ _ _ 1, americanPrice_succ _ _ _ _ 0, americanPrice_succ _ _ _ _ 0]
  norm_num [binomialOptionPriceOnePeriod_eq_formula, discount_rate,
    sample_upProbability_real, payoff, max_def]

private theorem bermudan_treePrice :
    bermudanPrice ({1} : Set ℕ) (3 / 2) (1 / 2) rate payoff 2 6 = 39 / 50 := by
  rw [bermudanPrice_succ_of_notMem (by norm_num : (1 : ℕ) + 1 ∉ ({1} : Set ℕ))]
  simp only [bermudanPrice_succ_of_mem (by norm_num : (0 : ℕ) + 1 ∈ ({1} : Set ℕ))]
  norm_num [binomialOptionPriceOnePeriod_eq_formula, discount_rate, sample_upProbability_real,
    payoff, max_def]

/-- Exercise confined to maturity gives a binomial price of `27 / 50`. -/
theorem maturityOnly_price : binomialPrice (3 / 2) (1 / 2) rate payoff 2 6 = 27 / 50 := by
  rw [binomialPrice_succ_eq_onePeriod _ _ _ _ 1,
    binomialPrice_succ_eq_onePeriod _ _ _ _ 0, binomialPrice_succ_eq_onePeriod _ _ _ _ 0]
  norm_num [binomialOptionPriceOnePeriod_eq_formula, discount_rate, sample_upProbability_real,
    payoff, max_def]

/-- With exercise confined to maturity, capital `27 / 50` funds exact delivery with no
withdrawals at any date through maturity. -/
theorem maturityOnly_hedge :
    let Z := binomialExerciseReward 6 (3 / 2) (1 / 2) rate payoff
    ∃ φ C, IsExerciseSuperhedge flipFiltration (discountedSpot 6 (3 / 2) (1 / 2) rate)
      ∅ Z 2 (27 / 50) φ C ∧ (∀ n ≤ 2, C n = 0) ∧
      ∀ ω, 27 / 50 + martingaleTransform φ (discountedSpot 6 (3 / 2) (1 / 2) rate) 2 ω = Z 2 ω := by
  intro Z
  have : IsProbabilityMeasure law := by
    unfold law
    infer_instance
  have hq₀ : 0 < (3 / 4 : ℝ≥0) := by norm_num
  have hq₁ : (3 / 4 : ℝ≥0) < 1 := by norm_num
  have hQ : IsEMM flipFiltration law (discountedSpot 6 (3 / 2) (1 / 2) rate) 2 law :=
    .of_martingale (martingale_discountedSpot sample_noArbitrage 6 hq₁.le sample_upProbability)
      .rfl .rfl 2
  have hcomplete := isCompleteMarket_discountedSpot_flipFiltration sample_noArbitrage
    (by norm_num : (6 : ℝ) ≠ 0) hq₁.le sample_upProbability law 2
  have hZ (n : ℕ) : PathAdaptedAt n (Z n) :=
    binomialExerciseReward_pathAdaptedAt 6 (3 / 2) (1 / 2) rate payoff n
  have ha : Adapted flipFiltration Z := fun n ↦
    (stronglyMeasurable_flipFiltration_iff.2 (hZ n)).measurable
  have hzero : snellEnvelope law flipFiltration ∅ Z 2 0 = fun _ ↦ (27 / 50 : ℝ) := by
    rw [← maturityOnly_price]
    exact snellEnvelope_binomialExerciseReward_zero hq₀ hq₁ sample_upProbability 6 payoff ∅ 2
  let C := -predictablePart (snellEnvelope law flipFiltration ∅ Z 2) flipFiltration law
  obtain ⟨φ, hH, -, hcontact⟩ := hQ.exists_exerciseSuperhedge_of_isCompleteMarket hcomplete ha
    (fun n ↦ (hZ n).integrable law)
    (coinFlipMeasure_eq_empty_of_flipFiltration_null hq₀ hq₁ 2) hzero
  have hdelivery (ω : ℕ → Bool) : (∀ n ≤ 2, C n ω = 0) ∧
      27 / 50 + martingaleTransform φ (discountedSpot 6 (3 / 2) (1 / 2) rate) 2 ω = Z 2 ω := by
    have heligible := (snellContactOn_spec (P := law) (𝓕 := flipFiltration) (E := ∅) (Z := Z) 2 ω).1
    have ht := heligible.resolve_left (Set.notMem_empty _)
    simpa only [ht] using hcontact ω
  exact ⟨φ, C, hH, fun n hn ↦ funext fun ω ↦ (hdelivery ω).1 n hn,
    fun ω ↦ (hdelivery ω).2⟩

private theorem two_steps : ⌊((2 : ℝ≥0) : ℝ) / 1⌋₊ = 2 := by
  norm_num

/-- The two-step American put has market value `39 / 50`, and this is the smallest
initial capital that covers exercise at every date with trading and consumption. -/
theorem marketPrice_and_leastHedgingCapital :
    sampleMarket.americanPrice law (europeanPutPayoff 6) 2 = 39 / 50 ∧
    IsLeast {x | ∃ φ C, IsExerciseSuperhedge flipFiltration
      (discountedSpot 6 (3 / 2) (1 / 2) rate) Set.univ
      (binomialExerciseReward 6 (3 / 2) (1 / 2) rate payoff) 2 x φ C} (39 / 50) := by
  have hp : sampleMarket.americanPrice law (europeanPutPayoff 6) 2 = 39 / 50 := by
    rw [sampleMarket, law, Binomial.americanPrice_market_europeanPutPayoff
      (by norm_num : (0 : ℝ) < 1) upProbability_lt_one.le sample_upProbability, two_steps]
    exact american_treePrice
  refine ⟨hp, ?_⟩
  rw [← hp]
  have hpayoff : payoff = fun S ↦ max (6 - S) 0 := rfl
  simpa only [sampleMarket, law, two_steps, hpayoff] using
    Binomial.americanPrice_isLeast_exerciseSuperhedge (by norm_num : (0 : ℝ) < 1)
      sample_noArbitrage (by norm_num : (6 : ℝ) ≠ 0) upProbability_lt_one.le
      sample_upProbability law 6 2

/-- A Bermudan put hedge with date one and maturity as the exercise dates. At contact it
pays the exercise reward and has made zero withdrawals through that date. -/
theorem bermudan_put_hedge :
    let E : Set ℕ := {n | 2 - n ∈ ({1} : Set ℕ)}
    let Z := binomialExerciseReward 6 (3 / 2) (1 / 2) rate payoff
    ∃ φ C, IsExerciseSuperhedge flipFiltration (discountedSpot 6 (3 / 2) (1 / 2) rate)
      E Z 2 (39 / 50) φ C ∧
      ∀ ω, let τ := snellContactOn law flipFiltration E Z 2 ω
        (τ = 1 ∨ τ = 2) ∧ (∀ n ≤ τ, C n ω = 0) ∧
        39 / 50 + martingaleTransform φ (discountedSpot 6 (3 / 2) (1 / 2) rate) τ ω = Z τ ω := by
  intro E Z
  obtain ⟨φ, C, hH, -, hτ⟩ := bermudanPrice_hedgeWithConsumption sample_noArbitrage
    (by norm_num : (6 : ℝ) ≠ 0) upProbability_lt_one.le sample_upProbability payoff ({1} : Set ℕ) 2
  refine ⟨φ, C, by simpa only [bermudan_treePrice] using hH, fun ω ↦ ?_⟩
  let τ := snellContactOn law flipFiltration E Z 2 ω
  change (τ = 1 ∨ τ = 2) ∧ _
  have heligible : τ ∈ E ∨ τ = 2 := (snellContactOn_spec (P := law) (𝓕 := flipFiltration)
    (E := E) (Z := Z) 2 ω).1
  have hdate : τ = 1 ∨ τ = 2 := by
    simp only [E, Set.mem_ofPred_eq, Set.mem_singleton_iff] at heligible
    omega
  exact ⟨hdate, by simpa only [law, bermudan_treePrice] using hτ ω⟩

namespace NullState

/-- Only the `false` state has positive probability. -/
noncomputable def law : Measure Bool := Measure.dirac false

/-- The state is revealed at date one. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by split_ifs <;> simp

/-- The payoff pays one in the `true` state, starting at date one. -/
def reward (n : ℕ) (ω : Bool) : ℝ := if n ≠ 0 ∧ ω = true then 1 else 0

private theorem reward_adapted : Adapted information reward := by
  intro n
  by_cases hn : n = 0
  · have he : reward n = fun _ ↦ 0 := by
      funext ω
      simp [reward, hn]
    rw [he]
    exact measurable_const
  · change Measurable[if n = 0 then ⊥ else inferInstance] (reward n)
    rw [ite_eq_right hn]
    exact measurable_of_finite _

private theorem complete : IsCompleteMarket information law (fun _ _ ↦ (0 : ℝ)) 1 := by
  intro Y _ _
  refine ⟨Y false, 0, fun _ _ ↦ stronglyMeasurable_zero, ⟨0, by simp⟩, ?_⟩
  simp [law, Filter.EventuallyEq, ae_dirac_eq, martingaleTransform]

private theorem initialValue : snellEnvelope law information ∅ reward 1 0 = fun _ ↦ 0 := by
  have : IsProbabilityMeasure law := by
    unfold law
    infer_instance
  rw [snellEnvelope_succ_of_notMem (by decide : (0 : ℕ) < 1) (Set.notMem_empty _)]
  have h₀ : information 0 = ⊥ := rfl
  rw [h₀, condExp_bot, snellEnvelope_after_horizon le_rfl]
  simp [law, reward]

/-- At zero capital the terminal payoff can be delivered almost surely with predictable
holdings and zero cumulative consumption on the support of the pricing law. -/
theorem zeroCapital_pays_ae :
    let C := -predictablePart (snellEnvelope law information ∅ reward 1) information law
    ∃ φ : ℕ → Bool → ℝ, StronglyMeasurable[information 0] (φ 1) ∧
      ∀ᵐ ω ∂law, C 1 ω = 0 ∧ martingaleTransform φ (fun _ _ ↦ (0 : ℝ)) 1 ω = reward 1 ω := by
  intro C
  have : IsProbabilityMeasure law := by
    unfold law
    infer_instance
  have hQ : IsEMM information law (fun _ _ ↦ (0 : ℝ)) 1 law :=
    .of_martingale (martingale_const information law 0) .rfl .rfl 1
  obtain ⟨φ, hφ, -, -, -, he⟩ := hQ.exists_snellHedge_of_isCompleteMarket
    complete reward_adapted (fun _ ↦ Integrable.of_finite) initialValue
  refine ⟨φ, hφ 0 Nat.zero_lt_one, ?_⟩
  filter_upwards [he] with ω hω
  have hdate := (snellContactOn_spec (P := law) (𝓕 := information) (E := ∅) (Z := reward) 1 ω).1
  have ht := hdate.resolve_left (Set.notMem_empty _)
  exact ⟨hω.2.2.1 1 ht.ge, by simpa only [ht, zero_add] using hω.2.2.2⟩

/-- Every hedge that covers both states needs capital of at least one unit. -/
theorem statewise_initialCapital_ge_one {x : ℝ} {φ C : ℕ → Bool → ℝ}
    (h : IsExerciseSuperhedge information (fun _ _ ↦ (0 : ℝ)) ∅ reward 1 x φ C) : 1 ≤ x := by
  have hcap : 1 ≤ x - C 1 true := by
    simpa [reward, martingaleTransform] using h.dominates 1 le_rfl (Or.inr rfl) true
  exact hcap.trans (sub_le_self _ (h.consumption_nonneg 1 le_rfl true))

end NullState

end MathFinLibExamples.AmericanPutHedge
