/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Binomial.AmericanMarket
public import MathFinLib.Models.Binomial.MartingaleRepresentation
public import MathFinLib.Models.Binomial.MultiPeriodFTAP
public import MathFinLib.Pricing.ExerciseSuperhedge
public import MathFinLib.Probability.Discrete.ScheduledSnellContact

/-!
# The American and Bermudan binomial hedge with consumption

The martingale part of the Snell envelope is replicated by a predictable holding in the
discounted spot. The negative of its Doob predictable part is cumulative consumption.
The consuming hedge equals the envelope at each date and consumption is zero through
the first eligible exercise contact. At that contact the gains portfolio pays the
exercise reward exactly. The minimality of the Snell envelope bounds the capital of
any competing hedge below by the initial value.

The schedule specifies steps remaining to maturity. The terminal payoff is mandatory,
including for a signed reward. For an exercise right with a zero alternative at maturity,
use the positive part there. The American put payoff is already nonnegative.

## Main definitions

* `binomialExerciseReward`: the discounted exercise payoff along a binomial path.

## Main results

* `bermudanPrice_hedgeWithConsumption`: a bounded predictable hedge with consumption and
  first-contact exercise for an arbitrary set of binomial exercise steps.
* `bermudanPrice_isLeast_exerciseSuperhedge`: the Bermudan price is the least hedging capital.
* `Contracts.Binomial.americanPrice_isLeast_exerciseSuperhedge`: the upper exercise value
  in the binomial `Market` is the least capital of the grid hedge for the American put.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  Theorems 4.4.2–4.4.5 and (4.4.14)–(4.4.15) for the American case.
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.3.

## Tags

American put, Bermudan option, binomial hedge, consumption, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The payoff from exercise at a tree date, in initial money-market units. -/
noncomputable def binomialExerciseReward (S₀ u d r : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (ω : ℕ → Bool) : ℝ := Real.exp (-r * n) * g (spotPath S₀ u d n ω)

private theorem binomialExerciseReward_pathAdaptedAt (S₀ u d r : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    PathAdaptedAt n (binomialExerciseReward S₀ u d r g n) := by
  intro ω ω' h
  simp only [binomialExerciseReward, pathAdaptedAt_spotPath S₀ u d n ω ω' h]

private theorem exists_binomial_holding_bound {φ : ℕ → (ℕ → Bool) → ℝ} {N : ℕ}
    (hφ₀ : φ 0 = 0) (hφ : ∀ n < N, StronglyMeasurable[flipFiltration n] (φ (n + 1))) :
    ∃ K : ℝ, ∀ n ≤ N, ∀ ω, ‖φ n ω‖ ≤ K := by
  let vals (x : Fin (N + 1) × (Fin N → Bool)) := ‖φ x.1 (padFlips N x.2)‖
  obtain ⟨K, hK⟩ := (Set.finite_range vals).bddAbove
  refine ⟨K, fun n hn ω ↦ ?_⟩
  have hnode := hK (Set.mem_range_self (f := vals) (⟨n, Nat.lt_succ_of_le hn⟩, flips N ω))
  have hsame : φ n (padFlips N (flips N ω)) = φ n ω := by
    cases n with
    | zero => rw [hφ₀]
    | succ n =>
      refine stronglyMeasurable_flipFiltration_iff.1 (hφ n hn) _ _ fun k hk ↦ ?_
      simp [padFlips, flips, hk.trans_le (Nat.le_of_succ_le hn)]
  simpa only [vals, hsame] using hnode

private theorem riskNeutralProb_strict {u d r : ℝ} {q : ℝ≥0} (h : BinomialNoArb u d r)
    (hqcrr : crrUpProb u d r = q) : 0 < q ∧ q < 1 := by
  have hq := crrUpProb_mem_Ioo h
  rw [hqcrr] at hq
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

private theorem binomialSnell_initial {u d r : ℝ} {q : ℝ≥0} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hqcrr : crrUpProb u d r = q) (S₀ : ℝ) (g : ℝ → ℝ) (E : Set ℕ) (N : ℕ) :
    snellEnvelope (coinFlipMeasure q hq₁.le) flipFiltration {n | N - n ∈ E}
      (binomialExerciseReward S₀ u d r g) N 0 = fun _ ↦ bermudanPrice E u d r g N S₀ := by
  have hZ : Adapted flipFiltration (binomialExerciseReward S₀ u d r g) := fun n ↦
    (stronglyMeasurable_flipFiltration_iff.2
      (binomialExerciseReward_pathAdaptedAt S₀ u d r g n)).measurable
  funext ω
  refine PathAdaptedAt.eq_of_ae_eq hq₀ hq₁ (stronglyMeasurable_flipFiltration_iff.1
    (snellEnvelope_stronglyAdapted hZ N 0)) (fun _ _ _ ↦ rfl) ?_ ω
  simpa [binomialExerciseReward, spotPath] using
    snellEnvelope_discounted_bermudanPrice (E := E) hq₁.le u d r g S₀ hqcrr (Nat.zero_le N)

private theorem binomialPredictablePart_succ {q : ℝ≥0} (hq₀ : 0 < q) (hq₁ : q < 1)
    {U : ℕ → (ℕ → Bool) → ℝ} (hU : StronglyAdapted flipFiltration U)
    (hUi : ∀ n, Integrable (U n) (coinFlipMeasure q hq₁.le)) (n : ℕ) (ω : ℕ → Bool) :
    predictablePart U flipFiltration (coinFlipMeasure q hq₁.le) (n + 1) ω =
      predictablePart U flipFiltration (coinFlipMeasure q hq₁.le) n ω +
        (coinFlipMeasure q hq₁.le)[U (n + 1) | flipFiltration n] ω - U n ω := by
  let Q := coinFlipMeasure q hq₁.le
  have hA : StronglyMeasurable[flipFiltration n] (predictablePart U flipFiltration Q n) :=
    stronglyAdapted_predictablePart' n
  exact PathAdaptedAt.eq_of_ae_eq hq₀ hq₁
    (stronglyMeasurable_flipFiltration_iff.1 (stronglyAdapted_predictablePart n))
    (stronglyMeasurable_flipFiltration_iff.1 ((hA.add stronglyMeasurable_condExp).sub (hU n)))
    (predictablePart_succ_ae_eq hU hUi n) ω

/-- The Bermudan tree produces a consuming hedge whose value equals the discounted Snell
envelope at each date. Exercise is allowed at maturity and at dates with `N - n ∈ E`.
At first permitted contact, the portfolio without withdrawals pays the reward exactly. -/
theorem bermudanPrice_hedgeWithConsumption {u d r S₀ : ℝ} (h : BinomialNoArb u d r)
    (hS₀ : S₀ ≠ 0) {q : ℝ≥0} (hq : q ≤ 1) (hqcrr : crrUpProb u d r = q)
    (g : ℝ → ℝ) (E : Set ℕ) (N : ℕ) :
    let Q := coinFlipMeasure q hq
    let Z := binomialExerciseReward S₀ u d r g
    let dates : Set ℕ := {n | N - n ∈ E}
    let U := snellEnvelope Q flipFiltration dates Z N
    let v := bermudanPrice E u d r g N S₀
    ∃ (φ : ℕ → (ℕ → Bool) → ℝ) (C : ℕ → (ℕ → Bool) → ℝ),
      IsExerciseSuperhedge flipFiltration (discountedSpot S₀ u d r) dates Z N v φ C ∧
      (∀ n ≤ N, ∀ ω, v + martingaleTransform φ (discountedSpot S₀ u d r) n ω - C n ω = U n ω) ∧
      ∀ ω, let τ := snellContactOn Q flipFiltration dates Z N ω
        (∀ n ≤ τ, C n ω = 0) ∧
        v + martingaleTransform φ (discountedSpot S₀ u d r) τ ω = Z τ ω := by
  intro Q Z dates U v
  obtain ⟨hq₀, hq₁⟩ := riskNeutralProb_strict h hqcrr
  have hZ (n : ℕ) : PathAdaptedAt n (Z n) := binomialExerciseReward_pathAdaptedAt S₀ u d r g n
  have hZa : Adapted flipFiltration Z :=
    fun n ↦ (stronglyMeasurable_flipFiltration_iff.2 (hZ n)).measurable
  have hZi (n : ℕ) : Integrable (Z n) Q := (hZ n).integrable Q
  have hU := snellEnvelope_stronglyAdapted (P := Q) (X := dates) hZa N
  have hUi (n : ℕ) : Integrable (U n) Q := snellEnvelope_integrable hZi N n
  let M := martingalePart U flipFiltration Q
  let A := predictablePart U flipFiltration Q
  let C : ℕ → (ℕ → Bool) → ℝ := -A
  have hM : Martingale M flipFiltration Q := martingale_martingalePart hU hUi
  have hA : StronglyAdapted flipFiltration (fun n ↦ A (n + 1)) := stronglyAdapted_predictablePart
  have hA₀ : A 0 = 0 := predictablePart_zero
  have hMA : M + A = U := martingalePart_add_predictablePart flipFiltration Q U
  have hU₀ : U 0 = fun _ ↦ v := binomialSnell_initial hq₀ hq₁ hqcrr S₀ g E N
  have hM₀ : M 0 = fun _ ↦ v := by
    simpa only [Pi.add_apply, hA₀, add_zero, hU₀] using congrFun hMA 0
  obtain ⟨ψ, hψ, -, hrepl⟩ := binomial_martingale_representation hq₀ hq₁ hM
    (martingale_discountedSpot h S₀ hq hqcrr) (discountedSpot_update_ne h hS₀)
  let φ (n : ℕ) : (ℕ → Bool) → ℝ := if n = 0 then 0 else ψ n
  have hφ (n : ℕ) : φ (n + 1) = ψ (n + 1) := by simp [φ]
  have hφpred (n : ℕ) (_ : n < N) : StronglyMeasurable[flipFiltration n] (φ (n + 1)) :=
    (hφ n).symm ▸ hψ n
  have hgain (n : ℕ) (ω : ℕ → Bool) :
      martingaleTransform φ (discountedSpot S₀ u d r) n ω =
        martingaleTransform ψ (discountedSpot S₀ u d r) n ω :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hφ i]
  have hvalue (n : ℕ) (ω : ℕ → Bool) :
      v + martingaleTransform φ (discountedSpot S₀ u d r) n ω - C n ω = U n ω := by
    have hn : M n ω = v + martingaleTransform ψ (discountedSpot S₀ u d r) n ω := by
      simpa only [hM₀] using hrepl n ω
    rw [hgain, ← hn]
    simpa only [Pi.add_apply, C, Pi.neg_apply, sub_neg_eq_add] using congrFun (congrFun hMA n) ω
  have hC₀ : C 0 = 0 := by simp [C, hA₀]
  have hCstep (n : ℕ) (ω : ℕ → Bool) :
      C (n + 1) ω = C n ω + (U n ω - Q[U (n + 1) | flipFiltration n] ω) := by
    have hn : A (n + 1) ω = A n ω + Q[U (n + 1) | flipFiltration n] ω - U n ω :=
      binomialPredictablePart_succ hq₀ hq₁ hU hUi n ω
    simp only [C, Pi.neg_apply, hn]
    ring
  have hCinc (n : ℕ) (hn : n < N) (ω : ℕ → Bool) : C n ω ≤ C (n + 1) ω := by
    rw [hCstep]
    apply le_add_of_nonneg_right
    by_cases hd : n ∈ dates
    · rw [sub_nonneg, show U n ω = max (Z n ω) (Q[U (n + 1) | flipFiltration n] ω) from
        congrFun (snellEnvelope_succ_of_mem (P := Q) (𝓕 := flipFiltration) (Z := Z) hn hd) ω]
      exact le_max_right _ _
    · exact sub_nonneg.mpr (congrFun
        (snellEnvelope_succ_of_notMem (P := Q) (𝓕 := flipFiltration) (Z := Z) hn hd) ω).ge
  have hdom (n : ℕ) (hn : n ≤ N) (hd : n ∈ dates ∨ n = N) (ω : ℕ → Bool) :
      Z n ω ≤ v + martingaleTransform φ (discountedSpot S₀ u d r) n ω - C n ω := by
    rw [hvalue]
    simpa only [min_eq_left hn] using
      snellEnvelope_dominates (P := Q) (𝓕 := flipFiltration) (Z := Z)
        (hd.imp_right fun he ↦ he.ge) ω
  refine ⟨φ, C, ⟨hφpred, exists_binomial_holding_bound (by simp [φ]) hφpred,
    fun n _ ↦ (hA n).neg, hC₀, hCinc, hdom⟩, fun n _ ↦ hvalue n, fun ω ↦ ?_⟩
  let τ := snellContactOn Q flipFiltration dates Z N ω
  have hflat (n : ℕ) (hn : n ≤ τ) : C n ω = 0 := by
    induction n with
    | zero => simp [hC₀]
    | succ n ih =>
      have hn' : n < τ := Nat.lt_of_succ_le hn
      rw [hCstep, snellContactOn_before N n ω hn', sub_self, add_zero]
      exact ih hn'.le
  refine ⟨hflat, ?_⟩
  have ht : U τ ω = Z τ ω := (snellContactOn_spec (P := Q) (𝓕 := flipFiltration)
    (E := dates) (Z := Z) N ω).2
  simpa only [hflat τ le_rfl, sub_zero, ht] using hvalue τ ω

/-- In the binomial tree, the Bermudan price is the least capital for an exercise hedge
trading on the full date grid with consumption. -/
theorem bermudanPrice_isLeast_exerciseSuperhedge {u d r S₀ : ℝ} (h : BinomialNoArb u d r)
    (hS₀ : S₀ ≠ 0) {q : ℝ≥0} (hq : q ≤ 1) (hqcrr : crrUpProb u d r = q)
    (g : ℝ → ℝ) (E : Set ℕ) (N : ℕ) :
    IsLeast {x | ∃ φ C, IsExerciseSuperhedge flipFiltration (discountedSpot S₀ u d r)
      {n | N - n ∈ E} (binomialExerciseReward S₀ u d r g) N x φ C}
      (bermudanPrice E u d r g N S₀) := by
  obtain ⟨φ, C, hH, -, -⟩ := bermudanPrice_hedgeWithConsumption h hS₀ hq hqcrr g E N
  obtain ⟨hq₀, hq₁⟩ := riskNeutralProb_strict h hqcrr
  let Q := coinFlipMeasure q hq
  have hQ : IsEMM flipFiltration Q (discountedSpot S₀ u d r) N Q :=
    IsEMM.of_martingale (martingale_discountedSpot h S₀ hq hqcrr) .rfl .rfl N
  refine ⟨⟨φ, C, hH⟩, ?_⟩
  rintro x ⟨ψ, D, hD⟩
  exact hD.initialSnellValue_le hQ
    (fun n ↦ (binomialExerciseReward_pathAdaptedAt S₀ u d r g n).integrable Q)
    (binomialSnell_initial hq₀ hq₁ hqcrr S₀ g E N)

namespace Contracts.Binomial

/-- At a grid date, the market's discounted exercise payoff is the put reward of the tree. -/
theorem exerciseValue_europeanPutPayoff_at_gridDate {u d r h : ℝ} (hh : 0 ≤ h)
    (P : Measure (ℕ → Bool)) (S₀ K : ℝ) {t : ℝ≥0} {n : ℕ} (ht : (t : ℝ) / h = n) :
    (market P S₀ u d r hh).exerciseValue (europeanPutPayoff K) t =
      binomialExerciseReward S₀ u d r (fun S ↦ max (K - S) 0) n := by
  simp only [exerciseValue_market_europeanPutPayoff, ht, Nat.floor_natCast, binomialExerciseReward]

/-- The American put price in the binomial market is the cost of the least grid hedge
that covers the discounted put at every exercise date. -/
theorem americanPrice_isLeast_exerciseSuperhedge {u d r S₀ h : ℝ} (hh : 0 < h)
    (hna : BinomialNoArb u d r) (hS₀ : S₀ ≠ 0) {q : ℝ≥0} (hq : q ≤ 1)
    (hqcrr : crrUpProb u d r = q) (P : Measure (ℕ → Bool)) (K : ℝ) (T : ℝ≥0) :
    IsLeast {x | ∃ φ C, IsExerciseSuperhedge flipFiltration (discountedSpot S₀ u d r)
      Set.univ (binomialExerciseReward S₀ u d r (fun S ↦ max (K - S) 0))
      ⌊(T : ℝ) / h⌋₊ x φ C}
      ((market P S₀ u d r hh.le).americanPrice (coinFlipMeasure q hq) (europeanPutPayoff K) T) := by
  rw [americanPrice_market_europeanPutPayoff hh hq hqcrr P S₀ K T]
  simpa only [Set.mem_univ, Set.setOf_true, americanPrice] using
    bermudanPrice_isLeast_exerciseSuperhedge hna hS₀ hq hqcrr
      (fun S ↦ max (K - S) 0) Set.univ ⌊(T : ℝ) / h⌋₊

end Contracts.Binomial

end MathFinLib
