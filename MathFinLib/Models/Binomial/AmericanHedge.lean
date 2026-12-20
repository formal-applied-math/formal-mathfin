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

* `isCompleteMarket_discountedSpot_flipFiltration`: replication of every terminal claim
  measurable in the observed flips, under any reference law on paths.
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

/-- The discounted exercise reward at a tree date depends only on the observed flips. -/
theorem binomialExerciseReward_pathAdaptedAt (S₀ u d r : ℝ) (g : ℝ → ℝ) (n : ℕ) :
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
    | zero => simp [hφ₀]
    | succ n =>
      refine stronglyMeasurable_flipFiltration_iff.1 (hφ n hn) _ _ fun k hk ↦ ?_
      simp [padFlips, flips, hk.trans_le (Nat.le_of_succ_le hn)]
  simpa only [vals, hsame] using hnode

private theorem riskNeutralProb_strict {u d r : ℝ} {q : ℝ≥0} (h : BinomialNoArb u d r)
    (hqcrr : crrUpProb u d r = q) : 0 < q ∧ q < 1 := by
  have hq := crrUpProb_mem_Ioo h
  rw [hqcrr] at hq
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

/-- At the initial date the scheduled Snell envelope equals the corresponding tree price. -/
theorem snellEnvelope_binomialExerciseReward_zero {u d r : ℝ} {q : ℝ≥0} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hqcrr : crrUpProb u d r = q) (S₀ : ℝ) (g : ℝ → ℝ) (E : Set ℕ) (N : ℕ) :
    snellEnvelope (coinFlipMeasure q hq₁.le) flipFiltration {n | N - n ∈ E}
      (binomialExerciseReward S₀ u d r g) N 0 = fun _ ↦ bermudanPrice E u d r g N S₀ := by
  have hZ : Adapted flipFiltration (binomialExerciseReward S₀ u d r g) := fun n ↦
    (stronglyMeasurable_flipFiltration_iff.2
      (binomialExerciseReward_pathAdaptedAt S₀ u d r g n)).measurable
  have hv : PathAdaptedAt 0 (fun _ : ℕ → Bool ↦ bermudanPrice E u d r g N S₀) :=
    fun _ _ _ ↦ rfl
  funext ω
  refine PathAdaptedAt.eq_of_ae_eq hq₀ hq₁ (stronglyMeasurable_flipFiltration_iff.1
    (snellEnvelope_stronglyAdapted hZ N 0)) hv ?_ ω
  change snellEnvelope (coinFlipMeasure q hq₁.le) flipFiltration {n | N - n ∈ E}
    (fun n ω ↦ Real.exp (-r * n) * g (spotPath S₀ u d n ω)) N 0 =ᵐ[coinFlipMeasure q hq₁.le]
    fun _ ↦ bermudanPrice E u d r g N S₀
  simpa [spotPath] using
    snellEnvelope_discounted_bermudanPrice (E := E) hq₁.le u d r g S₀ hqcrr (Nat.zero_le N)

/-- Each nonempty event determined by finitely many flips has positive risk-neutral mass
when both branches have positive probability. -/
theorem coinFlipMeasure_eq_empty_of_flipFiltration_null {q : ℝ≥0} (hq₀ : 0 < q) (hq₁ : q < 1)
    (N : ℕ) (A : Set (ℕ → Bool)) (hA : MeasurableSet[flipFiltration N] A)
    (hnull : coinFlipMeasure q hq₁.le A = 0) : A = ∅ := by
  obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ ?_
  have hsub : flips N ⁻¹' {flips N ω} ⊆ flips N ⁻¹' B := by
    intro ω' (hω' : flips N ω' = flips N ω)
    change flips N ω' ∈ B
    rwa [hω']
  exact (coinFlipMeasure_flips_preimage_pos hq₀ hq₁ N (flips N ω)).ne'
    (measure_mono_null hsub hnull)

/-- The discounted spot makes the flip-filtration market complete at every finite horizon.
Terminal replication is pointwise, so completeness holds under any reference law on paths. -/
theorem isCompleteMarket_discountedSpot_flipFiltration {u d r S₀ : ℝ} (h : BinomialNoArb u d r)
    (hS₀ : S₀ ≠ 0) {q : ℝ≥0} (hq : q ≤ 1) (hqcrr : crrUpProb u d r = q)
    (P : Measure (ℕ → Bool)) (N : ℕ) :
    IsCompleteMarket flipFiltration P (discountedSpot S₀ u d r) N := by
  intro Y hYm _
  let Q := coinFlipMeasure q hq
  have hY : PathAdaptedAt N Y := stronglyMeasurable_flipFiltration_iff.1 hYm
  obtain ⟨ψ, hψ, hrep⟩ := binomial_replication_of_pathAdaptedAt h hS₀ hq hqcrr hY (hY.integrable Q)
  let φ (n : ℕ) : (ℕ → Bool) → ℝ := if n = 0 then 0 else ψ n
  have hφ (n : ℕ) : φ (n + 1) = ψ (n + 1) := by simp [φ]
  have hpred (n : ℕ) (_ : n < N) : StronglyMeasurable[flipFiltration n] (φ (n + 1)) :=
    (hφ n).symm ▸ hψ n
  refine ⟨∫ ω, Y ω ∂Q, φ, hpred, exists_binomial_holding_bound (by simp [φ]) hpred,
    ae_of_all _ fun ω ↦ ?_⟩
  have hgain : martingaleTransform φ (discountedSpot S₀ u d r) N ω =
      martingaleTransform ψ (discountedSpot S₀ u d r) N ω :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hφ i]
  change Y ω = (∫ ω', Y ω' ∂Q) + martingaleTransform φ (discountedSpot S₀ u d r) N ω
  rw [hgain]
  exact hrep ω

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
  have hQ : IsEMM flipFiltration Q (discountedSpot S₀ u d r) N Q :=
    IsEMM.of_martingale (martingale_discountedSpot h S₀ hq hqcrr) .rfl .rfl N
  have hc := isCompleteMarket_discountedSpot_flipFiltration h hS₀ hq hqcrr Q N
  have hzero : U 0 = fun _ ↦ v := snellEnvelope_binomialExerciseReward_zero hq₀ hq₁ hqcrr S₀ g E N
  obtain ⟨φ, hH, hvalue, hcontact⟩ := hQ.exists_exerciseSuperhedge_of_isCompleteMarket hc hZa hZi
    (coinFlipMeasure_eq_empty_of_flipFiltration_null hq₀ hq₁ N) hzero
  exact ⟨φ, -predictablePart U flipFiltration Q, hH, hvalue, hcontact⟩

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
    (snellEnvelope_binomialExerciseReward_zero hq₀ hq₁ hqcrr S₀ g E N)

namespace Contracts.Binomial

/-- At a grid date, the market's discounted exercise payoff is the put reward of the tree. -/
theorem exerciseValue_europeanPutPayoff_at_gridDate {u d r h : ℝ} (hh : 0 ≤ h)
    (P : Measure (ℕ → Bool)) (S₀ K : ℝ) {t : ℝ≥0} {n : ℕ} (ht : (t : ℝ) / h = n) :
    (market P S₀ u d r hh).exerciseValue (europeanPutPayoff K) t =
      binomialExerciseReward S₀ u d r (fun S ↦ max (K - S) 0) n := by
  simp only [exerciseValue_market_europeanPutPayoff, ht, Nat.floor_natCast]
  rfl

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
  simpa only [Set.mem_univ, Set.ofPred_true, americanPrice] using
    bermudanPrice_isLeast_exerciseSuperhedge hna hS₀ hq hqcrr
      (fun S ↦ max (K - S) 0) Set.univ ⌊(T : ℝ) / h⌋₊

end Contracts.Binomial

end MathFinLib
