/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FiniteMarket
public import MathFinLib.Risk.AcceptanceSet
public import MathFinLib.Risk.Coherent
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology

/-!
# The superhedging price is a coherent risk measure

In the one-period finite-state market with excess-return matrix `z : ι → Ω → ℝ`
(`Pricing/SuperhedgingDuality.lean`), the **superhedging price** of a claim `Y` (a liability
paying `Yₙ` in state `n`) is the least initial capital `x` for which some portfolio `θ` makes the
terminal wealth `x + ∑ₘ θₘ zₘₙ` dominate `Y` in every state. Read as a *loss*, `Y` is charged the
capital that makes it acceptable, which is the library's convention for a coherent risk measure
(`IsCoherentRiskMeasure`: a larger loss is worse, `ρ (Y + m) = ρ Y + m`).

A superreplicating capital always exists (the claim's absolute value summed over states, with no
portfolio), and a martingale probability vector `q` bounds every such capital below by `∑ qₙ Yₙ`
(`emm_le_superReplication`), so with such a vector the infimum is a genuine real greatest lower
bound. That hypothesis, `(martingaleProbVectors z).Nonempty`, is weaker than
no arbitrage (`martingaleProbVectors_nonempty_of_not_hasArbitrage`), because a martingale
probability vector may vanish on a state.

Superhedging is a pointwise-in-states notion, so it is monotone for the pointwise order only. The
axioms of `IsCoherentRiskMeasure` ask monotonicity almost surely; for them to hold the reference
measure `P` on the states must charge every state (`hP : ∀ n, P {n} ≠ 0`).

The **duality** follows by separating a point `(0, b)`, for a capital `b` strictly above the
martingale prices, from the compact convex hull of the return–payoff pairs. The separating
functional gives a superhedge at cost `b`. Weak duality then identifies the infimum of
superhedging capitals with the supremum of martingale prices (`superhedgingPrice_isLUB`).
This upper-expectation representation supplies coherence and the martingale probability
vectors are precisely its representing set (`representingSet_superhedgingPrice`).

## Main definitions

* `superhedgingPrice`: the least capital that superreplicates a claim,
  `sInf {x | ∃ θ, SuperReplicates z Y x θ}`.

## Main results

* `MathFinLib.isCoherentRiskMeasure_superhedgingPrice`: the superhedging price is a coherent risk
  measure of the claim, viewed as a loss.
* `MathFinLib.representingSet_superhedgingPrice`: the representing set of the superhedging price is
  `martingaleProbVectors z`.
* `MathFinLib.superhedgingPrice_isLUB`: **superhedging duality**, the superhedging price is the
  least
  upper bound of the prices `∑ qₙ Yₙ` over the martingale probability vectors `q`.
* `MathFinLib.le_superhedgingPrice`: the price under every martingale probability vector is a lower
  bound of the superhedging price.
* `MathFinLib.Market.IsPricingMeasure.price_pay_le_superhedgingPrice`: the joint with `Market`: the
  price of a payment under a pricing measure of a finite-state market is at most the superhedging
  price of its deflated payoff, in the deflated excess returns `Market.excessReturn`
  (`Market.IsPricingMeasure.mem_martingaleProbVectors`).
* `MathFinLib.Market.IsPricingMeasure.price_pay_eq_superhedgingPrice`: the equality when the
  terminal asset payoffs span all states.
* `MathFinLib.martingaleProbVectors_nonempty_of_not_hasArbitrage`: no arbitrage supplies the
  hypothesis.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.3 and §7.1
* [P. Artzner et al., *Coherent measures of risk*][ArtznerDelbaenEberHeath1999]

## Tags

superhedging, super-replication, superhedging price, coherent risk measure, martingale
probability vector, capital requirement, MSC 91G20, MSC 91G70, JEL G13, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped NNReal Matrix

variable {ι Ω : Type*} [Fintype ι]
  {z : ι → Ω → ℝ} {Y Y' : Ω → ℝ} {x x' : ℝ} {θ θ' : ι → ℝ}

/-- The **superhedging price** of a claim `Y` in the market `z` is the infimum of
the initial capitals from which some portfolio superreplicates `Y`.
With finitely many states the set of capitals is nonempty. A martingale probability
vector bounds it below (`le_superhedgingPrice`), and without a lower bound the real `sInf` would
return the junk value `0`. -/
noncomputable def superhedgingPrice (z : ι → Ω → ℝ) (Y : Ω → ℝ) : ℝ :=
  sInf {x | ∃ θ, SuperReplicates z Y x θ}

namespace SuperReplicates

/-- A superreplicating portfolio of a larger claim superreplicates the smaller one. -/
lemma mono (hY : Y ≤ Y') (h : SuperReplicates z Y' x θ) : SuperReplicates z Y x θ :=
  fun n ↦ (hY n).trans (h n)

/-- Adding the constant `m` to a claim adds `m` to its superreplicating capital. -/
lemma add_const (h : SuperReplicates z Y x θ) (m : ℝ) :
    SuperReplicates z (fun n ↦ Y n + m) (x + m) θ :=
  fun n ↦ by linarith [h n]

/-- Subtracting the constant `m` from a claim's superreplicating capital: the converse of
`add_const`. -/
lemma sub_const {m : ℝ} (h : SuperReplicates z (fun n ↦ Y n + m) x θ) :
    SuperReplicates z Y (x - m) θ :=
  fun n ↦ by linarith [h n]

/-- Scaling a claim by `c ≥ 0` scales its superreplicating capital and portfolio by `c`. -/
lemma smul (h : SuperReplicates z Y x θ) {c : ℝ} (hc : 0 ≤ c) :
    SuperReplicates z (fun n ↦ c * Y n) (c * x) (c • θ) := fun n ↦ by
  simp only [Matrix.smul_vecMul c θ z, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (h n) hc]

/-- Superreplicating two claims superreplicates their sum, at the sum of the capitals. -/
lemma add (h : SuperReplicates z Y x θ) (h' : SuperReplicates z Y' x' θ') :
    SuperReplicates z (fun n ↦ Y n + Y' n) (x + x') (θ + θ') := fun n ↦ by
  simp only [Matrix.add_vecMul z θ θ', Pi.add_apply]
  linarith [h n, h' n]

end SuperReplicates

section FiniteStates

variable [Finite Ω]

variable (z Y) in
/-- Every claim is superreplicated by some capital: the sum of its absolute values, with no
portfolio. -/
lemma exists_superReplicates : ∃ x θ, SuperReplicates z Y x θ := by
  let _ := Fintype.ofFinite Ω
  refine ⟨∑ n, |Y n|, 0, fun n ↦ ?_⟩
  have h := Finset.single_le_sum (f := fun n ↦ |Y n|) (fun i _ ↦ abs_nonneg (Y i))
    (Finset.mem_univ n)
  simpa [Matrix.zero_vecMul z] using (le_abs_self (Y n)).trans h

/-- A lower bound of every superreplicating capital is a lower bound of the superhedging price. -/
lemma le_superhedgingPrice_of_forall {a : ℝ}
    (h : ∀ x θ, SuperReplicates z Y x θ → a ≤ x) : a ≤ superhedgingPrice z Y := by
  obtain ⟨x, θ, hs⟩ := exists_superReplicates z Y
  exact le_csInf ⟨x, θ, hs⟩ fun _ ⟨θ, hθ⟩ ↦ h _ θ hθ

end FiniteStates

variable [Fintype Ω]

/-- **The price under a martingale probability vector bounds the superhedging price from below**:
`∑ qₙ Yₙ ≤ superhedgingPrice z Y` for every `q` in `martingaleProbVectors z`, so in particular for
every equivalent martingale measure. This is `emm_le_superReplication` passed to the infimum of
the superreplicating capitals. -/
theorem le_superhedgingPrice {q : Ω → ℝ} (hq : q ∈ martingaleProbVectors z)
    (Y : Ω → ℝ) : ∑ n, q n * Y n ≤ superhedgingPrice z Y :=
  le_superhedgingPrice_of_forall fun _ _ h ↦ emm_le_superReplication z Y hq h

/-- The superhedging price is at most every superreplicating capital, when a martingale
probability vector bounds the capitals below. -/
theorem superhedgingPrice_le (hz : (martingaleProbVectors z).Nonempty)
    (h : SuperReplicates z Y x θ) : superhedgingPrice z Y ≤ x := by
  obtain ⟨q, hq⟩ := hz
  exact csInf_le ⟨∑ n, q n * Y n, fun _ ⟨_, hθ⟩ ↦ emm_le_superReplication z Y hq hθ⟩ ⟨θ, h⟩

/-- No arbitrage supplies a martingale probability vector (the multi-state FTAP). -/
theorem martingaleProbVectors_nonempty_of_not_hasArbitrage {M N : ℕ} [NeZero N]
    {z : Fin M → Fin N → ℝ} (hNA : ¬ HasArbitrageMultiState z) :
    (martingaleProbVectors z).Nonempty :=
  let ⟨q, hq, _⟩ :=
    (hasEMMMultiState_iff_exists_pos_mem z).mp (hasEMM_multi_of_not_hasArbitrage z hNA)
  ⟨q, hq⟩

/-- **Monotonicity**: a pointwise larger claim has the larger superhedging price. -/
theorem superhedgingPrice_mono (hz : (martingaleProbVectors z).Nonempty) (h : Y ≤ Y') :
    superhedgingPrice z Y ≤ superhedgingPrice z Y' :=
  le_superhedgingPrice_of_forall fun _ _ hs ↦ superhedgingPrice_le hz (hs.mono h)

/-- **Cash invariance**: adding `m` to the claim adds `m` to its superhedging price. -/
theorem superhedgingPrice_add_const (hz : (martingaleProbVectors z).Nonempty) (Y : Ω → ℝ)
    (m : ℝ) : superhedgingPrice z (fun n ↦ Y n + m) = superhedgingPrice z Y + m := by
  refine le_antisymm ?_ ?_
  · have : superhedgingPrice z (fun n ↦ Y n + m) - m ≤ superhedgingPrice z Y :=
      le_superhedgingPrice_of_forall fun x θ hs ↦ by
        linarith [superhedgingPrice_le hz (hs.add_const m)]
    linarith
  · exact le_superhedgingPrice_of_forall fun x θ hs ↦ by
      linarith [superhedgingPrice_le hz hs.sub_const]

/-- **Positive homogeneity**: `superhedgingPrice (c Y) = c · superhedgingPrice Y` for `c ≥ 0`. -/
theorem superhedgingPrice_smul (hz : (martingaleProbVectors z).Nonempty) (Y : Ω → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    superhedgingPrice z (fun n ↦ c * Y n) = c * superhedgingPrice z Y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨q, hq⟩ := hz
    have h0 : (fun n ↦ (0 : ℝ) * Y n) = 0 := funext fun n ↦ zero_mul _
    rw [h0, zero_mul]
    exact le_antisymm
      (superhedgingPrice_le ⟨q, hq⟩ (x := 0) (θ := 0) fun n ↦ by simp [Matrix.zero_vecMul z])
      (by simpa using le_superhedgingPrice hq 0)
  · refine le_antisymm ?_ ?_
    · have : superhedgingPrice z (fun n ↦ c * Y n) / c ≤ superhedgingPrice z Y :=
        le_superhedgingPrice_of_forall fun x θ hs ↦ by
          rw [div_le_iff₀ hc]
          linarith [superhedgingPrice_le hz (hs.smul hc.le)]
      linarith [(div_le_iff₀ hc).1 this]
    · refine le_superhedgingPrice_of_forall fun x θ hs ↦ ?_
      have hs' := hs.smul (inv_nonneg.2 hc.le)
      simp only [inv_mul_cancel_left₀ hc.ne'] at hs'
      calc c * superhedgingPrice z Y ≤ c * (c⁻¹ * x) :=
            mul_le_mul_of_nonneg_left (superhedgingPrice_le hz hs') hc.le
        _ = x := mul_inv_cancel_left₀ hc.ne' x

/-- **Subadditivity**: the superhedging price of a sum is at most the sum of the prices. -/
theorem superhedgingPrice_add_le (hz : (martingaleProbVectors z).Nonempty) (Y Y' : Ω → ℝ) :
    superhedgingPrice z (fun n ↦ Y n + Y' n) ≤ superhedgingPrice z Y + superhedgingPrice z Y' := by
  have : superhedgingPrice z (fun n ↦ Y n + Y' n) - superhedgingPrice z Y' ≤
      superhedgingPrice z Y :=
    le_superhedgingPrice_of_forall fun x θ hs ↦ by
      have : superhedgingPrice z (fun n ↦ Y n + Y' n) - x ≤ superhedgingPrice z Y' :=
        le_superhedgingPrice_of_forall fun x' θ' hs' ↦ by
          linarith [superhedgingPrice_le hz (hs.add hs')]
      linarith
  linarith

/-- **The representing set of the superhedging price is the set of martingale probability
vectors.** A vector pricing every claim of nonpositive superhedging price at most `0` is a
martingale vector: the gain `∑ₘ θₘ zₘ·` of a portfolio `θ` is superreplicated at capital `0` by
`θ`, so `q` prices it at most `0`, and applying this to `±` a basis vector gives
`∑ₙ qₙ zₘₙ = 0`. Conversely a martingale vector prices a claim at most its superhedging price
(`le_superhedgingPrice`). -/
theorem representingSet_superhedgingPrice (hz : (martingaleProbVectors z).Nonempty) :
    representingSet (superhedgingPrice z) = martingaleProbVectors z := by
  classical
  ext q
  refine ⟨fun ⟨hq0, hq1, hq⟩ ↦ ⟨hq0, hq1, fun m ↦ ?_⟩, fun hq ↦ ⟨hq.1, hq.2.1, fun Z hZ ↦ ?_⟩⟩
  · have key (θ : ι → ℝ) : ∑ n, q n * ∑ m, θ m * z m n ≤ 0 :=
      hq (fun n ↦ ∑ m, θ m * z m n)
        (superhedgingPrice_le hz (x := 0) (θ := θ) fun n ↦ (zero_add _).ge)
    have hsingle (c : ℝ) : ∑ n, q n * ∑ m', (Pi.single m c : ι → ℝ) m' * z m' n =
        c * ∑ n, q n * z m n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_eq_single m (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, zero_mul])
        fun h ↦ absurd (Finset.mem_univ m) h, Pi.single_eq_same]
      ring
    have h1 := key (Pi.single m 1)
    have h2 := key (Pi.single m (-1))
    rw [hsingle] at h1 h2
    linarith
  · exact (le_superhedgingPrice hq Z).trans hZ

private theorem exists_superReplicates_of_strict_price_bound
    (hz : (martingaleProbVectors z).Nonempty) (Y : Ω → ℝ) (b : ℝ)
    (hb : ∀ q ∈ martingaleProbVectors z, (∑ ω, q ω * Y ω) < b) :
    ∃ θ, SuperReplicates z Y b θ := by
  classical
  let row (ω : Ω) : (ι → ℝ) × ℝ := (fun i ↦ z i ω, Y ω)
  let K := convexHull ℝ (Set.range row)
  let cash (r : ℝ) : (ι → ℝ) × ℝ := (0, r)
  have hnot : cash b ∉ K := by
    intro h
    change cash b ∈ convexHull ℝ (Set.range row) at h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s, a, ha, ha₁, heq⟩ := h
    rw [Finset.affineCombination_eq_linear_combination s row a ha₁] at heq
    let q (ω : Ω) := if ω ∈ s then a ω else 0
    have hsum (g : Ω → ℝ) : ∑ ω, q ω * g ω = ∑ ω ∈ s, a ω * g ω := by
      rw [← Finset.sum_subset s.subset_univ]
      · exact Finset.sum_congr rfl fun ω hω ↦ by simp [q, hω]
      · intro ω _ hω
        simp [q, hω]
    have hq : q ∈ martingaleProbVectors z := by
      refine ⟨fun ω ↦ by by_cases hω : ω ∈ s <;> simp [q, hω, ha], ?_, fun i ↦ ?_⟩
      · have h := hsum (fun _ ↦ 1)
        simp only [mul_one] at h
        exact h.trans ha₁
      · rw [hsum]
        simpa [row, cash, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrArg (fun v : (ι → ℝ) × ℝ ↦ v.1 i) heq
    have hy : ∑ ω, q ω * Y ω = b := by
      rw [hsum]
      simpa [row, cash, Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd heq
    exact (hb q hq).ne hy
  obtain ⟨f, d, hK, hd⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range row).isCompact_convexHull ℝ).isClosed hnot
  let g : StrongDual ℝ (ι → ℝ) := f.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)
  let k := f (cash 1)
  have hsplit (v : ι → ℝ) (r : ℝ) : f (v, r) = g v + r * k := by
    have hv : (v, r) = (v, (0 : ℝ)) + r • cash 1 := by simp [cash]
    rw [hv, map_add, map_smul]
    rfl
  have hk : 0 < k := by
    obtain ⟨q, hq⟩ := hz
    let p := ∑ ω, q ω * Y ω
    have hpoint : cash p ∈ K := by
      have heq : Finset.univ.affineCombination ℝ row q = cash p := by
        rw [Finset.affineCombination_eq_linear_combination Finset.univ row q hq.2.1]
        apply Prod.ext
        · funext i
          simpa [row, cash, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            using hq.2.2 i
        · simp [row, cash, p, Prod.snd_sum, smul_eq_mul]
      exact heq ▸ affineCombination_mem_convexHull (fun ω _ ↦ hq.1 ω) hq.2.1
    have hsep : p * k < b * k := by
      simpa [cash, hsplit] using (hK _ hpoint).trans hd
    have hpos : 0 < b - p := sub_pos.2 (hb q hq)
    by_contra! hk'
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hk']
  let θ (i : ι) := -g (Pi.single i 1) / k
  refine ⟨θ, fun ω ↦ ?_⟩
  have hsep : g (fun i ↦ z i ω) + Y ω * k < b * k := by
    simpa [row, cash, hsplit] using
      (hK _ (subset_convexHull ℝ _ ⟨ω, rfl⟩)).trans hd
  rw [functional_eq_sum_single] at hsep
  have hθ : (θ ᵥ* z) ω = -(∑ i, z i ω * g (Pi.single i 1)) / k := by
    change (∑ i, θ i * z i ω) = _
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [θ]; ring
  rw [hθ]
  have hmul : (Y ω - b) * k ≤ -(∑ i, z i ω * g (Pi.single i 1)) := by
    linarith
  linarith [(le_div_iff₀ hk).2 hmul]

/-- **Superhedging duality.** The finite-state superhedging price is the least upper bound
of martingale expectations. A capital strictly above all of them yields a superhedge by
separating its return–payoff point from the convex hull of the state points. -/
theorem superhedgingPrice_isLUB (hz : (martingaleProbVectors z).Nonempty) (Y : Ω → ℝ) :
    IsLUB ((fun q ↦ ∑ n, q n * Y n) '' martingaleProbVectors z) (superhedgingPrice z Y) := by
  refine ⟨?_, fun b hb ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact le_superhedgingPrice hq Y
  · obtain ⟨θ, hθ⟩ := exists_superReplicates_of_strict_price_bound hz Y (b + ε)
      fun q hq ↦ (hb ⟨q, hq, rfl⟩).trans_lt (lt_add_of_pos_right _ hε)
    exact superhedgingPrice_le hz hθ

/-- **The superhedging price is a coherent risk measure.** For a full-support reference
measure, finite-state duality represents it by the upper expectation over the martingale
probability vectors. -/
theorem isCoherentRiskMeasure_superhedgingPrice [MeasurableSpace Ω]
    (hz : (martingaleProbVectors z).Nonempty) {P : Measure Ω} (hP : ∀ n, P {n} ≠ 0) :
    IsCoherentRiskMeasure P (superhedgingPrice z) :=
  coherentRisk_of_isLUB_probabilityVectors hP (A := martingaleProbVectors z)
    (fun _ hq ↦ ⟨hq.1, hq.2.1⟩)
    (superhedgingPrice_isLUB hz)

/-! ### The joint with `Market`: a pricing measure prices below the superhedging price -/

section MarketBridge

open MathFinLib.Contracts

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- **The state-price value of a claim is at most its superhedging price.** In a market on finitely
many states with a pricing measure `Q` up to `T` and deterministic initial numéraire and prices,
the price of the payment `Y` at `T`, `∑ ω, (N 0 / N T)(ω) Q {ω} Y ω` (`Market.statePrice`), is at
most the superhedging price of the deflated claim `(N 0 / N T) Y` in the deflated excess returns:
no portfolio superreplicates it more cheaply. -/
theorem Market.IsPricingMeasure.statePricePricing_le_superhedgingPrice
    {mk : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : mk.IsPricingMeasure T Q) {n₀ : ℝ} (hN₀ : ∀ ω, mk.numeraire 0 ω = n₀) {pr : ι → ℝ}
    (hpr : ∀ k ω, mk.asset k 0 ω = pr k) (Y : Ω → ℝ) :
    statePricePricing Finset.univ (mk.statePrice Q T) Y ≤
      superhedgingPrice (mk.excessReturn T pr) fun ω ↦ mk.deflator T ω * Y ω := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_))
    (le_superhedgingPrice (hQ.mem_martingaleProbVectors hN₀ hpr) fun ω ↦ mk.deflator T ω * Y ω)
  simp only [Market.statePrice]
  ring

omit [Fintype Ω] in
/-- **A contract's market price is at most the superhedging price of its payoff**: for a payment of
`a` at `T`, `mk.price Q (.pay T a)` is at most the superhedging price, in the deflated excess
returns, of the deflated payoff `(N 0 / N T) a`. The market price under any pricing measure `Q`
is a lower bound of the cost of every superreplication, which is the one-sided half of the duality
`superhedgingPrice_isLUB`. -/
theorem Market.IsPricingMeasure.price_pay_le_superhedgingPrice [Finite Ω]
    {mk : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : mk.IsPricingMeasure T Q) {n₀ : ℝ} (hN₀ : ∀ ω, mk.numeraire 0 ω = n₀) {pr : ι → ℝ}
    (hpr : ∀ k ω, mk.asset k 0 ω = pr k) (a : Payoff ι) :
    mk.price Q (.pay T a) ≤ superhedgingPrice (mk.excessReturn T pr)
      fun ω ↦ mk.deflator T ω * a.eval (scenarioAt mk.asset ω) := by
  let _ := Fintype.ofFinite Ω
  have := hQ.isProb
  rw [Market.price_pay_eq_statePricePricing]
  exact hQ.statePricePricing_le_superhedgingPrice hN₀ hpr _

/-- When terminal asset payoffs span the states, the price of a payment equals its
buy-and-hold superhedging capital. Every fair probability vector agrees with the
weights of the pricing measure. -/
theorem Market.IsPricingMeasure.price_pay_eq_superhedgingPrice
    {mk : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}
    (hQ : mk.IsPricingMeasure T Q) {n₀ : ℝ} {pr : ι → ℝ}
    (hComplete : mk.IsFiniteComplete T n₀ pr) (a : Payoff ι) :
    mk.price Q (.pay T a) = superhedgingPrice (mk.excessReturn T pr)
      fun ω ↦ mk.deflator T ω * a.eval (scenarioAt mk.asset ω) := by
  have := hQ.isProb
  have hq := hQ.mem_martingaleProbVectors hComplete.numeraire_zero hComplete.asset_zero
  let Y (ω : Ω) := mk.deflator T ω * a.eval (scenarioAt mk.asset ω)
  have hprice : mk.price Q (.pay T a) = ∑ ω, Q.real {ω} * Y ω := by
    rw [Market.price_pay_eq_statePricePricing]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [Market.statePrice, Y]; ring
  have hlo := hQ.price_pay_le_superhedgingPrice hComplete.numeraire_zero hComplete.asset_zero a
  refine hlo.antisymm ((superhedgingPrice_isLUB ⟨_, hq⟩ Y).2 ?_)
  rintro v ⟨q, hq', rfl⟩
  rw [hComplete.martingaleProbVector_eq hq' hq, hprice]

end MarketBridge

end MathFinLib
