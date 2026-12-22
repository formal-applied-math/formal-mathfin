/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FiniteMarket
public import MathFinLib.Pricing.UpperPrice
public import MathFinLib.Risk.AcceptanceSet
public import MathFinLib.Risk.Coherent
public import MathFinLib.Risk.HedgedRisk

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

The **duality** is the worst-case case of `Risk/HedgedRisk.lean`: the superhedging price is the
least worst-case loss left after trading (`superhedgingPrice_eq_hedgedRisk`), and the duality for
coherent risk after hedging identifies it with the supremum of martingale prices
(`superhedgingPrice_isLUB`). This upper-expectation representation supplies coherence, and the
martingale probability vectors are precisely its representing set
(`representingSet_superhedgingPrice`).

## Main definitions

* `superhedgingPrice`: the least capital that superreplicates a claim,
  `sInf {x | ∃ θ, SuperReplicates z Y x θ}`.

## Main results

* `MathFinLib.isCoherentRiskMeasure_superhedgingPrice`: the superhedging price is a coherent risk
  measure of the claim, viewed as a loss.
* `MathFinLib.representingSet_superhedgingPrice`: the representing set of the superhedging price is
  `martingaleProbVectors z`.
* `MathFinLib.superhedgingPrice_eq_hedgedRisk`: the superhedging price is the hedged worst-case
  loss.
* `MathFinLib.superhedgingPrice_isLUB`: **superhedging duality**, the superhedging price is the
  least
  upper bound of the prices `∑ qₙ Yₙ` over the martingale probability vectors `q`.
* `MathFinLib.le_superhedgingPrice`: the price under every martingale probability vector is a lower
  bound of the superhedging price.
* `MathFinLib.Market.exists_coherentRisk_eq_superPrice`: on finitely many states the upper price
  of a contract over a nonempty family of pricing measures is a coherent risk measure of its
  deflated payoff.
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

omit [Fintype Ω] in
/-- The capitals from which some portfolio superreplicates a claim are those from which some
gain in the span of the excess returns dominates it. -/
theorem setOf_superReplicates_eq (z : ι → Ω → ℝ) (Y : Ω → ℝ) :
    {x | ∃ θ, SuperReplicates z Y x θ} =
      {x | ∃ g ∈ Submodule.span ℝ (Set.range (Matrix.of z).row), ∀ ω, Y ω ≤ x + g ω} := by
  rw [← range_vecMulLinear]
  ext x
  exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨_, ⟨θ, rfl⟩, hθ⟩, fun ⟨_, ⟨θ, rfl⟩, h⟩ ↦ ⟨θ, h⟩⟩

/-- **The superhedging price is the hedged worst-case loss** over the gains spanned by the excess
returns. -/
theorem superhedgingPrice_eq_hedgedRisk [Nonempty Ω] (hz : (martingaleProbVectors z).Nonempty)
    (Y : Ω → ℝ) :
    superhedgingPrice z Y =
      hedgedRisk worstCase (Submodule.span ℝ (Set.range (Matrix.of z).row)) Y := by
  rw [superhedgingPrice, setOf_superReplicates_eq]
  refine sInf_capital_eq_hedgedRisk_worstCase ?_ Y
  exact (pricingProbVectorsForGains_span_range (Matrix.of z)).symm ▸ hz

/-- **Superhedging duality.** The finite-state superhedging price is the least upper bound of
martingale expectations. It is the duality for coherent risk after hedging
(`hedgedRisk_isLUB`) at the worst-case loss. -/
theorem superhedgingPrice_isLUB (hz : (martingaleProbVectors z).Nonempty) (Y : Ω → ℝ) :
    IsLUB ((fun q ↦ ∑ n, q n * Y n) '' martingaleProbVectors z) (superhedgingPrice z Y) := by
  have : Nonempty Ω := by
    obtain ⟨q, hq⟩ := hz
    exact (Finset.nonempty_of_sum_ne_zero (hq.2.1.trans_ne one_ne_zero)).to_type
  have hR : pricingProbVectorsForGains (Submodule.span ℝ (Set.range (Matrix.of z).row)) =
      martingaleProbVectors z :=
    pricingProbVectorsForGains_span_range (Matrix.of z)
  rw [superhedgingPrice_eq_hedgedRisk hz, ← hR]
  exact hedgedRisk_worstCase_isLUB (hR.symm ▸ hz) Y

/-- **The representing set of the superhedging price is the set of martingale probability
vectors**: the representing set of the hedged worst-case loss (`representingSet_hedgedRisk`). -/
theorem representingSet_superhedgingPrice (hz : (martingaleProbVectors z).Nonempty) :
    representingSet (superhedgingPrice z) = martingaleProbVectors z := by
  have : Nonempty Ω := by
    obtain ⟨q, hq⟩ := hz
    exact (Finset.nonempty_of_sum_ne_zero (hq.2.1.trans_ne one_ne_zero)).to_type
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hρ := worstCase_isCoherent (ι := Ω) (P := Measure.count) fun ω ↦ by simp
  have hR : pricingProbVectorsForGains (Submodule.span ℝ (Set.range (Matrix.of z).row)) =
      martingaleProbVectors z :=
    pricingProbVectorsForGains_span_range (Matrix.of z)
  obtain ⟨q, hq⟩ := hR.symm ▸ hz
  have hq' := (representingSet_worstCase_inter _).ge hq
  rw [funext (superhedgingPrice_eq_hedgedRisk hz),
    representingSet_hedgedRisk hρ (risk_neg_nonneg_of_mem hρ hq'.1 hq'.2),
    representingSet_worstCase_inter, hR]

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

omit [Fintype ι] [Fintype Ω] in
/-- **The upper price is a coherent risk measure.** On finitely many states, with a reference
measure `P` charging every state and a nonempty family of pricing measures, there is one coherent
risk measure `ρ` whose value on the deflated payoff of any contract is the contract's upper price
over the family. The loss is in units of time `0`: a payoff is deflated before `ρ` reads it. -/
theorem Market.exists_coherentRisk_eq_superPrice [Finite Ω] {mk : Market ι Ω} {T : ℝ≥0}
    {A : Set (Measure Ω)} {P : Measure Ω} (hP : ∀ ω, P {ω} ≠ 0)
    (hne : (mk.pricingMeasures T ∩ A).Nonempty) :
    ∃ ρ : (Ω → ℝ) → ℝ, IsCoherentRiskMeasure P ρ ∧ ∀ c : Contract ι,
      mk.superPrice T c A = ρ fun ω ↦
        c.pathPV (fun t ↦ mk.deflator t ω) (scenarioAt mk.asset ω) := by
  let _ := Fintype.ofFinite Ω
  refine ⟨fun X ↦ sSup ((fun Q ↦ ∫ ω, X ω ∂Q) '' (mk.pricingMeasures T ∩ A)), ?_, fun _ ↦ rfl⟩
  refine coherentRisk_of_isLUB_probabilityVectors hP
    (A := (fun Q ω ↦ Q.real {ω}) '' (mk.pricingMeasures T ∩ A)) ?_ fun X ↦ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1.isProb
    exact ⟨fun _ ↦ measureReal_nonneg, (sum_measureReal_singleton Finset.univ).trans (by simp)⟩
  have himage : (fun q ↦ ∑ ω, q ω * X ω) ''
        ((fun Q ω ↦ Q.real {ω}) '' (mk.pricingMeasures T ∩ A)) =
      (fun Q ↦ ∫ ω, X ω ∂Q) '' (mk.pricingMeasures T ∩ A) := by
    rw [Set.image_image]
    refine Set.image_congr fun Q hQ ↦ ?_
    have := hQ.1.isProb
    simp only [integral_fintype (μ := Q) (f := X) .of_finite, smul_eq_mul]
  rw [himage]
  refine isLUB_csSup (hne.image _) ⟨∑ ω, |X ω|, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have := hQ.1.isProb
  refine (integral_mono .of_finite (integrable_const _) fun ω ↦ ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  exact (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (X i)) (Finset.mem_univ ω))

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
