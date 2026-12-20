/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.MartingaleRepresentation
public import MathFinLib.Probability.Discrete.ScheduledSnellContact

/-!
# Dynamic hedging of an exercise payoff

An exercise hedge holds a predictable portfolio and permits predictable cumulative
withdrawals. Discounted wealth equals initial capital plus discounted trading gains
less cumulative consumption, and must cover the reward at every permitted exercise
date, including maturity. Under an equivalent martingale measure, the gross wealth
dominates discounted wealth after withdrawals. Snell minimality therefore bounds every
hedging capital below by the initial Snell value.

Completeness replicates the terminal value of the Doob martingale, which recovers that
martingale at every earlier date. With cumulative consumption given by the negative
predictable part, the hedge then matches the Snell envelope almost surely. If every
nonempty event in the terminal information has positive measure, these identities
hold at every state. At first eligible contact the gains portfolio pays the reward
without any preceding withdrawals.

## Main definitions

* `IsExerciseSuperhedge`: a bounded predictable hedge with increasing consumption.

## Main results

* `IsExerciseSuperhedge.initialSnellValue_le`: every such hedge starts from capital at least
  the initial Snell value under an equivalent martingale measure.
* `IsEMM.exists_snellHedge_of_isCompleteMarket`: predictable holdings and consumption
  reproduce the scheduled Snell envelope and pay at first contact almost surely.
* `IsEMM.exists_exerciseSuperhedge_of_isCompleteMarket`: the complete-market construction
  gives a statewise exercise hedge and first-contact payment when terminal information
  has no nonempty null event.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.3.
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  Theorems 4.4.2–4.4.5 for the American binomial hedge, including (4.4.14)–(4.4.15).

## Tags

American exercise, Bermudan exercise, superhedging, predictable trading, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An exercise hedge covers the discounted reward at every eligible date and at maturity.
The cash withdrawals are recorded by the predictable cumulative consumption `C`. -/
structure IsExerciseSuperhedge (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (S : ℕ → Ω → F)
    (E : Set ℕ) (Z : ℕ → Ω → ℝ) (N : ℕ) (x : ℝ) (φ : ℕ → Ω → F) (C : ℕ → Ω → ℝ) : Prop where
  holdings_predictable : ∀ n < N, StronglyMeasurable[𝓕 n] (φ (n + 1))
  holdings_bounded : ∃ K : ℝ, ∀ n ≤ N, ∀ ω, ‖φ n ω‖ ≤ K
  consumption_predictable : ∀ n < N, StronglyMeasurable[𝓕 n] (C (n + 1))
  consumption_zero : C 0 = 0
  consumption_increasing : ∀ n < N, C n ≤ C (n + 1)
  dominates : ∀ n ≤ N, (n ∈ E ∨ n = N) → ∀ ω,
    Z n ω ≤ x + martingaleTransform φ S n ω - C n ω

namespace IsExerciseSuperhedge

variable {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {S : ℕ → Ω → F} {E : Set ℕ} {Z : ℕ → Ω → ℝ}
  {N : ℕ} {x : ℝ} {φ : ℕ → Ω → F} {C : ℕ → Ω → ℝ}

/-- Increasing cumulative consumption started at zero is nonnegative through the horizon. -/
theorem consumption_nonneg (h : IsExerciseSuperhedge 𝓕 S E Z N x φ C) (n : ℕ) (hn : n ≤ N) :
    0 ≤ C n := by
  induction n with
  | zero => rw [h.consumption_zero]
  | succ n ih => exact (ih (Nat.le_of_succ_le hn)).trans (h.consumption_increasing n hn)

variable [CompleteSpace F]

/-- Under an equivalent martingale measure for the discounted assets, the initial value
of the Snell envelope is a lower bound for every superhedging capital. -/
theorem initialSnellValue_le {P Q : Measure Ω} (h : IsExerciseSuperhedge 𝓕 S E Z N x φ C)
    (hQ : IsEMM 𝓕 P S N Q) (hZ : ∀ n, Integrable (Z n) Q) {v : ℝ}
    (hzero : snellEnvelope Q 𝓕 E Z N 0 = fun _ ↦ v) : v ≤ x := by
  have := hQ.isProb
  obtain ⟨G, hG, hpref⟩ := hQ.exists_martingale_gains_eq_through_horizon
    h.holdings_predictable h.holdings_bounded
  have hw : Martingale (fun n ω ↦ x + G n ω) 𝓕 Q := (martingale_const 𝓕 Q x).add hG
  have hbound (n : ℕ) (hn : n ≤ N) (he : n ∈ E ∨ n = N) :
      Z n ≤ᵐ[Q] fun ω ↦ x + G n ω := ae_of_all _ fun ω ↦ by
    change Z n ω ≤ x + G n ω
    rw [hpref n hn]
    exact (h.dominates n hn he ω).trans (sub_le_self _ (h.consumption_nonneg n hn ω))
  have hle := snellEnvelope_le_supermartingale hw.supermartingale hZ hbound (Nat.zero_le N)
  rw [hzero, hpref 0 (Nat.zero_le N), martingaleTransform_zero] at hle
  have hbound₀ : ∀ᵐ _ω ∂Q, v ≤ x := by
    simpa only [Filter.EventuallyLE, Pi.zero_apply, add_zero] using hle
  exact eventually_const.mp hbound₀

end IsExerciseSuperhedge

namespace IsEMM

variable [CompleteSpace F] [FiniteDimensional ℝ F] {P Q : Measure Ω}
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {S : ℕ → Ω → F} {E : Set ℕ} {Z : ℕ → Ω → ℝ}
  {N : ℕ} {v : ℝ}

/-- In a complete market, bounded predictable holdings and the negative Doob predictable
part reproduce the scheduled Snell envelope almost surely through maturity. Cumulative
consumption is predictable, increases almost surely and remains zero through first
eligible contact, when the gains portfolio pays the reward. -/
theorem exists_snellHedge_of_isCompleteMarket (hQ : IsEMM 𝓕 P S N Q)
    (hc : IsCompleteMarket 𝓕 P S N) (hZ : Adapted 𝓕 Z) (hi : ∀ n, Integrable (Z n) Q)
    (hzero : snellEnvelope Q 𝓕 E Z N 0 = fun _ ↦ v) :
    let U := snellEnvelope Q 𝓕 E Z N
    let C := -predictablePart U 𝓕 Q
    let τ := snellContactOn Q 𝓕 E Z N
    ∃ φ : ℕ → Ω → F, (∀ n < N, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ N, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      (StronglyAdapted 𝓕 fun n ↦ C (n + 1)) ∧ C 0 = 0 ∧
      ∀ᵐ ω ∂Q, Monotone (C · ω) ∧
        (∀ n ≤ N, v + martingaleTransform φ S n ω - C n ω = U n ω) ∧
        (∀ n ≤ τ ω, C n ω = 0) ∧ v + martingaleTransform φ S (τ ω) ω = Z (τ ω) ω := by
  intro U C τ
  have := hQ.isProb
  let M := martingalePart U 𝓕 Q
  have hM : Martingale M 𝓕 Q :=
    martingale_martingalePart (snellEnvelope_stronglyAdapted hZ N) (snellEnvelope_integrable hi N)
  have hM₀ : M 0 = fun _ ↦ v := martingalePart_zero.trans hzero
  have hmean : (∫ ω, M N ω ∂Q) = v := by
    simpa [hM₀] using (hM.setIntegral_eq (Nat.zero_le N) MeasurableSet.univ).symm
  obtain ⟨_, _, ⟨φ, hφ, hb, rfl⟩, hrep⟩ :=
    hQ.exists_gain_of_isCompleteMarket hc (hM.stronglyAdapted N).measurable
  obtain ⟨G, hG, hpref⟩ := hQ.exists_martingale_gains_eq_through_horizon hφ hb
  have hW : Martingale (fun n ω ↦ v + G n ω) 𝓕 Q := (martingale_const 𝓕 Q v).add hG
  have hterminal : M N =ᵐ[Q] fun ω ↦ v + G N ω := by
    rw [hmean, ← hpref N le_rfl] at hrep
    exact hQ.ac.ae_eq hrep
  have hvalue (n : ℕ) : ∀ᵐ ω ∂Q, n ≤ N →
      v + martingaleTransform φ S n ω - C n ω = U n ω := by
    by_cases hn : n ≤ N
    · have he := (hM.condExp_ae_eq hn).symm.trans
        ((condExp_congr_ae (m := 𝓕 n) hterminal).trans (hW.condExp_ae_eq hn))
      filter_upwards [he] with ω hω _
      rw [← hpref n hn, ← hω]
      simpa only [C, Pi.neg_apply, sub_neg_eq_add, Pi.add_apply] using
        congrFun (congrFun (martingalePart_add_predictablePart 𝓕 Q U) n) ω
    · simp [hn]
  refine ⟨φ, hφ, hb, fun n ↦ (stronglyAdapted_predictablePart n).neg,
    by simp [C, predictablePart_zero], ?_⟩
  filter_upwards [ae_all_iff.2 hvalue, predictablePart_scheduledSnell_antitone (E := E) hZ hi N,
    predictablePart_eq_zero_through_snellContactOn (E := E) hZ hi N] with ω he hanti hflat
  have hstay (n : ℕ) (hn : n ≤ τ ω) : C n ω = 0 := neg_eq_zero.mpr (hflat n hn)
  refine ⟨fun _ _ hij ↦ neg_le_neg (hanti hij), he, hstay, ?_⟩
  have hpay := he (τ ω) (snellContactOn_le N ω)
  rw [hstay (τ ω) le_rfl, sub_zero] at hpay
  exact hpay.trans (snellContactOn_spec N ω).2

private theorem forall_of_ae_of_empty_measurable_nulls
    (hfull : ∀ A, MeasurableSet[𝓕 N] A → Q A = 0 → A = ∅) {p : Ω → Prop}
    (hmeas : MeasurableSet[𝓕 N] {ω | ¬p ω}) (hp : ∀ᵐ ω ∂Q, p ω) : ∀ ω, p ω := by
  intro ω
  by_contra h
  have hmem : ω ∈ {ω | ¬p ω} := h
  rw [hfull _ hmeas (ae_iff.1 hp)] at hmem
  exact hmem

/-- A complete market with positive mass on every nonempty terminal-information event
admits an exact exercise hedge with predictable consumption. At first eligible contact
the strategy has withdrawn nothing and its gains portfolio pays the reward. -/
theorem exists_exerciseSuperhedge_of_isCompleteMarket (hQ : IsEMM 𝓕 P S N Q)
    (hc : IsCompleteMarket 𝓕 P S N) (hZ : Adapted 𝓕 Z) (hi : ∀ n, Integrable (Z n) Q)
    (hfull : ∀ A, MeasurableSet[𝓕 N] A → Q A = 0 → A = ∅)
    (hzero : snellEnvelope Q 𝓕 E Z N 0 = fun _ ↦ v) :
    let U := snellEnvelope Q 𝓕 E Z N
    let C := -predictablePart U 𝓕 Q
    ∃ φ : ℕ → Ω → F, IsExerciseSuperhedge 𝓕 S E Z N v φ C ∧
      (∀ n ≤ N, ∀ ω, v + martingaleTransform φ S n ω - C n ω = U n ω) ∧
      ∀ ω, let τ := snellContactOn Q 𝓕 E Z N ω
        (∀ n ≤ τ, C n ω = 0) ∧ v + martingaleTransform φ S τ ω = Z τ ω := by
  intro U C
  have := hQ.isProb
  let τ := snellContactOn Q 𝓕 E Z N
  obtain ⟨φ, hφ, hb, hCpred, hC₀, he⟩ := hQ.exists_snellHedge_of_isCompleteMarket hc hZ hi hzero
  have hC : StronglyAdapted 𝓕 C := fun n ↦ (stronglyAdapted_predictablePart' n).neg
  have hU : StronglyAdapted 𝓕 U := snellEnvelope_stronglyAdapted hZ N
  have hgain := stronglyMeasurable_martingaleTransform (fun _ hn ↦ hQ.adapted hn) hφ
  have hvalue (n : ℕ) (hn : n ≤ N) (ω : Ω) :
      v + martingaleTransform φ S n ω - C n ω = U n ω := by
    have hW : Measurable[𝓕 N] (fun ω ↦ v + martingaleTransform φ S n ω - C n ω) :=
      ((stronglyMeasurable_const.add (hgain n hn)).sub (hC n)).measurable.mono (𝓕.mono hn) le_rfl
    have hm := measurableSet_eq_fun hW ((hU n).mono (𝓕.mono hn)).measurable
    exact forall_of_ae_of_empty_measurable_nulls hfull hm.compl
      (he.mono fun _ hω ↦ hω.2.1 n hn) ω
  have hinc (n : ℕ) (hn : n < N) : C n ≤ C (n + 1) := by
    have hm := measurableSet_le ((hC n).mono (𝓕.mono hn.le)).measurable
      ((hC (n + 1)).mono (𝓕.mono (Nat.succ_le_of_lt hn))).measurable
    exact forall_of_ae_of_empty_measurable_nulls hfull hm.compl
      (he.mono fun _ hω ↦ hω.1 n.le_succ)
  have hflat (n : ℕ) (hn : n ≤ N) (ω : Ω) (hτ : n ≤ τ ω) : C n ω = 0 := by
    have hdate := measurableSet_le_snellContactOn (P := Q) (E := E) hZ N n
    have hnot : MeasurableSet[𝓕 n] {ω | C n ω ≠ 0} :=
      (measurableSet_eq_fun (hC n).measurable measurable_const).compl
    have hm : MeasurableSet[𝓕 N] {ω | ¬(n ≤ τ ω → C n ω = 0)} := by
      rw [show {ω | ¬(n ≤ τ ω → C n ω = 0)} = {ω | n ≤ τ ω} ∩ {ω | C n ω ≠ 0} from
        Set.ext fun _ ↦ not_imp]
      exact 𝓕.mono hn _ (hdate.inter hnot)
    exact forall_of_ae_of_empty_measurable_nulls hfull hm
      (he.mono fun _ hω ↦ hω.2.2.1 n) ω hτ
  refine ⟨φ, ⟨hφ, hb, fun n _ ↦ hCpred n, hC₀, hinc, ?_⟩, hvalue, ?_⟩
  · intro n hn hdate ω
    rw [hvalue n hn ω]
    simpa only [U, min_eq_left hn] using
      snellEnvelope_dominates (P := Q) (𝓕 := 𝓕) (Z := Z) (hdate.imp_right fun h ↦ h.ge) ω
  · intro ω
    have hτ : τ ω ≤ N := snellContactOn_le N ω
    refine ⟨fun n hn ↦ hflat n (hn.trans hτ) ω hn, ?_⟩
    have hpay := hvalue (τ ω) hτ ω
    rw [hflat (τ ω) hτ ω le_rfl, sub_zero] at hpay
    exact hpay.trans (snellContactOn_spec N ω).2

end IsEMM

end MathFinLib
