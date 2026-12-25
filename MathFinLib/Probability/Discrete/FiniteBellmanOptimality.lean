/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.DiscreteContactMartingale
public import MathFinLib.Probability.Discrete.SnellEnvelope
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Process.HittingTime

/-! # First-contact attainment of the finite Snell envelope (the Bellman recursion)

One first contact serves every case: the first date at or after a starting time `σ` at which the
Snell envelope of the exercise set `E` meets the reward, a date being eligible when it is in `E` or
is the horizon. Before the first contact the envelope is strictly above the reward at every eligible
date, so the maximum in its recursion is the conditional continuation. The envelope stopped at the
contact is then a martingale, not only a supermartingale, and it ends at the reward: the expected
reward at the contact is the initial value of the envelope, which no stopping time exceeds.

## Main definitions

* `snellContactAfter`: the first eligible date in `[σ, N]` at which the Snell envelope meets the
  reward.
* `snellContactOn`: the same from the date `0`.

## Main results

* `snellContactAfter_le`, `snellContactAfter_stopping`: the contact is at most `N`, and for an
  adapted reward and a stopping time `σ ≤ N` it is a stopping time.
* `snellContactAfter_spec`: it lies in `[σ, N]`, it is eligible, the envelope equals the reward
  there, and at the eligible dates before it the reward is below the envelope.
* `snellContactAfter_before`: between `σ` and the contact the envelope equals its conditional
  continuation.
* `snellContactOn_le`, `snellContactOn_stopping`, `snellContactOn_spec`,
  `snellContactOn_before`: the same from the date `0`.
* `snellContactOn_martingale`, `snellContactOn_expected_payoff`: the envelope stopped at the
  contact is a martingale, and the expected reward there is the initial value.
* `snellContactOn_optimal`: for adapted integrable `Z`, no stopping time bounded by `N` that stops
  at a date in `E` or at `N` has larger expected reward `∫ Z (τ ω)` than the first contact.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §6.2, §7.3.

## Tags

Snell envelope, first-contact attainment, Bellman recursion, optimal stopping, Bermudan exercise,
stopping time, finite horizon, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Set Filter MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {E : Set ℕ} {Z : ℕ → Ω → ℝ}

/-- The arbitrary-default projection `ℕ∞ → ℕ` returns the natural number of a finite value. -/
theorem untopA_eq_of_eq_natCast {x : ℕ∞} {k : ℕ} (h : x = k) : x.untopA = k := by
  subst h
  rfl

/-- The first date in `[σ, N]`, in `E` or equal to `N`, at which the Snell envelope of the exercise
set `E` meets the reward. -/
noncomputable def snellContactAfter (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (E : Set ℕ) (Z : ℕ → Ω → ℝ) (N : ℕ) (σ : Ω → ℕ∞) : Ω → ℕ := by
  classical
  exact fun ω ↦ hittingBtwn (fun n ω ↦ if n ∈ E ∨ n = N then
    snellEnvelope P 𝓕 E Z N n ω - Z (min n N) ω else 1) {0} (σ ω).untopA N ω

theorem snellContactAfter_le (N : ℕ) (σ : Ω → ℕ∞) (ω : Ω) :
    snellContactAfter P 𝓕 E Z N σ ω ≤ N := by
  classical
  exact hittingBtwn_le ω

/-- The first contact after a stopping time `σ ≤ N` is a stopping time. -/
theorem snellContactAfter_stopping (ha : Adapted 𝓕 Z) {N : ℕ} {σ : Ω → ℕ∞}
    (hσ : IsStoppingTime 𝓕 σ) (hσN : ∀ ω, σ ω ≤ N) :
    IsStoppingTime 𝓕 fun ω ↦ ((snellContactAfter P 𝓕 E Z N σ ω : ℕ) : ℕ∞) := by
  classical
  unfold snellContactAfter
  refine Adapted.isStoppingTime_hittingBtwn_isStoppingTime hσ hσN (measurableSet_singleton 0) ?_
  intro n
  by_cases hn : n ∈ E ∨ n = N
  · simp only [ite_eq_left hn]
    change Measurable[𝓕 n] (snellEnvelope P 𝓕 E Z N n - Z (min n N))
    exact (snellEnvelope_stronglyAdapted ha N n).measurable.sub
      ((ha (min n N)).mono (𝓕.mono (min_le_left _ _)) le_rfl)
  · simpa only [ite_eq_right hn] using (measurable_const : Measurable[𝓕 n] (fun _ : Ω ↦ (1 : ℝ)))

/-- The facts about the first contact `τ` at or after the date `k ≤ N`: it lies in `[k, N]`, it is
in `E` or is `N`, the envelope meets the reward there, and at the dates of `E` from `k` on that are
strictly before it the reward is below the envelope. -/
theorem snellContactAfter_spec {N k : ℕ} {σ : Ω → ℕ∞} {ω : Ω} (hk : σ ω = k) (hkN : k ≤ N) :
    k ≤ snellContactAfter P 𝓕 E Z N σ ω ∧
      (snellContactAfter P 𝓕 E Z N σ ω ∈ E ∨ snellContactAfter P 𝓕 E Z N σ ω = N) ∧
      snellEnvelope P 𝓕 E Z N (snellContactAfter P 𝓕 E Z N σ ω) ω =
        Z (snellContactAfter P 𝓕 E Z N σ ω) ω ∧
      ∀ j, k ≤ j → j < snellContactAfter P 𝓕 E Z N σ ω → j ∈ E →
        Z j ω < snellEnvelope P 𝓕 E Z N j ω := by
  classical
  let gap (n : ℕ) (ω : Ω) : ℝ := if n ∈ E ∨ n = N then
    snellEnvelope P 𝓕 E Z N n ω - Z (min n N) ω else 1
  have hτ : snellContactAfter P 𝓕 E Z N σ ω = hittingBtwn gap {0} k N ω := by
    unfold snellContactAfter
    exact congrArg (fun a ↦ hittingBtwn gap {0} a N ω) (untopA_eq_of_eq_natCast hk)
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = hittingBtwn gap {0} k N ω := ⟨_, rfl⟩
  rw [hτ, ← hτdef]
  have hbound : τ ≤ N := hτdef.trans_le (hittingBtwn_le ω)
  have hkτ : k ≤ τ := (le_hittingBtwn (u := gap) (s := {0}) hkN ω).trans_eq hτdef.symm
  have he : ∃ j ∈ Icc k N, gap j ω ∈ ({0} : Set ℝ) :=
    ⟨N, ⟨hkN, le_rfl⟩, by simp [gap, snellEnvelope_after_horizon le_rfl]⟩
  have hz : gap τ ω ∈ ({0} : Set ℝ) := by
    rw [hτdef]
    exact hittingBtwn_mem_set he
  have hE : τ ∈ E ∨ τ = N := by
    by_contra h
    simp [gap, h] at hz
  refine ⟨hkτ, hE, sub_eq_zero.mp (by simpa [gap, hE, min_eq_left hbound] using hz),
    fun j hkj hj hjE ↦ ?_⟩
  have hn : gap j ω ∉ ({0} : Set ℝ) := notMem_of_lt_hittingBtwn (hj.trans_eq hτdef) hkj
  have hjN : j ≤ N := (hj.trans_le hbound).le
  have hne : snellEnvelope P 𝓕 E Z N j ω ≠ Z j ω := by
    simpa [gap, hjE, min_eq_left hjN, sub_eq_zero] using hn
  have hdom : Z j ω ≤ snellEnvelope P 𝓕 E Z N j ω := by
    simpa only [min_eq_left hjN] using
      snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z) (N := N) (Or.inl hjE) ω
  exact lt_of_le_of_ne hdom hne.symm

/-- Between the starting time and the first contact, the envelope equals its conditional
continuation. -/
theorem snellContactAfter_before {N k i : ℕ} {σ : Ω → ℕ∞} {ω : Ω} (hk : σ ω = k) (hki : k ≤ i)
    (hi : i < snellContactAfter P 𝓕 E Z N σ ω) :
    P[snellEnvelope P 𝓕 E Z N (i + 1) | 𝓕 i] ω = snellEnvelope P 𝓕 E Z N i ω := by
  have hiN : i < N := hi.trans_le (snellContactAfter_le N σ ω)
  by_cases hE : i ∈ E
  · have hlt := (snellContactAfter_spec (P := P) (𝓕 := 𝓕) (Z := Z) hk
      (hki.trans hiN.le)).2.2.2 i hki hi hE
    have hrec := congrFun (snellEnvelope_succ_of_mem (P := P) (𝓕 := 𝓕) (Z := Z) hiN hE) ω
    rw [hrec] at hlt
    exact (hrec.trans (max_eq_right ((lt_max_iff.mp hlt).resolve_left (lt_irrefl _)).le)).symm
  · exact congrFun (snellEnvelope_succ_of_notMem (P := P) (𝓕 := 𝓕) (Z := Z) hiN hE).symm ω

/-- The first contact from the date `0`: at a date in `E` or at the horizon `N`. -/
noncomputable def snellContactOn (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (E : Set ℕ) (Z : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℕ :=
  snellContactAfter P 𝓕 E Z N fun _ ↦ 0

theorem snellContactOn_le (N : ℕ) (ω : Ω) : snellContactOn P 𝓕 E Z N ω ≤ N :=
  snellContactAfter_le N _ ω

/-- The first permitted contact is a stopping time. -/
theorem snellContactOn_stopping (ha : Adapted 𝓕 Z) (N : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ (snellContactOn P 𝓕 E Z N ω : WithTop ℕ) :=
  snellContactAfter_stopping ha (isStoppingTime_const 𝓕 0) fun _ ↦ zero_le

/-- At first contact the exercise date is eligible and the value equals its payoff. -/
theorem snellContactOn_spec (N : ℕ) (ω : Ω) :
    (snellContactOn P 𝓕 E Z N ω ∈ E ∨ snellContactOn P 𝓕 E Z N ω = N) ∧
    snellEnvelope P 𝓕 E Z N (snellContactOn P 𝓕 E Z N ω) ω =
      Z (snellContactOn P 𝓕 E Z N ω) ω :=
  have h := snellContactAfter_spec (P := P) (𝓕 := 𝓕) (E := E) (Z := Z) (N := N) (k := 0)
    (σ := fun _ ↦ 0) (ω := ω) rfl (Nat.zero_le N)
  ⟨h.2.1, h.2.2.1⟩

/-- Prior to the first permitted contact, the envelope equals conditional continuation. -/
theorem snellContactOn_before (N i : ℕ) (ω : Ω)
    (hi : i < snellContactOn P 𝓕 E Z N ω) :
    P[snellEnvelope P 𝓕 E Z N (i + 1) | 𝓕 i] ω = snellEnvelope P 𝓕 E Z N i ω :=
  snellContactAfter_before (k := 0) (σ := fun _ ↦ 0) rfl (Nat.zero_le i) hi

variable [IsProbabilityMeasure P]

/-- The envelope of the exercise set `E`, stopped at the first contact, is a martingale. -/
theorem snellContactOn_martingale (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) (N : ℕ) :
    Martingale (stoppedProcess (snellEnvelope P 𝓕 E Z N)
      (fun ω => (snellContactOn P 𝓕 E Z N ω : WithTop ℕ))) 𝓕 P :=
  discrete_stopped_martingale_of_before (snellEnvelope_stronglyAdapted ha N)
    (snellEnvelope_integrable hi N) (snellContactOn_stopping ha N)
    (snellContactOn_before N)

/-- The expected reward at the first contact is the initial value of the envelope of `E`. -/
theorem snellContactOn_expected_payoff (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) (N : ℕ) :
    (∫ ω, Z (snellContactOn P 𝓕 E Z N ω) ω ∂P) =
      ∫ ω, snellEnvelope P 𝓕 E Z N 0 ω ∂P := by
  have hm := snellContactOn_martingale (E := E) ha hi N
  have h0 : stoppedProcess (snellEnvelope P 𝓕 E Z N)
      (fun ω => (snellContactOn P 𝓕 E Z N ω : WithTop ℕ)) 0 = snellEnvelope P 𝓕 E Z N 0 := by
    ext ω
    change snellEnvelope P 𝓕 E Z N (min 0 (snellContactOn P 𝓕 E Z N ω)) ω = _
    simp
  have hN : stoppedProcess (snellEnvelope P 𝓕 E Z N)
      (fun ω => (snellContactOn P 𝓕 E Z N ω : WithTop ℕ)) N =
        fun ω => Z (snellContactOn P 𝓕 E Z N ω) ω := by
    ext ω
    change snellEnvelope P 𝓕 E Z N (min N (snellContactOn P 𝓕 E Z N ω)) ω = _
    rw [min_eq_right (snellContactOn_le N ω)]
    exact (snellContactOn_spec N ω).2
  have he := hm.setIntegral_eq (i := 0) (j := N) (Nat.zero_le _) (s := univ) MeasurableSet.univ
  rw [h0,hN] at he
  simpa only [Measure.restrict_univ] using he.symm

/-- A stopping time bounded by `N` that stops at a date in `E` or at `N` has expected reward at most
the initial value of the envelope of `E`. -/
theorem expected_discrete_payoff_le_snellEnvelope (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) {N : ℕ} {τ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℕ))) (hb : ∀ ω, τ ω ≤ N)
    (hE : ∀ ω, τ ω ∈ E ∨ τ ω = N) :
    (∫ ω, Z (τ ω) ω ∂P) ≤ ∫ ω, snellEnvelope P 𝓕 E Z N 0 ω ∂P := by
  have hU := snellEnvelope_supermartingale (X := E) ha hi N
  have hbound : ∀ ω, (τ ω : WithTop ℕ) ≤ (N : WithTop ℕ) := fun ω => by exact_mod_cast hb ω
  have hiZ : Integrable (fun ω => Z (τ ω) ω) P := by
    convert! integrable_stoppedValue ℕ hτ hi hbound using 1
  have hiU : Integrable (fun ω => snellEnvelope P 𝓕 E Z N (τ ω) ω) P := by
    convert! integrable_stoppedValue ℕ hτ (snellEnvelope_integrable hi N) hbound using 1
  have hle : (∫ ω, Z (τ ω) ω ∂P) ≤ ∫ ω, snellEnvelope P 𝓕 E Z N (τ ω) ω ∂P := by
    apply integral_mono hiZ hiU
    intro ω
    simpa only [min_eq_left (hb ω)] using snellEnvelope_dominates (P := P) (𝓕 := 𝓕)
        (X := E) (Z := Z) (N := N) (i := τ ω) ((hE ω).imp_right fun h => h.ge) ω
  have ho := hU.neg.expected_stoppedValue_mono (isStoppingTime_const 𝓕 0) hτ
    (fun ω => bot_le) hbound
  have ho' : (∫ ω, snellEnvelope P 𝓕 E Z N (τ ω) ω ∂P) ≤
      ∫ ω, snellEnvelope P 𝓕 E Z N 0 ω ∂P := by
    simp only [stoppedValue,Pi.neg_apply,integral_neg,neg_le_neg_iff] at ho
    convert! ho using 1
  exact hle.trans ho'

/-- **The first contact is optimal for every set of exercise dates**: among the stopping times
bounded by `N` that stop at a date in `E` or at `N`, none has a larger expected reward than the
first contact of the envelope of `E`. With `E = univ` this is the American statement, with other
sets the Bermudan ones. -/
theorem snellContactOn_optimal (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) {N : ℕ} {τ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℕ))) (hb : ∀ ω, τ ω ≤ N)
    (hE : ∀ ω, τ ω ∈ E ∨ τ ω = N) :
    (∫ ω, Z (τ ω) ω ∂P) ≤ ∫ ω, Z (snellContactOn P 𝓕 E Z N ω) ω ∂P := by
  rw [snellContactOn_expected_payoff ha hi N]
  exact expected_discrete_payoff_le_snellEnvelope ha hi hτ hb hE

end MathFinLib
