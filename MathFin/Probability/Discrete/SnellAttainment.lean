/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Discrete.SnellDuality
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Process.HittingTime

/-!
# Conditional attainment and the largest optimal time of the Snell envelope

For an adapted integrable reward `Z` with horizon `N` and `U = snellEnvelope P 𝓕 Set.univ Z N`,
`condExp_stoppedValue_le_snellEnvelope` bounds the conditional expected reward of every stopping
time `τ ≥ σ` by `U_σ`, and `snellContact_optimal` attains the bound at `σ = 0` in expectation. Here
the bound is attained conditionally, and the optimal times are located.

* **Conditional attainment.** For a stopping time `σ ≤ N`, the first contact `snellContactAfter` of
  `U` with `Z` at or after `σ` is a stopping time with `σ ≤ τ ≤ N` and
  `𝔼[Z_τ | 𝓕_σ] = U_σ` almost surely. Together with the optional sampling bound, `U_σ` is the
  essential supremum of `𝔼[Z_τ | 𝓕_σ]` over the stopping times `σ ≤ τ ≤ N`, and the supremum is a
  maximum. The proof is the Doob decomposition `U = M + A`: the compensator `A` is constant between
  `σ` and the contact time, so `𝔼[A_τ | 𝓕_σ] = A_σ`, and `𝔼[M_τ | 𝓕_σ] = M_σ` by optional sampling
  for the martingale `M`.
* **The largest optimal time.** `snellLargestTime`, the first index at which the compensator
  decreases, is a stopping time that attains the value `𝔼[U_0]`, and every stopping time `τ ≤ N`
  attaining it is almost surely at most `snellLargestTime`. The first contact time is the
  smallest optimal time and this is the largest.

## Main definitions

* `snellContactAfter`: the first index in `[σ, N]` at which the Snell envelope meets the reward.
* `snellLargestTime`: the first index in `[0, N]` at which the compensator of the Snell envelope
  decreases, `N` if none.

## Main results

* `condExp_stoppedValue_snellContactAfter`: `𝔼[Z_τ | 𝓕_σ] = U_σ` almost surely at the first
  contact `τ` after `σ`.
* `exists_condExp_stoppedValue_eq_snellEnvelope`: `U_σ` is the almost-sure maximum of
  `𝔼[Z_τ | 𝓕_σ]` over the stopping times `σ ≤ τ ≤ N`.
* `integral_stoppedValue_snellLargestTime`: `snellLargestTime` is optimal.
* `ae_le_snellLargestTime`: every optimal stopping time is almost surely at most it.

## References

* [D. Lamberton and B. Lapeyre, *Introduction to Stochastic Calculus Applied to
  Finance*][LambertonLapeyre2008], §2.2; §2.3
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §6.2

## Tags

Snell envelope, optimal stopping, conditional attainment, essential supremum, largest optimal
stopping time, Doob decomposition, American option, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {Z : ℕ → Ω → ℝ}

/-- A value of `ℕ∞` below a natural number is a natural number. -/
theorem exists_natCast_eq_of_le {x : ℕ∞} {N : ℕ} (h : x ≤ N) : ∃ k : ℕ, x = k ∧ k ≤ N := by
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top N) h)
  exact ⟨k, rfl, by exact_mod_cast h⟩

/-- The arbitrary-default projection `ℕ∞ → ℕ` returns the natural number of a finite value. -/
theorem untopA_eq_of_eq_natCast {x : ℕ∞} {k : ℕ} (h : x = k) : x.untopA = k := by
  first | (subst h; rfl) | simp [h]

/-- The value of a process at a stopping time with natural values. -/
theorem stoppedValue_natCast (u : ℕ → Ω → ℝ) (τ : Ω → ℕ) :
    stoppedValue u (fun ω ↦ ((τ ω : ℕ) : ℕ∞)) = fun ω ↦ u (τ ω) ω := by
  funext ω
  simp [stoppedValue]

/-- The first index in `[σ, N]` at which the Snell envelope meets the reward, that is at which
`snellEnvelope P 𝓕 Set.univ Z N i - Z (min i N)` vanishes: the first contact at or after the
stopping time `σ`, at most `N`. At `σ = 0` it is `snellContact`. -/
noncomputable def snellContactAfter (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → ℝ) (N : ℕ) (σ : Ω → ℕ∞) : Ω → ℕ := fun ω ↦
  hittingBtwn (fun i ω ↦ snellEnvelope P 𝓕 Set.univ Z N i ω - Z (min i N) ω) {0}
    (σ ω).untopA N ω

/-- At `σ = 0` the first contact after `σ` is the first contact. -/
theorem snellContactAfter_zero (N : ℕ) :
    snellContactAfter P 𝓕 Z N (fun _ ↦ 0) = snellContact P 𝓕 Z N := rfl

theorem snellContactAfter_le (N : ℕ) (σ : Ω → ℕ∞) (ω : Ω) :
    snellContactAfter P 𝓕 Z N σ ω ≤ N := hittingBtwn_le ω

theorem snellContactAfter_stopping (ha : Adapted 𝓕 Z) {N : ℕ} {σ : Ω → ℕ∞}
    (hσ : IsStoppingTime 𝓕 σ) (hσN : ∀ ω, σ ω ≤ N) :
    IsStoppingTime 𝓕 fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞) := by
  unfold snellContactAfter
  refine Adapted.isStoppingTime_hittingBtwn_isStoppingTime hσ hσN (measurableSet_singleton 0) ?_
  intro i
  exact ((snellEnvelope_stronglyAdapted ha N i).measurable).sub
    ((ha (min i N)).mono (𝓕.mono (min_le_left _ _)) le_rfl)

/-- The facts about the first contact `τ` of `U` with `Z` at or after the time `k ≤ N`: it lies in
`[k, N]`, `U` meets `Z` there, and strictly before it, from `k` on, `Z < U`. -/
theorem snellContactAfter_spec {N k : ℕ} {σ : Ω → ℕ∞} {ω : Ω} (hk : σ ω = k) (hkN : k ≤ N) :
    k ≤ snellContactAfter P 𝓕 Z N σ ω ∧
      snellEnvelope P 𝓕 Set.univ Z N (snellContactAfter P 𝓕 Z N σ ω) ω =
        Z (snellContactAfter P 𝓕 Z N σ ω) ω ∧
      ∀ j, k ≤ j → j < snellContactAfter P 𝓕 Z N σ ω →
        Z j ω < snellEnvelope P 𝓕 Set.univ Z N j ω := by
  have hτ : snellContactAfter P 𝓕 Z N σ ω = hittingBtwn
      (fun i ω ↦ snellEnvelope P 𝓕 Set.univ Z N i ω - Z (min i N) ω) {0} k N ω := by
    unfold snellContactAfter
    rw [untopA_eq_of_eq_natCast hk]
  rw [hτ]
  have hbound := hittingBtwn_le (u := fun i ω ↦ snellEnvelope P 𝓕 Set.univ Z N i ω -
    Z (min i N) ω) (s := ({0} : Set ℝ)) (n := k) (m := N) ω
  refine ⟨le_hittingBtwn hkN ω, ?_, fun j hkj hj ↦ ?_⟩
  · have he : ∃ j ∈ Icc k N, snellEnvelope P 𝓕 Set.univ Z N j ω - Z (min j N) ω ∈
        ({0} : Set ℝ) := by
      refine ⟨N, ⟨hkN, le_rfl⟩, ?_⟩
      simp [snellEnvelope_after_horizon le_rfl]
    have hh := hittingBtwn_mem_set
      (u := fun i ω ↦ snellEnvelope P 𝓕 Set.univ Z N i ω - Z (min i N) ω) (ω := ω) he
    change snellEnvelope P 𝓕 Set.univ Z N (hittingBtwn _ ({0} : Set ℝ) k N ω) ω -
      Z (min (hittingBtwn _ ({0} : Set ℝ) k N ω) N) ω = 0 at hh
    rw [min_eq_left hbound] at hh
    exact sub_eq_zero.mp hh
  · have hn := notMem_of_lt_hittingBtwn
      (u := fun i ω ↦ snellEnvelope P 𝓕 Set.univ Z N i ω - Z (min i N) ω)
      (s := ({0} : Set ℝ)) hj hkj
    have hjN : j < N := hj.trans_le hbound
    have hne : snellEnvelope P 𝓕 Set.univ Z N j ω ≠ Z j ω := by
      simpa only [mem_singleton_iff, min_eq_left hjN.le, sub_eq_zero] using hn
    exact lt_of_le_of_ne
      (by simpa only [min_eq_left hjN.le] using
        snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z) (N := N) (Or.inl (mem_univ j)) ω)
      hne.symm

theorem le_snellContactAfter {N : ℕ} {σ : Ω → ℕ∞} (hσN : ∀ ω, σ ω ≤ N) :
    σ ≤ fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞) := fun ω ↦ by
  obtain ⟨k, hk, hkN⟩ := exists_natCast_eq_of_le (hσN ω)
  show σ ω ≤ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞)
  rw [hk]
  exact_mod_cast (snellContactAfter_spec (P := P) (𝓕 := 𝓕) (Z := Z) hk hkN).1

theorem snellContactAfter_le_natCast (N : ℕ) (σ : Ω → ℕ∞) :
    ∀ ω, ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞) ≤ N := fun ω ↦
  by exact_mod_cast snellContactAfter_le (P := P) (𝓕 := 𝓕) (Z := Z) N σ ω

variable [IsProbabilityMeasure P]

/-- Almost surely, the compensator of the Snell envelope is constant across every step in the
continuation region. -/
theorem ae_forall_predictablePart_snellEnvelope_succ_eq (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ i, i < N → Z i ω < snellEnvelope P 𝓕 Set.univ Z N i ω →
      predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (i + 1) ω =
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P i ω :=
  ae_all_iff.2 fun i ↦ by
    by_cases hi' : i < N
    · filter_upwards [predictablePart_snellEnvelope_succ_of_lt ha hi N hi'] with ω h _ using h
    · exact ae_of_all _ fun ω h ↦ absurd h hi'

/-- **Conditional attainment of the Snell envelope.** For an adapted integrable reward `Z`, a
horizon `N` and a stopping time `σ ≤ N`, the first contact `τ` of the Snell envelope `U` with `Z`
at or after `σ` is a stopping time with `σ ≤ τ ≤ N` and

  `𝔼[Z_τ | 𝓕_σ] = U_σ`  almost surely.

By the Doob decomposition `U = M + A`, the compensator `A` is constant on `[σ, τ]` (the steps taken
before `τ` lie in the continuation region), so `A_τ = A_σ`, which is `𝓕_σ`-measurable; and
`𝔼[M_τ | 𝓕_σ] = M_σ` by optional sampling for the martingale `M`. -/
theorem condExp_stoppedValue_snellContactAfter (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) {N : ℕ} {σ : Ω → ℕ∞} (hσ : IsStoppingTime 𝓕 σ)
    (hσN : ∀ ω, σ ω ≤ N) :
    P[stoppedValue Z (fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞)) |
        hσ.measurableSpace] =ᵐ[P] stoppedValue (snellEnvelope P 𝓕 Set.univ Z N) σ := by
  set U := snellEnvelope P 𝓕 Set.univ Z N
  set τ : Ω → ℕ∞ := fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞)
  have hUa : StronglyAdapted 𝓕 U := snellEnvelope_stronglyAdapted ha N
  have hUi : ∀ i, Integrable (U i) P := snellEnvelope_integrable hi N
  have hτ : IsStoppingTime 𝓕 τ := snellContactAfter_stopping ha hσ hσN
  have hτN : ∀ ω, τ ω ≤ N := snellContactAfter_le_natCast N σ
  have hστ : σ ≤ τ := le_snellContactAfter hσN
  set M := martingalePart U 𝓕 P
  set A := predictablePart U 𝓕 P
  have hM : Martingale M 𝓕 P := martingale_martingalePart hUa hUi
  have hMA : M + A = U := martingalePart_add_predictablePart 𝓕 P U
  have hAad : StronglyAdapted 𝓕 A := stronglyAdapted_predictablePart'
  have hAi (n : ℕ) : Integrable (A n) P := by
    have h := congrFun hMA n
    rw [Pi.add_apply] at h
    rw [eq_sub_of_add_eq' h]
    exact (hUi n).sub (hM.integrable n)
  have hflat : ∀ᵐ ω ∂P, ∀ i, i < N → Z i ω < U i ω → A (i + 1) ω = A i ω :=
    ae_forall_predictablePart_snellEnvelope_succ_eq ha hi N
  -- the contact lies on the envelope
  have hZU : stoppedValue Z τ = stoppedValue U τ := by
    change stoppedValue Z (fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞)) =
      stoppedValue U (fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞))
    rw [stoppedValue_natCast, stoppedValue_natCast]
    funext ω
    obtain ⟨k, hk, hkN⟩ := exists_natCast_eq_of_le (hσN ω)
    exact (snellContactAfter_spec (P := P) (𝓕 := 𝓕) (Z := Z) hk hkN).2.1.symm
  -- the compensator does not move between `σ` and `τ`
  have hAeq : stoppedValue A τ =ᵐ[P] stoppedValue A σ := by
    change stoppedValue A (fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞)) =ᵐ[P] _
    rw [stoppedValue_natCast]
    filter_upwards [hflat] with ω hω
    obtain ⟨k, hk, hkN⟩ := exists_natCast_eq_of_le (hσN ω)
    obtain ⟨hle, -, hbefore⟩ := snellContactAfter_spec (P := P) (𝓕 := 𝓕) (Z := Z) hk hkN
    have hleN := snellContactAfter_le (P := P) (𝓕 := 𝓕) (Z := Z) N σ ω
    have key : ∀ j, k ≤ j → j ≤ snellContactAfter P 𝓕 Z N σ ω → A j ω = A k ω := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; rfl
      | succ j hj ih =>
        intro hj1
        rw [← ih (by omega)]
        exact hω j (by omega) (hbefore j hj (by omega))
    change A (snellContactAfter P 𝓕 Z N σ ω) ω = A (σ ω).untopA ω
    rw [untopA_eq_of_eq_natCast hk]
    exact key _ hle le_rfl
  have hMτi : Integrable (stoppedValue M τ) P := integrable_stoppedValue ℕ hτ hM.integrable hτN
  have hAτi : Integrable (stoppedValue A τ) P := integrable_stoppedValue ℕ hτ hAi hτN
  have hMτ : P[stoppedValue M τ | hσ.measurableSpace] =ᵐ[P] stoppedValue M σ :=
    (hM.stoppedValue_ae_eq_condExp_of_le hτ hσ hστ hτN).symm
  have hAmeas : StronglyMeasurable[hσ.measurableSpace] (stoppedValue A σ) :=
    (measurable_stoppedValue hAad.isStronglyProgressive_of_discrete hσ).stronglyMeasurable
  have hAτ : P[stoppedValue A τ | hσ.measurableSpace] =ᵐ[P] stoppedValue A σ :=
    calc P[stoppedValue A τ | hσ.measurableSpace]
        =ᵐ[P] P[stoppedValue A σ | hσ.measurableSpace] := condExp_congr_ae hAeq
      _ = stoppedValue A σ := condExp_of_stronglyMeasurable hσ.measurableSpace_le hAmeas
          (integrable_stoppedValue ℕ hσ hAi hσN)
  have hUτ : stoppedValue U τ = stoppedValue M τ + stoppedValue A τ := funext fun ω ↦
    (congrFun (congrFun hMA _) ω).symm
  rw [hZU, hUτ]
  filter_upwards [condExp_add hMτi hAτi hσ.measurableSpace, hMτ, hAτ] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  exact congrFun (congrFun hMA _) ω

/-- **The Snell envelope is the essential supremum of the conditional expected rewards, and the
supremum is attained.** For a stopping time `σ ≤ N`, `U_σ` is, almost surely, the least upper bound
of `𝔼[Z_τ | 𝓕_σ]` over the stopping times `σ ≤ τ ≤ N`, and it equals `𝔼[Z_τ | 𝓕_σ]` at a stopping
time `τ`, the first contact after `σ`. -/
theorem exists_condExp_stoppedValue_eq_snellEnvelope (ha : Adapted 𝓕 Z)
    (hi : ∀ i, Integrable (Z i) P) {N : ℕ} {σ : Ω → ℕ∞} (hσ : IsStoppingTime 𝓕 σ)
    (hσN : ∀ ω, σ ω ≤ N) :
    (∀ ρ : Ω → ℕ∞, IsStoppingTime 𝓕 ρ → σ ≤ ρ → (∀ ω, ρ ω ≤ N) →
      P[stoppedValue Z ρ | hσ.measurableSpace] ≤ᵐ[P]
        stoppedValue (snellEnvelope P 𝓕 Set.univ Z N) σ) ∧
    ∃ τ : Ω → ℕ∞, IsStoppingTime 𝓕 τ ∧ σ ≤ τ ∧ (∀ ω, τ ω ≤ N) ∧
      P[stoppedValue Z τ | hσ.measurableSpace] =ᵐ[P]
        stoppedValue (snellEnvelope P 𝓕 Set.univ Z N) σ :=
  ⟨fun _ hρ hσρ hρN ↦ condExp_stoppedValue_le_snellEnvelope ha hi hσ hρ hσρ hρN,
    fun ω ↦ ((snellContactAfter P 𝓕 Z N σ ω : ℕ) : ℕ∞), snellContactAfter_stopping ha hσ hσN,
    le_snellContactAfter hσN, snellContactAfter_le_natCast N σ,
    condExp_stoppedValue_snellContactAfter ha hi hσ hσN⟩

/-- **The expected stopped envelope is the initial value plus the expected stopped
compensator.** For a stopping time `τ ≤ N`, with `A` the compensator of the Snell envelope `U`,
`𝔼[U_τ] = 𝔼[U_0] + 𝔼[A_τ]`: the martingale part of `U` has expectation `𝔼[U_0]` at `τ`. -/
theorem integral_snellEnvelope_stopped (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    {N : ℕ} {τ : Ω → ℕ} (hτ : IsStoppingTime 𝓕 fun ω ↦ ((τ ω : ℕ) : ℕ∞)) (hb : ∀ ω, τ ω ≤ N) :
    ∫ ω, snellEnvelope P 𝓕 Set.univ Z N (τ ω) ω ∂P =
      ∫ ω, snellEnvelope P 𝓕 Set.univ Z N 0 ω ∂P +
        ∫ ω, predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (τ ω) ω ∂P := by
  set U := snellEnvelope P 𝓕 Set.univ Z N
  have hUa : StronglyAdapted 𝓕 U := snellEnvelope_stronglyAdapted ha N
  have hUi : ∀ i, Integrable (U i) P := snellEnvelope_integrable hi N
  set M := martingalePart U 𝓕 P
  set A := predictablePart U 𝓕 P
  have hM : Martingale M 𝓕 P := martingale_martingalePart hUa hUi
  have hMA : M + A = U := martingalePart_add_predictablePart 𝓕 P U
  have hAi (n : ℕ) : Integrable (A n) P := by
    have h := congrFun hMA n
    rw [Pi.add_apply] at h
    rw [eq_sub_of_add_eq' h]
    exact (hUi n).sub (hM.integrable n)
  have hbound : ∀ ω, ((τ ω : ℕ) : ℕ∞) ≤ N := fun ω ↦ by exact_mod_cast hb ω
  have hMτ : Integrable (fun ω ↦ M (τ ω) ω) P := by
    simpa only [stoppedValue_natCast] using integrable_stoppedValue ℕ hτ hM.integrable hbound
  have hAτ : Integrable (fun ω ↦ A (τ ω) ω) P := by
    simpa only [stoppedValue_natCast] using integrable_stoppedValue ℕ hτ hAi hbound
  have hU (n : ℕ) (ω : Ω) : U n ω = M n ω + A n ω := (congrFun (congrFun hMA n) ω).symm
  have hA0 : A 0 = 0 := predictablePart_zero
  calc ∫ ω, U (τ ω) ω ∂P = ∫ ω, (M (τ ω) ω + A (τ ω) ω) ∂P := by simp only [hU]
    _ = ∫ ω, M 0 ω ∂P + ∫ ω, A (τ ω) ω ∂P := by
        rw [integral_add hMτ hAτ, hM.integral_stoppedValue_eq hτ hb]
    _ = ∫ ω, U 0 ω ∂P + ∫ ω, A (τ ω) ω ∂P := by
        simp only [hU 0, hA0, Pi.zero_apply, add_zero]

/-- The first index in `[0, N]` at which the compensator of the Snell envelope decreases, `N` if it
does not decrease before `N`: the **largest optimal stopping time**. -/
noncomputable def snellLargestTime (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℕ :=
  hittingBtwn (fun i ω ↦ predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (i + 1) ω -
    predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P i ω) (Iio 0) 0 N

theorem snellLargestTime_le (N : ℕ) (ω : Ω) : snellLargestTime P 𝓕 Z N ω ≤ N := hittingBtwn_le ω

theorem snellLargestTime_stopping (N : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ ((snellLargestTime P 𝓕 Z N ω : ℕ) : ℕ∞) := by
  unfold snellLargestTime
  refine Adapted.isStoppingTime_hittingBtwn ?_ measurableSet_Iio
  intro i
  exact ((stronglyAdapted_predictablePart (f := snellEnvelope P 𝓕 Set.univ Z N) (ℱ := 𝓕)
    (μ := P) i).measurable).sub
    ((stronglyAdapted_predictablePart' (f := snellEnvelope P 𝓕 Set.univ Z N) (ℱ := 𝓕)
      (μ := P) i).measurable)

/-- Before the largest optimal time the compensator is constant at `0`, and at it the envelope
meets the reward. Almost surely. -/
theorem ae_snellLargestTime_spec (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P) (N : ℕ) :
    ∀ᵐ ω ∂P, predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P
        (snellLargestTime P 𝓕 Z N ω) ω = 0 ∧
      snellEnvelope P 𝓕 Set.univ Z N (snellLargestTime P 𝓕 Z N ω) ω =
        Z (snellLargestTime P 𝓕 Z N ω) ω ∧
      (snellLargestTime P 𝓕 Z N ω < N →
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (snellLargestTime P 𝓕 Z N ω + 1) ω <
          predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (snellLargestTime P 𝓕 Z N ω) ω) := by
  filter_upwards [predictablePart_snellEnvelope_antitone ha hi N,
    ae_forall_predictablePart_snellEnvelope_succ_eq ha hi N] with ω hanti hflat
  have hbound : snellLargestTime P 𝓕 Z N ω ≤ N := snellLargestTime_le N ω
  have hbefore : ∀ j, j < snellLargestTime P 𝓕 Z N ω →
      predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (j + 1) ω =
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P j ω := fun j hj ↦ by
    have hn := notMem_of_lt_hittingBtwn
      (u := fun i ω ↦ predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (i + 1) ω -
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P i ω) (s := Iio (0 : ℝ)) hj
      (Nat.zero_le j)
    have hn' : ¬ (predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (j + 1) ω -
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P j ω < 0) := hn
    exact le_antisymm (hanti (Nat.le_succ j)) (sub_nonneg.1 (not_lt.1 hn'))
  have hlt : snellLargestTime P 𝓕 Z N ω < N →
      predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (snellLargestTime P 𝓕 Z N ω + 1) ω <
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (snellLargestTime P 𝓕 Z N ω) ω :=
    fun h ↦ sub_neg.1 (hittingBtwn_mem_set_of_hittingBtwn_lt
      (u := fun i ω ↦ predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P (i + 1) ω -
        predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P i ω) (s := Iio (0 : ℝ)) h)
  have hzero : ∀ j, j ≤ snellLargestTime P 𝓕 Z N ω →
      predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P j ω = 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih => intro hj; rw [hbefore j (by omega), ih (by omega)]
  refine ⟨hzero _ le_rfl, ?_, hlt⟩
  rcases hbound.lt_or_eq with hN | hN
  · by_contra hne
    have hdom : Z (snellLargestTime P 𝓕 Z N ω) ω ≤
        snellEnvelope P 𝓕 Set.univ Z N (snellLargestTime P 𝓕 Z N ω) ω := by
      simpa only [min_eq_left hbound] using snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z)
        (N := N) (Or.inl (mem_univ (snellLargestTime P 𝓕 Z N ω))) ω
    exact (hlt hN).ne (hflat _ hN (lt_of_le_of_ne hdom (Ne.symm hne)))
  · rw [hN, snellEnvelope_after_horizon le_rfl]

/-- **The largest optimal time is optimal.** The first time the compensator of the Snell envelope
decreases attains the value of the optimal stopping problem. -/
theorem integral_stoppedValue_snellLargestTime (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (N : ℕ) :
    ∫ ω, Z (snellLargestTime P 𝓕 Z N ω) ω ∂P = ∫ ω, snellEnvelope P 𝓕 Set.univ Z N 0 ω ∂P := by
  have hspec := ae_snellLargestTime_spec ha hi N
  have h1 := integral_snellEnvelope_stopped ha hi
    (snellLargestTime_stopping (P := P) (𝓕 := 𝓕) (Z := Z) N)
    (snellLargestTime_le (P := P) (𝓕 := 𝓕) (Z := Z) N)
  have hcongr : ∫ ω, Z (snellLargestTime P 𝓕 Z N ω) ω ∂P =
      ∫ ω, snellEnvelope P 𝓕 Set.univ Z N (snellLargestTime P 𝓕 Z N ω) ω ∂P :=
    integral_congr_ae (by filter_upwards [hspec] with ω h using h.2.1.symm)
  have hA0 : ∫ ω, predictablePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P
      (snellLargestTime P 𝓕 Z N ω) ω ∂P = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hspec] with ω h using h.1)
  rw [hcongr, h1, hA0, add_zero]

/-- **Every optimal stopping time is at most the largest one.** A stopping time `τ ≤ N` whose
expected reward is the value `𝔼[U_0]` of the optimal stopping problem satisfies
`τ ≤ snellLargestTime` almost surely: an optimal rule cannot continue past a decrease of the
compensator. -/
theorem ae_le_snellLargestTime (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P) {N : ℕ}
    {τ : Ω → ℕ} (hτ : IsStoppingTime 𝓕 fun ω ↦ ((τ ω : ℕ) : ℕ∞)) (hb : ∀ ω, τ ω ≤ N)
    (hopt : ∫ ω, Z (τ ω) ω ∂P = ∫ ω, snellEnvelope P 𝓕 Set.univ Z N 0 ω ∂P) :
    ∀ᵐ ω ∂P, τ ω ≤ snellLargestTime P 𝓕 Z N ω := by
  set U := snellEnvelope P 𝓕 Set.univ Z N
  set A := predictablePart U 𝓕 P
  have hUa : StronglyAdapted 𝓕 U := snellEnvelope_stronglyAdapted ha N
  have hUi : ∀ i, Integrable (U i) P := snellEnvelope_integrable hi N
  have hbound : ∀ ω, ((τ ω : ℕ) : ℕ∞) ≤ N := fun ω ↦ by exact_mod_cast hb ω
  have hZτ : Integrable (fun ω ↦ Z (τ ω) ω) P := by
    simpa only [stoppedValue_natCast] using integrable_stoppedValue ℕ hτ hi hbound
  have hUτ : Integrable (fun ω ↦ U (τ ω) ω) P := by
    simpa only [stoppedValue_natCast] using integrable_stoppedValue ℕ hτ hUi hbound
  set M := martingalePart U 𝓕 P
  have hMi : Martingale M 𝓕 P := martingale_martingalePart hUa hUi
  have hMA : M + A = U := martingalePart_add_predictablePart 𝓕 P U
  have hAi (n : ℕ) : Integrable (A n) P := by
    have h := congrFun hMA n
    rw [Pi.add_apply] at h
    rw [eq_sub_of_add_eq' h]
    exact (hUi n).sub (hMi.integrable n)
  have hAτ : Integrable (fun ω ↦ A (τ ω) ω) P := by
    simpa only [stoppedValue_natCast] using integrable_stoppedValue ℕ hτ hAi hbound
  have hdom : ∫ ω, Z (τ ω) ω ∂P ≤ ∫ ω, U (τ ω) ω ∂P :=
    integral_mono hZτ hUτ fun ω ↦ by
      simpa only [min_eq_left (hb ω)] using snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z)
        (N := N) (Or.inl (mem_univ (τ ω))) ω
  have hint : ∫ ω, U (τ ω) ω ∂P = ∫ ω, U 0 ω ∂P + ∫ ω, A (τ ω) ω ∂P :=
    integral_snellEnvelope_stopped ha hi hτ hb
  have hanti : ∀ᵐ ω ∂P, Antitone fun n ↦ A n ω := predictablePart_snellEnvelope_antitone ha hi N
  have hA0 : A 0 = 0 := predictablePart_zero
  have hnonpos : ∀ᵐ ω ∂P, A (τ ω) ω ≤ 0 := by
    filter_upwards [hanti] with ω h
    calc A (τ ω) ω ≤ A 0 ω := h (Nat.zero_le _)
      _ = 0 := by simp [hA0]
  have hge : 0 ≤ ∫ ω, A (τ ω) ω ∂P := by linarith
  have hAzero : ∀ᵐ ω ∂P, A (τ ω) ω = 0 := by
    have h0 : ∫ ω, -A (τ ω) ω ∂P = 0 := by
      rw [integral_neg]
      exact neg_eq_zero.2 (le_antisymm (integral_nonpos_of_ae hnonpos) hge)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hnonpos] with ω h using neg_nonneg.2 h) hAτ.neg).1 h0] with ω h
    simpa using h
  have hspec : ∀ᵐ ω ∂P, A (snellLargestTime P 𝓕 Z N ω) ω = 0 ∧
      U (snellLargestTime P 𝓕 Z N ω) ω = Z (snellLargestTime P 𝓕 Z N ω) ω ∧
      (snellLargestTime P 𝓕 Z N ω < N →
        A (snellLargestTime P 𝓕 Z N ω + 1) ω < A (snellLargestTime P 𝓕 Z N ω) ω) :=
    ae_snellLargestTime_spec ha hi N
  filter_upwards [hanti, hAzero, hspec] with ω hanti' hA hspec'
  by_contra hlt
  have hlt' := not_le.1 hlt
  have hN : snellLargestTime P 𝓕 Z N ω < N := hlt'.trans_le (hb ω)
  have h1 := hspec'.2.2 hN
  have h2 : A (τ ω) ω ≤ A (snellLargestTime P 𝓕 Z N ω + 1) ω := hanti' (Nat.succ_le_of_lt hlt')
  rw [hspec'.1] at h1
  linarith

end MathFin
