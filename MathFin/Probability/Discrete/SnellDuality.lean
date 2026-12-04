/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Discrete.SnellDoobDecomposition
public import MathFin.Probability.Discrete.DiscreteStoppingValue
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Martingale duality of the Snell envelope

The martingale duality for the discrete optimal stopping value of an adapted integrable reward
`Z` with horizon `N`. For every martingale `M` adapted to the same filtration with `M 0 = 0`, the
value `stoppingValue P 𝓕 Z N` is at most the expected maximum of `Z k - M k` over `k ≤ N` (the
weak-duality bound). The bound is exact for the martingale part of the Doob decomposition of the
Snell envelope `U = snellEnvelope P 𝓕 Set.univ Z N`, recentered to start at `0`:

  `E[max_{k ≤ N} (Z k - (martingalePart U k - martingalePart U 0))] = E[U 0]`,

the strong-duality equality; with `stoppingValue_eq_integral_snellEnvelope` the stopping value
equals that expected maximum. At `M ≡ 0` the bound is the expected running maximum of the reward,
the value of stopping with perfect foresight.

## Main results

* `stoppingValue_le_integral_sup_sub`: the weak-duality bound: any martingale with `M 0 = 0`
  bounds the stopping value from above by the expected maximum of `Z k - M k`.
* `integral_sup_sub_martingalePart_eq`: the strong-duality equality at the recentered Doob
  martingale of the Snell envelope.
* `stoppingValue_le_integral_sup`: the perfect-foresight bound (`M ≡ 0`).
* `integral_stoppedValue_eq_zero`: the expectation of a martingale with `M 0 = 0` at a bounded
  stopping time is `0`.
* `martingale_sub_initial`: a martingale minus its initial value is a martingale.
* `integrable_sup_sub_martingale`: the maximum of `Z k - M k` over `k ≤ N` is integrable.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 19, Thm 19.4
  (eq. 19.4) and Thm 19.5 (the equality case of eq. 19.4)

## Tags

Snell envelope, martingale duality, optimal stopping, stopping value, upper bound, Doob
decomposition, martingale part, perfect foresight, MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Filter Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {Z M : ℕ → Ω → ℝ}

section Aux

variable {N : ℕ}

omit [IsProbabilityMeasure P] in
/-- The maximum of `Z k - M k` over `k ≤ N` is integrable: its absolute value is at most the
sum of the absolute values, each integrable. -/
theorem integrable_sup_sub_martingale (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (hM : Martingale M 𝓕 P) :
    Integrable (fun ω ↦ (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
      fun k ↦ Z k ω - M k ω) P := by
  have hmeas (k : ℕ) : Measurable fun ω ↦ Z k ω - M k ω :=
    ((ha k).mono (𝓕.le k) le_rfl).sub ((hM.1 k).measurable.mono (𝓕.le k) le_rfl)
  have hsup : Measurable fun ω ↦ (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
      fun k ↦ Z k ω - M k ω :=
    Finset.measurable_range_sup'' fun k _ ↦ hmeas k
  refine Integrable.mono'
    (integrable_finsetSum (Finset.range (N + 1)) fun k _ ↦ ((hi k).sub (hM.integrable k)).abs)
    hsup.aestronglyMeasurable ?_
  filter_upwards with ω
  change ‖(Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
    (fun k ↦ Z k ω - M k ω)‖ ≤ ∑ j ∈ Finset.range (N + 1), |Z j ω - M j ω|
  rw [Real.norm_eq_abs]
  have hmem : ∀ k ∈ Finset.range (N + 1), |Z k ω - M k ω| ≤
      ∑ j ∈ Finset.range (N + 1), |Z j ω - M j ω| := fun k hk ↦
    Finset.single_le_sum (f := fun j ↦ |Z j ω - M j ω|) (fun j _ ↦ abs_nonneg _) hk
  refine abs_le.2 ⟨?_, ?_⟩
  · have hs0 : Z 0 ω - M 0 ω ≤ (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        fun k ↦ Z k ω - M k ω :=
      Finset.le_sup' (f := fun k ↦ Z k ω - M k ω) (Finset.mem_range.2 (Nat.succ_pos N))
    have hneg0 := le_abs_self (-(Z 0 ω - M 0 ω))
    calc -(∑ j ∈ Finset.range (N + 1), |Z j ω - M j ω|) ≤ -|Z 0 ω - M 0 ω| :=
      neg_le_neg (hmem 0 (Finset.mem_range.2 (Nat.succ_pos N)))
      _ ≤ Z 0 ω - M 0 ω := by simpa only [neg_neg, abs_neg] using neg_le_neg hneg0
      _ ≤ (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
            fun k ↦ Z k ω - M k ω := hs0
  · refine Finset.sup'_le (nonempty_range_add_one (n := N)) (fun k ↦ Z k ω - M k ω) fun k hk ↦ ?_
    exact le_trans (le_abs_self _) (hmem k hk)

/-- The expected value of a martingale with `M 0 = 0` at a bounded stopping time is `0`: the
expectation form of optional sampling, from `expected_stoppedValue_mono` applied to `M` and to
`-M`. -/
theorem integral_stoppedValue_eq_zero (hM : Martingale M 𝓕 P) (hM0 : M 0 = 0)
    {τ : Ω → ℕ} (hτ : IsStoppingTime 𝓕 fun ω ↦ ((τ ω : ℕ) : ℕ∞)) (hb : ∀ ω, τ ω ≤ N) :
    ∫ ω, M (τ ω) ω ∂P = 0 := by
  have hcoeq : stoppedValue M (fun ω ↦ ((τ ω : ℕ) : ℕ∞)) = fun ω ↦ M (τ ω) ω := by
    funext ω
    simp [stoppedValue]
  have hcoeq2 : stoppedValue (-M) (fun ω ↦ ((τ ω : ℕ) : ℕ∞)) = fun ω ↦ -M (τ ω) ω := by
    funext ω
    simp [stoppedValue]
  have h1 := (hM.submartingale).expected_stoppedValue_mono (isStoppingTime_const 𝓕 0) hτ
    (fun (ω : Ω) ↦ WithTop.coe_nonneg.2 (Nat.zero_le (τ ω))) (fun ω ↦ WithTop.coe_le_coe.2 (hb ω))
  have h2 := (hM.neg.submartingale).expected_stoppedValue_mono (isStoppingTime_const 𝓕 0) hτ
    (fun (ω : Ω) ↦ WithTop.coe_nonneg.2 (Nat.zero_le (τ ω))) (fun ω ↦ WithTop.coe_le_coe.2 (hb ω))
  rw [hcoeq] at h1
  rw [hcoeq2] at h2
  simp only [stoppedValue_const, Pi.neg_apply, integral_neg] at h2
  simp only [stoppedValue_const] at h1
  rw [hM0] at h1 h2
  simp only [Pi.zero_apply, integral_zero] at h2
  simp only [Pi.zero_apply, integral_zero] at h1
  linarith

/-- Recentering a martingale by its initial value is a martingale. -/
theorem martingale_sub_initial (hM : Martingale M 𝓕 P) :
    Martingale (fun k ω ↦ M k ω - M 0 ω) 𝓕 P := by
  refine ⟨fun k ↦ (hM.1 k).sub ((hM.1 0).mono (𝓕.mono (Nat.zero_le k))),
    fun i j hij ↦ ?_⟩
  change P[M j - M 0 | 𝓕 i] =ᵐ[P] M i - M 0
  trans
  · exact condExp_sub (hM.integrable j) (hM.integrable 0) (𝓕 i)
  · have h0 : P[M 0 | 𝓕 i] = M 0 :=
      condExp_of_stronglyMeasurable (𝓕.le i) ((hM.1 0).mono (𝓕.mono (Nat.zero_le i)))
        (hM.integrable 0)
    exact (hM.2 i j hij).sub (Filter.EventuallyEq.of_eq h0)

end Aux

/-- **Weak duality** (eq. 19.4 of the cited source): for any martingale `M` adapted to the same
filtration with `M 0 = 0`, the stopping value of an adapted integrable reward `Z` with horizon
`N` is at most the expected maximum of `Z k - M k` over `k ≤ N`. -/
theorem stoppingValue_le_integral_sup_sub (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (hM : Martingale M 𝓕 P) (hM0 : M 0 = 0) (N : ℕ) :
    stoppingValue P 𝓕 Z N ≤
      ∫ ω, (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω - M k ω) ∂P := by
  refine stoppingValue_le Set.univ_nonempty fun θ _ ↦ ?_
  have hZeq : stoppedValue Z (fun ω ↦ ((θ.time ω : ℕ) : ℕ∞)) = fun ω ↦ Z (θ.time ω) ω := by
    funext ω
    simp [stoppedValue]
  have hintZ : Integrable (fun ω ↦ Z (θ.time ω) ω) P := by
    rw [← hZeq]
    exact integrable_stoppedValue ℕ θ.stopping hi
      (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
  have hMeq : stoppedValue M (fun ω ↦ ((θ.time ω : ℕ) : ℕ∞)) = fun ω ↦ M (θ.time ω) ω := by
    funext ω
    simp [stoppedValue]
  have hintM : Integrable (fun ω ↦ M (θ.time ω) ω) P := by
    rw [← hMeq]
    exact integrable_stoppedValue ℕ θ.stopping (fun i ↦ hM.integrable i)
      (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
  have hsplit := integral_sub hintZ hintM
  rw [integral_stoppedValue_eq_zero hM hM0 θ.stopping θ.le_horizon, sub_zero] at hsplit
  rw [← hsplit]
  refine integral_mono (hintZ.sub hintM) (integrable_sup_sub_martingale ha hi hM) fun ω ↦ ?_
  exact Finset.le_sup' (f := fun k ↦ Z k ω - M k ω)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (θ.le_horizon ω)))

/-- **Strong duality** (Thm 19.5 of the cited source, the equality case of eq. 19.4): at the
martingale part of the Doob decomposition of the Snell envelope
`U = snellEnvelope P 𝓕 Set.univ Z N`, recentered to start at `0`, the expected maximum of
`Z k - M k` over `k ≤ N` equals the expected envelope at the initial time. With
`stoppingValue_eq_integral_snellEnvelope` this is the equality case of the weak-duality
bound. -/
theorem integral_sup_sub_martingalePart_eq (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (N : ℕ) :
    ∫ ω, (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω -
          (martingalePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P k ω -
            martingalePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P 0 ω)) ∂P
      = ∫ ω, snellEnvelope P 𝓕 Set.univ Z N 0 ω ∂P := by
  obtain ⟨Mp, A, ⟨hMpm, hApa, hA0, hMA⟩, hAnti, -, -⟩ := snellEnvelope_doob_decomposition ha hi N
  have hUi : ∀ i, Integrable (snellEnvelope P 𝓕 Set.univ Z N i) P := snellEnvelope_integrable hi N
  have hMA' : ∀ n, Mp n + A n = snellEnvelope P 𝓕 Set.univ Z N n := fun n ↦ by
    simpa using congrFun hMA n
  have hAeq : ∀ n, A n = snellEnvelope P 𝓕 Set.univ Z N n - Mp n := fun n ↦ by
    linear_combination hMA' n
  have hAint : ∀ n, Integrable (A n) P := fun n ↦ hAeq n ▸ (hUi n).sub (hMpm.integrable n)
  have hcanon : ∀ n : ℕ, Mp n =ᵐ[P]
      martingalePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P n :=
    fun n ↦ (doob_decomposition_unique hMpm hApa hA0 hAint hMA n).1
  have hcongr : (fun ω ↦ (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω - (martingalePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P k ω -
          martingalePart (snellEnvelope P 𝓕 Set.univ Z N) 𝓕 P 0 ω)))
      =ᵐ[P] fun ω ↦ (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
        (fun k ↦ Z k ω - (Mp k ω - Mp 0 ω)) := by
    filter_upwards [ae_all_iff.2 fun k : ℕ => hcanon k] with ω hall
    refine Finset.sup'_congr (nonempty_range_add_one (n := N)) rfl fun k _ ↦ ?_
    rw [hall k, hall 0]
  rw [integral_congr_ae hcongr]
  have hMr : Martingale (fun k ω ↦ Mp k ω - Mp 0 ω) 𝓕 P := martingale_sub_initial hMpm
  have hMr0 : (fun k ω ↦ Mp k ω - Mp 0 ω) 0 = 0 := by
    funext ω
    simp
  have hlow := stoppingValue_le_integral_sup_sub ha hi hMr hMr0 N
  rw [stoppingValue_eq_integral_snellEnvelope ha hi N] at hlow
  refine le_antisymm ?_ hlow
  refine integral_mono_ae (integrable_sup_sub_martingale ha hi hMr)
    (snellEnvelope_integrable hi N 0) ?_
  filter_upwards [hAnti] with ω hanti
  change (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N))
      (fun k ↦ Z k ω - (Mp k ω - Mp 0 ω)) ≤ snellEnvelope P 𝓕 Set.univ Z N 0 ω
  refine Finset.sup'_le (nonempty_range_add_one (n := N))
    (fun k ↦ Z k ω - (Mp k ω - Mp 0 ω)) fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have hdom : Z k ω ≤ snellEnvelope P 𝓕 Set.univ Z N k ω := by
    have h := snellEnvelope_dominates (P := P) (𝓕 := 𝓕) (Z := Z) (N := N) (X := Set.univ)
      (Or.inl (Set.mem_univ k)) ω
    rwa [min_eq_left hkN] at h
  have hMp0ω : Mp 0 ω = snellEnvelope P 𝓕 Set.univ Z N 0 ω := by
    have h := congrFun (hMA' 0) ω
    rw [Pi.add_apply] at h
    rw [← h, congrFun hA0 ω, Pi.zero_apply, add_zero]
  have hMAk : Mp k ω + A k ω = snellEnvelope P 𝓕 Set.univ Z N k ω := congrFun (hMA' k) ω
  have hAk : A k ω ≤ A 0 ω := hanti (Nat.zero_le k)
  have hA0ω : A 0 ω = 0 := congrFun hA0 ω
  linarith

/-- The perfect-foresight bound: the stopping value is at most the expected running maximum of
the reward, the weak-duality bound at the zero martingale. -/
theorem stoppingValue_le_integral_sup (ha : Adapted 𝓕 Z) (hi : ∀ i, Integrable (Z i) P)
    (N : ℕ) :
    stoppingValue P 𝓕 Z N ≤
      ∫ ω, (Finset.range (N + 1)).sup' (nonempty_range_add_one (n := N)) (fun k ↦ Z k ω) ∂P := by
  have h := stoppingValue_le_integral_sup_sub ha hi (martingale_const 𝓕 P 0) rfl N
  simpa using h

end MathFin
