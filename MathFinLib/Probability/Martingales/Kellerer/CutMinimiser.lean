/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Martingales.Kellerer.Pasting

/-!
# One law that is almost Markov at every date

For a payoff `f(X_t)` and a date `u ≤ t`, the **gap** is what the raw past of `u` adds to the
forecast that uses the value at `u` alone. A nonempty compact family of laws with fixed marginals,
equicontinuous in probability and stable under cutting the past at any date (`paste r P P`),
contains one law whose gaps, for finitely many bounded payoffs, are small at every date up to the
payoff's own.

The proof follows the curve `u ↦ A(u)`, the sum over the payoffs of the mean squares of their
forecasts from the past of `u`. Cutting at `r` lowers `A(r)` by the sum of the gaps at `r`, does
not raise `A` after `r`, and before `r` leaves it below its new value at `r`. The law is chosen by
minimising the excess of `A` over finitely many levels, one after the other from the highest one
down. The excess is a weighted sum over a dense sequence of dates, so no integral over the dates is
needed. A large gap at `r` would let a cut lower the excess at some level without raising it at a
higher one.

## Main definitions

* `ProcessLaw.gap P u t f`: what the raw past of `u` adds to the forecast of `f(X_t)` from the
  value at `u`.

## Main results

* `exists_successive_minimiser`: lower semicontinuous functions can be minimised one after the
  other on a compact set.
* `ProcessLaw.exists_forall_gap_le`: Liu's lemma, a law with small gaps at all dates.

## References

* [Z. Liu, *A multidimensional Kellerer theorem for the raw natural
  filtration*][Liu2026Kellerer], Lemma 3.1

## Tags

Markov process, conditional independence, forecast, lexicographic minimum, MSC 60J25
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal unitInterval

namespace MathFinLib

/-- Lower semicontinuous functions can be minimised one after the other on a compact set, each
over the minimisers of the previous ones. -/
lemma exists_successive_minimiser {X : Type*} [TopologicalSpace X] (n : ℕ) {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (V : ℕ → X → ℝ≥0∞)
    (hV : ∀ k, LowerSemicontinuousOn (V k) K) :
    ∃ x ∈ K, ∀ y ∈ K, ∀ k < n, (∀ j < k, V j y ≤ V j x) → V k x ≤ V k y := by
  induction n generalizing K V with
  | zero => exact ⟨hne.some, hne.some_mem, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, hmin⟩ := (hV 0).exists_isMinOn hne hK
    obtain ⟨x, hx, h⟩ := ih ((hV 0).isCompact_inter_preimage_Iic hK (V 0 z))
      ⟨z, hz, le_refl (V 0 z)⟩ (fun k ↦ V (k + 1)) fun k ↦ (hV (k + 1)).mono inter_subset_left
    refine ⟨x, hx.1, fun y hy k hk hj ↦ ?_⟩
    cases k with
    | zero => exact le_trans hx.2 (hmin hy)
    | succ k =>
      exact h y ⟨hy, (hj 0 k.succ_pos).trans hx.2⟩ k (by omega) fun j hjk ↦ hj (j + 1) (by omega)

namespace ProcessLaw

/-- How much the raw past of `u`, over the value at `u`, improves the forecast of `f` at `t`. -/
noncomputable def gap {T E : Type*} [Preorder T] [MeasurableSpace E] (P : ProcessLaw T E) (u t : T)
    (f : E → ℝ) : ℝ :=
  forecast P.toMeasure (cylinderEvents (Iic u)) (fun ω ↦ f (ω t)) -
    forecast P.toMeasure (cylinderEvents {u}) (fun ω ↦ f (ω t))

section Score

variable {E : Type*} [MeasurableSpace E] {P : ProcessLaw I E} {r t : I} {f : E → ℝ}

/-- The mean square of the forecast from the past of `u`; from `t` on, that of the payoff. -/
private noncomputable def score (P : ProcessLaw I E) (t : I) (f : E → ℝ) (u : I) : ℝ :=
  forecast P.toMeasure (cylinderEvents (Iic (min u t))) (fun ω ↦ f (ω t))

private lemma score_mono (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Monotone (score P t f) :=
  fun _ _ h ↦ forecast_mono (cylinderEvents_mono (Iic_subset_Iic.2 (min_le_min_right t h)))
    cylinderEvents_le_pi (hf.comp (measurable_pi_apply t)) fun _ ↦ hb _

/-- There is no gap at maturity. -/
private lemma gap_self (P : ProcessLaw I E) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (t : I) :
    gap P t t f = 0 := by
  rw [gap, forecast_of_measurable cylinderEvents_le_pi (measurable_comp_eval self_mem_Iic hf)
    fun _ ↦ hb _, forecast_of_measurable cylinderEvents_le_pi (measurable_comp_eval rfl hf)
    fun _ ↦ hb _,
    sub_self]

/-- There is no gap at the first date. -/
private lemma gap_zero (P : ProcessLaw I E) (t : I) (f : E → ℝ) : gap P 0 t f = 0 := by
  have : (Iic 0 : Set I) = {0} := Iic_bot
  rw [gap, this, sub_self]

variable [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E]

/-- Cutting at `r` does not improve the forecasts made from `r` on. -/
private lemma score_paste_le (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {u : I} (hu : r ≤ u) :
    score (paste r P P) t f u ≤ score P t f u := by
  have h : IsPasting r P P (paste r P P) := isPasting_paste rfl
  rcases le_or_gt t r with htr | hrt
  · exact (h.forecast_past (Iic_subset_Iic.2 ((min_le_right _ _).trans htr))
      (measurable_comp_eval htr hf) fun _ ↦ hb _).le
  · rw [score, h.forecast_Iic (le_min hu hrt.le) (measurable_comp_eval hrt.le hf) fun _ ↦ hb _]
    exact forecast_mono (cylinderEvents_mono Icc_subset_Iic_self) cylinderEvents_le_pi
      (hf.comp (measurable_pi_apply t)) fun _ ↦ hb _

/-- Cutting at `r` removes the gap at `r`. -/
private lemma score_paste_self (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hr : r < t) :
    score (paste r P P) t f r = score P t f r - gap P r t f := by
  have h : IsPasting r P P (paste r P P) := isPasting_paste rfl
  rw [score, h.forecast_Iic (le_min le_rfl hr.le) (measurable_comp_eval hr.le hf) fun _ ↦ hb _,
    score, gap, min_eq_left hr.le, Icc_self]
  ring

end Score

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {μ : I → ProbabilityMeasure E}

/-- **Liu's lemma.** Let a nonempty compact family of laws with fixed marginals be equicontinuous in
probability and contain `paste r P P` with every `P`, for all `r`. For finitely many payoffs
`f i (X_{t i})` bounded by one and `ε > 0`, it contains one law whose gap for each `i` is at most
`ε` at every date `u ≤ t i`. -/
theorem exists_forall_gap_le {K : Set (ProcessLaw I E)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKμ : K ⊆ withMarginals μ) (hcut : ∀ P ∈ K, ∀ r, paste r P P ∈ K)
    (hcont : EquicontinuousInProbability K) {ι : Type*} [Finite ι] (t : ι → I) (f : ι → E → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ K, ∀ i, ∀ u ≤ t i, gap P u (t i) (f i) ≤ ε := by
  cases nonempty_fintype ι
  -- `A P u` is the total mean square of the forecasts from the past of `u`
  let A (P : ProcessLaw I E) (u : I) : ℝ := ∑ i, score P (t i) (f i) u
  have hA_mono P : Monotone (A P) := fun _ _ h ↦
    Finset.sum_le_sum fun i _ ↦ score_mono (hf i) (hb i) h
  have hA_le P u : A P u ≤ Fintype.card ι :=
    (Finset.sum_le_sum fun i _ ↦ forecast_le_one fun _ ↦ hb i _).trans (by simp)
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq I
  -- the excess over the level `card ι - k ε`, summed over a dense sequence of dates
  let g (k n : ℕ) (x : ℝ) : ℝ≥0∞ := 2⁻¹ ^ n * ENNReal.ofReal (x - (Fintype.card ι - k * ε))
  have hg_mono k n : Monotone (g k n) := fun _ _ h ↦ by dsimp only [g]; gcongr
  let V (k : ℕ) (P : ProcessLaw I E) : ℝ≥0∞ := ∑' n, g k n (A P (q n))
  have hV k : LowerSemicontinuousOn (V k) K := by
    refine lowerSemicontinuousOn_tsum fun n ↦ Continuous.comp_lowerSemicontinuousOn (g := g k n)
      ?_ ?_ (hg_mono k n)
    · exact (ENNReal.continuous_const_mul (by simp)).comp
        (ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const))
    · exact lowerSemicontinuousOn_sum fun i _ ↦
        (lowerSemicontinuousOn_forecast μ _ (t i) (hf i) (hb i)).mono hKμ
  obtain ⟨P, hPK, hmin⟩ :=
    exists_successive_minimiser (⌊Fintype.card ι / ε⌋₊ + 2) hK hne V hV
  refine ⟨P, hPK, fun i r hr ↦ not_lt.1 fun hgap ↦ ?_⟩
  have hrt : r < t i := hr.lt_of_ne fun h ↦ by
    rw [h, gap_self P (hf i) (hb i)] at hgap; exact hgap.not_gt hε
  have hr0 : 0 < r := unitInterval.pos_iff_ne_zero.2 fun h ↦ by
    rw [h, gap_zero] at hgap; exact hgap.not_gt hε
  -- cutting `P` at `r` lowers the curve by more than `ε` at `r`
  let Q := paste r P P
  have hQP u (hu : r ≤ u) : A Q u ≤ A P u :=
    Finset.sum_le_sum fun i _ ↦ score_paste_le (hf i) (hb i) hu
  have hdrop : A Q r < A P r - ε := by
    have h1 := score_paste_self (P := P) (hf i) (hb i) hrt
    have h2 := Finset.single_le_sum
      (f := fun j ↦ score P (t j) (f j) r - score Q (t j) (f j) r)
      (fun j _ ↦ sub_nonneg.2 (score_paste_le (hf j) (hb j) le_rfl)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at h2
    simp only [A]
    linarith
  -- a level strictly between the new and the old value at `r`
  let k := ⌊(Fintype.card ι - A P r) / ε⌋₊ + 1
  have hk1 : Fintype.card ι - k * ε < A P r := by
    have := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one ((Fintype.card ι - A P r) / ε))
    push_cast [k]
    linarith
  have hk2 : A Q r < Fintype.card ι - k * ε := by
    have := (le_div_iff₀ hε).1
      (Nat.floor_le (div_nonneg (sub_nonneg.2 (hA_le P r)) hε.le))
    push_cast [k]
    linarith
  have hkn : k < ⌊Fintype.card ι / ε⌋₊ + 2 := by
    have : 0 ≤ A P r := Finset.sum_nonneg fun _ _ ↦ forecast_nonneg
    have : ⌊(Fintype.card ι - A P r) / ε⌋₊ ≤ ⌊Fintype.card ι / ε⌋₊ := by gcongr; linarith
    omega
  -- at this level and the higher ones the cut does not raise the excess
  have hterm j (hj : j ≤ k) n : g j n (A Q (q n)) ≤ g j n (A P (q n)) := by
    rcases le_total (q n) r with hn | hn
    · have : (j : ℝ) * ε ≤ k * ε := by gcongr
      have := hA_mono Q hn
      simp only [g]
      rw [ENNReal.ofReal_of_nonpos (by linarith), mul_zero]
      exact zero_le
    · exact hg_mono j n (hQP _ hn)
  refine (hmin Q (hcut P hPK r) k hkn fun j hj ↦ tsum_le_tsum (hterm j hj.le)).not_gt ?_
  -- and at this level it lowers the excess, by left continuity at `r`
  obtain ⟨s, hs, hAs⟩ : ∃ s < r, Fintype.card ι - k * ε < A P s := by
    have : Nonempty ι := ⟨i⟩
    have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    obtain ⟨δ, hδ, hδA⟩ : ∃ δ > 0, Fintype.card ι - k * ε < A P r - Fintype.card ι * δ :=
      ⟨(A P r - (Fintype.card ι - k * ε)) / (2 * Fintype.card ι),
        div_pos (sub_pos.2 hk1) (by positivity), by field_simp; linarith⟩
    have hcontP : EquicontinuousInProbability {P} :=
      hcont.mono (singleton_subset_iff.2 hPK)
    have hleft i : ∃ s < r, score P (t i) (f i) r - δ ≤ score P (t i) (f i) s := by
      rcases lt_or_ge (t i) r with htr | hrt
      · exact ⟨t i, htr, by rw [score, score, min_eq_right htr.le, min_self]; linarith⟩
      · obtain ⟨s, hs, h⟩ := exists_lt_forecast P hcontP hr0
          ((hf i).comp (measurable_pi_apply (t i))) (fun _ ↦ hb i _) hδ
        exact ⟨s, hs, by rwa [score, score, min_eq_left hrt, min_eq_left (hs.le.trans hrt)]⟩
    choose s hs h using hleft
    refine ⟨Finset.univ.sup' Finset.univ_nonempty s, (Finset.sup'_lt_iff _).2 fun i _ ↦ hs i, ?_⟩
    calc Fintype.card ι - k * ε < A P r - Fintype.card ι * δ := hδA
      _ = ∑ i, (score P (t i) (f i) r - δ) := by simp [A, Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦
        (h i).trans (score_mono (hf i) (hb i) (Finset.le_sup' s hi))
  obtain ⟨_, ⟨n, rfl⟩, hsn, hnr⟩ := hq.exists_between hs
  refine ENNReal.tsum_lt_tsum (i := n) ?_ (hterm k le_rfl) ?_
  · refine ne_top_of_le_ne_top (b := 2 * ENNReal.ofReal (k * ε)) (by finiteness) ?_
    rw [← ENNReal.tsum_geometric_two, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n ↦ ?_
    dsimp only [g]
    gcongr
    linarith [hA_le Q (q n)]
  · have := hA_mono Q hnr.le
    have := hA_mono P hsn.le
    dsimp only [g]
    rw [ENNReal.ofReal_of_nonpos (by linarith), mul_zero]
    exact ENNReal.mul_pos (by simp) (by simpa using by linarith)

end ProcessLaw

end MathFinLib
