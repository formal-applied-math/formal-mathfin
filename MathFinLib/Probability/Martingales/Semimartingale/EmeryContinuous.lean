/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.ContinuousExit
public import MathFinLib.Probability.Martingales.Semimartingale.BurkholderInequality
public import MathFinLib.Probability.Martingales.Semimartingale.EmeryTopology

/-!
# The topology of Émery on continuous local martingales

Émery convergence asks more than uniform convergence on compacts in probability: the elementary
integrals of all simple integrands bounded by `1` must converge uniformly. For continuous local
martingales the two agree. Stop such a process when its absolute value reaches a small `δ`. It is
then a martingale with values in `[-δ, δ]`, and the maximal inequality for elementary integrals
bounds all of them at once.

## Main results

* `tendstoEmery_zero_of_isLocalMartingale_of_continuous`: convergence to `0`, along any filter.
* `tendstoEmery_of_tendstoUcp_of_continuous`: sequences of continuous local martingales which
  converge uniformly on compacts in probability converge in the topology of Émery.

## References

* [M. Émery, *Une topologie sur l'espace des semimartingales*][Emery1979]

## Tags

Émery topology, semimartingale topology, continuous local martingale, uniform convergence on
compacts in probability, MSC 60G44, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω κ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {l : Filter κ}

/-- **Continuous local martingales which tend to `0` uniformly on compacts in probability tend to
`0` in the topology of Émery**, under a finite measure and along any filter. -/
theorem tendstoEmery_zero_of_isLocalMartingale_of_continuous [IsFiniteMeasure P]
    {Yn : κ → ℝ≥0 → Ω → ℝ} (hm : ∀ k, IsLocalMartingale (Yn k) 𝓕 P)
    (ha : ∀ k, StronglyAdapted 𝓕 (Yn k)) (hc : ∀ k ω, Continuous (Yn k · ω))
    (h : TendstoUcp P Yn l 0) : TendstoEmery 𝓕 P Yn l 0 := by
  -- one process: before `|Y|` reaches `δ` it is a martingale with values in `[-δ, δ]`
  have key (k : κ) (T : ℝ≥0) (ε : ℝ≥0∞) (δ : ℝ≥0) (hδ : 0 < δ) :
      ε * emerySup 𝓕 P T ε (Yn k) ≤
        ε * P {ω | (δ : ℝ≥0∞) ≤ supUpTo T (Yn k) ω} + 2 * (2 * δ * P univ) := by
    set τ : Ω → WithTop ℝ≥0 := hittingAfter (Yn k) {x | (δ : ℝ) ≤ ‖x‖} ⊥ with hτ
    set N := stoppedProcess (fun s ↦ {ω | ⊥ < τ ω}.indicator (Yn k s)) τ with hN
    have hτs : IsStoppingTime 𝓕 τ := (ha k).isStoppingTime_hittingAfter_norm (hc k) δ ⊥
    have hNb (t : ℝ≥0) (ω : Ω) : ‖N t ω‖ ≤ δ :=
      norm_stoppedIndicator_hittingAfter_le (hc k) δ.2 t ω
    have hNm : Martingale N 𝓕 P := by
      refine bounded_localMartingale_is_martingale
        ((isStable_martingale (𝓕 := 𝓕) (P := P)).locally _ (hm k) _ hτs)
        ((ha k).stoppedProcess_indicator (fun ω ↦ (hc k ω).isCadlag.isRightContinuous) hτs) hNb
    have hNc (ω : Ω) : IsRightContinuous (N · ω) :=
      (rightContinuous_indicator (fun ω ↦ (hc k ω).isCadlag.isRightContinuous) _ ω).stoppedProcess τ
    have hle (V : SimpleProcess ℝ 𝓕) : P {ω | ε ≤ supUpTo T (simpleInt V (Yn k)) ω} ≤
        P {ω | (δ : ℝ≥0∞) ≤ supUpTo T (Yn k) ω} + P {ω | ε ≤ supUpTo T (simpleInt V N) ω} := by
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hT : τ ω ≤ T
      · obtain ⟨u, hu, h1⟩ := (hittingAfter_le_iff_of_isClosed
          (isClosed_le continuous_const continuous_norm) (hc k ω) ⊥ T).1 hT
        refine .inl (le_trans ?_ (enorm_le_supUpTo (Yn k) hu.2 ω))
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal h1
      · refine .inr (le_trans hω (supUpTo_le_iff.2 fun t ht ↦ ?_))
        rw [simpleInt_congr_of_forall_le (Y := N) V fun s hs ↦ ?_]
        · exact enorm_le_supUpTo _ ht ω
        · have h1 : (s : WithTop ℝ≥0) ≤ τ ω :=
            (WithTop.coe_le_coe.2 (hs.trans ht)).trans (not_le.1 hT).le
          rw [hN, stoppedProcess_eq_of_le h1, indicator_of_mem]
          exact bot_le.trans_lt (not_le.1 hT)
    have hB (V : SimpleProcess ℝ 𝓕) (hV : ∀ t ω, |V t ω| ≤ 1) :
        ε * P {ω | ε ≤ supUpTo T (simpleInt V N) ω} ≤ 2 * (2 * δ * P univ) := by
      refine (mul_measure_supUpTo_simpleInt_le hNm hNc V (c := 1) (by simpa using hV) T).trans ?_
      rw [ENNReal.coe_one, mul_one]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const]
      refine lintegral_mono fun ω ↦ ?_
      have h1 (t : ℝ≥0) : ‖N t ω‖ₑ ≤ δ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hNb t ω)
      refine (eNorm_sub_le).trans ?_
      rw [two_mul]
      exact add_le_add (h1 T) (h1 0)
    simp only [emerySup, ENNReal.mul_iSup]
    refine iSup₂_le fun V hV ↦ (mul_le_mul_right (hle V) ε).trans ?_
    rw [mul_add]
    exact add_le_add_right (hB V hV) _
  have h0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in l, P {ω | ε ≤ ‖(Yn k - 0) 0 ω‖ₑ} ≤ ε := fun ε hε ↦ by
    filter_upwards [h.eventually_le 0 hε hε] with k hk
    simpa only [supUpTo_zero_left] using hk
  refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) h0
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε zero_lt_one
  have het : e ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨δ, hδ, hδ'⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.mul_ne_top (by simp : (4 : ℝ≥0∞) ≠ ∞) (measure_ne_top P univ))
    (mul_ne_zero he0.ne' (ENNReal.half_pos he0.ne').ne')
  filter_upwards [h.eventually_le T (ENNReal.coe_pos.2 hδ) (ENNReal.half_pos he0.ne')] with k hk
  rw [sub_zero] at hk ⊢
  refine (emerySup_anti T (min_le_left ε 1) _).trans (le_trans ?_ (min_le_left ε 1))
  refine (ENNReal.mul_le_mul_iff_right he0.ne' het).1 ((key k T e δ hδ).trans ?_)
  calc e * P {ω | (δ : ℝ≥0∞) ≤ supUpTo T (Yn k) ω} + 2 * (2 * δ * P univ)
      ≤ e * (e / 2) + e * (e / 2) := by
        refine add_le_add (mul_le_mul_right hk e) (le_trans (le_of_eq ?_) hδ'.le)
        ring
    _ = e * e := by rw [← mul_add, ENNReal.add_halves]

/-- **For continuous local martingales uniform convergence on compacts in probability is Émery
convergence**, under a finite measure and a complete filtration. Nothing is asked of the limit. -/
theorem tendstoEmery_of_tendstoUcp_of_continuous [IsFiniteMeasure P] [𝓕.IsComplete P]
    {Yn : ℕ → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} (hm : ∀ k, IsLocalMartingale (Yn k) 𝓕 P)
    (ha : ∀ k, StronglyAdapted 𝓕 (Yn k)) (hc : ∀ k ω, Continuous (Yn k · ω))
    (h : TendstoUcp P Yn atTop Y) : TendstoEmery 𝓕 P Yn atTop Y := by
  have h1 : TendstoUcp P (fun p : ℕ × ℕ ↦ Yn p.1 - Yn p.2) (atTop ×ˢ atTop) 0 := by
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_self] using
      (h.comp tendsto_fst).add ((h.comp tendsto_snd).const_smul (-1))
  have h2 := tendstoEmery_zero_of_isLocalMartingale_of_continuous
    (fun p : ℕ × ℕ ↦ isLocalMartingale_sub (hm p.1) (hm p.2))
    (fun p ↦ (ha p.1).sub (ha p.2)) (fun p ω ↦ (hc p.1 ω).sub (hc p.2 ω)) h1
  obtain ⟨Z, -, -, hZ⟩ := exists_tendstoEmery_of_cauchy ha (fun k ω ↦ (hc k ω).isCadlag)
    fun T ε hε ↦ by
      have h3 := ((h2 T ε hε).1.eventually (ge_mem_nhds hε)).and
        ((h2 T ε hε).2.eventually (ge_mem_nhds hε))
      rw [prod_atTop_atTop_eq] at h3
      obtain ⟨⟨a, b⟩, hN⟩ := eventually_atTop.1 h3
      refine ⟨max a b, fun m hm n hn ↦ ?_⟩
      have h4 := hN (m, n) ⟨(le_max_left a b).trans hm, (le_max_right a b).trans hn⟩
      rwa [sub_zero] at h4
  exact hZ.congr (fun _ ↦ .of_forall fun _ _ ↦ rfl) (hZ.tendstoUcp.ae_eq h)

end MathFinLib
