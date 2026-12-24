/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.BoundedVariationPath
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Pasting of semimartingales

Let `P` be a finite measure and let the filtration be right-continuous and complete for `P`. Let
`ρ n` be stopping times which tend to infinity almost surely, and let the adapted càdlàg process `X`
agree with a semimartingale `Z n` at all times before `ρ n`. Then `X` is a semimartingale. The value
at the time `ρ n` is free. This is more than the statement about processes which are semimartingales
when stopped at `ρ n`: there the jump at `ρ n` belongs to the stopped process. The times need not
increase.

Let `Z n = Z n 0 + M n + A n` be decompositions. The local martingale part of `X` is the sum of the
increments of `M n` between `ρ n` and `ρ (n + 1)`. What remains of `X` has between these times the
increments of `A n` and a jump at the end, so its paths have locally bounded variation.

## Main results

* `isSemimartingale_of_forall_lt`: pasting along stopping times.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II, for
  processes which agree with a semimartingale strictly before a stopping time

## Tags

semimartingale, localisation, prelocal, stopping time, finite variation, MSC 60G48, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ}

/-! ### Paths -/

/-- The time `t`, cut at `c`. -/
private noncomputable abbrev cut (c : WithTop ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) c).untopA

private lemma coe_cut (c : WithTop ℝ≥0) (t : ℝ≥0) :
    (cut c t : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) c :=
  coe_untopA_min t c

private lemma cut_of_le {c : WithTop ℝ≥0} {t : ℝ≥0} (h : (t : WithTop ℝ≥0) ≤ c) : cut c t = t :=
  WithTop.coe_injective ((coe_cut c t).trans (min_eq_left h))

private lemma coe_cut_of_ge {c : WithTop ℝ≥0} {t : ℝ≥0} (h : c ≤ t) : (cut c t : WithTop ℝ≥0) = c :=
  (coe_cut c t).trans (min_eq_right h)

private lemma cut_cut {c d : WithTop ℝ≥0} (h : c ≤ d) (t : ℝ≥0) : cut c (cut d t) = cut c t :=
  WithTop.coe_injective (by rw [coe_cut, coe_cut, coe_cut, min_assoc, min_eq_right h])

private lemma monotone_cut (c : WithTop ℝ≥0) : Monotone (cut c) := fun s t h ↦ by
  rw [← WithTop.coe_le_coe, coe_cut, coe_cut]
  exact min_le_min_right c (WithTop.coe_le_coe.2 h)

/-- A path of locally bounded variation keeps this property when it is stopped. -/
private lemma locallyBoundedVariationOn_cut {f : ℝ≥0 → ℝ} (hf : LocallyBoundedVariationOn f univ)
    (c : WithTop ℝ≥0) : LocallyBoundedVariationOn (fun t ↦ f (cut c t)) univ := fun a b _ _ ↦
  ne_top_of_le_ne_top (hf (cut c a) (cut c b) (mem_univ _) (mem_univ _))
    (eVariationOn.comp_le_of_monotoneOn f (cut c) ((monotone_cut c).monotoneOn _)
      fun _ ht ↦ ⟨mem_univ _, monotone_cut c ht.2.1, monotone_cut c ht.2.2⟩)

/-! ### Pasting -/

/-- **Pasting of semimartingales.** Let `P` be a finite measure and let the filtration be
right-continuous and complete for `P`. Let `ρ n` be stopping times which tend to infinity almost
surely, and let the adapted càdlàg process `X` agree before each `ρ n` with a semimartingale `Z n`,
almost surely. Then `X` is a semimartingale. Nothing is assumed about `X` and `Z n` at the time
`ρ n`. -/
theorem isSemimartingale_of_forall_lt [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : IsPreLocalizingSequence 𝓕 ρ P) {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale 𝓕 P (Z n))
    (hXZ : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ρ n ω → X t ω = Z n t ω) :
    IsSemimartingale 𝓕 P X := by
  -- make the times increase, and add the time `0`
  obtain ⟨τ, hτ, hτρ⟩ : ∃ τ, IsLocalizingSequence 𝓕 τ P ∧ ∀ n ω, τ n ω ≤ ρ n ω :=
    ⟨_, hρ.isLocalizingSequence_biInf, fun n ω ↦ iInf₂_le n le_rfl⟩
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ n.casesOn (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) τ
  have hσ (n : ℕ) : IsStoppingTime 𝓕 (σ n) := by
    cases n with
    | zero => exact isStoppingTime_const 𝓕 0
    | succ n => exact hτ.isStoppingTime n
  have hσm : ∀ᵐ ω ∂P, Monotone (σ · ω) := hτ.mono.mono fun ω h ↦ monotone_nat_of_le_succ fun n ↦ by
    cases n with
    | zero => exact WithTop.coe_zero.trans_le zero_le
    | succ n => exact h n.le_succ
  have hσt : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ k, (T : WithTop ℝ≥0) < σ k ω :=
    hτ.tendsto_top.mono fun ω h T ↦
      let ⟨n, hn⟩ := (h.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
      ⟨n + 1, hn⟩
  choose hZ0 M A hMl hMa hMc hM0 hA hZe using hZ
  -- the increments of the martingale parts between two consecutive times
  let D (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    stoppedProcess (M n) (σ (n + 1)) t ω - stoppedProcess (M n) (σ n) t ω
  let S (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ n ∈ Finset.range k, D n t ω
  have hMst (n : ℕ) {ν : Ω → WithTop ℝ≥0} (hν : IsStoppingTime 𝓕 ν) :
      IsLocalMartingale (stoppedProcess (M n) ν) 𝓕 P := by
    rw [← stoppedProcess_indicator_of_zero (hM0 n)]
    exact isStable_martingale.locally _ (hMl n) ν hν
  have hSl (k : ℕ) : IsLocalMartingale (S k) 𝓕 P := isLocalMartingale_sum _ fun n _ ↦
    isLocalMartingale_sub (hMst n (hσ (n + 1))) (hMst n (hσ n))
  have hSa (k : ℕ) : StronglyAdapted 𝓕 (S k) := fun t ↦
    Finset.stronglyMeasurable_fun_sum _ fun n _ ↦
      (stronglyAdapted_stoppedProcess (hMa n) (fun ω ↦ (hMc n ω).isRightContinuous) (hσ (n + 1))
        t).sub
        (stronglyAdapted_stoppedProcess (hMa n) (fun ω ↦ (hMc n ω).isRightContinuous) (hσ n) t)
  have hcut {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (c : WithTop ℝ≥0) : IsCadlag fun t ↦ f (cut c t) :=
    hf.comp_of_monotone_of_continuous (monotone_cut c) (continuous_untopA_min c)
  have hSc (k : ℕ) (ω : Ω) : IsCadlag (S k · ω) := by
    induction k with
    | zero => simpa only [S, Finset.sum_range_zero] using IsCadlag.const
    | succ k ih =>
      simp only [S, Finset.sum_range_succ]
      exact ih.add ((hcut (hMc k ω) _).sub (hcut (hMc k ω) _))
  have hS0 (k : ℕ) (ω : Ω) : S k 0 ω = 0 := Finset.sum_eq_zero fun n _ ↦ by
    simp only [D, stoppedProcess, untopA_min_zero, sub_self]
  -- the sums do not change any more before `σ k`
  have hSk {ω : Ω} (hω : Monotone (σ · ω)) {k j : ℕ} (hkj : k ≤ j) {t : ℝ≥0}
      (ht : (t : WithTop ℝ≥0) ≤ σ k ω) : S j t ω = S k t ω := by
    refine (Finset.sum_subset (Finset.range_mono hkj) fun n _ hn ↦ ?_).symm
    have hkn : k ≤ n := not_lt.1 fun h ↦ hn (Finset.mem_range.2 h)
    simp only [D]
    rw [stoppedProcess_eq_of_le (ht.trans (hω hkn)),
      stoppedProcess_eq_of_le (ht.trans (hω (hkn.trans n.le_succ))), sub_self]
  let L (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop fun k ↦ S k t ω
  have hLa : StronglyAdapted 𝓕 L := fun t ↦
    @StronglyMeasurable.limUnder ℕ Ω ℝ (𝓕 t) _ _ _ _ _ _ _ fun k ↦ hSa k t
  have hL {ω : Ω} (hω : Monotone (σ · ω)) {k : ℕ} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ σ k ω) :
      L t ω = S k t ω :=
    (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun j hj ↦ (hSk hω hj ht).symm⟩)).limUnder_eq
  -- the rest has locally bounded variation
  have hXZ' : ∀ᵐ ω ∂P, ∀ n, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < σ (n + 1) ω → X t ω = Z n t ω :=
    ae_all_iff.2 fun n ↦ (hXZ n).mono fun ω h t ht ↦ h t (ht.trans_le (hτρ n ω))
  let B (t : ℝ≥0) (ω : Ω) : ℝ := X t ω - X 0 ω - L t ω
  have hBa : StronglyAdapted 𝓕 B := fun t ↦
    ((ha t).sub ((ha 0).mono (𝓕.mono zero_le))).sub (hLa t)
  have hB : ∀ᵐ ω ∂P, IsCadlag (B · ω) ∧ B 0 ω = 0 ∧ LocallyBoundedVariationOn (B · ω) univ := by
    filter_upwards [hσm, hσt, hXZ'] with ω hω hωt hXω
    refine ⟨?_, ?_, ?_⟩
    · refine ((hc ω).sub IsCadlag.const).sub (isCadlag_of_forall_eqOn fun T ↦ ?_)
      obtain ⟨k, hk⟩ := hωt T
      exact ⟨_, hSc k ω, fun t ht ↦ hL hω ((WithTop.coe_le_coe.2 ht).trans hk.le)⟩
    · simp only [B, hL hω (k := 0) (t := 0) le_rfl, hS0, sub_self]
    · refine locallyBoundedVariationOn_of_forall_eqOn fun T ↦ ?_
      obtain ⟨k, hk⟩ := hωt T
      let J (n : ℕ) (t : ℝ≥0) : ℝ := X (cut (σ (n + 1) ω) t) ω - X (cut (σ n ω) t) ω
        - (Z n (cut (σ (n + 1) ω) t) ω - Z n (cut (σ n ω) t) ω)
      -- `J n` is `0` before `σ (n + 1)` and constant from then on
      have hJ0 (n : ℕ) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < σ (n + 1) ω) : J n t = 0 := by
        have h1 : (cut (σ n ω) t : WithTop ℝ≥0) < σ (n + 1) ω :=
          ((coe_cut _ t).trans_le (min_le_left _ _)).trans_lt ht
        simp only [J]
        rw [cut_of_le ht.le, hXω n t ht, hXω n _ h1, sub_self]
      have hJ1 (n : ℕ) (s t : ℝ≥0) (hs : σ (n + 1) ω ≤ s) (hst : s ≤ t) : J n s = J n t := by
        have ht := hs.trans (WithTop.coe_le_coe.2 hst)
        have h1 := hω n.le_succ
        have h2 : cut (σ (n + 1) ω) s = cut (σ (n + 1) ω) t :=
          WithTop.coe_injective ((coe_cut_of_ge hs).trans (coe_cut_of_ge ht).symm)
        have h3 : cut (σ n ω) s = cut (σ n ω) t := WithTop.coe_injective
          ((coe_cut_of_ge (h1.trans hs)).trans (coe_cut_of_ge (h1.trans ht)).symm)
        simp only [J, h2, h3]
      -- so its positive and its negative part increase
      have hJg (n : ℕ) (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) (hg0 : g 0 = 0) :
          LocallyBoundedVariationOn (fun t ↦ g (J n t)) univ := by
        refine MonotoneOn.locallyBoundedVariationOn fun s _ t _ hst ↦ ?_
        rcases lt_or_ge (s : WithTop ℝ≥0) (σ (n + 1) ω) with hs | hs
        · exact ((congrArg g (hJ0 n s hs)).trans hg0).trans_le (hg _)
        · exact (congrArg g (hJ1 n s t hs hst)).le
      have hJ (n : ℕ) : LocallyBoundedVariationOn (J n) univ :=
        (funext fun t ↦ max_zero_sub_max_neg_zero_eq_self (J n t) :
          (fun t ↦ max (J n t) 0 - max (-J n t) 0) = J n) ▸
        locallyBoundedVariationOn_sub (hJg n (max · 0) (fun _ ↦ le_max_right _ _) (max_self 0))
          (hJg n (fun x ↦ max (-x) 0) (fun _ ↦ le_max_right _ _) (by simp))
      refine ⟨fun t ↦ ∑ n ∈ Finset.range k, (J n t
        + (A n (cut (σ (n + 1) ω) t) ω - A n (cut (σ n ω) t) ω)),
        locallyBoundedVariationOn_finset_sum _ fun n _ ↦ locallyBoundedVariationOn_add (hJ n)
          (locallyBoundedVariationOn_sub
            (locallyBoundedVariationOn_cut ((hA n).boundedVariation ω) _)
            (locallyBoundedVariationOn_cut ((hA n).boundedVariation ω) _)), fun t ht ↦ ?_⟩
      have htk := (WithTop.coe_le_coe.2 ht).trans hk.le
      have h1 : X t ω - X 0 ω
          = ∑ n ∈ Finset.range k, (X (cut (σ (n + 1) ω) t) ω - X (cut (σ n ω) t) ω) := by
        rw [Finset.sum_range_sub fun n ↦ X (cut (σ n ω) t) ω, cut_of_le htk]
        congr 2
        exact (WithTop.coe_injective (coe_cut_of_ge (WithTop.coe_le_coe.2 zero_le))).symm
      simp only [B, hL hω htk, h1, S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [J, D, stoppedProcess]
      rw [hZe n (cut (σ (n + 1) ω) t), hZe n (cut (σ n ω) t)]
      ring
  -- change the paths on a null set
  obtain ⟨F, hFa, hF, hBF⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hBa
    (p := fun g ↦ IsCadlag g ∧ g 0 = 0 ∧ LocallyBoundedVariationOn g univ) (c := fun _ ↦ 0)
    ⟨IsCadlag.const, rfl, (monotone_const.monotoneOn univ).locallyBoundedVariationOn⟩ hB
  have hF0 (ω : Ω) : F 0 ω = 0 := (hF ω).2.1
  let N (t : ℝ≥0) (ω : Ω) : ℝ := X t ω - X 0 ω - F t ω
  have hNa : StronglyAdapted 𝓕 N := fun t ↦
    ((ha t).sub ((ha 0).mono (𝓕.mono zero_le))).sub (hFa t)
  have hNc (ω : Ω) : IsCadlag (N · ω) := ((hc ω).sub IsCadlag.const).sub (hF ω).1
  have hN0 (ω : Ω) : N 0 ω = 0 := by simp only [N, hF0, sub_self]
  have hNl : IsLocalMartingale N 𝓕 P := by
    suffices h : Locally (fun Y ↦ IsLocalMartingale Y 𝓕 P) 𝓕 N P from
      (isStable_martingale (𝓕 := 𝓕) (P := P)).locally_locally_iff'.1 h
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    rw [stoppedProcess_indicator_of_zero hN0]
    refine isLocalMartingale_congr_ae (hSl (n + 1))
      (stronglyAdapted_stoppedProcess hNa (fun ω ↦ (hNc ω).isRightContinuous) (hτ.isStoppingTime n))
      (fun ω ↦ hcut (hNc ω) _) ?_
    filter_upwards [hσm, hBF] with ω hω h t
    have h1 : N (cut (σ (n + 1) ω) t) ω = S (n + 1) (cut (σ (n + 1) ω) t) ω := by
      rw [← hL hω ((coe_cut _ t).trans_le (min_le_right _ _))]
      simp only [N, ← h, B]
      ring
    refine Eq.trans ?_ h1.symm
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m + 1 ≤ n + 1 := Finset.mem_range.1 hm
    exact congrArg₂ (fun u v ↦ M m u ω - M m v ω) (cut_cut (hω hm') t).symm
      (cut_cut (hω (m.le_succ.trans hm')) t).symm
  exact ⟨ha 0, N, F, hNl, hNa, hNc, hN0, ⟨hFa, fun ω ↦ (hF ω).1, hF0, fun ω ↦ (hF ω).2.2⟩,
    fun t ω ↦ by simp only [N]; ring⟩

end MathFinLib
