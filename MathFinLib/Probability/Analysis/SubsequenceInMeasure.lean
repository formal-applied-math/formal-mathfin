/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Convergence in measure through subsequences

Mathlib has the subsequence of a sequence which converges in measure to a known limit
(`MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`). Here the limit need not be known, and in
the other direction the convergence of a quantity follows from what happens along subsequences.

## Main results

* `MeasureTheory.exists_subseq_ae_tendsto_of_cauchy`: a sequence which is Cauchy in measure has a
  subsequence which converges almost everywhere.
* `MeasureTheory.tendstoInMeasure_of_forall_seq`: a quantity whose limit is determined, along almost
  everywhere convergent sequences, by the limits of two others converges in measure with them.

## Tags

convergence in measure, Cauchy sequence, subsequence, Borel–Cantelli lemma, MSC 28A20
-/

@[expose] public section

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}

/-- **A sequence which is Cauchy in measure has a subsequence that converges almost everywhere**,
for every measure and with values in a complete normed group. The functions need not be
measurable. -/
theorem exists_subseq_ae_tendsto_of_cauchy {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → α → E}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, μ {x | ε ≤ ‖f m x - f n x‖ₑ} ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, ∃ a, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 a) := by
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_eventually' fun k : ℕ ↦
    (h (2⁻¹ ^ k) (ENNReal.pow_pos (by simp) k)).imp
      fun N hN (K : ℕ) (hK : K ≥ N) m (hm : m ≥ K) n (hn : n ≥ K) ↦
        hN m (hK.trans hm) n (hK.trans hn)
  have hs : ∑' k, μ {x | (2⁻¹ : ℝ≥0∞) ^ k ≤ ‖f (φ (k + 1)) x - f (φ k) x‖ₑ} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      (tsum_le_tsum fun k ↦ hP k _ (hφ.monotone k.le_succ) _ le_rfl)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  refine ⟨φ, hφ, (ae_eventually_notMem hs).mono fun x hx ↦ ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hx
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_geometric_two (2⁻¹ ^ K)
    (ENNReal.pow_ne_top (by simp)) (f := fun j ↦ f (φ (K + j)) x) fun j ↦ by
      rw [edist_comm, eDist_eq_eNorm_sub, div_eq_mul_inv, ENNReal.inv_pow, ← pow_add]
      exact (not_le.1 (hK (K + j) (Nat.le_add_right _ _))).le)
  refine ⟨a, (tendsto_add_atTop_iff_nat K).1 (ha.congr fun j ↦ ?_)⟩
  rw [add_comm]

/-- **Convergence in measure of a quantity which is determined in the limit by two others.** Let `A`
and `B` converge in measure to `a` and `b`, for a finite measure. If along every sequence of indices
`F` tends to `c` at almost every point where `A` and `B` tend to `a` and `b`, then `F` converges to
`c` in measure. For one sequence, and without `A` and `B`, compare
`exists_seq_tendstoInMeasure_atTop_iff`. -/
theorem tendstoInMeasure_of_forall_seq [IsFiniteMeasure μ] {ι E₁ E₂ E₃ : Type*}
    [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂] [PseudoEMetricSpace E₃] {l : Filter ι}
    [l.IsCountablyGenerated] {A : ι → α → E₁} {B : ι → α → E₂} {F : ι → α → E₃} {a : α → E₁}
    {b : α → E₂} {c : α → E₃} (hA : TendstoInMeasure μ A l a)
    (hB : TendstoInMeasure μ B l b) (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (H : ∀ u : ℕ → ι, Tendsto u atTop l → ∀ᵐ x ∂μ, Tendsto (fun n ↦ A (u n) x) atTop (𝓝 (a x)) →
      Tendsto (fun n ↦ B (u n) x) atTop (𝓝 (b x)) →
        Tendsto (fun n ↦ F (u n) x) atTop (𝓝 (c x))) : TendstoInMeasure μ F l c := by
  intro δ hδ
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, hφ, hA'⟩ := (hA.comp hns).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hB'⟩ := ((hB.comp hns).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨fun n ↦ φ (ψ n), ?_⟩
  refine tendstoInMeasure_of_tendsto_ae (f := fun n ↦ F (ns (φ (ψ n)))) (fun n ↦ hF _) ?_ δ hδ
  filter_upwards [H (fun n ↦ ns (φ (ψ n)))
    (hns.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)), hA', hB'] with x h1 h2 h3
  exact h1 (h2.comp hψ.tendsto_atTop) h3

end MeasureTheory
