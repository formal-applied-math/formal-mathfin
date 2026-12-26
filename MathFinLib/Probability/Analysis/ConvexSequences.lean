/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Topology.Sequences

/-!
# Sequences of convex functions on the line

A sequence of convex functions that is bounded at every point has a subsequence that converges
everywhere. With it come the facts used to pass to the limit in supporting lines.

## Main results

* `MathFinLib.ConvexOn.exists_strictMono_tendsto`: convergent subsequences of convex functions.
* `MathFinLib.ConvexOn.exists_abs_le_of_exists_le`: a pointwise bound from a few upper bounds.
* `MathFinLib.ConvexOn.sub_le_sub_of_add_one_le`: monotonicity of the unit increments.
* `MathFinLib.ConvexOn.ae_differentiableAt`: differentiability almost everywhere.
* `MathFinLib.eq_deriv_of_forall_le`: a supporting slope at a point of differentiability.

## References

* [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale Benamou–Brenier:
  a probabilistic perspective*][BackhoffBeiglbockHuesmannKallblad2020]

## Tags

convex functions, pointwise convergence, supporting line, MSC 26A51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Topology Set

/-- A sequence of convex functions that is bounded at every point has a subsequence that converges
everywhere, uniformly near convergent points. -/
theorem ConvexOn.exists_strictMono_tendsto {G : ℕ → ℝ → ℝ} (hG : ∀ n, ConvexOn ℝ univ (G n))
    (hb : ∀ u, ∃ B, ∀ n, |G n u| ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ ConvexOn ℝ univ g ∧
      ∀ (N : ℕ → ℕ) (u : ℕ → ℝ) (v : ℝ), Tendsto N atTop atTop → Tendsto u atTop (𝓝 v) →
        Tendsto (fun j ↦ G (φ (N j)) (u j)) atTop (𝓝 (g v)) := by
  choose B hB using hb
  have hlip (R : ℝ) (hR : 0 ≤ R) : ∃ K, ∀ n, LipschitzOnWith K (G n) (Metric.ball 0 R) := by
    set M := max (B (R + 1)) (B (-(R + 1))) with hM
    have hup (n u) (hu : u ∈ Metric.ball (0 : ℝ) (R + 1)) : G n u ≤ M := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hu
      have := (hG n).le_max_of_mem_Icc (mem_univ (-(R + 1))) (mem_univ (R + 1))
        (show u ∈ Icc (-(R + 1)) (R + 1) from ⟨hu.1.le, hu.2.le⟩)
      refine this.trans (max_le ?_ ?_)
      exacts [(le_abs_self _).trans ((hB _ n).trans (le_max_right _ _)),
        (le_abs_self _).trans ((hB _ n).trans (le_max_left _ _))]
    have habs (n u) (hu : dist u (0 : ℝ) < R + 1) : |G n u| ≤ M + 2 * B 0 := by
      have h0 : 0 ≤ B 0 := (abs_nonneg _).trans (hB 0 0)
      have h1 := hup n u hu
      have h2 := hup n (-u) (by simpa using hu)
      have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have h3 := (hG n).2 (mem_univ u) (mem_univ (-u)) h12 h12 (add_halves 1)
      have h4 := neg_le_of_abs_le (hB 0 n)
      simp only [smul_eq_mul] at h3
      rw [show (1 / 2 : ℝ) * u + 1 / 2 * -u = 0 by ring] at h3
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨(2 * (M + 2 * B 0) / 1).toNNReal, fun n ↦ ?_⟩
    have := ((hG n).subset (subset_univ _) (convex_ball (0 : ℝ) (R + 1))
      ).lipschitzOnWith_of_abs_le one_pos (M := M + 2 * B 0) (habs n)
    rwa [add_sub_cancel_right] at this
  set v : ℕ → ℚ → ℝ := fun n q ↦ G n q
  have hK : IsCompact (univ.pi fun q : ℚ ↦ Icc (-B q) (B q)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨l, -, φ, hφ, hl⟩ := hK.tendsto_subseq (x := v) fun n q _ ↦ abs_le.1 (hB _ n)
  have hcau (u : ℝ) : ∃ c, Tendsto (fun n ↦ G (φ n) u) atTop (𝓝 c) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨K, hKl⟩ := hlip (|u| + 1) (by positivity)
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show u < u + min 1 (ε / 3 / (K + 1)) from lt_add_of_pos_right _
        (lt_min one_pos (by positivity)))
    have hu : u ∈ Metric.ball (0 : ℝ) (|u| + 1) := by simp
    have hqm : (q : ℝ) ∈ Metric.ball (0 : ℝ) (|u| + 1) := by
      have := min_le_left 1 (ε / 3 / (K + 1))
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [le_abs_self u, neg_abs_le u]
    have hclose (n) : dist (G (φ n) u) (G (φ n) q) ≤ ε / 3 := by
      refine ((hKl (φ n)).dist_le_mul u hu q hqm).trans ?_
      have h1 : dist u q ≤ ε / 3 / (K + 1) := by
        have := min_le_right 1 (ε / 3 / (K + 1))
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      rw [le_div_iff₀ hK1] at h1
      nlinarith [dist_nonneg (x := u) (y := (q : ℝ)), K.coe_nonneg]
    have hcq : CauchySeq fun n ↦ G (φ n) q := (tendsto_pi_nhds.1 hl q).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcq (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have h1 := hclose i
    have h2 := hclose j
    rw [dist_comm] at h2
    have h3 := dist_triangle4 (G (φ i) u) (G (φ i) q) (G (φ j) q) (G (φ j) u)
    linarith [hN i hi j hj]
  choose g hg using hcau
  refine ⟨φ, g, hφ, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun N u w hN hu ↦ ?_⟩
  · exact le_of_tendsto_of_tendsto' (hg _) (((hg x).const_smul a).add ((hg y).const_smul b))
      fun n ↦ (hG _).2 (mem_univ _) (mem_univ _) ha hb hab
  obtain ⟨K, hKl⟩ := hlip (|w| + 1) (by positivity)
  have hw : w ∈ Metric.ball (0 : ℝ) (|w| + 1) := by simp
  have hd : Tendsto (fun n ↦ G (φ (N n)) (u n) - G (φ (N n)) w) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n ↦ K * dist (u n) w) ?_ ?_
    · filter_upwards [hu.eventually (Metric.isOpen_ball.mem_nhds hw)] with n hn
      rw [← dist_eq_norm]
      exact (hKl (φ (N n))).dist_le_mul _ hn _ hw
    · simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul (K : ℝ)
  simpa [Function.comp_def] using hd.add ((hg w).comp hN)

/-- Convex functions that vanish at `0` and are bounded above at some point of every unit
interval are bounded at every point. -/
lemma ConvexOn.exists_abs_le_of_exists_le {G : ℕ → ℝ → ℝ} (hG : ∀ n, ConvexOn ℝ univ (G n))
    (h0 : ∀ n, G n 0 = 0) (h : ∀ v, ∃ y ∈ Ioo v (v + 1), ∃ B, ∀ n, G n y ≤ B) (u : ℝ) :
    ∃ B, ∀ n, |G n u| ≤ B := by
  have hup (u : ℝ) : ∃ B, ∀ n, G n u ≤ B := by
    obtain ⟨z₁, hz₁, B₁, h₁⟩ := h (u - 1)
    obtain ⟨z₂, hz₂, B₂, h₂⟩ := h u
    rw [sub_add_cancel] at hz₁
    exact ⟨max B₁ B₂, fun n ↦ ((hG n).le_max_of_mem_Icc (mem_univ z₁) (mem_univ z₂)
      ⟨hz₁.2.le, hz₂.1.le⟩).trans (max_le_max (h₁ n) (h₂ n))⟩
  obtain ⟨B₁, h₁⟩ := hup u
  obtain ⟨B₂, h₂⟩ := hup (-u)
  refine ⟨max B₁ B₂, fun n ↦ abs_le.2 ⟨?_, (h₁ n).trans (le_max_left _ _)⟩⟩
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h3 := (hG n).2 (mem_univ u) (mem_univ (-u)) h12 h12 (add_halves 1)
  simp only [smul_eq_mul] at h3
  rw [show (1 / 2 : ℝ) * u + 1 / 2 * -u = 0 by ring, h0] at h3
  linarith [h₁ n, h₂ n, le_max_left B₁ B₂, le_max_right B₁ B₂]

/-- The increments over unit intervals of a convex function are nondecreasing. -/
lemma ConvexOn.sub_le_sub_of_add_one_le {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {a b : ℝ}
    (h : a + 1 ≤ b) :
    f (a + 1) - f a ≤ f b - f (b - 1) := by
  have hab : a < b := by linarith
  have a1 := hf.slope_mono (mem_univ a) ⟨mem_univ (a + 1), by simp⟩ ⟨mem_univ b, hab.ne'⟩ h
  have a2 := hf.slope_mono (mem_univ b) (a := a) ⟨mem_univ _, hab.ne⟩ (b := b - 1)
    ⟨mem_univ _, by simp⟩ (by linarith)
  rw [slope_comm _ b a] at a2
  have a3 := a1.trans a2
  simp only [slope_def_field] at a3
  rwa [add_sub_cancel_left, div_one, show b - 1 - b = -1 by ring, div_neg, div_one,
    neg_sub] at a3

/-- A slope of a supporting line at a point of differentiability is the derivative. -/
lemma eq_deriv_of_forall_le {g : ℝ → ℝ} {u s : ℝ} (hg : DifferentiableAt ℝ g u)
    (h : ∀ v, g u + s * (v - u) ≤ g v) : s = deriv g u := by
  have hmin : IsLocalMin (fun v ↦ g v - s * v) u :=
    Eventually.of_forall fun v ↦ by
      have := h v
      change g u - s * u ≤ g v - s * v
      linarith
  have hd : HasDerivAt (fun v ↦ g v - s * v) (deriv g u - s * 1) u :=
    hg.hasDerivAt.sub ((hasDerivAt_id u).const_mul s)
  have := hmin.hasDerivAt_eq_zero hd
  linarith

/-- A convex function on the line is differentiable almost everywhere. -/
lemma ConvexOn.ae_differentiableAt {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) :
    ∀ᵐ u : ℝ, DifferentiableAt ℝ g u := by
  have h (n : ℕ) : ∀ᵐ u : ℝ, u ∈ Metric.ball (0 : ℝ) n → DifferentiableAt ℝ g u := by
    obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K g (Metric.ball (0 : ℝ) n) := by
      have hc : Continuous g := continuousOn_univ.1 (hg.continuousOn isOpen_univ)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (n + 1)).exists_bound_of_continuousOn
        hc.continuousOn
      have := (hg.subset (subset_univ _) (convex_ball (0 : ℝ) (n + 1))
        ).lipschitzOnWith_of_abs_le one_pos (M := M)
          fun a ha ↦ hM a (Metric.ball_subset_closedBall ha)
      rw [add_sub_cancel_right] at this
      exact ⟨_, this⟩
    filter_upwards [hK.ae_differentiableWithinAt_of_mem_real] with u hu hmem
    exact (hu hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
  filter_upwards [ae_all_iff.2 h] with u hu
  obtain ⟨n, hn⟩ := exists_nat_gt |u|
  exact hu n (by simpa using hn)

end MathFinLib
