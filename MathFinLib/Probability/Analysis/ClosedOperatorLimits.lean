/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Limits for closed derivative operators

A derivative that is first defined on smooth functions is extended by closing its graph. This file
collects what one needs to pass from smooth functions to larger classes with a closed operator.

* A bounded sequence in the graph whose first components converge has weakly convergent second
  components, and the limit is in the graph. The graph is a closed subspace, so it is weakly closed,
  and bounded sets of a Hilbert space are weakly compact.
* Lipschitz functions and bounded Borel functions are limits of smooth or continuous functions with
  the same bound.

## Main results

* `exists_tendsto_inner_of_norm_le`: weak limits of bounded families along an ultrafilter.
* `LinearPMap.IsClosed.exists_mem_graph_of_norm_le`: bounded sequences in the graph of a closed
  operator.
* `LipschitzWith.exists_contDiff_dist_le`: a Lipschitz function is a uniform limit of smooth
  functions with the same Lipschitz constant.
* `HasCompactSupport.exists_contDiff_dist_le`: a compactly supported `C¹` function is a uniform
  limit, with its derivative, of smooth compactly supported functions.
* `exists_seq_continuous_tendsto_ae`: a bounded Borel function on the line is an almost everywhere
  limit of continuous functions with the same bound.

## Tags

closed operator, weak compactness, mollification, Lipschitz function, Lusin approximation, MSC 46E30
-/

@[expose] public section
noncomputable section

namespace MathFinLib

open MeasureTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace Convolution

/-! ### Weak limits -/

/-- **Weak compactness of balls in a Hilbert space**: along an ultrafilter every bounded family has
a weak limit in the same ball. -/
theorem exists_tendsto_inner_of_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α : Type*} (U : Ultrafilter α) {y : α → H} {C : ℝ} (hy : ∀ n, ‖y n‖ ≤ C) :
    ∃ y₀, ‖y₀‖ ≤ C ∧ ∀ v, Tendsto (fun n ↦ ⟪y n, v⟫_ℝ) U (𝓝 ⟪y₀, v⟫_ℝ) := by
  let Y (n : α) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (y n))
  obtain ⟨ℓ, hℓ, hlim⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := H) 0 C).ultrafilter_le_nhds
    (U.map Y) (by
      rw [le_principal_iff]
      exact mem_map.2 (univ_mem' fun n ↦ by simpa [Y] using hy n))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ℓ), ?_, fun v ↦ ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    simpa using hℓ
  · rw [InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.eval_continuous v).tendsto ℓ).comp hlim

/-- **Bounded sequences in the graph of a closed operator.** Let `(xₙ, yₙ)` lie in the graph of a
closed operator from a normed space to a Hilbert space, with `xₙ → x` and `‖yₙ‖ ≤ C`. Then `x` lies
in the domain, its image `y` satisfies `‖y‖ ≤ C`, and `yₙ → y` weakly. -/
theorem _root_.LinearPMap.IsClosed.exists_mem_graph_of_norm_le {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E →ₗ.[ℝ] H} (hf : f.IsClosed) {α : Type*} {l : Filter α} [l.NeBot] {x : α → E} {y : α → H}
    {x₀ : E} {C : ℝ} (hxy : ∀ n, (x n, y n) ∈ f.graph) (hx : Tendsto x l (𝓝 x₀))
    (hy : ∀ n, ‖y n‖ ≤ C) :
    ∃ y₀, (x₀, y₀) ∈ f.graph ∧ ‖y₀‖ ≤ C ∧ ∀ v, Tendsto (fun n ↦ ⟪y n, v⟫_ℝ) l (𝓝 ⟪y₀, v⟫_ℝ) := by
  -- the weak limit along an ultrafilter lies in the graph
  have key (U : Ultrafilter α) (hU : ↑U ≤ l) : ∃ y₀, (x₀, y₀) ∈ f.graph ∧ ‖y₀‖ ≤ C ∧
      ∀ v, Tendsto (fun n ↦ ⟪y n, v⟫_ℝ) U (𝓝 ⟪y₀, v⟫_ℝ) := by
    obtain ⟨y₀, hC, hw⟩ := exists_tendsto_inner_of_norm_le U hy
    refine ⟨y₀, ?_, hC, hw⟩
    by_contra hn
    obtain ⟨g, u, hg, hu⟩ := geometric_hahn_banach_closed_point f.graph.convex hf hn
    let b : H := (InnerProductSpace.toDual ℝ H).symm (g.comp (.inr ℝ E H))
    have hb (e : E) (v : H) : g (e, v) = g (e, 0) + ⟪v, b⟫_ℝ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h1 : Tendsto (fun n ↦ g (x n, y n)) U (𝓝 (g (x₀, y₀))) := by
      simp only [hb _ (y _), hb _ y₀]
      exact ((g.continuous.tendsto _).comp ((hx.mono_left hU).prodMk_nhds tendsto_const_nhds)).add
        (hw b)
    exact hu.not_ge (le_of_tendsto' h1 fun n ↦ (hg _ (hxy n)).le)
  obtain ⟨y₀, h1, h2, -⟩ := key (Ultrafilter.of l) (Ultrafilter.of_le l)
  refine ⟨y₀, h1, h2, fun v ↦ (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_⟩
  obtain ⟨y₁, h3, -, h4⟩ := key U hU
  rw [show y₀ = y₁ from LinearPMap.mem_graph_snd_inj' f h1 h3 rfl]
  exact h4 v

/-! ### Approximation of functions -/

/-- **A Lipschitz function is a uniform limit of smooth functions with the same Lipschitz
constant**, its averages over small balls. -/
theorem _root_.LipschitzWith.exists_contDiff_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : E → ℝ, ContDiff ℝ 1 ψ ∧ LipschitzWith K ψ ∧ ∀ x, dist (ψ x) (φ x) ≤ ε := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hK : (0 : ℝ) < K + 1 := by positivity
  let ρ : ContDiffBump (0 : E) :=
    ⟨ε / (K + 1) / 2, ε / (K + 1), by positivity, half_lt_self (by positivity)⟩
  have hi (x : E) : Integrable (fun t ↦ ρ.normed μ t • φ (x - t)) μ :=
    Continuous.integrable_of_hasCompactSupport (μ := μ)
      ((ρ.continuous_normed (μ := μ)).smul
        (hφ.continuous.comp (continuous_const.sub continuous_id)))
      (ρ.hasCompactSupport_normed (μ := μ)).smul_right
  refine ⟨ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ,
    (ρ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _ ρ.contDiff_normed
      (hφ.continuous.locallyIntegrable (μ := μ)), .of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [convolution_lsmul, convolution_lsmul, dist_eq_norm, ← integral_sub (hi x) (hi y)]
    calc ‖∫ t, ρ.normed μ t • φ (x - t) - ρ.normed μ t • φ (y - t) ∂μ‖
        ≤ ∫ t, ρ.normed μ t * (K * dist x y) ∂μ := by
          refine norm_integral_le_of_norm_le ((ρ.integrable_normed (μ := μ)).mul_const _)
            (ae_of_all _ fun t ↦ ?_)
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
          refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed t)
          simpa [dist_eq_norm] using hφ.dist_le_mul (x - t) (y - t)
      _ = K * dist x y := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  · refine ρ.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable fun y hy ↦ ?_
    calc dist (φ y) (φ x) ≤ K * dist y x := hφ.dist_le_mul y x
      _ ≤ (K + 1) * (ε / (K + 1)) := by
          gcongr
          · exact le_add_of_nonneg_right zero_le_one
          · exact (Metric.mem_ball.1 hy).le
      _ = ε := mul_div_cancel₀ ε hK.ne'

/-- **A compactly supported `C¹` function is a uniform limit, together with its derivative, of
smooth compactly supported functions**, its averages over small balls. -/
theorem _root_.HasCompactSupport.exists_contDiff_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ} (hs : HasCompactSupport h)
    (hh : ContDiff ℝ 1 h) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (∀ x, dist (g x) (h x) ≤ ε) ∧ ∀ x, dist (fderiv ℝ g x) (fderiv ℝ h x) ≤ ε := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuous_iff.1
    (hs.uniformContinuous_of_continuous hh.continuous) ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuous_iff.1
    ((hs.fderiv ℝ).uniformContinuous_of_continuous (hh.continuous_fderiv one_ne_zero)) ε hε
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  let ρ : ContDiffBump (0 : E) := ⟨min δ₁ δ₂ / 2, min δ₁ δ₂, half_pos hδ, half_lt_self hδ⟩
  refine ⟨ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h,
    (ρ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _ ρ.contDiff_normed
      (hh.continuous.locallyIntegrable (μ := μ)),
    HasCompactSupport.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
      (ρ.hasCompactSupport_normed (μ := μ)) hs, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ρ.dist_normed_convolution_le hh.continuous.aestronglyMeasurable fun y hy ↦
      (h1 ((Metric.mem_ball.1 hy).trans_le (min_le_left δ₁ δ₂))).le
  · have h3 : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E
        = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) :=
      ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ rfl
    rw [(hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ.continuous_normed (μ := μ)).locallyIntegrable (μ := μ)) hh x).fderiv, h3]
    exact ρ.dist_normed_convolution_le
      (hh.continuous_fderiv one_ne_zero).aestronglyMeasurable fun y hy ↦
        (h2 ((Metric.mem_ball.1 hy).trans_le (min_le_right δ₁ δ₂))).le

/-- A bounded Borel function on the line is the limit of continuous functions with the same bound,
almost everywhere for Lebesgue measure and for a given finite measure. -/
theorem exists_seq_continuous_tendsto_ae {ψ : ℝ → ℝ} (hψ : Measurable ψ) {K : ℝ}
    (hK : ∀ x, |ψ x| ≤ K) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, |g n x| ≤ K) ∧
      (∀ᵐ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (ψ x))) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n ↦ g n x) atTop (𝓝 (ψ x)) := by
  let ρ := (volume : Measure ℝ).toFinite + ν
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hψρ : MemLp ψ 1 ρ := .of_bound hψ.aestronglyMeasurable K (ae_of_all _ hK)
  choose g hg _ using fun n : ℕ ↦ hψρ.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  have hlim : Tendsto (fun n ↦ eLpNorm ((g n : ℝ → ℝ) - ψ) 1 ρ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun n ↦ by
        rw [eLpNorm_sub_comm]
        exact hg n
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim).exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂ρ, Tendsto (fun n ↦ max (-K) (min K (g (ns n) x))) atTop (𝓝 (ψ x)) := by
    filter_upwards [hns] with x hx
    have h1 := (tendsto_const_nhds (x := -K)).max ((tendsto_const_nhds (x := K)).min hx)
    rwa [min_eq_right (abs_le.1 (hK x)).2, max_eq_right (abs_le.1 (hK x)).1] at h1
  refine ⟨fun n x ↦ max (-K) (min K (g (ns n) x)), fun n ↦ by fun_prop, fun n x ↦ ?_, ?_, ?_⟩
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · exact (absolutelyContinuous_toFinite volume).ae_le
      (ae_add_measure_iff.1 hae).1
  · exact (ae_add_measure_iff.1 hae).2

end MathFinLib
