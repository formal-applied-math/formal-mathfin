/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoTime
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaCutoff
public import MathFinLib.Probability.Brownian.Ito.ItoProductRule
public import MathFinLib.Probability.Brownian.SDE.VolterraPicard

/-!
# An integral equation with additive forcing, path by path

For continuous `p` and a continuous `g`, Lipschitz in its second argument uniformly on bounded
times, the equation `x_t = p_t + ∫₀ᵗ g(s, x_s) ds` has exactly one continuous solution on
`[0, ∞)`. It is the pointwise limit of the Picard iterates. When `p` and `g` depend on a random
path in an adapted way, so do the iterates, and hence their limit, the solution.

`Volterra.existsUnique_fixedPoint_of_volterra` is the version for maps of a Banach space of
processes. Here the unknown is one path and nothing is averaged.

## Main definitions

* `picardIter`: the Picard iterates.

## Main results

* `eq_of_volterra`: uniqueness on `[0, R]`.
* `exists_volterra`: existence on `[0, ∞)`, as the limit of the iterates.
* `stronglyAdapted_picardIter`: the iterates of an equation with adapted data are adapted.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §5.2

## Tags

Volterra equation, Picard iteration, additive noise, MSC 60H10
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Volterra

open MeasureTheory Filter Topology
open MathFinLib.AdaptedDrift (stronglyAdapted_driftPath_of_continuous)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoFormulaAdapted (integrableOn_Ioc_of_continuousOn)
open scoped NNReal ENNReal Nat

variable {p x y : ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ → ℝ} {R : ℝ≥0} {K : ℝ}

/-- The difference of two integrals of a Lipschitz rate. -/
theorem abs_integral_sub_le (hg : Continuous (Function.uncurry g))
    (hL : ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) (hx : Continuous x) (hy : Continuous y)
    {t : ℝ≥0} (ht : t ≤ R) :
    |∫ s in Set.Ioc 0 t, g s (x s) ∂timeMeasure - ∫ s in Set.Ioc 0 t, g s (y s) ∂timeMeasure|
      ≤ K * ∫ s in Set.Ioc 0 t, |x s - y s| ∂timeMeasure := by
  have hgx : Continuous fun s ↦ g s (x s) := hg.comp (continuous_id.prodMk hx)
  have hgy : Continuous fun s ↦ g s (y s) := hg.comp (continuous_id.prodMk hy)
  rw [← integral_sub (integrableOn_Ioc_of_continuousOn hgx.continuousOn)
    (integrableOn_Ioc_of_continuousOn hgy.continuousOn), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on
    (integrableOn_Ioc_of_continuousOn (hgx.sub hgy).abs.continuousOn)
    (integrableOn_Ioc_of_continuousOn (by fun_prop)) measurableSet_Ioc
    fun s hs ↦ hL s (hs.2.trans ht) _ _)

/-- Two continuous solutions of the equation on `[0, R]` agree there. -/
theorem eq_of_volterra (hg : Continuous (Function.uncurry g)) (hK : 0 ≤ K)
    (hL : ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) (hx : Continuous x) (hy : Continuous y)
    (h1 : ∀ t ≤ R, x t = p t + ∫ s in Set.Ioc 0 t, g s (x s) ∂timeMeasure)
    (h2 : ∀ t ≤ R, y t = p t + ∫ s in Set.Ioc 0 t, g s (y s) ∂timeMeasure) :
    ∀ t ≤ R, x t = y t := by
  intro t ht
  have hc : Continuous fun s ↦ |x s - y s| := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb := iterate_integral_le (u := fun _ s ↦ |x s - y s|) (T := R) (M := M) hK
    (fun _ _ _ ↦ integrableOn_Ioc_of_continuousOn hc.continuousOn)
    (fun s hs ↦ (le_abs_self _).trans (hM s ⟨zero_le, hs⟩)) fun _ s hs ↦ by
      rw [h1 s hs, h2 s hs, add_sub_add_left_eq_sub]
      exact abs_integral_sub_le hg hL hx hy hs
  have hlim : Tendsto (fun n : ℕ ↦ M * ((K * t) ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (K * (t : ℝ))).const_mul M
  have h0 : |x t - y t| ≤ 0 := ge_of_tendsto' hlim fun n ↦ hb n t ht
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- The Picard iterates of `x_t = p_t + ∫₀ᵗ g(s, x_s) ds`, from the start `p`. -/
def picardIter (p : ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ → ℝ) : ℕ → ℝ≥0 → ℝ
  | 0 => p
  | n + 1 => fun t ↦ p t + ∫ s in Set.Ioc 0 t, g s (picardIter p g n s) ∂timeMeasure

theorem continuous_picardIter (hp : Continuous p) (hg : Continuous (Function.uncurry g)) (n : ℕ) :
    Continuous (picardIter p g n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    exact hp.add (MathFinLib.continuous_timeMeasure_primitive (hg.comp (continuous_id.prodMk ih)))

/-- The equation has a continuous solution on `[0, ∞)`, the limit of the Picard iterates. -/
theorem exists_volterra (hp : Continuous p) (hg : Continuous (Function.uncurry g))
    (hL : ∀ R : ℝ≥0, ∃ K, 0 ≤ K ∧ ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) :
    ∃ x : ℝ≥0 → ℝ, Continuous x ∧
      (∀ t, x t = p t + ∫ s in Set.Ioc 0 t, g s (x s) ∂timeMeasure) ∧
      ∀ t, Tendsto (fun n ↦ picardIter p g n t) atTop (𝓝 (x t)) := by
  have hP := continuous_picardIter hp hg
  set d : ℕ → ℝ≥0 → ℝ := fun n t ↦ picardIter p g (n + 1) t - picardIter p g n t with hd
  have hdc (n : ℕ) : Continuous (d n) := (hP (n + 1)).sub (hP n)
  have hbound (R : ℝ≥0) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ≤ R, ‖d n t‖ ≤ u n := by
    obtain ⟨K, hK, hKL⟩ := hL R
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn
      (hdc 0).continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
    have hb := iterate_integral_le (u := fun n t ↦ |d n t|) (T := R) (M := M) hK
      (fun n _ _ ↦ integrableOn_Ioc_of_continuousOn (hdc n).abs.continuousOn)
      (fun s hs ↦ hM s ⟨zero_le, hs⟩) fun n t ht ↦ by
        have := abs_integral_sub_le hg hKL (hP (n + 1)) (hP n) ht
        simpa only [hd, picardIter, add_sub_add_left_eq_sub] using this
    refine ⟨fun n ↦ M * ((K * R) ^ n / n !), (Real.summable_pow_div_factorial _).mul_left M,
      fun n t ht ↦ (hb n t ht).trans ?_⟩
    have : (t : ℝ) ≤ R := NNReal.coe_le_coe.2 ht
    dsimp only
    gcongr
  have hsum (n : ℕ) (t : ℝ≥0) : ∑ k ∈ Finset.range n, d k t = picardIter p g n t - p t :=
    Finset.sum_range_sub (fun k ↦ picardIter p g k t) n
  have hsm (t : ℝ≥0) : Summable fun n ↦ d n t := by
    obtain ⟨u, hu, hle⟩ := hbound t
    exact .of_norm_bounded hu fun n ↦ hle n t le_rfl
  set x : ℝ≥0 → ℝ := fun t ↦ p t + ∑' n, d n t with hx
  have hlim (t : ℝ≥0) : Tendsto (fun n ↦ picardIter p g n t) atTop (𝓝 (x t)) := by
    have h := ((hsm t).hasSum.tendsto_sum_nat).const_add (p t)
    simpa only [hsum, add_sub_cancel] using h
  have hxc : Continuous x := by
    refine hp.add (continuous_iff_continuousAt.2 fun t ↦ ?_)
    obtain ⟨u, hu, hle⟩ := hbound (t + 1)
    exact (continuousOn_tsum (s := Set.Iic (t + 1)) (fun n ↦ (hdc n).continuousOn) hu
      fun n s hs ↦ hle n s hs).continuousAt (Iic_mem_nhds (lt_add_one t))
  refine ⟨x, hxc, fun t ↦ ?_, hlim⟩
  obtain ⟨K, hK, hKL⟩ := hL t
  obtain ⟨u, hu, hle⟩ := hbound t
  have hgc (n : ℕ) : Continuous fun s ↦ g s (picardIter p g n s) :=
    hg.comp (continuous_id.prodMk (hP n))
  have hgx : Continuous fun s ↦ g s (x s) := hg.comp (continuous_id.prodMk hxc)
  have hdist (n : ℕ) (s : ℝ≥0) (hs : s ≤ t) : |picardIter p g n s - x s| ≤ 2 * ∑' k, u k := by
    have h1 : |picardIter p g n s - p s| ≤ ∑' k, u k := by
      rw [← hsum n s]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hle k s hs).trans
        (hu.sum_le_tsum _ fun k _ ↦ (norm_nonneg _).trans (hle k s hs)))
    have h2 : |x s - p s| ≤ ∑' k, u k := by
      rw [hx, add_sub_cancel_left]
      exact (norm_tsum_le_tsum_norm (hsm s).norm).trans
        ((hsm s).norm.tsum_le_tsum (fun k ↦ hle k s hs) hu)
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hI : Tendsto (fun n ↦ ∫ s in Set.Ioc 0 t, g s (picardIter p g n s) ∂timeMeasure) atTop
      (𝓝 (∫ s in Set.Ioc 0 t, g s (x s) ∂timeMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ |g s (x s)| + K * (2 * ∑' k, u k)) (fun n ↦ (hgc n).aestronglyMeasurable)
      (integrableOn_Ioc_of_continuousOn (by fun_prop)) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1 := (hKL s hs.2 (picardIter p g n s) (x s)).trans
        (mul_le_mul_of_nonneg_left (hdist n s hs.2) hK)
      rw [Real.norm_eq_abs]
      calc |g s (picardIter p g n s)|
          = |g s (x s) + (g s (picardIter p g n s) - g s (x s))| := by rw [add_sub_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (by gcongr)
    · filter_upwards with s
      exact ((hg.comp (continuous_const.prodMk continuous_id)).tendsto (x s)).comp (hlim s)
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim t)) (hI.const_add (p t))

/-- **The Picard iterates of an equation with adapted data are adapted.** The rate `g ω` may depend
on the random path. At each time `s` it is measurable in the state and in what is known at `s`. -/
theorem stronglyAdapted_picardIter {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {p : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ≥0 → ℝ → ℝ} (hp : StronglyAdapted ℱ p)
    (hpc : ∀ ω, Continuous (p · ω)) (hgc : ∀ ω, Continuous (Function.uncurry (g ω)))
    (hg : ∀ s, Measurable[(ℱ s).prod inferInstance] fun z : Ω × ℝ ↦ g z.1 s z.2) (n : ℕ) :
    StronglyAdapted ℱ fun t ω ↦ picardIter (p · ω) (g ω) n t := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have hc (ω : Ω) := continuous_picardIter (hpc ω) (hgc ω) n
    refine fun t ↦ (hp t).add (stronglyAdapted_driftPath_of_continuous
      (b := fun s ω ↦ g ω s (picardIter (p · ω) (g ω) n s))
      (fun s ↦ ?_) (fun ω ↦ (hgc ω).comp (continuous_id.prodMk (hc ω))) t)
    let : MeasurableSpace Ω := ℱ s
    exact ((hg s).comp (measurable_id.prodMk (ih s).measurable)).stronglyMeasurable

end MathFinLib.Volterra
