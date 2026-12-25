/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.ExponentialRemainder
public import MathFinLib.Probability.Analysis.FiniteMeasureFamily
public import MathFinLib.Probability.Jumps.PoissonArrivals
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormula
public import MathFinLib.Probability.Martingales.Semimartingale.PathCovariation
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation

/-!
# Sums and products over the jumps of a path

Let `w s` be real numbers, one for each time `s`, with `∑_{0 < s ≤ t} |w s| < ∞` for all `t`. The
sum `t ↦ ∑_{0 < s ≤ t} w s` is a càdlàg path of locally bounded variation which moves only by its
jumps `w s`. The product `V t = ∏_{0 < s ≤ t} (1 + w s)` is the only càdlàg path with
`V t = 1 + ∑_{0 < s ≤ t} V_{s-} w s`: the linear equation driven by a path of pure jumps.

For a process `X` with jumps `ΔX` and a function `g` with `g x = O(x²)` at `0` the sums
`∑_{0 < s ≤ t} g (ΔX_s)` converge absolutely, because `∑ (ΔX_s)²` does. Let `g` be measurable and
the filtration complete. Then the sums form an adapted càdlàg process of finite variation: the sums
over the positive and over the negative parts of `g (ΔX)` are integrals against the increasing
process `[X, X]`, whose jumps are `(ΔX)²`.

The product `∏_{0 < s ≤ t} (1 + ΔX_s) e^{-ΔX_s}` of the stochastic exponential is computed from such
sums: the sum of `log |1 + ΔX| - ΔX`, the number of jumps below `-1` and the number of jumps equal
to `-1` (`tprod_one_add_mul_exp_neg` in `Probability/Analysis/ExponentialRemainder.lean`). This
shows that it is adapted.

## Main definitions

* `IsPureJumpProcess`: adapted càdlàg processes which are the sum of their jumps.

## Main results

* `isCadlag_tsum_Ioc`, `leftLim_tsum_Ioc`, `locallyBoundedVariationOn_of_hasSum`: sums of jumps.
* `eq_mul_tprod_iff`: the càdlàg solutions of `v = v₀ + ∑ v_{s-} w s` are the multiples of the
  product.
* `hasSum_jump_compoundSum`, `tprod_one_add_jump_compoundSum`: `∑_{i < N_t} U_i` along a counting
  path is the sum of its jumps, and the product of its jump factors is `∏ (1 + U_i)`.
* `IsIntegralOperator.ae_hasSum_of_hasSum`: the integral against a process which is the sum of its
  jumps is the sum `∑_{0 < s ≤ t} H_s ΔA_s`.
* `ae_hasSum_covariation_of_hasSum`: its covariation with `X` is `∑_{0 < s ≤ t} ΔA_s ΔX_s`.
* `ae_summable_jump`, `exists_isCadlagFiniteVariation_jumpSum`: the sums `∑ g (ΔX_s)`.
* `IsPureJumpProcess.exists_isIntegralOperator`: a process which is the sum of its jumps has an
  integral operator.
* `IsPureJumpProcess.covariationContinuousPart_ae_eq`: jumps added to continuous processes do not
  change the continuous part of the covariation.
* `exists_jumpProd`: `∏_{0 < s ≤ t} (1 + ΔX_s) e^{-ΔX_s}` as an adapted càdlàg process.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

jump, infinite product, pure jump process, compound sum, finite variation, linear equation,
MSC 60H05, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc timeMeasure_singleton)
open scoped NNReal ENNReal Topology

/-! ### Paths which move only by jumps -/

section Path

/-- The left limits of a constant path. -/
theorem leftLim_fun_const (c : ℝ) (t : ℝ≥0) : leftLim (fun _ : ℝ≥0 ↦ c) t = c :=
  continuousWithinAt_const.leftLim_eq

variable {w : ℝ≥0 → ℝ} {v : ℝ≥0 → ℝ} {s t T : ℝ≥0}

/-- A sum over `(0, t]` which converges absolutely does so over `(0, t)`. -/
theorem summable_Ioo (h : Summable fun s : Ioc 0 t ↦ w s) : Summable fun s : Ioo 0 t ↦ w s :=
  h.comp_injective (inclusion_injective Ioo_subset_Ioc_self)

/-- The sum over `(0, t]` is the sum over `(0, t)` and the last jump. -/
theorem tsum_Ioc_eq_tsum_Ioo_add (h : Summable fun s : Ioc 0 t ↦ w s) (ht : 0 < t) :
    ∑' s : Ioc 0 t, w s = ∑' s : Ioo 0 t, w s + w t := by
  have h1 : HasSum (fun s : ({t} : Set ℝ≥0) ↦ w s) (w t) := by
    simpa using hasSum_unique fun s : ({t} : Set ℝ≥0) ↦ w s
  have h2 := (summable_Ioo h).hasSum.add_disjoint (by simp) h1
  rw [Ioo_union_right ht] at h2
  exact h2.tsum_eq

variable (hw : ∀ t : ℝ≥0, Summable fun s : Ioc 0 t ↦ w s)

include hw

/-- The limits of a sum of jumps `∑_{0 < s ≤ u} w s` from the right and from the left: the jump at
`t` belongs to the first and not to the second. -/
theorem tendsto_tsum_Ioc : (∀ t : ℝ≥0, Tendsto (fun u : ℝ≥0 ↦ ∑' s : Ioc 0 u, w s) (𝓝[>] t)
      (𝓝 (∑' s : Ioc 0 t, w s))) ∧
    ∀ t : ℝ≥0, Tendsto (fun u : ℝ≥0 ↦ ∑' s : Ioc 0 u, w s) (𝓝[<] t)
      (𝓝 (∑' s : Ioo 0 t, w s)) := by
  have hs t : Summable ((Ioc 0 t).indicator w) := summable_subtype_iff_indicator.1 (hw t)
  have hle {u T : ℝ≥0} (h : u ≤ T) (s : ℝ≥0) :
      ‖(Ioc 0 u).indicator w s‖ ≤ |(Ioc 0 T).indicator w s| := by
    by_cases hs : s ∈ Ioc 0 u
    · rw [indicator_of_mem hs, indicator_of_mem (show s ∈ Ioc 0 T from ⟨hs.1, hs.2.trans h⟩),
        Real.norm_eq_abs]
    · rw [indicator_of_notMem hs, norm_zero]
      exact abs_nonneg _
  simp only [fun S : Set ℝ≥0 ↦ tsum_subtype S w]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine tendsto_tsum_of_dominated_convergence (hs (t + 1)).abs (fun s ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      rcases le_or_gt s t with h | h
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have : s ∈ Ioc 0 t ↔ s ∈ Ioc 0 u := by
          simp only [mem_Ioc, h, h.trans (mem_Ioi.1 hu).le]
        by_cases h1 : s ∈ Ioc 0 t
        · rw [indicator_of_mem h1, indicator_of_mem (this.1 h1)]
        · rw [indicator_of_notMem h1, indicator_of_notMem (mt this.2 h1)]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with u hu
        rw [indicator_of_notMem (show s ∉ Ioc 0 t from fun h1 ↦ h1.2.not_gt h),
          indicator_of_notMem (show s ∉ Ioc 0 u from fun h1 ↦ h1.2.not_gt (mem_Iio.1 hu))]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t))] with u hu s
      exact hle hu s
  · refine tendsto_tsum_of_dominated_convergence (hs t).abs (fun s ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      rcases lt_or_ge s t with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu
        by_cases h1 : 0 < s
        · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨h1, h⟩),
            indicator_of_mem (show s ∈ Ioc 0 u from ⟨h1, (mem_Ioi.1 hu).le⟩)]
        · rw [indicator_of_notMem (show s ∉ Ioo 0 t from fun h2 ↦ h1 h2.1),
            indicator_of_notMem (show s ∉ Ioc 0 u from fun h2 ↦ h1 h2.1)]
      · filter_upwards [self_mem_nhdsWithin] with u hu
        rw [indicator_of_notMem (show s ∉ Ioo 0 t from fun h1 ↦ h1.2.not_ge h),
          indicator_of_notMem (show s ∉ Ioc 0 u from fun h1 ↦
            (h1.2.trans_lt (mem_Iio.1 hu)).not_ge h)]
    · filter_upwards [self_mem_nhdsWithin] with u hu s
      exact hle (mem_Iio.1 hu).le s

/-- **A sum of jumps is a càdlàg path.** -/
theorem isCadlag_tsum_Ioc : IsCadlag fun t : ℝ≥0 ↦ ∑' s : Ioc 0 t, w s where
  isRightContinuous := (tendsto_tsum_Ioc hw).1
  tendsto_nhdsLT t := ⟨_, (tendsto_tsum_Ioc hw).2 t⟩

/-- **The left limit of a sum of jumps** at `t` is the sum of the jumps before `t`. -/
theorem leftLim_tsum_Ioc (t : ℝ≥0) :
    leftLim (fun t : ℝ≥0 ↦ ∑' s : Ioc 0 t, w s) t = ∑' s : Ioo 0 t, w s := by
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · have ht : t = 0 := by
      by_contra ht
      exact (neBot_nhdsLT_of_pos (pos_iff_ne_zero.2 ht)).ne h
    rw [leftLim_eq_of_eq_bot _ h, ht]
    simp
  · exact leftLim_eq_of_tendsto ((tendsto_tsum_Ioc hw).2 t)

omit hw in
/-- A path which is the sum of its jumps has locally bounded variation. -/
theorem locallyBoundedVariationOn_of_hasSum
    (h : ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ w s) (v t - v 0)) :
    LocallyBoundedVariationOn v univ := by
  have h1 : v = fun t ↦ ∑' s : Ioc 0 t, w s - -v 0 := by
    ext t
    rw [(h t).tsum_eq, sub_neg_eq_add, sub_add_cancel]
  rw [h1]
  exact locallyBoundedVariationOn_sub (locallyBoundedVariationOn_tsum_Ioc fun t ↦ (h t).summable)
    monotoneOn_const.locallyBoundedVariationOn

/-! ### The product of the factors `1 + w s` -/

/-- **A product over jump times as a sum.** Let `S ⊆ (0, t]` contain with a time all earlier
positive times, for example `(0, t]` or `(0, t)`. Then
`∏_{s ∈ S} (1 + w s) = 1 + ∑_{s ∈ S} w s ∏_{0 < r < s} (1 + w r)`, with an absolutely convergent
sum. -/
theorem tprod_one_add_eq_of_subset_Ioc {S : Set ℝ≥0} {t : ℝ≥0} (hS : S ⊆ Ioc 0 t)
    (h : ∀ s ∈ S, ∀ r, 0 < r → r < s → r ∈ S) :
    Summable (fun s : S ↦ w s * ∏' r : Ioo 0 (s : ℝ≥0), (1 + w r)) ∧
      ∏' s : S, (1 + w s) = 1 + ∑' s : S, w s * ∏' r : Ioo 0 (s : ℝ≥0), (1 + w r) := by
  have hf : Summable (S.indicator w) :=
    summable_subtype_iff_indicator.1 ((hw t).comp_injective (inclusion_injective hS))
  have hp (A : Set ℝ≥0) : ∏' s : A, (1 + w s) = ∏' s, (1 + A.indicator w s) := by
    refine (tprod_subtype A fun s ↦ 1 + w s).trans (tprod_congr fun s ↦ ?_)
    by_cases hs : s ∈ A
    · rw [mulIndicator_of_mem hs, indicator_of_mem hs]
    · rw [mulIndicator_of_notMem hs, indicator_of_notMem hs, add_zero]
  have he : (fun s ↦ S.indicator w s * ∏' r, (1 + (Iio s).indicator (S.indicator w) r))
      = S.indicator fun s ↦ w s * ∏' r : Ioo 0 (s : ℝ≥0), (1 + w r) := by
    ext s
    by_cases hs : s ∈ S
    · rw [indicator_of_mem hs, indicator_of_mem hs, hp, indicator_indicator]
      rw [show Iio s ∩ S = Ioo 0 s from Set.ext fun r ↦
        ⟨fun hr ↦ ⟨(hS hr.2).1, hr.1⟩, fun hr ↦ ⟨hr.2, h s hs r hr.1 hr.2⟩⟩]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]
  obtain ⟨h1, h2⟩ := tprod_one_add_eq_one_add_tsum hf
  rw [he] at h1 h2
  exact ⟨summable_subtype_iff_indicator.2 h1, by
    rw [hp, h2, tsum_subtype S fun s ↦ w s * ∏' r : Ioo 0 (s : ℝ≥0), (1 + w r)]⟩

/-- The product `V` of the factors `1 + w s` over `(0, t]` is càdlàg with locally bounded variation,
its left limit is the product over `(0, t)`, and `V t = 1 + ∑_{0 < s ≤ t} V_{s-} w s`. -/
theorem tprod_one_add_Ioc : IsCadlag (fun t : ℝ≥0 ↦ ∏' s : Ioc 0 t, (1 + w s)) ∧
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ ∏' s : Ioc 0 t, (1 + w s)) univ ∧
    (∀ t : ℝ≥0, leftLim (fun t : ℝ≥0 ↦ ∏' s : Ioc 0 t, (1 + w s)) t
      = ∏' s : Ioo 0 t, (1 + w s)) ∧
    ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦
      leftLim (fun t : ℝ≥0 ↦ ∏' s : Ioc 0 t, (1 + w s)) s * w s)
        (∏' s : Ioc 0 t, (1 + w s) - 1) := by
  set z : ℝ≥0 → ℝ := fun s ↦ w s * ∏' r : Ioo 0 (s : ℝ≥0), (1 + w r)
  have h1 (t : ℝ≥0) := tprod_one_add_eq_of_subset_Ioc hw (t := t) subset_rfl
    fun s hs r h0 hr ↦ ⟨h0, hr.le.trans hs.2⟩
  have h2 (t : ℝ≥0) := tprod_one_add_eq_of_subset_Ioc hw (t := t) Ioo_subset_Ioc_self
    fun s hs r h0 hr ↦ ⟨h0, hr.trans hs.2⟩
  have hz (t : ℝ≥0) : Summable fun s : Ioc 0 t ↦ z s := (h1 t).1
  have e : (fun t : ℝ≥0 ↦ ∏' s : Ioc 0 t, (1 + w s))
      = fun t : ℝ≥0 ↦ 1 + ∑' s : Ioc 0 t, z s := funext fun t ↦ (h1 t).2
  have hl (t : ℝ≥0) : leftLim (fun t : ℝ≥0 ↦ ∏' s : Ioc 0 t, (1 + w s)) t
      = ∏' s : Ioo 0 t, (1 + w s) := by
    rw [(h2 t).2, ← leftLim_tsum_Ioc hz, e]
    have := leftLim_add_mul (IsCadlag.const (X := ℝ≥0) (c := (1 : ℝ))) (isCadlag_tsum_Ioc hz) 1 t
    simpa only [one_mul, leftLim_fun_const] using this
  refine ⟨?_, ?_, hl, fun t ↦ ?_⟩
  · rw [e]
    exact IsCadlag.const.add (isCadlag_tsum_Ioc hz)
  · have h3 := locallyBoundedVariationOn_sub (locallyBoundedVariationOn_tsum_Ioc hz)
      ((monotone_const (c := (-1 : ℝ))).monotoneOn univ).locallyBoundedVariationOn
    rw [e]
    simpa only [sub_neg_eq_add, add_comm] using h3
  · simp only [hl]
    rw [(h1 t).2, add_sub_cancel_left]
    exact (hz t).hasSum.congr_fun fun s ↦ mul_comm _ _

/-- **The linear equation driven by jumps.** Let `∑_{0 < s ≤ t} |w s| < ∞` for all `t`. A càdlàg
path `v` satisfies `v t = v 0 + ∑_{0 < s ≤ t} v_{s-} w s` for all `t` if and only if
`v t = v 0 ∏_{0 < s ≤ t} (1 + w s)` for all `t`. -/
theorem eq_mul_tprod_iff (hv : IsCadlag v) :
    (∀ t : ℝ≥0, v t = v 0 + ∑' s : Ioc 0 t, leftLim v s * w s) ↔
      ∀ t : ℝ≥0, v t = v 0 * ∏' s : Ioc 0 t, (1 + w s) := by
  obtain ⟨hVc, -, hVl, hV⟩ := tprod_one_add_Ioc hw
  set V : ℝ≥0 → ℝ := fun t ↦ ∏' s : Ioc 0 t, (1 + w s)
  refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · -- the difference `u` solves the equation with `u 0 = 0`
    set u : ℝ≥0 → ℝ := fun t ↦ v t + -v 0 * V t
    have huc : IsCadlag u := hv.add (hVc.const_smul (-v 0))
    have hul (s : ℝ≥0) : leftLim u s = leftLim v s + -v 0 * leftLim V s :=
      leftLim_add_mul hv hVc _ s
    have hsum {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
        Summable fun s : Ioc 0 t ↦ leftLim f s * w s := by
      obtain ⟨R, hR⟩ := exists_norm_le_and_norm_leftLim_le hf t
      refine ((hw t).abs.mul_left R).of_norm_bounded fun s ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hR s s.2.2).2 (abs_nonneg _)
    have hu (t : ℝ≥0) : u t = ∑' s : Ioc 0 t, leftLim u s * w s := by
      have h1 := (hsum hv t).tsum_add ((hsum hVc t).mul_left (-v 0))
      have h2 := (hV t).tsum_eq
      rw [tsum_mul_left, h2] at h1
      rw [show (∑' s : Ioc 0 t, leftLim u s * w s)
        = ∑' s : Ioc 0 t, (leftLim v s * w s + -v 0 * (leftLim V s * w s)) from
          tsum_congr fun s ↦ by rw [hul]; ring, h1]
      simp only [u]
      linear_combination h t
    -- compare with the solution of the equation for `2 |w|`
    have hw2 (t : ℝ≥0) : Summable fun s : Ioc 0 t ↦ 2 * |w s| := (hw t).abs.mul_left 2
    obtain ⟨hEc, -, -, hE⟩ := tprod_one_add_Ioc (w := fun s ↦ 2 * |w s|) hw2
    set E : ℝ≥0 → ℝ := fun t ↦ ∏' s : Ioc 0 t, (1 + 2 * |w s|)
    have hE1 (t : ℝ≥0) : 1 ≤ E t := by
      refine ge_of_tendsto' (Real.multipliable_one_add_of_summable (hw2 t)).hasProd fun F ↦ ?_
      calc (1 : ℝ) = ∏ s ∈ F, 1 := Finset.prod_const_one.symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun s _ ↦
          le_add_of_nonneg_right (by positivity)
    intro T
    obtain ⟨R, hR⟩ := exists_norm_le_and_norm_leftLim_le huc T
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR T le_rfl).1
    have key (n : ℕ) : ∀ t ≤ T, |u t| ≤ R / 2 ^ n * E t := by
      induction n with
      | zero =>
        intro t ht
        simpa using (hR t ht).1.trans (le_mul_of_one_le_right hR0 (hE1 t))
      | succ n ih =>
        intro t ht
        have hl (s : ℝ≥0) (hs : s ≤ T) : |leftLim u s| ≤ R / 2 ^ n * leftLim E s := by
          rcases eq_or_neBot (𝓝[<] s) with h0 | h0
          · rw [leftLim_eq_of_eq_bot _ h0, leftLim_eq_of_eq_bot _ h0]
            exact ih s hs
          · refine le_of_tendsto_of_tendsto (huc.tendsto_nhdsLT_leftLim s).abs
              ((hEc.tendsto_nhdsLT_leftLim s).const_mul _) ?_
            filter_upwards [self_mem_nhdsWithin] with r hr
            exact ih r ((mem_Iio.1 hr).le.trans hs)
        have h1 : HasSum (fun s : Ioc 0 t ↦ R / 2 ^ (n + 1) * (leftLim E s * (2 * |w s|)))
          (R / 2 ^ (n + 1) * (E t - 1)) := (hE t).mul_left _
        rw [hu t]
        refine (tsum_of_norm_bounded (f := fun s : Ioc 0 t ↦ leftLim u s * w s) h1
          fun s ↦ ?_).trans ?_
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_right (hl s (s.2.2.trans ht)) (abs_nonneg _)).trans_eq ?_
          rw [pow_succ]
          field_simp
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h0 : |u T| ≤ 0 := by
      refine ge_of_tendsto' (x := atTop) ?_ fun n ↦ key n T le_rfl
      have := (tendsto_const_nhds (x := R)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
      simpa using this.mul_const (E T)
    have h1 := abs_nonpos_iff.1 h0
    simp only [u] at h1
    linarith
  · have e : v = fun t ↦ v 0 * V t := funext h
    have hl (s : ℝ≥0) : leftLim v s = v 0 * leftLim V s := by
      have := leftLim_add_mul (IsCadlag.const (X := ℝ≥0) (c := (0 : ℝ))) hVc (v 0) s
      simp only [zero_add, leftLim_fun_const] at this
      rw [← this]
      exact congrArg (fun f ↦ leftLim f s) e
    simp only [hl, mul_assoc]
    rw [tsum_mul_left, (hV t).tsum_eq, h t]
    ring

omit hw in
/-- The jumps of a path whose increments are sums of jumps. -/
theorem sub_leftLim_of_hasSum {b : ℝ≥0 → ℝ}
    (h : ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ w s) (b t - b 0)) (ht : 0 < t) :
    b t - leftLim b t = w t := by
  have hw (t : ℝ≥0) := (h t).summable
  have e : b = fun t : ℝ≥0 ↦ b 0 + 1 * ∑' s : Ioc 0 t, w s := by
    ext t
    rw [(h t).tsum_eq]
    ring
  have h1 : leftLim b t = b 0 + ∑' s : Ioo 0 t, w s := by
    conv_lhs => rw [e]
    rw [leftLim_add_mul IsCadlag.const (isCadlag_tsum_Ioc hw), leftLim_fun_const,
      leftLim_tsum_Ioc hw, one_mul]
  rw [h1, congrFun e t, tsum_Ioc_eq_tsum_Ioo_add (hw t) ht]
  ring

end Path

/-! ### Compound sums along a counting path -/

section CompoundSum

variable {Ω : Type*} {V : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {U : ℕ → Ω → ℝ}

/-- **A compound sum along a counting path is the sum of its jumps.** Let the path of `N` at `ω` be
nondecreasing and right-continuous. Then `V_t = ∑_{i < N_t} U_i` is càdlàg at `ω`, and
`V_t - V_0 = ∑_{0 < s ≤ t} ΔV_s`. -/
theorem hasSum_jump_compoundSum {ω : Ω} (hn : Monotone (N · ω))
    (hr : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (hV : V = fun t ↦ compoundSum (N t) U) :
    IsCadlag (V · ω) ∧ ∀ t : ℝ≥0,
      HasSum (fun s : Ioc 0 t ↦ V s ω - leftProcess V (s, ω)) (V t ω - V 0 ω) := by
  have h1 : (V · ω) = fun t ↦ ∑ i ∈ Finset.range (N t ω), U i ω := by
    rw [hV]
    rfl
  refine ⟨h1 ▸ isCadlag_comp_nat hn hr fun k ↦ ∑ i ∈ Finset.range k, U i ω, fun t ↦ ?_⟩
  have h2 (s : ℝ≥0) : V s ω = ∑ i ∈ Finset.range (N s ω), U i ω := congrFun h1 s
  have h3 (s : ℝ≥0) : leftProcess V (s, ω) = ∑ i ∈ Finset.range (leftLim (N · ω) s), U i ω := by
    rw [← leftLim_comp_nat hn fun k ↦ ∑ i ∈ Finset.range k, U i ω]
    exact congrArg (leftLim · s) h1
  have h4 := hasSum_sum_Ico_leftLim hn hr (U · ω) t
  simp only [h2, h3]
  rw [← Finset.sum_Ico_eq_sub _ (hn zero_le)]
  exact h4.congr_fun fun s ↦ (Finset.sum_Ico_eq_sub _ (hn.leftLim_le le_rfl)).symm

/-- **The product of the jump factors of a compound sum.** Let the path of `N` at `ω` be
nondecreasing and right-continuous with jumps of size at most one. Then
`∏_{0 < s ≤ t} (1 + ΔV_s) = ∏_{N_0 ≤ i < N_t} (1 + U_i)` for `V_t = ∑_{i < N_t} U_i`. -/
theorem tprod_one_add_jump_compoundSum {ω : Ω} (hn : Monotone (N · ω))
    (hr : ∀ t, ContinuousWithinAt (N · ω) (Ici t) t) (h1 : ∀ t, N t ω ≤ leftLim (N · ω) t + 1)
    (hV : V = fun t ↦ compoundSum (N t) U) (t : ℝ≥0) :
    ∏' s : Ioc 0 t, (1 + (V s ω - leftProcess V (s, ω)))
      = ∏ i ∈ Finset.Ico (N 0 ω) (N t ω), (1 + U i ω) := by
  have h2 : (V · ω) = fun t ↦ ∑ i ∈ Finset.range (N t ω), U i ω := by
    rw [hV]
    rfl
  have h3 (s : ℝ≥0) : leftProcess V (s, ω) = ∑ i ∈ Finset.range (leftLim (N · ω) s), U i ω := by
    rw [← leftLim_comp_nat hn fun k ↦ ∑ i ∈ Finset.range k, U i ω]
    exact congrArg (leftLim · s) h2
  rw [← (hasProd_prod_Ico_leftLim hn hr (fun i ↦ 1 + U i ω) t).tprod_eq]
  refine tprod_congr fun s ↦ ?_
  rw [show V s ω = _ from congrFun h2 s, h3]
  obtain h | h : N s ω = leftLim (N · ω) s ∨ N s ω = leftLim (N · ω) s + 1 := by
    have h4 : leftLim (N · ω) s ≤ N s ω := hn.leftLim_le le_rfl
    have := h1 s
    lia
  · simp [h]
  · rw [h, Finset.sum_range_succ_sub_sum, Nat.Ico_succ_singleton, Finset.prod_singleton]

end CompoundSum

/-! ### Processes which move only by jumps -/

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A X Y : ℝ≥0 → Ω → ℝ} {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {g : ℝ → ℝ}

/-- **The integral against a sum of jumps.** Let `A t = A 0 + ∑_{0 < s ≤ t} a s` with absolutely
convergent sums, and let `J` be an integral operator for `A`. Then `∫_0^t H dA` is the sum
`∑_{0 < s ≤ t} H_s a_s`, for every locally bounded predictable `H`. -/
theorem IsIntegralOperator.ae_hasSum_of_hasSum (hJ : IsIntegralOperator 𝓕 P A J)
    {a : ℝ≥0 → Ω → ℝ}
    (ha : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ a s ω) (A t ω - A 0 ω))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ H (s, ω) * a s ω) (J H t ω) := by
  refine predictable_induction (P := P) (C := fun H ↦ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    HasSum (fun s : Ioc 0 t ↦ H (s, ω) * a s ω) (J H t ω)) (fun V ↦ ?_)
    (fun c H G hH hHb hG hGb h1 h2 ↦ ?_) (fun Hn H K hHn hH hK hle hlim h ↦ ?_) hH hb
  · filter_upwards [hJ.simple V, ha] with ω h1 h2 t
    rw [h1, simpleInt, simpleIntegral_apply]
    have h3 (p : ℝ≥0 × ℝ≥0) (hp : p ∈ V.value.support) :
        HasSum (fun s : Ioc 0 t ↦ (Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) (s : ℝ≥0) * a s ω)
          (V.value p ω * (A (min p.2 t) ω - A (min p.1 t) ω)) := by
      have hle := V.le_of_mem_support_value p hp
      have h4 (u : ℝ≥0) := (hasSum_subtype_iff_indicator (f := fun s ↦ a s ω)
        (s := Ioc 0 u)).1 (h2 u)
      have h5 := ((h4 (min p.2 t)).sub (h4 (min p.1 t))).mul_left (V.value p ω)
      rw [sub_sub_sub_cancel_right] at h5
      refine (hasSum_subtype_iff_indicator (s := Ioc 0 t) (f := fun s ↦
        (Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) s * a s ω)).2 (h5.congr_fun fun s ↦ ?_)
      simp only [indicator_apply, mem_Ioc, le_min_iff]
      by_cases h6 : 0 < s ∧ s ≤ t
      · by_cases h7 : s ≤ p.1
        · simp [h6, h7, h7.trans hle, h7.not_gt]
        · by_cases h8 : s ≤ p.2 <;> simp [h6, h7, h8, not_le.1 h7]
      · have h7 (b : ℝ≥0) : ¬(0 < s ∧ s ≤ b ∧ s ≤ t) := fun h ↦ h6 ⟨h.1, h.2.2⟩
        simp [h6, h7]
    refine (hasSum_sum h3).congr_fun fun s ↦ ?_
    rw [uncurry_apply_pair, SimpleProcess.apply_eq,
      indicator_of_notMem (by simpa using s.2.1.ne'), zero_add, Finsupp.sum, Finset.sum_mul]
  · filter_upwards [h1, h2, hJ.add_smul c H G hH hHb hG hGb] with ω h1 h2 h3 t
    rw [h3]
    refine ((h1 t).add ((h2 t).mul_left c)).congr_fun fun s ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hs : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Summable (fun s : Ioc 0 t ↦ H (s, ω) * a s ω) ∧
        Tendsto (fun n ↦ J (Hn n) t ω) atTop (𝓝 (∑' s : Ioc 0 t, H (s, ω) * a s ω)) := by
      filter_upwards [ha, hK.ae_isPathBounded, ae_all_iff.2 h] with ω h1 h2 h3 t
      obtain ⟨c, hc⟩ := h2 t
      have h4 (n : ℕ) (s : Ioc 0 t) : ‖Hn n (s, ω) * a s ω‖ ≤ c * |a s ω| := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hle n _).trans ((le_abs_self _).trans (hc s s.2)))
          (abs_nonneg _)
      have h5 : Summable fun s : Ioc 0 t ↦ c * |a s ω| := (h1 t).summable.abs.mul_left c
      have h6 (s : Ioc 0 t) : Tendsto (fun n ↦ Hn n (s, ω) * a s ω) atTop
          (𝓝 (H (s, ω) * a s ω)) := (hlim _).mul_const _
      refine ⟨h5.of_norm_bounded fun s ↦ le_of_tendsto' (h6 s).norm fun n ↦ h4 n s, ?_⟩
      refine (tendsto_tsum_of_dominated_convergence h5 h6 (.of_forall h4)).congr fun n ↦ ?_
      exact (h3 n t).tsum_eq
    filter_upwards [hs, (hJ.tendsto Hn H K hHn hH hK hle hlim).ae_eq_of_tendsto
      (hs.mono fun ω h t ↦ (h t).2)] with ω h1 h2 t
    rw [h2]
    exact (h1 t).1.hasSum

/-- The covariation of `X` with a process `A` which moves only by jumps is the sum of the products
of the jumps. Here the measure is finite, and `X` and `A` are adapted and càdlàg with integral
operators. -/
theorem ae_hasSum_covariation_of_hasSum [IsFiniteMeasure P] (hJ : IsIntegralOperator 𝓕 P A J)
    (hI : IsIntegralOperator 𝓕 P X I) (hA : StronglyAdapted 𝓕 A) (hAc : ∀ ω, IsCadlag (A · ω))
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {a : ℝ≥0 → Ω → ℝ}
    (ha : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ a s ω) (A t ω - A 0 ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, HasSum (fun s : Ioc 0 t ↦ a s ω * (X s ω - leftProcess X (s, ω)))
      (covariation J I A X t ω) := by
  have hv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (A · ω) univ := ha.mono fun ω h ↦ by
    have h1 := locallyBoundedVariationOn_sub
      (locallyBoundedVariationOn_tsum_Ioc (w := (a · ω)) fun t ↦ (h t).summable)
      ((monotone_const (c := -A 0 ω)).monotoneOn univ).locallyBoundedVariationOn
    convert h1 using 2 with t
    rw [(h t).tsum_eq]
    ring
  filter_upwards [ha, ae_hasSum_covariation hJ hI hA hAc hv hX hXc] with ω h1 h2 t
  refine (h2 t).congr_fun fun s ↦ ?_
  rw [sub_leftLim_of_hasSum (w := (a · ω)) h1 s.2.1, leftProcess]

/-- **The sums `∑ g (ΔX_s)` converge absolutely** if `g x = O(x²)` at `0`. Here the measure is
finite, and `X` is adapted and càdlàg with an integral operator. -/
theorem ae_summable_jump [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hg : g =O[𝓝 0] fun y ↦ y ^ 2) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Summable fun s : Ioc 0 t ↦ g (X s ω - leftProcess X (s, ω)) := by
  filter_upwards [ae_tsum_sq_jump_le_covariation_self hI hX hXc] with ω h t
  exact summable_comp_of_summable_sq (h t).1 hg

/-- Let `A` be adapted, càdlàg and increasing from `0`, and let `Y` be progressively measurable.
Then the pathwise integrals of `φ (Y)` against `dA` are adapted, for every measurable `φ ≥ 0`. -/
theorem IsCadlagIncreasing.measurable_lintegral_comp (hA : IsCadlagIncreasing 𝓕 A)
    (hY : IsStronglyProgressive 𝓕 Y) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ ∫⁻ s, φ (Y s ω) ∂hA.pathMeasure t ω := by
  -- the process frozen at `t`, as an increasing process over the single σ-algebra `𝓕 t`
  have hB : @IsCadlagIncreasing Ω (𝓕 t) (Filtration.const ℝ≥0 (𝓕 t) le_rfl)
      fun s ω ↦ A (min s t) ω :=
    @IsCadlagIncreasing.mk Ω (𝓕 t) (Filtration.const ℝ≥0 (𝓕 t) le_rfl) _
      (fun s ↦ (hA.adapted (min s t)).mono (𝓕.mono (min_le_right s t)))
      (fun ω ↦ (hA.rightContinuous ω).comp_of_monotone_of_continuous
        (fun _ _ h ↦ min_le_min h le_rfl) (continuous_id.min continuous_const))
      (fun ω ↦ by simp only [zero_min, hA.zero])
      (fun ω _ _ h ↦ hA.mono ω (min_le_min h le_rfl))
  have hf : Measurable[Prod.instMeasurableSpace (m₂ := 𝓕 t)]
      fun z : ℝ≥0 × Ω ↦ φ (Y (min z.1 t) z.2) := by
    let : MeasurableSpace Ω := 𝓕 t
    exact hφ.comp (((hY t).comp_measurable (g := fun z : ℝ≥0 × Ω ↦
      ((⟨min z.1 t, min_le_right _ _⟩ : Iic t), z.2))
      (((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd)).measurable)
  have h1 := @IsCadlagIncreasing.measurable_lintegral_pathMeasure Ω (𝓕 t) _ _ hB t _ hf
  convert h1 using 1
  funext ω
  have hμ : @IsCadlagIncreasing.pathMeasure Ω (𝓕 t) _ _ hB t ω = hA.pathMeasure t ω := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [@IsCadlagIncreasing.pathMeasure_Iic Ω (𝓕 t) _ _ hB, hA.pathMeasure_Iic, min_assoc,
      min_self]
  rw [hμ]
  refine lintegral_congr_ae ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ ?_)
  simp only [min_eq_left hs.2]

/-- Let `ΔA = (Δx)²` along one path. Then the sum of the positive parts of `g (Δx)` is an integral
against `dA`, namely that of `g (Δx) / (Δx)²`. -/
theorem IsCadlagIncreasing.toReal_lintegral_jump (hA : IsCadlagIncreasing 𝓕 A) {x : ℝ≥0 → ℝ}
    (hx : IsCadlag x) {ω : Ω} (h : ∀ s, A s ω - leftLim (A · ω) s = (x s - leftLim x s) ^ 2)
    (h0 : g 0 = 0) (t : ℝ≥0) :
    (∫⁻ s, ENNReal.ofReal (g (x s - leftLim x s) / (x s - leftLim x s) ^ 2)
      ∂hA.pathMeasure t ω).toReal = ∑' s : Ioc 0 t, max (g (x s - leftLim x s)) 0 := by
  set d : ℝ≥0 → ℝ := fun s ↦ x s - leftLim x s with hd
  set S : Set ℝ≥0 := {s | d s ≠ 0} ∩ Ioc 0 t
  have hS : S.Countable := (countable_leftJumpSet_of_isCadlag hx).mono fun s hs ↦
    show leftLim x s ≠ x s from fun h1 ↦ hs.1 (by simp only [hd, h1, sub_self])
  have hμ (s : S) : ENNReal.ofReal (g (d s) / d s ^ 2) * hA.pathMeasure t ω {(s : ℝ≥0)}
      = ENNReal.ofReal (g (d s)) := by
    have h1 : hA.pathMeasure t ω {(s : ℝ≥0)} = ENNReal.ofReal (d s ^ 2) := by
      have h2 : leftLim (fun u ↦ A (min u t) ω) s = leftLim (A · ω) s := by
        have := neBot_nhdsLT_of_pos s.2.2.1
        refine leftLim_eq_of_tendsto (((hA.cadlag ω).tendsto_nhdsLT_leftLim s).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [min_eq_left ((mem_Iio.1 hu).le.trans s.2.2.2)]
      rw [IsCadlagIncreasing.pathMeasure, StieltjesFunction.measure_singleton]
      change ENNReal.ofReal (A (min s t) ω - leftLim (fun u ↦ A (min u t) ω) s) = _
      rw [h2, min_eq_left s.2.2.2, h]
    rw [h1, ← ENNReal.ofReal_mul' (sq_nonneg _), div_mul_cancel₀ _ (pow_ne_zero 2 s.2.1)]
  have h1 : ∫⁻ s, ENNReal.ofReal (g (d s) / d s ^ 2) ∂hA.pathMeasure t ω
      = ∑' s : S, ENNReal.ofReal (g (d s)) := by
    rw [← tsum_congr hμ, ← lintegral_countable (fun s ↦ ENNReal.ofReal (g (d s) / d s ^ 2)) hS,
      ← lintegral_indicator hS.measurableSet]
    refine lintegral_congr_ae ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ ?_)
    by_cases h3 : d s = 0
    · rw [indicator_of_notMem (show s ∉ S from fun h ↦ h.1 h3)]
      simp [h3]
    · rw [indicator_of_mem (show s ∈ S from ⟨h3, hs⟩)]
  rw [h1, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal']
  rw [tsum_subtype S fun s ↦ max (g (d s)) 0, tsum_subtype (Ioc 0 t) fun s ↦ max (g (d s)) 0]
  refine tsum_congr fun s ↦ ?_
  by_cases h3 : d s = 0
  · simp [indicator_apply, h3, h0]
  · simp [indicator_apply, S, h3]

/-- **The sums of the jumps as a process.** Let the measure be finite and the filtration complete,
and let `X` be adapted and càdlàg with an integral operator. If `g` is measurable and `g x = O(x²)`
at `0`, there is an adapted càdlàg process `A` of finite variation with
`A t = ∑_{0 < s ≤ t} g (ΔX_s)` for all `t`, almost surely, and these sums converge absolutely. -/
theorem exists_isCadlagFiniteVariation_jumpSum [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hgm : Measurable g) (hg : g =O[𝓝 0] fun y ↦ y ^ 2) :
    ∃ A, IsCadlagFiniteVariation 𝓕 A ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : Ioc 0 t ↦ g (X s ω - leftProcess X (s, ω))) (A t ω) := by
  classical
  have h0 : g 0 = 0 := by
    obtain ⟨c, hc⟩ := hg.bound
    simpa using hc.self_of_nhds
  have h := ((ae_covariation_zero hI hI hX hXc hX hXc).and
    (ae_monotone_covariation_self hI hX hXc)).and
    ((jump_covariation_ae_eq hI hI hX hXc hX hXc).and (ae_summable_jump hI hX hXc hg))
  set G : Set Ω := {ω | (covariation I I X X 0 ω = 0 ∧ Monotone (covariation I I X X · ω)) ∧
    (∀ t, covariation I I X X t ω - leftLim (covariation I I X X · ω) t
      = (X t ω - leftLim (X · ω) t) * (X t ω - leftLim (X · ω) t)) ∧
    ∀ t : ℝ≥0, Summable fun s : Ioc 0 t ↦ g (X s ω - leftProcess X (s, ω))}
  have hG (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h1 : MeasurableSet[𝓕 t] Gᶜ := Filtration.IsComplete.measurableSet_of_null (ae_iff.1 h) t
    simpa using h1.compl
  have hQ : IsCadlagIncreasing 𝓕 fun t ↦ G.indicator (covariation I I X X t) := by
    refine ⟨fun t ↦ (stronglyAdapted_covariation hI hI hX hXc hX hXc t).indicator (hG t),
      fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
    all_goals by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using
        (isCadlag_covariation hI hI hX hXc hX hXc ω).isRightContinuous
    · simpa only [indicator_of_notMem hω] using IsCadlag.const.isRightContinuous
    · rw [indicator_of_mem hω, hω.1.1]
    · exact indicator_of_notMem hω _
    · simpa only [indicator_of_mem hω] using hω.1.2
    · simpa only [indicator_of_notMem hω] using monotone_const
  -- the jumps are progressively measurable
  have hY : IsStronglyProgressive 𝓕 fun s ω ↦ X s ω - leftProcess X (s, ω) := fun t ↦
    ((hX.isStronglyProgressive_of_rightContinuous fun ω ↦ (hXc ω).isRightContinuous) t).sub
      ((show IsStronglyPredictable 𝓕 (Function.curry (leftProcess X)) from
        stronglyMeasurable_leftProcess hX hXc).isStronglyProgressive t)
  have key {g : ℝ → ℝ} (hgm : Measurable g) (h0 : g 0 = 0) (t : ℝ≥0) :
      Measurable[𝓕 t] (G.indicator fun ω ↦
        ∑' s : Ioc 0 t, max (g (X s ω - leftProcess X (s, ω))) 0) := by
    have h1 := (hQ.measurable_lintegral_comp hY (φ := fun y ↦ ENNReal.ofReal (g y / y ^ 2))
      (hgm.div (measurable_id.pow_const 2)).ennreal_ofReal t).ennreal_toReal.indicator (hG t)
    convert h1 using 1
    refine indicator_congr fun ω hω ↦ ?_
    refine (hQ.toReal_lintegral_jump (hXc ω) (fun s ↦ ?_) h0 t).symm
    simp only [indicator_of_mem hω]
    rw [hω.2.1 s, sq]
  have hs (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) := hω.2.2 t
  refine ⟨fun t ↦ G.indicator fun ω ↦ ∑' s : Ioc 0 t, g (X s ω - leftProcess X (s, ω)),
    ⟨fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩, h.mono fun ω hω t ↦ ?_⟩
  · have h1 := ((key hgm h0 t).sub (key hgm.neg (by simp [h0]) t)).stronglyMeasurable
    convert h1 using 1
    funext ω
    by_cases hω : ω ∈ G
    · have h2 := hs ω hω t
      simp only [Pi.sub_apply, indicator_of_mem hω, Pi.neg_apply]
      rw [← (h2.abs.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
        fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)).tsum_sub
        (h2.abs.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
        fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _))]
      refine tsum_congr fun s ↦ ?_
      rcases le_total 0 (g (X s ω - leftProcess X (s, ω))) with h3 | h3
      · rw [max_eq_left h3, max_eq_right (neg_nonpos.2 h3), sub_zero]
      · rw [max_eq_right h3, max_eq_left (neg_nonneg.2 h3), zero_sub, neg_neg]
    · simp only [Pi.sub_apply, indicator_of_notMem hω, sub_zero]
  · by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using
        isCadlag_tsum_Ioc (w := fun s ↦ g (X s ω - leftProcess X (s, ω))) (hs ω hω)
    · simpa only [indicator_of_notMem hω] using IsCadlag.const
  · have : IsEmpty (Ioc (0 : ℝ≥0) 0) := by simp
    rw [indicator_apply, tsum_empty, ite_self]
  · by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using
        locallyBoundedVariationOn_tsum_Ioc (w := fun s ↦ g (X s ω - leftProcess X (s, ω)))
          (hs ω hω)
    · simpa only [indicator_of_notMem hω] using
        (monotone_const.monotoneOn _).locallyBoundedVariationOn
  · beta_reduce
    rw [indicator_of_mem (s := G) hω]
    exact (hs ω hω t).hasSum

/-! ### The product of the jump factors -/

/-- **The product of the jump factors as a process.** Let the measure be finite and the filtration
complete, and let `X` be adapted and càdlàg with an integral operator. There is an adapted càdlàg
process `V` with `V t = ∏_{0 < s ≤ t} (1 + ΔX_s) e^{-ΔX_s}` for all `t`, almost surely. -/
theorem exists_jumpProd [IsFiniteMeasure P] [𝓕.IsComplete P] (hI : IsIntegralOperator 𝓕 P X I)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∃ V : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 V ∧ (∀ ω, IsCadlag (V · ω)) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      V t ω = ∏' s : Ioc 0 t, (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω))) := by
  classical
  have hO {S : Set ℝ} (hS : ∀ y ∈ S, y ≤ -1) :
      (S.indicator (1 : ℝ → ℝ)) =O[𝓝 0] fun x : ℝ ↦ x ^ 2 := by
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [lt_mem_nhds (neg_one_lt_zero (R := ℝ))] with x hx
    exact (indicator_of_notMem (fun h ↦ (hS x h).not_gt hx) _).symm
  obtain ⟨A₁, hA₁, h1⟩ := exists_isCadlagFiniteVariation_jumpSum hI hX hXc
    ((Real.measurable_log.comp (measurable_const.add measurable_id)).sub measurable_id)
    isBigO_log_one_add_sub
  obtain ⟨A₂, hA₂, h2⟩ := exists_isCadlagFiniteVariation_jumpSum hI hX hXc
    (measurable_one.indicator measurableSet_Iio) (hO (S := Iio (-1)) fun y hy ↦ (mem_Iio.1 hy).le)
  obtain ⟨A₃, hA₃, h3⟩ := exists_isCadlagFiniteVariation_jumpSum hI hX hXc
    (measurable_one.indicator (measurableSet_singleton (-1))) (hO (S := {-1}) (by simp))
  set U : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (if A₃ t ω = 0 then 1 else 0) * Real.cos (A₂ t ω * Real.pi) * Real.exp (A₁ t ω)
  have h : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, U t ω = ∏' s : Ioc 0 t, (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω)))) ∧
      ∀ t : ℝ≥0, Summable fun s : Ioc 0 t ↦ (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω))) - 1 := by
    filter_upwards [h1, h2, h3, ae_tsum_sq_jump_le_covariation_self hI hX hXc,
      ae_summable_jump hI hX hXc isBigO_one_add_mul_exp_neg_sub_one] with ω h1 h2 h3 h4 h5
    refine ⟨fun t ↦ ?_, h5⟩
    rw [tprod_one_add_mul_exp_neg (x := fun s : Ioc 0 t ↦ X s ω - leftProcess X (s, ω)) (h4 t).1,
      (h2 t).tsum_eq, (h3 t).tsum_eq]
    exact congrArg (fun y ↦ _ * Real.exp y) (h1 t).tsum_eq.symm
  set G : Set Ω := {ω | (∀ t : ℝ≥0, U t ω = ∏' s : Ioc 0 t, (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω)))) ∧
      ∀ t : ℝ≥0, Summable fun s : Ioc 0 t ↦ (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω))) - 1}
  have hG (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h1 : MeasurableSet[𝓕 t] Gᶜ := Filtration.IsComplete.measurableSet_of_null (ae_iff.1 h) t
    simpa using h1.compl
  refine ⟨fun t ↦ G.indicator (U t), fun t ↦ ?_, fun ω ↦ ?_, h.mono fun ω hω t ↦ ?_⟩
  · refine StronglyMeasurable.indicator (Measurable.stronglyMeasurable ?_) (hG t)
    have m1 := (hA₁.adapted t).measurable
    have m2 := (hA₂.adapted t).measurable
    have m3 := (hA₃.adapted t).measurable
    exact ((Measurable.ite (m3 (measurableSet_singleton 0)) measurable_const measurable_const).mul
      (Real.measurable_cos.comp (m2.mul_const _))).mul (Real.measurable_exp.comp m1)
  · by_cases hω : ω ∈ G
    · have h1 := (tprod_one_add_Ioc (w := fun s ↦ (1 + (X s ω - leftProcess X (s, ω)))
        * Real.exp (-(X s ω - leftProcess X (s, ω))) - 1) hω.2).1
      simp only [indicator_of_mem hω, hω.1]
      simpa only [add_sub_cancel] using h1
    · simpa only [indicator_of_notMem hω] using IsCadlag.const
  · beta_reduce
    rw [indicator_of_mem (s := G) hω]
    exact hω.1 t

/-! ### Processes which are the sum of their jumps -/

/-- `V` **moves only by jumps**: it is adapted and càdlàg, and almost surely
`V_t - V_0 = ∑_{0 < s ≤ t} ΔV_s` for all `t`, with an absolutely convergent sum. -/
structure IsPureJumpProcess (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 V
  cadlag : ∀ ω, IsCadlag (V · ω)
  hasSum_jump : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    HasSum (fun s : Ioc 0 t ↦ V s ω - leftProcess V (s, ω)) (V t ω - V 0 ω)

variable {V Y : ℝ≥0 → Ω → ℝ}

/-- The paths of a process which moves only by jumps have finite variation. -/
theorem IsPureJumpProcess.ae_locallyBoundedVariationOn (hV : IsPureJumpProcess 𝓕 P V) :
    ∀ᵐ ω ∂P, LocallyBoundedVariationOn (V · ω) univ :=
  hV.hasSum_jump.mono fun _ h ↦ locallyBoundedVariationOn_of_hasSum
    (w := fun s ↦ V s _ - leftProcess V (s, _)) h

/-- A process which moves only by jumps has an integral operator, if the filtration is complete. -/
theorem IsPureJumpProcess.exists_isIntegralOperator [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hV : IsPureJumpProcess 𝓕 P V) : ∃ K, IsIntegralOperator 𝓕 P V K := by
  obtain ⟨A, hA, hp, h⟩ := exists_stronglyAdapted_forall_of_ae (P := P) (𝓕 := 𝓕)
    (A := fun t ω ↦ V t ω - V 0 ω)
    (fun t ↦ (hV.adapted t).sub ((hV.adapted 0).mono (𝓕.mono zero_le)))
    (p := fun a ↦ IsCadlag a ∧ a 0 = 0 ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨.const, rfl, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩
    (hV.ae_locallyBoundedVariationOn.mono fun ω h ↦ ⟨(hV.cadlag ω).sub .const, sub_self _,
      locallyBoundedVariationOn_sub h monotoneOn_const.locallyBoundedVariationOn⟩)
  have hA' : IsCadlagFiniteVariation 𝓕 A :=
    ⟨hA, fun ω ↦ (hp ω).1, fun ω ↦ (hp ω).2.1, fun ω ↦ (hp ω).2.2⟩
  exact ⟨_, hA'.isIntegralOperator.iff_of_sub_zero.2 (h.mono fun ω hω t ↦ by
    rw [← hω, ← hω, sub_self, sub_zero])⟩

/-- The left limits of the sum of a process with a continuous path and a càdlàg process. -/
theorem leftProcess_add_of_continuous {ω : Ω} (hY : Continuous (Y · ω)) (hV : IsCadlag (V · ω))
    (s : ℝ≥0) : leftProcess (Y + V) (s, ω) = Y s ω + leftProcess V (s, ω) := by
  have h1 := leftLim_add_mul hY.isCadlag hV 1 s
  have h2 : leftLim (Y · ω) s = Y s ω := hY.continuousAt.continuousWithinAt.leftLim_eq
  simp only [one_mul, h2] at h1
  exact h1

/-- A càdlàg path differs from its left limits at countably many times, so at almost no time. -/
theorem ae_leftProcess_eq {ω : Ω} (hX : IsCadlag (X · ω)) :
    ∀ᵐ s ∂timeMeasure, leftProcess X (s, ω) = X s ω := by
  have : NullSingletonClass timeMeasure := ⟨timeMeasure_singleton⟩
  have h : ∀ᵐ s ∂timeMeasure, s ∉ {s | 0 < s ∧ leftProcess X (s, ω) ≠ X s ω} :=
    (countable_setOf_leftLimit_ne fun s hs ↦ have := neBot_nhdsLT_of_pos hs
      tendsto_leftProcess (hX.tendsto_nhdsLT s)).ae_notMem timeMeasure
  filter_upwards [h] with s hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact leftProcess_zero X ω
  · exact not_not.1 fun h ↦ hs ⟨pos_iff_ne_zero.2 h0, h⟩

/-- A predictable and locally bounded process is integrable over each bounded time interval, along
almost every path. -/
theorem IsLocallyBounded.ae_integrableOn_timeMeasure {H : ℝ≥0 × Ω → ℝ}
    (hHb : IsLocallyBounded 𝓕 P H) (hH : StronglyMeasurable[𝓕.predictable] H) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ H (s, ω)) (Ioc 0 t) timeMeasure := by
  filter_upwards [hHb.ae_isPathBounded] with ω h t
  obtain ⟨c, hc⟩ := h t
  exact .of_bound (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top)
    ((hH.mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable c
    (ae_restrict_of_forall_mem measurableSet_Ioc hc)

end Process

/-! ### The continuous part of the covariation of processes with jumps -/

section Jump

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {V Y V' Y' : ℝ≥0 → Ω → ℝ} {I K I' K' : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

namespace IsPureJumpProcess

/-- The continuous part of the covariation of `Y + V` and `Y' + V'` is `[Y, Y']`, for adapted
continuous `Y`, `Y'` and processes `V`, `V'` which move only by jumps. -/
theorem covariationContinuousPart_add_ae_eq [IsFiniteMeasure P] (hV : IsPureJumpProcess 𝓕 P V)
    (hV' : IsPureJumpProcess 𝓕 P V') (hI : IsIntegralOperator 𝓕 P Y I)
    (hK : IsIntegralOperator 𝓕 P V K) (hI' : IsIntegralOperator 𝓕 P Y' I')
    (hK' : IsIntegralOperator 𝓕 P V' K') (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, Continuous (Y · ω)) (hY' : StronglyAdapted 𝓕 Y')
    (hYc' : ∀ ω, Continuous (Y' · ω)) : ∀ᵐ ω ∂P, ∀ t,
      covariationContinuousPart (fun H ↦ I H + K H) (fun H ↦ I' H + K' H) (Y + V) (Y' + V') t ω
        = covariation I I' Y Y' t ω := by
  have hc (ω : Ω) : IsCadlag (Y · ω) := (hYc ω).isCadlag
  have hc' (ω : Ω) : IsCadlag (Y' · ω) := (hYc' ω).isCadlag
  have hX' : StronglyAdapted 𝓕 (Y' + V') := hY'.add hV'.adapted
  have hXc' (ω : Ω) : IsCadlag ((Y' + V') · ω) := (hc' ω).add (hV'.cadlag ω)
  have hS : IsIntegralOperator 𝓕 P (Y + (1 : ℝ) • V) fun H ↦ I H + K H := by
    simpa only [one_smul] using hI.add hK
  have hS' : IsIntegralOperator 𝓕 P (Y' + (1 : ℝ) • V') fun H ↦ I' H + K' H := by
    simpa only [one_smul] using hI'.add hK'
  filter_upwards [covariation_add_smul_ae_eq hS hI hK (hI'.add hK') hY hc hV.adapted hV.cadlag
      hX' hXc',
    covariation_add_smul_ae_eq hS' hI' hK' hI hY' hc' hV'.adapted hV'.cadlag hY hc,
    covariation_ae_eq_zero hK' hI hV'.adapted hV'.cadlag hV'.ae_locallyBoundedVariationOn hY hc
      (.of_forall fun ω t ↦ .inr (hYc ω).continuousAt),
    ae_hasSum_covariation hK (hI'.add hK') hV.adapted hV.cadlag hV.ae_locallyBoundedVariationOn
      hX' hXc'] with ω h1 h2 h3 h4 t
  simp only [one_smul, one_mul] at h1 h2
  have h5 : ∑' s : Ioc 0 t, ((Y + V) s ω - leftProcess (Y + V) (s, ω))
      * ((Y' + V') s ω - leftProcess (Y' + V') (s, ω))
        = covariation K (fun H ↦ I' H + K' H) V (Y' + V') t ω := by
    rw [← (h4 t).tsum_eq]
    refine tsum_congr fun s ↦ congrArg (· * _) ?_
    rw [leftProcess_add_of_continuous (hYc ω) (hV.cadlag ω), Pi.add_apply, Pi.add_apply,
      add_sub_add_left_eq_sub, leftProcess]
  rw [covariationContinuousPart, h5, h1 t, add_sub_cancel_right, covariation_comm, h2 t, h3 t,
    add_zero, covariation_comm]

/-- **The continuous part of the covariation does not see jumps.** Let `X` and `X'` be adapted
càdlàg processes with `X = Y + V` and `X' = Y' + V'` almost surely, for adapted continuous `Y`, `Y'`
and processes `V`, `V'` which move only by jumps. Then `[X, X']ᶜ = [Y, Y']`. -/
theorem covariationContinuousPart_ae_eq [IsFiniteMeasure P] {X X' : ℝ≥0 → Ω → ℝ}
    (hV : IsPureJumpProcess 𝓕 P V) (hV' : IsPureJumpProcess 𝓕 P V')
    (hI : IsIntegralOperator 𝓕 P Y I) (hK : IsIntegralOperator 𝓕 P V K)
    (hI' : IsIntegralOperator 𝓕 P Y' I') (hK' : IsIntegralOperator 𝓕 P V' K')
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, Continuous (Y · ω)) (hY' : StronglyAdapted 𝓕 Y')
    (hYc' : ∀ ω, Continuous (Y' · ω)) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hX' : StronglyAdapted 𝓕 X') (hXc' : ∀ ω, IsCadlag (X' · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω + V t ω) (h' : ∀ᵐ ω ∂P, ∀ t, X' t ω = Y' t ω + V' t ω) :
    ∀ᵐ ω ∂P, ∀ t, covariationContinuousPart (fun H ↦ I H + K H) (fun H ↦ I' H + K' H) X X' t ω
      = covariation I I' Y Y' t ω := by
  have hS : IsIntegralOperator 𝓕 P X fun H ↦ I H + K H :=
    (hI.add hK).iff_of_sub_zero.2 (h.mono fun ω hω t ↦ by simp only [hω, Pi.add_apply])
  have hS' : IsIntegralOperator 𝓕 P X' fun H ↦ I' H + K' H :=
    (hI'.add hK').iff_of_sub_zero.2 (h'.mono fun ω hω t ↦ by simp only [hω, Pi.add_apply])
  filter_upwards [hV.covariationContinuousPart_add_ae_eq hV' hI hK hI' hK' hY hYc hY' hYc',
    covariation_ae_eq hS (hI.add hK) hS' (hI'.add hK') hX hXc (hY.add hV.adapted)
      (fun ω ↦ (hYc ω).isCadlag.add (hV.cadlag ω)) hX' hXc' (hY'.add hV'.adapted)
      (fun ω ↦ (hYc' ω).isCadlag.add (hV'.cadlag ω)) h h', h, h'] with ω h1 h2 h3 h4 t
  rw [← h1 t]
  simp only [covariationContinuousPart, h2 t, leftProcess, h3, h4, Pi.add_apply]

end IsPureJumpProcess

end Jump

end MathFinLib
