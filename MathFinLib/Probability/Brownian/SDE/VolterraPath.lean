/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.Gronwall
public import MathFinLib.Probability.Brownian.Ito.AdaptedDrift
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoFormulaStopped
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral

/-!
# A Volterra equation with additive forcing, path by path

Let `k` be a measurable kernel that is integrable on every `(0, T]`; it may be singular at `0`. For
continuous `p` and a continuous `g`, Lipschitz in its second argument uniformly on bounded times,
the equation `x_t = p_t + ∫₀ᵗ k(t - s) g(s, x_s) ds` has exactly one continuous solution on
`[0, ∞)`. It is the pointwise limit of the Picard iterates. When `p` and `g` depend on a random
path in an adapted way, so do the iterates, and hence their limit, the solution. The kernel `k = 1`
gives the integral equation of a differential equation.

The iteration is a contraction for the weight `e^{-β t}` when `β` is large, because
`∫₀ᵗ |k(t - s)| e^{-β (t - s)} ds` then tends to zero uniformly on `[0, R]`.

Here the unknown is one path and nothing is averaged. The iteration for a stochastic equation, whose
steps are close in mean square only, is in `PicardIteration.lean`.

## Main definitions

* `picardIter`: the Picard iterates.

## Main results

* `exists_forall_mul_lintegral_exp_le`: an exponential weight that makes a locally integrable
  convolution kernel small.
* `eq_of_volterra`: uniqueness on `[0, R]`.
* `exists_volterra`: existence on `[0, ∞)`, as the limit of the iterates.
* `stronglyAdapted_picardIter`: the iterates of an equation with adapted data are adapted.
* `exists_stronglyAdapted_volterra`: with an adapted forcing the solution is adapted.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  equation (1.1)
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §5.2

## Tags

Volterra equation, convolution kernel, singular kernel, Picard iteration, additive noise,
MSC 60H10, MSC 45D05
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Volterra

open MeasureTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure integrableOn_Ioc_of_continuousOn
  measurableEmbedding_nnrealCoe measurePreserving_sub_left_timeMeasure)
open scoped NNReal ENNReal

/-! ### The exponential weight -/

/-- **An exponential weight makes a locally integrable kernel small.** Let `w` be finite,
measurable and integrable on `(0, R]`, and `c` finite. There is `β ≥ 0` such that
`c ∫₀ᵗ w(t - s) e^{β s} ds ≤ e^{β t} / 2` for every `t ≤ R`. -/
theorem exists_forall_mul_lintegral_exp_le {w : ℝ≥0 → ℝ≥0∞} (hw : Measurable w)
    (hwt : ∀ r, w r ≠ ∞) {R : ℝ≥0} (hfin : ∫⁻ r in Ioc 0 R, w r ∂timeMeasure ≠ ∞) {c : ℝ≥0∞}
    (hc : c ≠ ∞) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ t ≤ R,
      c * ∫⁻ s in Ioc 0 t, w (t - s) * ENNReal.ofReal (Real.exp (β * s)) ∂timeMeasure
        ≤ 2⁻¹ * ENNReal.ofReal (Real.exp (β * t)) := by
  have hm (n : ℕ) : Measurable fun r : ℝ≥0 ↦
      w r * ENNReal.ofReal (Real.exp (-(n * r))) := hw.mul (by fun_prop)
  have h0 : Tendsto (fun n : ℕ ↦ ∫⁻ r in Ioc 0 R,
      w r * ENNReal.ofReal (Real.exp (-(n * r))) ∂timeMeasure) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := timeMeasure.restrict (Ioc 0 R))
      (F := fun (n : ℕ) (r : ℝ≥0) ↦ w r * ENNReal.ofReal (Real.exp (-(n * r))))
      (f := fun _ ↦ 0) w hm
      (fun n ↦ ae_of_all _ fun r ↦ mul_le_of_le_one_right zero_le
        (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))) hfin
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(n * r))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const (NNReal.coe_pos.2 hr.1))
        simpa using ENNReal.Tendsto.const_mul (a := w r) (ENNReal.tendsto_ofReal h1)
          (Or.inr (hwt r)))
    rwa [lintegral_zero] at h
  have h1 := ENNReal.Tendsto.const_mul (a := c) h0 (Or.inr hc)
  rw [mul_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_le_const (show (0 : ℝ≥0∞) < 2⁻¹ by simp)).exists
  refine ⟨n, Nat.cast_nonneg n, fun t ht ↦ ?_⟩
  have hrev : ∫⁻ s in Ioc 0 t, w (t - s) * ENNReal.ofReal (Real.exp (n * s)) ∂timeMeasure
      = ENNReal.ofReal (Real.exp (n * t)) * ∫⁻ r in Ioc 0 t,
        w r * ENNReal.ofReal (Real.exp (-(n * r))) ∂timeMeasure := by
    rw [← lintegral_const_mul _ (hm n), ← (measurePreserving_sub_left_timeMeasure t).lintegral_comp
      ((hm n).const_mul (ENNReal.ofReal (Real.exp (n * t))))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      NNReal.coe_sub hs.2]
    congr 3
    ring
  rw [hrev, mul_left_comm, mul_comm (2⁻¹ : ℝ≥0∞)]
  refine mul_le_mul' le_rfl (le_trans ?_ hn)
  exact mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc_right ht))

/-! ### The integral against the kernel -/

variable {k p x y : ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ → ℝ} {R : ℝ≥0} {K β : ℝ}

/-- The kernel read backwards from `t`, times a continuous function, is integrable on `(0, t]`. -/
theorem integrableOn_kernel_mul (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ k (t - s) * f s) (Ioc 0 t) timeMeasure := by
  have h1 : IntegrableOn (fun s ↦ k (t - s)) (Ioc 0 t) timeMeasure :=
    (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable (hki t)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.mul_bdd h1 hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨zero_le, hs.2⟩)

/-- The convolution of a locally integrable kernel with a continuous function is continuous. -/
theorem continuous_kernel_integral (hk : Measurable k)
    (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure) {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Continuous fun t ↦ ∫ s in Ioc 0 t, k (t - s) * f s ∂timeMeasure := by
  have hrev (t : ℝ≥0) : ∫ s in Ioc 0 t, k (t - s) * f s ∂timeMeasure
      = ∫ r in Ioc 0 t, k r * f (t - r) ∂timeMeasure := by
    have h := measurePreserving_sub_left_timeMeasure t
    have hm : Measurable fun r ↦ k r * f (t - r) :=
      hk.mul (hf.measurable.comp (measurable_const.sub measurable_id))
    calc ∫ s in Ioc 0 t, k (t - s) * f s ∂timeMeasure
        = ∫ s in Ioc 0 t, k (t - s) * f (t - (t - s)) ∂timeMeasure :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            simp only [tsub_tsub_cancel_of_le hs.2]
      _ = ∫ r, k r * f (t - r) ∂Measure.map (t - ·) (timeMeasure.restrict (Ioc 0 t)) :=
          (integral_map h.measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [h.map_eq]
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a + 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hcut : ContinuousAt (fun t ↦ ∫ r in Ioc 0 (a + 1),
      (Iic t).indicator (fun r ↦ k r * f (t - r)) r ∂timeMeasure) a := by
    refine continuousAt_of_dominated (bound := fun r ↦ ‖k r‖ * C)
      (Eventually.of_forall fun t ↦ ((hk.mul (hf.measurable.comp
        (measurable_const.sub measurable_id))).indicator measurableSet_Iic).aestronglyMeasurable)
      ?_ ((hki (a + 1)).norm.mul_const C) ?_
    · filter_upwards [Iio_mem_nhds (lt_add_one a)] with t ht
      refine ae_of_all _ fun r ↦ (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ ⟨zero_le, tsub_le_self.trans (le_of_lt ht)⟩)
        (norm_nonneg _)
    · have hne : ∀ᵐ r ∂timeMeasure.restrict (Ioc 0 (a + 1)), r ≠ a := by
        refine ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ?_ :
          ∀ᵐ r ∂timeMeasure, r ∉ ({a} : Set ℝ≥0))
        rw [timeMeasure, measurableEmbedding_nnrealCoe.comap_apply, image_singleton,
          Real.volume_singleton]
      filter_upwards [hne] with r hr
      rcases lt_or_gt_of_ne hr with h | h
      · refine ((continuous_const.mul (hf.comp
          (continuous_id.sub continuous_const))).continuousAt (x := a)).congr
          (f := fun t ↦ k r * f (t - r)) ?_
        filter_upwards [Ioi_mem_nhds h] with t ht
        exact (indicator_of_mem (s := Iic t) (le_of_lt ht) fun r ↦ k r * f (t - r)).symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds h] with t ht
        exact (indicator_of_notMem (s := Iic t) (not_le.2 ht) fun r ↦ k r * f (t - r)).symm
  refine hcut.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one a)] with t ht
  rw [hrev, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    min_eq_right (le_of_lt (mem_Iio.1 ht))]

/-- The distance of two integrals of a Lipschitz rate, in the weighted norm: if
`|x s - y s| ≤ D e^{β s}` up to `t`, and `β` makes the kernel small, the integrals are within
`D e^{β t} / 2`. -/
theorem abs_integral_sub_le_half (hk : Measurable k)
    (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure) (hg : Continuous (Function.uncurry g))
    (hK : 0 ≤ K) (hL : ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) (hx : Continuous x)
    (hy : Continuous y)
    (hβ : ∀ t ≤ R, ENNReal.ofReal K
        * ∫⁻ s in Ioc 0 t, ‖k (t - s)‖ₑ * ENNReal.ofReal (Real.exp (β * s)) ∂timeMeasure
      ≤ 2⁻¹ * ENNReal.ofReal (Real.exp (β * t)))
    {t : ℝ≥0} (ht : t ≤ R) {D : ℝ} (hD : 0 ≤ D) (h : ∀ s ≤ t, |x s - y s| ≤ D * Real.exp (β * s)) :
    |∫ s in Ioc 0 t, k (t - s) * g s (x s) ∂timeMeasure
        - ∫ s in Ioc 0 t, k (t - s) * g s (y s) ∂timeMeasure| ≤ D / 2 * Real.exp (β * t) := by
  have hgx : Continuous fun s ↦ g s (x s) := hg.comp (continuous_id.prodMk hx)
  have hgy : Continuous fun s ↦ g s (y s) := hg.comp (continuous_id.prodMk hy)
  rw [← integral_sub (integrableOn_kernel_mul hki hgx t) (integrableOn_kernel_mul hki hgy t)]
  have hm : Measurable fun s ↦ ‖k (t - s)‖ₑ * ENNReal.ofReal (Real.exp (β * s)) :=
    ((hk.comp (measurable_const.sub measurable_id)).eNorm).mul (by fun_prop)
  have key : ‖∫ s in Ioc 0 t, (k (t - s) * g s (x s) - k (t - s) * g s (y s)) ∂timeMeasure‖ₑ
      ≤ ENNReal.ofReal (D / 2 * Real.exp (β * t)) := by
    calc _ ≤ ∫⁻ s in Ioc 0 t, ‖k (t - s) * g s (x s) - k (t - s) * g s (y s)‖ₑ ∂timeMeasure :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal K * ENNReal.ofReal D
            * (‖k (t - s)‖ₑ * ENNReal.ofReal (Real.exp (β * s))) ∂timeMeasure := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          have h1 : ‖g s (x s) - g s (y s)‖ₑ
              ≤ ENNReal.ofReal K * ENNReal.ofReal D * ENNReal.ofReal (Real.exp (β * s)) := by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK,
              ← ENNReal.ofReal_mul (mul_nonneg hK hD)]
            refine ENNReal.ofReal_le_ofReal ((hL s (hs.2.trans ht) _ _).trans ?_)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (h s hs.2) hK
          rw [← mul_sub, eNorm_mul]
          exact (mul_le_mul' le_rfl h1).trans_eq (by ring)
      _ = ENNReal.ofReal D * (ENNReal.ofReal K
            * ∫⁻ s in Ioc 0 t, ‖k (t - s)‖ₑ * ENNReal.ofReal (Real.exp (β * s)) ∂timeMeasure) := by
          rw [lintegral_const_mul _ hm]
          ring
      _ ≤ ENNReal.ofReal D * (2⁻¹ * ENNReal.ofReal (Real.exp (β * t))) :=
          mul_le_mul' le_rfl (hβ t ht)
      _ = _ := by
          rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hD]
          congr 1
          ring
  rw [Real.eNorm_eq_ofReal_abs] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-! ### The equation -/

/-- The weight for one horizon and one Lipschitz constant. -/
private theorem exists_weight (hk : Measurable k)
    (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure) (R : ℝ≥0) (K : ℝ) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ t ≤ R, ENNReal.ofReal K
        * ∫⁻ s in Ioc 0 t, ‖k (t - s)‖ₑ * ENNReal.ofReal (Real.exp (β * s)) ∂timeMeasure
      ≤ 2⁻¹ * ENNReal.ofReal (Real.exp (β * t)) :=
  exists_forall_mul_lintegral_exp_le (w := fun r ↦ ‖k r‖ₑ) hk.eNorm (fun _ ↦ eNorm_ne_top)
    (hki R).2.ne ENNReal.ofReal_ne_top

/-- Two continuous solutions of the equation on `[0, R]` agree there. -/
theorem eq_of_volterra (hk : Measurable k) (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure)
    (hg : Continuous (Function.uncurry g)) (hK : 0 ≤ K)
    (hL : ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) (hx : Continuous x) (hy : Continuous y)
    (h1 : ∀ t ≤ R, x t = p t + ∫ s in Ioc 0 t, k (t - s) * g s (x s) ∂timeMeasure)
    (h2 : ∀ t ≤ R, y t = p t + ∫ s in Ioc 0 t, k (t - s) * g s (y s) ∂timeMeasure) :
    ∀ t ≤ R, x t = y t := by
  obtain ⟨β, -, hβ⟩ := exists_weight hk hki R K
  have hc : Continuous fun s : ℝ≥0 ↦ |x s - y s| * Real.exp (-(β * s)) := by fun_prop
  obtain ⟨a, ha, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_isMaxOn
    ⟨0, le_rfl, zero_le⟩ hc.continuousOn
  set D := |x a - y a| * Real.exp (-(β * a)) with hD
  have hD0 : 0 ≤ D := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hb (s : ℝ≥0) (hs : s ≤ R) : |x s - y s| ≤ D * Real.exp (β * s) := by
    have h : |x s - y s| * Real.exp (-(β * s)) ≤ D := hmax ⟨zero_le, hs⟩
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  have h := abs_integral_sub_le_half hk hki hg hK hL hx hy hβ ha.2 hD0
    fun s hs ↦ hb s (hs.trans ha.2)
  rw [← add_sub_add_left_eq_sub _ _ (p a), ← h1 a ha.2, ← h2 a ha.2] at h
  have hD2 : D ≤ D / 2 := by
    have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(β * a))).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
  have hDz : D = 0 := by linarith
  intro t ht
  have h4 := hb t ht
  rw [hDz, zero_mul] at h4
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h4)

/-- The Picard iterates of `x_t = p_t + ∫₀ᵗ k(t - s) g(s, x_s) ds`, from the start `p`. -/
def picardIter (k p : ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ → ℝ) : ℕ → ℝ≥0 → ℝ
  | 0 => p
  | n + 1 => fun t ↦ p t + ∫ s in Ioc 0 t, k (t - s) * g s (picardIter k p g n s) ∂timeMeasure

theorem continuous_picardIter (hk : Measurable k)
    (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure) (hp : Continuous p)
    (hg : Continuous (Function.uncurry g)) (n : ℕ) : Continuous (picardIter k p g n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    exact hp.add (continuous_kernel_integral hk hki (hg.comp (continuous_id.prodMk ih)))

/-- The equation has a continuous solution on `[0, ∞)`, the limit of the Picard iterates. -/
theorem exists_volterra (hk : Measurable k) (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure)
    (hp : Continuous p) (hg : Continuous (Function.uncurry g))
    (hL : ∀ R : ℝ≥0, ∃ K, 0 ≤ K ∧ ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) :
    ∃ x : ℝ≥0 → ℝ, Continuous x ∧
      (∀ t, x t = p t + ∫ s in Ioc 0 t, k (t - s) * g s (x s) ∂timeMeasure) ∧
      ∀ t, Tendsto (fun n ↦ picardIter k p g n t) atTop (𝓝 (x t)) := by
  have hP := continuous_picardIter hk hki hp hg
  have hrate (R : ℝ≥0) : ∃ C : ℝ, ∀ t ≤ R, ∀ n,
      dist (picardIter k p g n t) (picardIter k p g (n + 1) t) ≤ C / 2 / 2 ^ n := by
    obtain ⟨K, hK, hKL⟩ := hL R
    obtain ⟨β, hβ0, hβ⟩ := exists_weight hk hki R K
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn
      ((hP 1).sub (hP 0)).continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
    have hb (n : ℕ) : ∀ t ≤ R,
        |picardIter k p g (n + 1) t - picardIter k p g n t| ≤ M / 2 ^ n * Real.exp (β * t) := by
      induction n with
      | zero =>
        intro t ht
        rw [pow_zero, div_one]
        exact (hM t ⟨zero_le, ht⟩).trans
          (le_mul_of_one_le_right hM0 (Real.one_le_exp (mul_nonneg hβ0 t.2)))
      | succ n ih =>
        intro t ht
        have h := abs_integral_sub_le_half hk hki hg hK hKL (hP (n + 1)) (hP n) hβ ht
          (D := M / 2 ^ n) (by positivity) fun s hs ↦ ih s (hs.trans ht)
        rw [← add_sub_add_left_eq_sub _ _ (p t)] at h
        exact h.trans_eq (by rw [pow_succ]; ring)
    refine ⟨2 * M * Real.exp (β * R), fun t ht n ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    calc _ ≤ M / 2 ^ n * Real.exp (β * t) := hb n t ht
      _ ≤ M / 2 ^ n * Real.exp (β * R) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hβ0)) (by positivity)
      _ = _ := by ring
  set x : ℝ≥0 → ℝ := fun t ↦ limUnder atTop fun n ↦ picardIter k p g n t with hx
  have hlim (t : ℝ≥0) : Tendsto (fun n ↦ picardIter k p g n t) atTop (𝓝 (x t)) := by
    obtain ⟨C, hC⟩ := hrate t
    exact (cauchySeq_of_le_geometric_two (hC t le_rfl)).tendsto_limUnder
  have h0 (C : ℝ) : Tendsto (fun n : ℕ ↦ C / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hxc : Continuous x := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨C, hC⟩ := hrate (t + 1)
    have hu : TendstoUniformlyOn (fun n t ↦ picardIter k p g n t) x atTop (Iic (t + 1)) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
      filter_upwards [(h0 C).eventually_lt_const hε] with n hn s hs
      rw [dist_comm]
      exact (dist_le_of_le_geometric_two_of_tendsto (hC s hs) (hlim s) n).trans_lt hn
    exact (hu.continuousOn (Eventually.of_forall fun n ↦ (hP n).continuousOn).frequently
      ).continuousAt (Iic_mem_nhds (lt_add_one t))
  refine ⟨x, hxc, fun t ↦ ?_, hlim⟩
  obtain ⟨K, hK, hKL⟩ := hL t
  obtain ⟨β, hβ0, hβ⟩ := exists_weight hk hki t K
  obtain ⟨C, hC⟩ := hrate t
  have hC0 : 0 ≤ C := by
    have h := dist_nonneg.trans (hC t le_rfl 0)
    rw [pow_zero, div_one] at h
    linarith
  have hI : Tendsto (fun n ↦ ∫ s in Ioc 0 t, k (t - s) * g s (picardIter k p g n s) ∂timeMeasure)
      atTop (𝓝 (∫ s in Ioc 0 t, k (t - s) * g s (x s) ∂timeMeasure)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (h0 (C / 2 * Real.exp (β * t))))
    have h := abs_integral_sub_le_half hk hki hg hK hKL (hP n) hxc hβ le_rfl
      (D := C / 2 ^ n) (by positivity) fun s hs ↦ by
        rw [← Real.dist_eq]
        refine (dist_le_of_le_geometric_two_of_tendsto (hC s hs) (hlim s) n).trans ?_
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (mul_nonneg hβ0 s.2))
    rw [Real.dist_eq]
    exact h.trans_eq (by ring)
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim t)) (hI.const_add (p t))

/-- **The Picard iterates of an equation with adapted data are adapted.** The rate `g ω` may depend
on the random path. At each time `s` it is measurable in the state and in what is known at `s`. -/
theorem stronglyAdapted_picardIter {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {p : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ≥0 → ℝ → ℝ} (hk : Measurable k)
    (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure) (hp : StronglyAdapted ℱ p)
    (hpc : ∀ ω, Continuous (p · ω)) (hgc : ∀ ω, Continuous (Function.uncurry (g ω)))
    (hg : ∀ s, Measurable[(ℱ s).prod inferInstance] fun z : Ω × ℝ ↦ g z.1 s z.2) (n : ℕ) :
    StronglyAdapted ℱ fun t ω ↦ picardIter k (p · ω) (g ω) n t := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have hc (ω : Ω) := continuous_picardIter hk hki (hpc ω) (hgc ω) n
    have hG (s : ℝ≥0) :
        StronglyMeasurable[ℱ s] fun ω ↦ g ω s (picardIter k (p · ω) (g ω) n s) := by
      let : MeasurableSpace Ω := ℱ s
      exact ((hg s).comp (measurable_id.prodMk (ih s).measurable)).stronglyMeasurable
    intro t
    refine (hp t).add ?_
    have h : (fun ω ↦ ∫ s in Ioc 0 t, k (t - s) * g ω s (picardIter k (p · ω) (g ω) n s)
          ∂timeMeasure)
        = fun ω ↦ ∫ s in Ioc 0 t, k (t - s)
          * g ω (min s t) (picardIter k (p · ω) (g ω) n (min s t)) ∂timeMeasure :=
      funext fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [min_eq_left hs.2]
    rw [h]
    let : MeasurableSpace Ω := ℱ t
    have h1 : StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
        g ω (min s t) (picardIter k (p · ω) (g ω) n (min s t))) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ω ↦ ((hgc ω).comp (continuous_id.prodMk (hc ω))).comp
          (continuous_id.min continuous_const))
        (fun s ↦ (hG (min s t)).mono (ℱ.mono (min_le_right s t)))
    have h2 : StronglyMeasurable fun z : Ω × ℝ≥0 ↦ k (t - z.2)
        * g z.1 (min z.2 t) (picardIter k (p · z.1) (g z.1) n (min z.2 t)) :=
      (hk.comp (measurable_const.sub measurable_snd)).stronglyMeasurable.mul
        (h1.comp_measurable measurable_swap)
    exact h2.integral_prod_right'

/-- **The equation driven by an adapted continuous path has an adapted solution.** The forcing `p`
may be random, for instance a noise added to the equation; the kernel and the rate are
deterministic. The solution is continuous and solves the equation on every path. -/
theorem exists_stronglyAdapted_volterra {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {p : ℝ≥0 → Ω → ℝ} (hk : Measurable k)
    (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure) (hp : StronglyAdapted ℱ p)
    (hpc : ∀ ω, Continuous (p · ω)) (hg : Continuous (Function.uncurry g))
    (hL : ∀ R : ℝ≥0, ∃ K, 0 ≤ K ∧ ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) :
    ∃ x : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ x ∧ (∀ ω, Continuous (x · ω)) ∧
      ∀ t ω, x t ω = p t ω + ∫ s in Ioc 0 t, k (t - s) * g s (x s ω) ∂timeMeasure := by
  choose x h1 h2 h3 using fun ω ↦ exists_volterra hk hki (hpc ω) hg hL
  refine ⟨fun t ω ↦ x ω t, fun t ↦ ?_, h1, fun t ω ↦ h2 ω t⟩
  have hm (s : ℝ≥0) : Measurable[(ℱ s).prod inferInstance] fun z : Ω × ℝ ↦ g s z.2 := by
    let : MeasurableSpace Ω := ℱ s
    exact (hg.comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_snd
  have ha (n : ℕ) := stronglyAdapted_picardIter (g := fun _ : Ω ↦ g) hk hki hp hpc (fun _ ↦ hg)
    hm n t
  let : MeasurableSpace Ω := ℱ t
  exact stronglyMeasurable_of_tendsto atTop ha (tendsto_pi_nhds.2 fun ω ↦ h3 ω t)

end MathFinLib.Volterra
