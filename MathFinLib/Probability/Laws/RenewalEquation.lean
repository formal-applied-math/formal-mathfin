/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.ConvolutionPower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The renewal equation

For a measure `ν` on `[0, ∞)` the renewal equation is `Z t = z t + ∫_{[0,t]} Z (t − y) ν(dy)`,
`t ≥ 0`. A solution that is bounded on bounded intervals is the sum of the convolutions of `z`
with the powers of `ν`, when `ν {0} < 1`. Hence there is at most one such solution.

For a probability law `ν` and a function `W` vanishing on the negatives, the integral of
`W − W ∗ ν` over `[0, t]` is the convolution of `W` with the tail of `ν`. This identity is what
turns a first-step equation for a random walk into a renewal equation, and what bounds and
identifies the solution in the key renewal theorem.

## Main results

* `MathFinLib.integral_sub_integral_comp_sub`: `∫₀ᵗ (W − W ∗ ν) = ∫₀ᵗ W (t − y) ν(y, ∞) dy`.
* `MathFinLib.hasSum_integral_convPow_of_renewal`: the solution is `∑ₙ z ∗ ν^{*n}`.

## References

* [W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II][Feller1971],
  Ch. XI
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010]

## Tags

renewal equation, renewal theory, convolution power, MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {ν : Measure ℝ} {W z Z : ℝ → ℝ} {t : ℝ}

/-- A function that vanishes on the negatives and is bounded on every `(-∞, T]`, composed with
`t − ·`, is bounded on `[0, ∞)`, hence integrable for a finite measure there. -/
lemma integrable_comp_const_sub [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0) (hW : Measurable W)
    (hb : ∀ T, ∃ B, ∀ s ≤ T, |W s| ≤ B) (t : ℝ) : Integrable (fun y ↦ W (t - y)) ν := by
  obtain ⟨B, hB⟩ := hb t
  refine Integrable.of_bound (hW.comp (measurable_const_sub t)).aestronglyMeasurable B ?_
  have h0 : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
  filter_upwards [h0] with y hy using hB _ (by linarith)

/-- **The tail identity.** For a probability law `ν` on `[0, ∞)` and `W` vanishing on the
negatives and bounded on bounded sets, `∫₀ᵗ (W s − ∫ W (s − y) ν(dy)) ds` is
`∫₀ᵗ W (t − y) ν(y, ∞) dy`. -/
theorem integral_sub_integral_comp_sub [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hW : Measurable W) (hW0 : ∀ s < 0, W s = 0) (hb : ∀ T, ∃ B, ∀ s ≤ T, |W s| ≤ B)
    (ht : 0 ≤ t) :
    ∫ s in (0)..t, (W s - ∫ y, W (s - y) ∂ν) = ∫ r in (0)..t, W (t - r) * ν.real (Ioi r) := by
  obtain ⟨B, hB⟩ := hb t
  have h0 : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
  have hint (a b : ℝ) (ha : a ≤ t) (hb' : b ≤ t) : IntervalIntegrable W volume a b := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ B) intervalIntegrable_const
      hW.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs ↦ hB s ?_)
    exact hs.2.trans (max_le ha hb')
  have hprod : Integrable (Function.uncurry fun s y ↦ W (s - y))
      ((volume.restrict (Ioc 0 t)).prod ν) := by
    refine Integrable.of_bound (hW.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      B ?_
    have hm : MeasurableSet {p : ℝ × ℝ | |W (p.1 - p.2)| ≤ B} :=
      measurableSet_le
        (continuous_abs.measurable.comp (hW.comp (measurable_fst.sub measurable_snd)))
        measurable_const
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    filter_upwards [h0] with y hy using hB _ (by linarith [hs.2])
  have hWint : IntervalIntegrable (fun s ↦ ∫ y, W (s - y) ∂ν) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hprod.integral_prod_left
  -- the inner integral, shifted
  have hshift (y : ℝ) (hy : 0 ≤ y) :
      (∫ s in (0)..t, W s) - ∫ s in (0)..t, W (s - y)
        = ∫ r in Ioc 0 t, (Iio y).indicator (fun r ↦ W (t - r)) r := by
    have hneg (a b : ℝ) (ha : a ≤ 0) (hb' : b ≤ 0) : ∫ s in a..b, W s = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with s hs h
      exact hW0 s (lt_of_le_of_ne (h.2.trans (max_le ha hb')) hs)
    have h1 : ∫ s in (0)..t, W (s - y) = ∫ s in (0)..(t - y), W s := by
      rw [intervalIntegral.integral_comp_sub_right, zero_sub,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint (-y) 0 (by linarith) ht) (hint 0 (t - y) ht (by linarith)),
        hneg (-y) 0 (by linarith) le_rfl, zero_add]
    have h2 : ∫ s in (0)..t, W s = ∫ r in (0)..t, W (t - r) := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    have h3 : ∫ s in (0)..(t - y), W s = ∫ r in y..t, W (t - r) := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self]
    have hint' (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) :
        IntervalIntegrable (fun r ↦ W (t - r)) volume a b := by
      simpa using (hint (t - a) (t - b) (by linarith) (by linarith)).comp_sub_left t
    rw [h1, h2, h3, ← intervalIntegral.integral_add_adjacent_intervals (hint' 0 y le_rfl hy)
      (hint' y t hy ht), add_sub_cancel_right, setIntegral_indicator measurableSet_Iio]
    rcases le_total y t with hyt | hty
    · rw [intervalIntegral.integral_of_le hy, integral_Ioc_eq_integral_Ioo]
      congr 2
      ext r
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.le.trans hyt⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    · have htail : ∫ r in t..y, W (t - r) = 0 := by
        rw [intervalIntegral.integral_comp_sub_left, sub_self]
        exact hneg _ _ (by linarith) le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint' 0 t le_rfl ht)
        (hint' t y ht hy), htail, add_zero, intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_set ?_
      have : (Ioc 0 t ∩ Iio y : Set ℝ) =ᵐ[volume] (Ioc 0 t \ {y} : Set ℝ) := by
        refine Filter.Eventually.of_forall fun r ↦ ?_
        exact ⟨fun h : r ∈ Ioc 0 t ∧ r < y ↦ ⟨h.1, h.2.ne⟩,
          fun h : r ∈ Ioc 0 t ∧ r ≠ y ↦ ⟨h.1, lt_of_le_of_ne (h.1.2.trans hty) h.2⟩⟩
      exact (this.trans (sdiff_null_ae_eq_self (measure_singleton y))).symm
  have hswap : ∫ s in (0)..t, ∫ y, W (s - y) ∂ν = ∫ y, (∫ s in (0)..t, W (s - y)) ∂ν := by
    simp only [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hprod
  have hprod' : Integrable (Function.uncurry fun y r ↦
      (Iio y).indicator (fun r ↦ W (t - r)) r) (ν.prod (volume.restrict (Ioc 0 t))) := by
    have hm : Measurable (Function.uncurry fun y r : ℝ ↦
        (Iio y).indicator (fun r ↦ W (t - r)) r) := by
      have : (Function.uncurry fun y r : ℝ ↦ (Iio y).indicator (fun r ↦ W (t - r)) r)
          = {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ W (t - p.2) := rfl
      rw [this]
      exact (hW.comp (measurable_snd.const_sub t)).indicator
        (measurableSet_lt measurable_snd measurable_fst)
    refine Integrable.of_bound hm.aestronglyMeasurable B ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).2
      (ae_of_all _ fun y ↦ ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (norm_indicator_le_norm_self (fun r ↦ W (t - r)) r).trans
      (hB (t - r) (by linarith [hr.1]))
  rw [intervalIntegral.integral_sub (hint 0 t ht le_rfl) hWint, hswap]
  have hI : Integrable (fun y ↦ ∫ s in (0)..t, W (s - y)) ν := by
    simp only [intervalIntegral.integral_of_le ht]
    exact hprod.integral_prod_right
  calc (∫ s in (0)..t, W s) - ∫ y, (∫ s in (0)..t, W (s - y)) ∂ν
      = ∫ y, ((∫ s in (0)..t, W s) - ∫ s in (0)..t, W (s - y)) ∂ν := by
        rw [integral_sub (integrable_const _) hI, integral_const, probReal_univ, one_smul]
    _ = ∫ y, (∫ r in Ioc 0 t, (Iio y).indicator (fun r ↦ W (t - r)) r) ∂ν :=
        integral_congr_ae (h0.mono hshift)
    _ = ∫ r in Ioc 0 t, (∫ y, (Iio y).indicator (fun r ↦ W (t - r)) r ∂ν) :=
        integral_integral_swap hprod'
    _ = ∫ r in (0)..t, W (t - r) * ν.real (Ioi r) := by
        rw [intervalIntegral.integral_of_le ht]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        have : (fun y ↦ (Iio y).indicator (fun r ↦ W (t - r)) r)
            = (Ioi r).indicator fun _ ↦ W (t - r) := rfl
        simp only [this, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]

/-- A measure on `[0, ∞)` without all its mass at `0` has a Laplace transform below one. -/
lemma exists_lintegral_exp_neg_lt_one [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0) (h0 : ν {0} < 1) :
    ∃ s, 0 ≤ s ∧ ∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂ν < 1 := by
  have hae : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (-(n : ℝ) * y)) ∂ν) atTop
      (𝓝 (∫⁻ y, ({0} : Set ℝ).indicator 1 y ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence 1 (fun n ↦ by fun_prop)
      (fun n ↦ hae.mono fun y hy ↦ ?_) (by simp) (hae.mono fun y hy ↦ ?_)
    · refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 n.cast_nonneg) hy
    · rcases hy.eq_or_lt with rfl | hy
      · simp
      · rw [indicator_of_notMem (show y ∉ ({0} : Set ℝ) from hy.ne'), ← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
        exact Tendsto.atBot_mul_const hy
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  rw [lintegral_indicator_one (measurableSet_singleton _)] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const h0).exists
  exact ⟨n, n.cast_nonneg, hn⟩

/-- The renewal series, for functions vanishing on the negatives. -/
private lemma hasSum_convPow_aux [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0) (h0 : ν {0} < 1)
    (hZ : Measurable Z) (hz : Measurable z) (hZ0 : ∀ s < 0, Z s = 0)
    (hb : ∀ T, ∃ B, ∀ s ≤ T, |Z s| ≤ B) (heq : ∀ s, Z s = z s + ∫ y, Z (s - y) ∂ν) (t : ℝ) :
    HasSum (fun n ↦ ∫ y, z (t - y) ∂(convPow ν n)) (Z t) := by
  obtain ⟨s, hs, hL⟩ := exists_lintegral_exp_neg_lt_one hν h0
  set L := ∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂ν with hLdef
  obtain ⟨B, hB⟩ := hb t
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t le_rfl)
  have hsupp (n : ℕ) : convPow ν n (Iio 0) = 0 := convPow_Iio_zero hν n
  have hae (n : ℕ) : ∀ᵐ y ∂(convPow ν n), 0 ≤ y := by
    rw [ae_iff]; simpa only [not_le, Iio_def] using hsupp n
  -- the mass of the `n`-th power below a level decays geometrically
  have hmass (n : ℕ) (a : ℝ) : (convPow ν n).real (Iic a) ≤ Real.exp (s * a) * L.toReal ^ n := by
    have h : ENNReal.ofReal (Real.exp (-s * a)) * convPow ν n (Iic a) ≤ L ^ n := by
      rw [hLdef, ← lintegral_exp_neg_convPow, ← setLIntegral_const]
      refine (setLIntegral_mono (by fun_prop) fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hy (neg_nonpos.2 hs)))
    have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top (hL.trans ENNReal.one_lt_top).ne) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_pow,
      neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h'
    exact h'
  have hr : L.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (hL.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hL
  have hgeo : Summable fun n ↦ B * (Real.exp (s * t) * L.toReal ^ n) :=
    ((summable_geometric_of_lt_one ENNReal.toReal_nonneg hr).mul_left _).mul_left _
  -- the remainder after `n` iterations
  have hrem (n : ℕ) : ‖∫ y, Z (t - y) ∂(convPow ν n)‖ ≤ B * (Real.exp (s * t) * L.toReal ^ n) := by
    have hZt : ∫ y, Z (t - y) ∂(convPow ν n) = ∫ y in Iic t, Z (t - y) ∂(convPow ν n) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        hZ0 _ (by simp only [mem_Iic, not_le] at hy; linarith)).symm
    rw [hZt]
    refine (norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _) ?_).trans
      (mul_le_mul_of_nonneg_left (hmass n t) hB0)
    filter_upwards [hae n] with y hy _ using hB _ (by linarith)
  have hzeq (u : ℝ) : z u = Z u - ∫ y, Z (u - y) ∂ν := by rw [heq u]; ring
  have hzb : ∀ T, ∃ C, ∀ u ≤ T, |z u| ≤ C := fun T ↦ by
    obtain ⟨C, hC⟩ := hb T
    refine ⟨C + C * ν.real univ, fun u hu ↦ ?_⟩
    have hν0 : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
    rw [hzeq u]
    refine (abs_sub _ _).trans (add_le_add (hC u hu) ?_)
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hν0] with y hy using hC _ (by linarith)
  -- one step of the iteration
  have hstep (n : ℕ) : ∫ y, Z (t - y) ∂(convPow ν n)
      = (∫ y, z (t - y) ∂(convPow ν n)) + ∫ y, Z (t - y) ∂(convPow ν (n + 1)) := by
    have hZi := integrable_comp_const_sub (hsupp (n + 1)) hZ hb t
    have hzi := integrable_comp_const_sub (hsupp n) hz hzb t
    rw [convPow] at hZi ⊢
    have hi : Integrable ((fun y ↦ Z (t - y)) ∘ fun p : ℝ × ℝ ↦ p.1 + p.2)
        ((convPow ν n).prod ν) :=
      (integrable_map_measure (hZ.comp (measurable_const_sub t)).aestronglyMeasurable
        (by fun_prop)).1 hZi
    have hinner : Integrable (fun x ↦ ∫ y, Z (t - x - y) ∂ν) (convPow ν n) := by
      simpa only [Function.comp_apply, ← sub_sub] using hi.integral_prod_left
    rw [integral_conv hZi, ← integral_add hzi]
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [← sub_sub]
      exact heq _
    · simpa only [← sub_sub] using hinner
  have hit (n : ℕ) : Z t = (∑ k ∈ Finset.range n, ∫ y, z (t - y) ∂(convPow ν k))
      + ∫ y, Z (t - y) ∂(convPow ν n) := by
    induction n with
    | zero => simp [convPow]
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, ← hstep, ← ih]
  have hsum : Summable fun n ↦ ∫ y, z (t - y) ∂(convPow ν n) := by
    refine Summable.of_norm_bounded (hgeo.add ((summable_nat_add_iff 1).2 hgeo)) fun n ↦ ?_
    rw [show (∫ y, z (t - y) ∂(convPow ν n))
      = (∫ y, Z (t - y) ∂(convPow ν n)) - ∫ y, Z (t - y) ∂(convPow ν (n + 1)) by
        rw [hstep n]; ring]
    exact (norm_sub_le _ _).trans (add_le_add (hrem n) (hrem (n + 1)))
  refine hsum.hasSum_iff_tendsto_nat.2 ?_
  have h0' : Tendsto (fun n ↦ ∫ y, Z (t - y) ∂(convPow ν n)) atTop (𝓝 0) :=
    squeeze_zero_norm hrem hgeo.tendsto_atTop_zero
  have := h0'.const_sub (Z t)
  rw [sub_zero] at this
  exact this.congr fun n ↦ sub_eq_of_eq_add (hit n)

/-- The integral over `[0, t]` sees a function through its extension by zero to the negatives. -/
lemma setIntegral_Icc_comp_const_sub (hν : ν (Iio 0) = 0) (t : ℝ) (Z : ℝ → ℝ) :
    ∫ y in Icc 0 t, Z (t - y) ∂ν = ∫ y, (Ici 0).indicator Z (t - y) ∂ν := by
  have h0 : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (h0.mono fun y hy ↦ ?_)
  dsimp only
  by_cases h : y ≤ t
  · rw [indicator_of_mem (show y ∈ Icc 0 t from ⟨hy, h⟩),
      indicator_of_mem (show t - y ∈ Ici 0 from sub_nonneg.2 h)]
  · rw [indicator_of_notMem (fun h' : y ∈ Icc 0 t ↦ h h'.2),
      indicator_of_notMem (fun h' : t - y ∈ Ici 0 ↦ h (sub_nonneg.1 h'))]

/-- **The solution of the renewal equation is the renewal series.** Let `ν` be a finite measure on
`[0, ∞)` with `ν {0} < 1`, and let `Z` be bounded on every `[0, T]` and solve
`Z t = z t + ∫_{[0,t]} Z (t − y) ν(dy)` for `t ≥ 0`. Then
`Z t = ∑ₙ ∫_{[0,t]} z (t − y) ν^{*n}(dy)`. In particular the equation has at most one such
solution. -/
theorem hasSum_integral_convPow_of_renewal [IsFiniteMeasure ν] (hν : ν (Iio 0) = 0)
    (h0 : ν {0} < 1) (hZ : Measurable Z) (hz : Measurable z)
    (hb : ∀ T, ∃ B, ∀ s ∈ Icc 0 T, |Z s| ≤ B)
    (heq : ∀ s, 0 ≤ s → Z s = z s + ∫ y in Icc 0 s, Z (s - y) ∂ν) (ht : 0 ≤ t) :
    HasSum (fun n ↦ ∫ y in Icc 0 t, z (t - y) ∂(convPow ν n)) (Z t) := by
  have h := hasSum_convPow_aux (Z := (Ici 0).indicator Z) (z := (Ici 0).indicator z) hν h0
    (hZ.indicator measurableSet_Ici) (hz.indicator measurableSet_Ici)
    (fun s hs ↦ indicator_of_notMem (notMem_Ici.2 hs) _) (fun T ↦ ?_) (fun s ↦ ?_) t
  · simpa only [← setIntegral_Icc_comp_const_sub (convPow_Iio_zero hν _),
      indicator_of_mem (mem_Ici.2 ht)] using h
  · obtain ⟨B, hB⟩ := hb T
    refine ⟨max B 0, fun s hs ↦ ?_⟩
    by_cases h : 0 ≤ s
    · rw [indicator_of_mem (mem_Ici.2 h)]; exact (hB s ⟨h, hs⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem (notMem_Ici.2 (not_le.1 h)), abs_zero]; exact le_max_right _ _
  · rcases lt_or_ge s 0 with hs | hs
    · have h0' : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
      rw [indicator_of_notMem (notMem_Ici.2 hs), indicator_of_notMem (notMem_Ici.2 hs),
        integral_eq_zero_of_ae, add_zero]
      exact h0'.mono fun y hy ↦ indicator_of_notMem (notMem_Ici.2 (by linarith)) _
    · rw [indicator_of_mem (mem_Ici.2 hs), indicator_of_mem (mem_Ici.2 hs),
        ← setIntegral_Icc_comp_const_sub hν]
      exact heq s hs

end MathFinLib
