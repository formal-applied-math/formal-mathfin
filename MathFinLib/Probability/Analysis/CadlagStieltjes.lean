/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.Cadlag

/-!
# Jumps of a nondecreasing path and integrals of càdlàg paths against it

A nondecreasing `g : ℝ≥0 → ℝ` has a Stieltjes measure whose atom at `u` is `g (u+) − g (u−)`,
and it may jump on either side of `u`. These are the facts about that measure, about unit steps and
about the bounds of a càdlàg path that an integral with a separate price for each side of a jump
needs.

## Main results

* `MathFinLib.measure_stieltjesFunction_Ioo`, `MathFinLib.measure_stieltjesFunction_singleton`:
  the measure of an open interval and of a point through the one-sided limits of `g`.
* `MathFinLib.setIntegral_stieltjes_of_unit_jump`: with one jump of size one and no other mass,
  integrating is evaluating.
* `MathFinLib.leftLim_indicator_unitStep`, `MathFinLib.rightLim_indicator_unitStep`,
  `MathFinLib.monotone_indicator_one_of_isUpperSet`: unit steps.
* `MathFinLib.exists_abs_le_of_isCadlag`: a càdlàg path and its left limits are bounded up to a
  time.
* `MathFinLib.integrableOn_leftLim_of_isCadlag`, `MathFinLib.summable_rightJump`,
  `MathFinLib.summable_rightJump_mul`: the integral of the left limits and the series over the
  right jumps converge.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  §I.3 (processes of finite variation).

## Tags

Stieltjes measure, jumps, càdlàg, left limit, right limit, finite variation, MSC 26A45, MSC 26A42
-/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped NNReal Topology

namespace MathFinLib

/-- The Stieltjes measure of an open interval. -/
theorem measure_stieltjesFunction_Ioo {g : ℝ≥0 → ℝ} (hg : Monotone g) (s t : ℝ≥0)
    [(𝓝[<] t).NeBot] :
    hg.stieltjesFunction.measure (Ioo s t)
      = ENNReal.ofReal (leftLim g t - rightLim g s) := by
  rw [StieltjesFunction.measure_Ioo, show ⇑hg.stieltjesFunction = rightLim g from
    funext fun x ↦ hg.stieltjesFunction_eq x, leftLim_rightLim (hg.tendsto_leftLim t)]

/-- **The atom of the Stieltjes measure at a point** is the whole jump there, from both sides. -/
theorem measure_stieltjesFunction_singleton {g : ℝ≥0 → ℝ} (hg : Monotone g) (u : ℝ≥0)
    [(𝓝[<] u).NeBot] :
    hg.stieltjesFunction.measure {u} = ENNReal.ofReal (rightLim g u - leftLim g u) := by
  rw [StieltjesFunction.measure_singleton, show ⇑hg.stieltjesFunction = rightLim g from
    funext fun x ↦ hg.stieltjesFunction_eq x, leftLim_rightLim (hg.tendsto_leftLim u)]

/-- If `g` jumps by one at `τ` and its measure has no other mass on `(s, t)`, then the integral over
`(s, t)` is the value at `τ`. -/
theorem setIntegral_stieltjes_of_unit_jump {g : ℝ≥0 → ℝ} (hg : Monotone g) {s τ t : ℝ≥0}
    (hτ : τ ∈ Ioo s t) (hjump : rightLim g τ - leftLim g τ = 1)
    (htot : leftLim g t - rightLim g s = 1) (f : ℝ≥0 → ℝ) :
    ∫ u in Ioo s t, f u ∂hg.stieltjesFunction.measure = f τ := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hτ.1⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨τ, hτ.2⟩
  have hsing : hg.stieltjesFunction.measure {τ} = 1 := by
    rw [measure_stieltjesFunction_singleton hg, hjump, ENNReal.ofReal_one]
  have hnull : hg.stieltjesFunction.measure (Ioo s t \ {τ}) = 0 := by
    rw [measure_sdiff (singleton_subset_iff.2 hτ) (measurableSet_singleton τ).nullMeasurableSet
      (by rw [hsing]; exact ENNReal.one_ne_top), measure_stieltjesFunction_Ioo hg, htot, hsing,
      ENNReal.ofReal_one, tsub_self]
  have hae : (Ioo s t : Set ℝ≥0) =ᵐ[hg.stieltjesFunction.measure] ({τ} : Set ℝ≥0) :=
    (ae_eq_set.2 ⟨hnull, by rw [sdiff_eq_empty.2 (singleton_subset_iff.2 hτ), measure_empty]⟩)
  rw [setIntegral_congr_set hae, integral_singleton, measureReal_def, hsing, ENNReal.toReal_one,
    one_smul]

/-- The left limits of a unit step at `τ`, whatever its value at `τ`. -/
theorem leftLim_indicator_unitStep {A : Set ℝ≥0} {τ : ℝ≥0} (h₁ : Ioi τ ⊆ A) (h₂ : A ⊆ Ici τ)
    {u : ℝ≥0} (hu : 0 < u) :
    leftLim (A.indicator (1 : ℝ≥0 → ℝ)) u = if τ < u then 1 else 0 := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  split_ifs with hτ
  · filter_upwards [Ioo_mem_nhdsLT hτ] with x hx
    simp [h₁ hx.1]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : x ∉ A := fun h ↦ (lt_of_lt_of_le hx (not_lt.1 hτ)).not_ge (h₂ h)
    simp [this]

/-- The right limits of a unit step at `τ`, whatever its value at `τ`. -/
theorem rightLim_indicator_unitStep {A : Set ℝ≥0} {τ : ℝ≥0} (h₁ : Ioi τ ⊆ A) (h₂ : A ⊆ Ici τ)
    (u : ℝ≥0) : rightLim (A.indicator (1 : ℝ≥0 → ℝ)) u = if τ ≤ u then 1 else 0 := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  split_ifs with hτ
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp [h₁ (show x ∈ Ioi τ from hτ.trans_lt hx)]
  · filter_upwards [Ioo_mem_nhdsGT (not_le.1 hτ)] with x hx
    have : x ∉ A := fun h ↦ hx.2.not_ge (h₂ h)
    simp [this]

/-- The indicator of a set closed upwards is a nondecreasing path. -/
theorem monotone_indicator_one_of_isUpperSet {A : Set ℝ≥0} (hA : IsUpperSet A) :
    Monotone (A.indicator (1 : ℝ≥0 → ℝ)) := fun a b hab ↦ by
  classical
  by_cases ha : a ∈ A
  · simp [ha, hA hab ha]
  · rw [indicator_of_notMem ha]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) b

/-- **A càdlàg path and its left limits are bounded** up to any time. -/
theorem exists_abs_le_of_isCadlag {X : ℝ≥0 → ℝ} (hX : IsCadlag X) (t : ℝ≥0) :
    ∃ C, ∀ u ≤ t, |X u| ≤ C ∧ |leftLim X u| ≤ C := by
  have hbdd : ∃ C, ∀ u ∈ Icc 0 t, |X u| ≤ C := by
    refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).induction_on
      (p := fun s ↦ ∃ C, ∀ u ∈ s, |X u| ≤ C) ⟨0, by simp⟩
      (fun a b hab ⟨C, hC⟩ ↦ ⟨C, fun u hu ↦ hC u (hab hu)⟩)
      (fun a b ⟨C, hC⟩ ⟨C', hC'⟩ ↦ ⟨max C C', fun u hu ↦ hu.elim
        (fun h ↦ (hC u h).trans (le_max_left _ _))
        fun h ↦ (hC' u h).trans (le_max_right _ _)⟩) fun x _ ↦ ?_
    obtain ⟨l, hl⟩ := hX.tendsto_nhdsLT x
    have hleft : ∀ᶠ u in 𝓝[<] x, |X u| ≤ |l| + 1 :=
      (hl.abs.eventually_lt_const (lt_add_one _)).mono fun _ ↦ le_of_lt
    have hright : ∀ᶠ u in 𝓝[≥] x, |X u| ≤ |X x| + 1 :=
      ((continuousWithinAt_Ioi_iff_Ici.1 (hX.isRightContinuous x)).tendsto.abs.eventually_lt_const
        (lt_add_one _)).mono
        fun _ ↦ le_of_lt
    have h : ∀ᶠ u in 𝓝 x, |X u| ≤ max (|l| + 1) (|X x| + 1) := by
      rw [← nhdsLT_sup_nhdsGE x, eventually_sup]
      exact ⟨hleft.mono fun _ h ↦ h.trans (le_max_left _ _),
        hright.mono fun _ h ↦ h.trans (le_max_right _ _)⟩
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, _, fun u hu ↦ hu⟩
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, fun u hu ↦ ⟨hC u ⟨zero_le, hu⟩, ?_⟩⟩
  rcases (𝓝[<] u).eq_or_neBot with h | h
  · rw [leftLim_eq_of_eq_bot _ h]
    exact hC u ⟨zero_le, hu⟩
  obtain ⟨l, hl⟩ := hX.tendsto_nhdsLT u
  rw [leftLim_eq_of_tendsto hl]
  refine le_of_tendsto hl.abs ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hC x ⟨zero_le, (le_of_lt hx).trans hu⟩

/-- The left limits of a càdlàg path are integrable against a Stieltjes measure on an interval. -/
theorem integrableOn_leftLim_of_isCadlag {X g : ℝ≥0 → ℝ} (hX : IsCadlag X) (hg : Monotone g)
    (s t : ℝ≥0) : IntegrableOn (leftLim X) (Ioo s t) hg.stieltjesFunction.measure := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_isCadlag hX t
  have hmeas : Measurable (leftLim X) := by
    have hXm : Measurable X := hX.isRightContinuous.measurable
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) u ↦ X (u - ((n : ℝ≥0) + 1)⁻¹))
      (fun n ↦ hXm.comp (measurable_id.sub_const _)) (tendsto_pi_nhds.2 fun u ↦ ?_)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
    rcases eq_zero_or_pos u with rfl | hu
    · have h0 : leftLim X 0 = X 0 := leftLim_eq_of_eq_bot _ (by
        rw [show (0 : ℝ≥0) = ⊥ from rfl, Iio_bot, nhdsWithin_empty])
      simp [h0]
    refine (hX.tendsto_nhdsLT_leftLim u).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using (tendsto_const_nhds (x := u)).sub hinv
    · exact Eventually.of_forall fun n ↦ tsub_lt_self hu (by positivity)
  refine IntegrableOn.of_bound ?_ hmeas.aestronglyMeasurable C ?_
  · rw [StieltjesFunction.measure_Ioo]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (hC u hu.2.le).2

/-- The right jumps of a nondecreasing path on an interval are summable. -/
theorem summable_rightJump {g : ℝ≥0 → ℝ} (hg : Monotone g) (s t : ℝ≥0) :
    Summable fun u : Ioo s t ↦ rightLim g u - g u := by
  have hjump (u : ℝ≥0) : 0 ≤ rightLim g u - g u := sub_nonneg.2 (hg.le_rightLim le_rfl)
  refine summable_of_sum_le (c := (hg.stieltjesFunction.measure (Ioo s t)).toReal)
    (fun u ↦ hjump u) fun F ↦ ?_
  have hfin : hg.stieltjesFunction.measure (Ioo s t) ≠ ⊤ := by
    rw [StieltjesFunction.measure_Ioo]
    exact ENNReal.ofReal_ne_top
  have hsub : ((F.map (Embedding.subtype _) : Finset ℝ≥0) : Set ℝ≥0) ⊆ Ioo s t := fun u hu ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hu
    exact v.2
  refine le_trans ?_ (ENNReal.toReal_mono hfin (measure_mono hsub))
  rw [← sum_measure_singleton, ENNReal.toReal_sum fun u _ ↦ by
    rw [StieltjesFunction.measure_singleton]; exact ENNReal.ofReal_ne_top, Finset.sum_map]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have : (𝓝[<] (u : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, u.2.1⟩
  rw [Embedding.coe_subtype, measure_stieltjesFunction_singleton hg, ENNReal.toReal_ofReal
    (sub_nonneg.2 ((hg.leftLim_le le_rfl).trans (hg.le_rightLim le_rfl)))]
  exact sub_le_sub_left (hg.leftLim_le le_rfl) _

/-- The jumps of a càdlàg path, weighted by the right jumps of a nondecreasing one, are
summable. -/
theorem summable_rightJump_mul {X g : ℝ≥0 → ℝ} (hX : IsCadlag X) (hg : Monotone g) (s t : ℝ≥0) :
    Summable fun u : Ioo s t ↦ (X u - leftLim X u) * (rightLim g u - g u) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_isCadlag hX t
  have hjump (u : ℝ≥0) : 0 ≤ rightLim g u - g u := sub_nonneg.2 (hg.le_rightLim le_rfl)
  refine Summable.of_norm_bounded ((summable_rightJump hg s t).mul_left (C + C)) fun u ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hjump u)]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (hjump u)
  exact add_le_add (hC u u.2.2.le).1 (hC u u.2.2.le).2

end MathFinLib
