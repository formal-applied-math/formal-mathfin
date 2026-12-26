/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.WeightedLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compact sets of weighted laws

Along a convergent sequence of weighted laws the weight is uniformly integrable and the laws are
tight. Hence one lower semicontinuous function has a mean bounded by one along the sequence and
bounded mean only on compact sets of weighted laws.

## Main results

* `WeightedLaw.exists_isCompact_setLIntegral_compl_le`: uniform integrability of the weight.
* `WeightedLaw.isCompact_setOf_lintegral_le`: a compactness criterion.
* `WeightedLaw.exists_lintegral_le_one_isCompact`: a convergent sequence of weighted laws has a
  common bound for the mean of a function with compact sublevel sets of laws.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019]. The proofs here are different.

## Tags

tightness, Prokhorov theorem, uniform integrability, MSC 60B10
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib.WeightedLaw

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {w : C(Y, ℝ)}

/-- The part of the weight above a high level has a small mean, uniformly along a convergent
sequence of laws and at its limit. -/
theorem exists_lintegral_sub_le (hw : ∀ y, 1 ≤ w y) {νs : ℕ → WeightedLaw w}
    {ν : WeightedLaw w} (hν : Tendsto νs atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, (∀ n, ∫⁻ y, ENNReal.ofReal (w y - R) ∂(νs n).toMeasure ≤ ENNReal.ofReal ε) ∧
      ∫⁻ y, ENNReal.ofReal (w y - R) ∂ν.toMeasure ≤ ENNReal.ofReal ε := by
  have hw0 (y) : 0 ≤ w y := zero_le_one.trans (hw y)
  set g : ℕ → Y → ℝ := fun R y ↦ max (w y - R) 0
  set m : ℕ → C(Y, ℝ) := fun R ↦ ⟨fun y ↦ min (w y) R, by fun_prop⟩
  have hm (R : ℕ) (y) : |m R y| ≤ 1 * w y := by
    rw [one_mul, abs_of_nonneg (show 0 ≤ m R y from le_min (hw0 y) R.cast_nonneg)]
    exact min_le_left _ _
  have hgm (R : ℕ) (y) : g R y = w y - m R y := by
    change max (w y - R) 0 = w y - min (w y) R
    rw [← max_sub_sub_left, sub_self, max_comm]
  have hgi (p : WeightedLaw w) (R : ℕ) : Integrable (g R) p.toMeasure :=
    (Integrable.sub p.2 (integrable_of_abs_le (hm R) p)).congr (ae_of_all _ fun y ↦ (hgm R y).symm)
  have hg (p : WeightedLaw w) (R : ℕ) :
      ∫ y, g R y ∂p.toMeasure = ∫ y, w y ∂p.toMeasure - ∫ y, m R y ∂p.toMeasure := by
    exact (integral_congr_ae (ae_of_all _ (hgm R))).trans
      (integral_sub p.2 (integrable_of_abs_le (hm R) p))
  have hsmall (p : WeightedLaw w) : ∀ᶠ R in atTop, ∫ y, g R y ∂p.toMeasure < ε := by
    have h : Tendsto (fun R ↦ ∫ y, g R y ∂p.toMeasure) atTop (𝓝 (∫ _, 0 ∂p.toMeasure)) := by
      refine tendsto_integral_of_dominated_convergence w
        (fun R ↦ (hgi p R).aestronglyMeasurable) p.2
        (fun R ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ R.cast_nonneg) (hw0 y)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (w y)] with R hR
        exact (max_eq_right (sub_nonpos.2 hR)).symm
    rw [integral_zero] at h
    exact h.eventually_lt_const hε
  obtain ⟨R₀, hR₀⟩ := (hsmall ν).exists
  have hconv : Tendsto (fun n ↦ ∫ y, g R₀ y ∂(νs n).toMeasure) atTop
      (𝓝 (∫ y, g R₀ y ∂ν.toMeasure)) := by
    simp only [hg]
    exact (tendsto_iff.1 hν).2.sub (((continuous_integral (hm R₀)).tendsto ν).comp hν)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv.eventually_lt_const hR₀)
  have hall : ∀ᶠ R : ℕ in atTop, R₀ ≤ R ∧ (∫ y, g R y ∂ν.toMeasure < ε) ∧
      ∀ n ∈ Finset.range N, ∫ y, g R y ∂(νs n).toMeasure < ε :=
    (eventually_ge_atTop R₀).and ((hsmall ν).and
      ((eventually_all_finset _).2 fun n _ ↦ hsmall (νs n)))
  obtain ⟨R, hR, hRν, hRn⟩ := hall.exists
  have key (p : WeightedLaw w) (h : ∫ y, g R y ∂p.toMeasure ≤ ε) :
      ∫⁻ y, ENNReal.ofReal (w y - R) ∂p.toMeasure ≤ ENNReal.ofReal ε := by
    have : ∫⁻ y, ENNReal.ofReal (w y - R) ∂p.toMeasure
        = ENNReal.ofReal (∫ y, g R y ∂p.toMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hgi p R) (ae_of_all _ fun y ↦ le_max_right _ _)]
      simp [g]
    exact this.trans_le (ENNReal.ofReal_le_ofReal h)
  refine ⟨R, fun n ↦ key _ ?_, key _ hRν.le⟩
  rcases lt_or_ge n N with h | h
  · exact (hRn n (Finset.mem_range.2 h)).le
  · refine (integral_mono (hgi _ R) (hgi _ R₀) fun y ↦ ?_).trans (hN n h).le
    exact max_le_max (sub_le_sub_left (Nat.cast_le.2 hR) _) le_rfl

/-- Along a convergent sequence of weighted laws the weight is uniformly small off compact sets. -/
theorem exists_isCompact_setLIntegral_compl_le (hw : ∀ y, 1 ≤ w y) {νs : ℕ → WeightedLaw w}
    {ν : WeightedLaw w} (hν : Tendsto νs atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set Y, IsCompact K ∧
      (∀ n, ∫⁻ y in Kᶜ, ENNReal.ofReal (w y) ∂(νs n).toMeasure ≤ ENNReal.ofReal ε) ∧
      ∫⁻ y in Kᶜ, ENNReal.ofReal (w y) ∂ν.toMeasure ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hRn, hRν⟩ := exists_lintegral_sub_le hw hν (half_pos hε)
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  have hcpt := (tendsto_iff.1 hν).1.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert ν.1 (range fun k ↦ (νs k).1)) (by rwa [hcpt.isClosed.closure_eq])
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  have hR1 : (0 : ℝ) < R + 1 := by positivity
  obtain ⟨K, hK, hKm⟩ := htight (ENNReal.ofReal (ε / 2 / (R + 1)))
    (ENNReal.ofReal_pos.2 (by positivity))
  have key (p : WeightedLaw w) (hp : p.1 ∈ insert ν.1 (range fun k ↦ (νs k).1))
      (h : ∫⁻ y, ENNReal.ofReal (w y - R) ∂p.toMeasure ≤ ENNReal.ofReal (ε / 2)) :
      ∫⁻ y in Kᶜ, ENNReal.ofReal (w y) ∂p.toMeasure ≤ ENNReal.ofReal ε := by
    have hpK : p.toMeasure Kᶜ ≤ ENNReal.ofReal (ε / 2 / (R + 1)) := hKm _ ⟨_, hp, rfl⟩
    have hpt (y) : ENNReal.ofReal (w y) ≤ ENNReal.ofReal (w y - R) + ENNReal.ofReal (R + 1) :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    refine (add_le_add ((setLIntegral_le_lintegral _ _).trans h)
      (mul_le_mul_right hpK _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hR1.le, mul_div_cancel₀ _ hR1.ne',
      ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact ⟨K, hK, fun n ↦ key _ (mem_insert_of_mem _ (mem_range_self n)) (hRn n),
    key _ (mem_insert _ _) hRν⟩

/-- Weakly convergent weighted laws under which the weight is uniformly integrable converge as
weighted laws. -/
theorem exists_tendsto_of_lintegral_sub_le (hw : ∀ y, 1 ≤ w y) {u : ℕ → WeightedLaw w}
    {p : ProbabilityMeasure Y} (hu : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p)) {M : ℝ≥0∞}
    (hM : M ≠ ∞) (hb : ∀ n, ∫⁻ y, ENNReal.ofReal (w y) ∂(u n).toMeasure ≤ M)
    (hui : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ n, ∫⁻ y, ENNReal.ofReal (w y - R) ∂(u n).toMeasure ≤ ε) :
    ∃ q : WeightedLaw w, Tendsto u atTop (𝓝 q) := by
  have hw0 (y) : 0 ≤ w y := zero_le_one.trans (hw y)
  set W : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y)
  have hlsc : ∫⁻ y, W y ∂(p : Measure Y) ≤ liminf (fun n ↦ ∫⁻ y, W y ∂(u n).toMeasure) atTop :=
    lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure w.continuous
      hw0 fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu hG
  have hfin : ∫⁻ y, W y ∂(p : Measure Y) ≠ ∞ :=
    ne_top_of_le_ne_top hM (hlsc.trans (liminf_le_of_frequently_le' (.of_forall hb)))
  have hi : Integrable w (p : Measure Y) :=
    (lintegral_ofReal_ne_top_iff_integrable w.continuous.aestronglyMeasurable
      (ae_of_all _ hw0)).1 hfin
  set q : WeightedLaw w := ⟨p, hi⟩
  have hsup : limsup (fun n ↦ ∫⁻ y, W y ∂(u n).toMeasure) atTop ≤ ∫⁻ y, W y ∂(p : Measure Y) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨R, hR, hRu⟩ := hui ε (ENNReal.coe_pos.2 hε)
    set m : C(Y, ℝ) := ⟨fun y ↦ min (w y) R, by fun_prop⟩
    have hm0 (y) : 0 ≤ m y := le_min (hw0 y) hR
    have hm (y) : |m y| ≤ 1 * w y := by
      rw [one_mul, abs_of_nonneg (hm0 y)]
      exact min_le_left _ _
    have hml (r : WeightedLaw w) :
        ∫⁻ y, ENNReal.ofReal (m y) ∂r.toMeasure = ENNReal.ofReal (∫ y, m y ∂r.toMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_of_abs_le hm r) (ae_of_all _ hm0)).symm
    have hconv : Tendsto (fun n ↦ ∫ y, m y ∂(u n).toMeasure) atTop
        (𝓝 (∫ y, m y ∂(p : Measure Y))) := by
      refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hu
        (.ofNormedAddCommGroup m m.continuous R fun y ↦ ?_))
      rw [Real.norm_of_nonneg (hm0 y)]
      exact min_le_right _ _
    have hsplit (n) : ∫⁻ y, W y ∂(u n).toMeasure
        ≤ ENNReal.ofReal (∫ y, m y ∂(u n).toMeasure) + ε := by
      have hpt (y) : W y ≤ ENNReal.ofReal (m y) + ENNReal.ofReal (w y - R) := by
        change ENNReal.ofReal (w y) ≤
          ENNReal.ofReal (min (w y) R) + ENNReal.ofReal (w y - R)
        rcases le_total (w y) R with h | h
        · rw [min_eq_left h]
          exact le_self_add
        · rw [min_eq_right h, ← ENNReal.ofReal_add hR (sub_nonneg.2 h), add_sub_cancel]
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left m.continuous.measurable.ennreal_ofReal, hml]
      exact add_le_add le_rfl (hRu n)
    refine (limsup_le_limsup (.of_forall hsplit)).trans ?_
    rw [((ENNReal.tendsto_ofReal hconv).add_const (ε : ℝ≥0∞)).limsup_eq]
    refine add_le_add ((hml q).symm.trans_le (lintegral_mono fun y ↦ ?_)) le_rfl
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have ht := tendsto_of_le_liminf_of_limsup_le hlsc hsup
  refine ⟨q, tendsto_iff.2 ⟨hu, ?_⟩⟩
  have htr (r : WeightedLaw w) : (∫⁻ y, W y ∂r.toMeasure).toReal = ∫ y, w y ∂r.toMeasure := by
    rw [← ofReal_integral_weight hw, ENNReal.toReal_ofReal (integral_nonneg hw0)]
  have h := (ENNReal.tendsto_toReal (a := ∫⁻ y, W y ∂q.toMeasure) hfin).comp ht
  simpa only [Function.comp_def, htr] using h

/-- The laws with a bounded sum of the means of the weight off increasing compact sets form a
compact set. -/
theorem isCompact_setOf_lintegral_le (hw : ∀ y, 1 ≤ w y) {K : ℕ → Set Y} (hK : ∀ k, IsCompact (K k))
    (hKm : Monotone K) (hφ : LowerSemicontinuous fun y ↦
      ∑' k, (K k)ᶜ.indicator (fun y ↦ ENNReal.ofReal (w y)) y) (M : ℝ≥0) :
    IsCompact {p : WeightedLaw w |
      ∫⁻ y, ∑' k, (K k)ᶜ.indicator (fun y ↦ ENNReal.ofReal (w y)) y ∂p.toMeasure ≤ M} := by
  set W : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y)
  have hW : Measurable W := w.continuous.measurable.ennreal_ofReal
  have hW1 (y) : 1 ≤ W y := ENNReal.one_le_ofReal.2 (hw y)
  set φ : Y → ℝ≥0∞ := fun y ↦ ∑' k, (K k)ᶜ.indicator W y
  have hind (k) : Measurable ((K k)ᶜ.indicator W) := hW.indicator (hK k).measurableSet.compl
  have hclosed : IsClosed {p : WeightedLaw w | ∫⁻ y, φ y ∂p.toMeasure ≤ M} := by
    exact ((lowerSemicontinuous_lintegral_probabilityMeasure hφ).comp
      continuous_val).isClosed_preimage _
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  have htail (k n : ℕ) : (k + 1) * ∫⁻ y in (K k)ᶜ, W y ∂(u n).toMeasure ≤ M := by
    rw [← lintegral_indicator (hK k).measurableSet.compl, ← lintegral_const_mul _ (hind k)]
    refine (lintegral_mono fun y ↦ ?_).trans (hu n)
    by_cases hy : y ∈ K k
    · simp [hy]
    refine le_trans ?_ (sum_le_tsum (Finset.range (k + 1)))
    have h : ∀ j ∈ Finset.range (k + 1), (K j)ᶜ.indicator W y = W y := fun j hj ↦
      indicator_of_mem (show y ∈ (K j)ᶜ from fun h ↦
        hy (hKm (Finset.mem_range_succ_iff.1 hj) h)) _
    rw [Finset.sum_congr rfl h]
    simp [hy]
  have hsmall (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ k : ℕ, ∀ n, ∫⁻ y in (K k)ᶜ, W y ∂(u n).toMeasure ≤ ε := by
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hε.ne' (ENNReal.coe_ne_top (r := M))
    refine ⟨k, fun n ↦ ?_⟩
    have h := ((htail k n).trans_lt hk).le
    refine (ENNReal.mul_le_mul_iff_right (a := (k : ℝ≥0∞) + 1) (by simp) (by simp)).1
      (h.trans ?_)
    exact mul_le_mul_left le_self_add _
  have htight : IsTightMeasureSet
      {((p : ProbabilityMeasure Y) : Measure Y) | p ∈ range fun n ↦ (u n).1} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨k, hk⟩ := hsmall ε hε
    refine ⟨K k, hK k, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine le_trans ?_ (hk n)
    rw [← setLIntegral_one]
    exact lintegral_mono hW1
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  obtain ⟨p, -, m, hm, hp⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := fun n ↦ (u n).1) fun n ↦ subset_closure (mem_range_self n)
  have hbound (k : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ K k, w y ≤ R := by
    obtain ⟨R, hR⟩ := (hK k).bddAbove_image w.continuous.continuousOn
    exact ⟨max R 0, le_max_right _ _, fun y hy ↦
      (hR (mem_image_of_mem _ hy)).trans (le_max_left _ _)⟩
  obtain ⟨R₀, -, hR₀⟩ := hbound 0
  obtain ⟨q, hq⟩ := exists_tendsto_of_lintegral_sub_le hw (u := u ∘ m) hp
    (M := ENNReal.ofReal R₀ + M)
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩) (fun n ↦ by
      rw [← lintegral_add_compl W (hK 0).measurableSet]
      refine add_le_add ?_ ?_
      · refine (setLIntegral_mono measurable_const fun y hy ↦
          ENNReal.ofReal_le_ofReal (hR₀ y hy)).trans ?_
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one
      · simpa using htail 0 (m n))
    (fun ε hε ↦ by
      obtain ⟨k, hk⟩ := hsmall ε hε
      obtain ⟨R, hR, hKR⟩ := hbound k
      refine ⟨R, hR, fun n ↦ le_trans ?_ (hk (m n))⟩
      rw [← lintegral_indicator (hK k).measurableSet.compl]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ K k
      · simp [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (hKR y hy))]
      · rw [indicator_of_mem (show y ∈ (K k)ᶜ from hy)]
        exact ENNReal.ofReal_le_ofReal (sub_le_self _ hR))
  exact ⟨q, hclosed.mem_of_tendsto hq (.of_forall fun n ↦ hu (m n)), m, hm, hq⟩

/-- A convergent sequence of laws has a common bound for the mean of a lower semicontinuous function
whose mean is bounded only on relatively compact sets of laws. -/
theorem exists_lintegral_le_one_isCompact (hw : ∀ y, 1 ≤ w y) {νs : ℕ → WeightedLaw w}
    {ν : WeightedLaw w} (hν : Tendsto νs atTop (𝓝 ν)) :
    ∃ φ : Y → ℝ≥0∞, LowerSemicontinuous φ ∧ (∀ n, ∫⁻ y, φ y ∂(νs n).toMeasure ≤ 1) ∧
      ∫⁻ y, φ y ∂ν.toMeasure ≤ 1 ∧
      ∀ M : ℝ≥0, IsCompact {p : WeightedLaw w | ∫⁻ y, φ y ∂p.toMeasure ≤ M} := by
  have hw0 (y) : 0 ≤ w y := zero_le_one.trans (hw y)
  set W : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y)
  have hW : Measurable W := w.continuous.measurable.ennreal_ofReal
  have hW1 (y) : 1 ≤ W y := ENNReal.one_le_ofReal.2 (hw y)
  choose K₀ hK₀ hKn hKν using fun k : ℕ ↦
    exists_isCompact_setLIntegral_compl_le hw hν (ε := (1 / 2) ^ (k + 1)) (by positivity)
  set K : ℕ → Set Y := accumulate K₀
  have hK (k) : IsCompact (K k) := by
    simp only [K, accumulate_def]
    exact (finite_le_nat k).isCompact_biUnion fun j _ ↦ hK₀ j
  set φ : Y → ℝ≥0∞ := fun y ↦ ∑' k, (K k)ᶜ.indicator W y
  have hind (k) : Measurable ((K k)ᶜ.indicator W) := hW.indicator (hK k).measurableSet.compl
  have hφ : LowerSemicontinuous φ := by
    refine lowerSemicontinuous_tsum fun k ↦ lowerSemicontinuous_iff_isOpen_preimage.2 fun c ↦ ?_
    have : (K k)ᶜ.indicator W ⁻¹' Ioi c = (K k)ᶜ ∩ W ⁻¹' Ioi c := by
      ext y
      by_cases hy : y ∈ K k <;> simp [hy]
    rw [this]
    exact (hK k).isClosed.isOpen_compl.inter
      (isOpen_Ioi.preimage (ENNReal.continuous_ofReal.comp w.continuous))
  have hφ1 (p : WeightedLaw w)
      (h : ∀ k, ∫⁻ y in (K₀ k)ᶜ, W y ∂p.toMeasure ≤ ENNReal.ofReal ((1 / 2) ^ (k + 1))) :
      ∫⁻ y, φ y ∂p.toMeasure ≤ 1 := by
    rw [lintegral_tsum fun k ↦ (hind k).aemeasurable]
    have h2 (k : ℕ) : ENNReal.ofReal ((1 / 2) ^ (k + 1)) = 2⁻¹ ^ (k + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    refine (tsum_le_tsum fun k ↦ ?_).trans_eq
      (by rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top])
    rw [lintegral_indicator (hK k).measurableSet.compl, ← h2]
    exact (lintegral_mono_set (compl_subset_compl.2 subset_accumulate)).trans (h k)
  refine ⟨φ, hφ, fun n ↦ hφ1 _ fun k ↦ hKn k n, hφ1 _ hKν, fun M ↦ ?_⟩
  exact isCompact_setOf_lintegral_le hw hK monotone_accumulate hφ M

end MathFinLib.WeightedLaw
