/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Tau
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.RayDiff

/-! # Removing the moving square-root singularity from the regular layer

Translate the integration variable by the current boundary. A local
Lipschitz bound on the boundary gives a uniform integrable majorant
proportional to the inverse square root of the translated variable.

## Main results

* `Data.regular_int`: under `D.Lip`, for every `e` and `t > 0`, `D.regular e t` is integrable
  on `(0, L)`.
* `Data.regular_cont`: under `D.Lip`, `(e, t) ↦ ∫ y in (0, L), D.regular e t y` is continuous on
  `{(e, t) | t > 0}`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat kernel, singular integral, dominated convergence, free boundary, MSC 35K10, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

variable (D : Data)

private theorem bound_gap (hl : D.Lip) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (t₀/2) (2*t₀),
      ∀ y ∈ Ioo 0 D.L, D.F t < y → y - D.F t ≤ C * (t - D.τ y) := by
  have ha : 0 < t₀ / 4 := by positivity
  obtain ⟨C, hC, hLip⟩ := hl ha (show t₀/4 < 2*t₀ by linarith)
  have hL := D.Lpos
  refine ⟨max C (D.L / (t₀/4)), hC.trans_le (le_max_left _ _), ?_⟩
  intro t ht y hy hfy
  have ht' := (half_pos ht₀).trans_le ht.1
  have hτ := (D.east hy.1 ht').mpr hfy
  have hu := sub_pos.mpr hτ
  rcases le_or_gt (t₀/4) (D.τ y) with hn | hn
  · have hh := hLip (D.τ y) ⟨hn, hτ.le.trans ht.2⟩ t
      ⟨hn.trans hτ.le, ht.2⟩ hτ.le
    rw [D.hit hy.1 (ha.trans_le hn)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le)
  · have hx : t₀/4 ≤ t - D.τ y := by linarith [ht.1]
    have hy' : y - D.F t ≤ D.L := by linarith [hy.2, D.pos ht']
    calc
      _ ≤ D.L := hy'
      _ = D.L / (t₀/4) * (t₀/4) := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) hx ha.le (hC.trans_le (le_max_left _ _)).le

private theorem bound_ray {u r C : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hC : 0 < C) (hd : r ≤ C*u) (e : ℝ) :
    |ray (r+e) u - ray e u| ≤ (10*C*Real.sqrt C) / Real.sqrt r := by
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_mul hC.le] at hs
  apply (ray_diff hu r e).trans
  rw [abs_of_pos hr, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 10 * (C*u) * (Real.sqrt C * Real.sqrt u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hs
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

private theorem inv_sqrt_int (C : ℝ) :
    IntegrableOn (fun r => C / Real.sqrt r) (Ioo 0 D.L) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (-(1/2 : ℝ))) (Ioo 0 D.L) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le D.Lpos.le).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1/2 : ℝ)))).mono_set Ioo_subset_Ioc_self
  apply (Integrable.const_mul hi C).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  change C * r ^ (-(1/2 : ℝ)) = C / Real.sqrt r
  rw [Real.rpow_neg hr.1.le, Real.sqrt_eq_rpow, div_eq_mul_inv C]

private def translated (p : ℝ × ℝ) (r : ℝ) : ℝ :=
  (Ioo 0 D.L).indicator (D.regular p.1 p.2) (D.F p.2 + r)

private theorem translated_meas (p : ℝ × ℝ) : Measurable (D.translated p) := by
  have hr : Measurable (D.regular p.1 p.2) := by
    have hu := (measurable_const (a := p.2)).sub D.meas
    have hv : Measurable (fun y => y - D.F p.2 + p.1) := by fun_prop
    exact ((ray_measurable.comp (hv.prodMk hu)).sub
      (ray_measurable.comp (measurable_const.prodMk hu))).mul D.mass_meas
  exact (hr.indicator measurableSet_Ioo).comp (measurable_const.add measurable_id')

private theorem translated_support {p : ℝ × ℝ} (ht : 0 < p.2) :
    (Ioo 0 D.L).indicator (D.translated p) = D.translated p := by
  apply indicator_eq_self.mpr
  intro r hr
  change D.translated p r ≠ 0 at hr
  unfold translated at hr
  have hy : D.F p.2 + r ∈ Ioo 0 D.L := by
    by_contra hn
    exact hr (indicator_of_notMem hn _)
  rw [indicator_of_mem hy, regular] at hr
  have he : D.τ (D.F p.2 + r) < p.2 := by
    by_contra! hn
    simp [ray_zero (sub_nonpos.mpr hn)] at hr
  exact ⟨by linarith [(D.east hy.1 ht).mp he], by linarith [D.pos ht, hy.2]⟩

private theorem translated_bound (hl : D.Lip) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ A : ℝ, ∀ p : ℝ × ℝ, p.2 ∈ Icc (t₀/2) (2*t₀) → ∀ r ∈ Ioo 0 D.L,
      ‖D.translated p r‖ ≤ A / Real.sqrt r := by
  obtain ⟨C, hC, hc⟩ := D.bound_gap hl ht₀
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := D.L)).exists_bound_of_continuousOn
    D.qc.continuousOn
  let B := |M| * Real.exp (D.ρ * (2*t₀))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(10*C*Real.sqrt C) * B, ?_⟩
  intro p ht r hr
  have ht' := (half_pos ht₀).trans_le ht.1
  let y := D.F p.2 + r
  change ‖(Ioo 0 D.L).indicator (D.regular p.1 p.2) y‖ ≤ _
  by_cases hy : y ∈ Ioo 0 D.L
  · rw [indicator_of_mem hy, Real.norm_eq_abs, regular, abs_mul]
    have hfy : D.F p.2 < y := lt_add_of_pos_right _ hr.1
    have hτ := (D.east hy.1 ht').mpr hfy
    have hm' : |D.mass y| ≤ B := by
      rw [mass, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul _ _ (Real.exp_pos _).le (abs_nonneg M)
      · simpa only [Real.norm_eq_abs] using
          (hm y (Ioo_subset_Icc_self hy)).trans (le_abs_self M)
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hτ.le.trans ht.2) D.ρpos.le)
    have hd := hc p.2 ht y hy hfy
    have hh := bound_ray (sub_pos.mpr hτ) (sub_pos.mpr hfy) hC hd p.1
    rw [show y - D.F p.2 = r by unfold y; ring] at hh ⊢
    rw [mul_div_right_comm]
    exact mul_le_mul hh hm' (abs_nonneg _) (by positivity)
  · rw [indicator_of_notMem hy, norm_zero]
    positivity

private theorem translated_cont {p : ℝ × ℝ} {r : ℝ} (ht : 0 < p.2) (hr : 0 < r)
    (hne : r ≠ D.L - D.F p.2) :
    ContinuousAt (fun z => D.translated z r) p := by
  let Y := fun z : ℝ × ℝ => D.F z.2 + r
  have hY : ContinuousAt Y p := ((D.cont ht).comp continuousAt_snd).add continuousAt_const
  have hy : 0 < Y p := add_pos (D.pos ht) hr
  have hyL : Y p ≠ D.L := by unfold Y; intro h; exact hne (by linarith)
  rcases hyL.lt_or_gt with hL|hL
  · have hτ : ContinuousAt (fun z => D.τ (Y z)) p := (D.tau_continuousAt hy).comp hY
    have hu : 0 < p.2 - D.τ (Y p) :=
      sub_pos.mpr ((D.east hy ht).mpr (lt_add_of_pos_right _ hr))
    have hu' : ContinuousAt (fun z : ℝ × ℝ => z.2 - D.τ (Y z)) p := continuousAt_snd.sub hτ
    have hm : ContinuousAt (fun z => D.mass (Y z)) p :=
      (D.qc.continuousAt.comp hY).mul (continuousAt_const.mul hτ).rexp
    have hc : ContinuousAt (fun z : ℝ × ℝ =>
        D.regular z.1 z.2 (Y z)) p := by
      have hd : ContinuousAt (fun z => Y z - D.F z.2 + z.1) p :=
        (hY.sub ((D.cont ht).comp continuousAt_snd)).add continuousAt_fst
      exact (((ray_cont_pos (d := Y p - D.F p.2 + p.1) hu).tendsto.comp (hd.prodMk_nhds hu')).sub
        ((ray_cont_pos (d := p.1) hu).tendsto.comp (continuousAt_fst.prodMk_nhds hu'))).mul hm
    apply hc.congr_of_eventuallyEq
    filter_upwards [hY.eventually (Ioo_mem_nhds hy hL)] with z hz
    exact indicator_of_mem (show Y z ∈ Ioo 0 D.L from hz) _
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hY.eventually (lt_mem_nhds hL)] with z hz
    exact indicator_of_notMem (show Y z ∉ Ioo 0 D.L from fun h => (not_lt_of_ge
      (le_of_lt hz)) h.2) _

private theorem translated_eq {p : ℝ × ℝ} (ht : 0 < p.2) :
    (∫ y in Ioo 0 D.L, D.regular p.1 p.2 y) = ∫ r in Ioo 0 D.L, D.translated p r := by
  rw [← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo (f := D.translated p), D.translated_support ht]
  exact (integral_add_left_eq_self _ (D.F p.2)).symm

theorem regular_int (hl : D.Lip) (e : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (D.regular e t) (Ioo 0 D.L) := by
  obtain ⟨A, hA⟩ := D.translated_bound hl ht
  have hi : IntegrableOn (D.translated (e,t)) (Ioo 0 D.L) := by
    refine Integrable.mono' (D.inv_sqrt_int A) (D.translated_meas _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hA (e,t) (show t ∈ Icc (t/2) (2*t) from ⟨by linarith, by linarith⟩) r hr
  have ht' := hi.integrable_indicator measurableSet_Ioo
  rw [D.translated_support (p := (e,t)) ht] at ht'
  rw [← integrable_indicator_iff measurableSet_Ioo]
  exact ((measurePreserving_add_left (volume : Measure ℝ) (D.F t)).integrable_comp_emb
    (Homeomorph.addLeft (D.F t)).measurableEmbedding).mp ht'

theorem regular_cont (hl : D.Lip) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ y in Ioo 0 D.L, D.regular p.1 p.2 y)
      {p | 0 < p.2} := by
  intro p hp
  change 0 < p.2 at hp
  obtain ⟨A,hA⟩ := D.translated_bound hl hp
  have hh : ContinuousAt (fun z => ∫ r in Ioo 0 D.L, D.translated z r) p := by
    apply continuousAt_of_dominated (F := D.translated) (bound := fun r => A / Real.sqrt r)
    · exact Eventually.of_forall fun z => (D.translated_meas z).aestronglyMeasurable
    · have hz : ∀ᶠ z : ℝ × ℝ in 𝓝 p, z.2 ∈ Icc (p.2/2) (2*p.2) :=
        continuousAt_snd.eventually (Icc_mem_nhds (half_lt_self hp) (by linarith))
      filter_upwards [hz] with z hz'
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hA z hz' r hr
    · exact D.inv_sqrt_int A
    · have hn : ∀ᵐ r : ℝ, r ≠ D.L - D.F p.2 := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hn] with r hr hne
      exact D.translated_cont hp hr.1 hne
  apply ContinuousAt.continuousWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds hp)] with z hz
  exact D.translated_eq (p := z) hz

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
