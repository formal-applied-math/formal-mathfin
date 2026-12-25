/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak convergence, uniformly over equicontinuous test functions

Weak convergence of probability measures is convergence of `∫ f dμ` for each bounded continuous `f`.
On a separable space it is uniform over every family of test functions which is uniformly bounded
and uniformly equicontinuous. In particular, for one bounded and uniformly continuous `f` on the
line, `∫ f (x + y) dμ(y)` converges uniformly in `x`. The proof measures the distance of two laws by
the Lévy–Prokhorov distance: if it is less than `δ`, and `f` is bounded by `C` and moves by at most
`ε` over distances less than `δ`, then the two integrals of `f` differ by at most `ε + 2 C δ`.

## Main results

* `abs_integral_sub_integral_le_of_levyProkhorovEDist_lt`: the bound by the Lévy–Prokhorov distance.
* `tendstoUniformly_integral_of_uniformEquicontinuous`: weak convergence is uniform over a uniformly
  bounded and uniformly equicontinuous family.

## References

* [R. Ranga Rao, *Relations between weak and uniform convergence of measures with
  applications*][RangaRao1962], for the subject

## Tags

weak convergence, Lévy–Prokhorov metric, uniform equicontinuity, bounded continuous function,
MSC 60B10, MSC 60F05
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace MathFinLib

variable {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- **Integrals of one function against two nearby laws.** If the Lévy–Prokhorov distance of the
probability measures `μ` and `ν` is less than `δ`, and the continuous function `f` is bounded by `C`
and moves by at most `ε` over distances less than `δ`, then `∫ f dμ` and `∫ f dν` differ by at most
`ε + 2 C δ`. -/
theorem abs_integral_sub_integral_le_of_levyProkhorovEDist_lt {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ ε C : ℝ} (hδ : 0 < δ)
    (hd : levyProkhorovEDist μ ν < ENNReal.ofReal δ) {f : Ω → ℝ} (hf : Continuous f)
    (hC : ∀ x, |f x| ≤ C) (hε : ∀ x y, dist x y < δ → |f x - f y| ≤ ε) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ε + 2 * C * δ := by
  obtain ⟨x₀⟩ : Nonempty Ω := μ.nonempty_of_neZero
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε x₀ x₀ (by simpa using hδ))
  have hint (P : Measure Ω) [IsProbabilityMeasure P] : Integrable f P :=
    .of_bound hf.measurable.aestronglyMeasurable C (ae_of_all _ hC)
  have hanti (P : Measure Ω) [IsProbabilityMeasure P] {S : ℝ → Set Ω} (hS : Antitone S) (M : ℝ) :
      IntegrableOn (fun t ↦ P.real (S t)) (Ioc 0 M) :=
    ((show Antitone fun t ↦ P.real (S t) from fun _ _ h ↦
      measureReal_mono (hS h)).locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  -- one direction, for `g = f + C ≥ 0`
  have key (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (hd : levyProkhorovEDist P Q < ENNReal.ofReal δ) :
      ∫ x, f x ∂P ≤ ∫ x, f x ∂Q + (ε + 2 * C * δ) := by
    have hg0 (x : Ω) : 0 ≤ f x + C := by linarith [(abs_le.1 (hC x)).1]
    let g : BoundedContinuousFunction Ω ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ f x + C) (hf.add continuous_const) (2 * C) fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
        linarith [(abs_le.1 (hC x)).2]
    have hg : ‖g‖ ≤ 2 * C := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (by linarith [(abs_nonneg _).trans (hC x₀)]) _
    have h1 := g.integral_le_of_levyProkhorovEDist_lt P Q hδ hd (ae_of_all _ hg0)
    have h2 : ∫ t in Ioc 0 ‖g‖, Q.real (thickening δ {a | t ≤ g a}) ≤
        ∫ t in Ioc 0 (2 * C + ε), Q.real {a | t ≤ f a + C + ε} := by
      refine (setIntegral_mono (hanti Q (fun s t hst ↦
        thickening_subset_of_subset δ fun a ha ↦ hst.trans ha) _)
        (hanti Q (fun s t hst a ha ↦ hst.trans ha) _) fun t ↦ measureReal_mono ?_).trans
        (setIntegral_mono_set (hanti Q (fun s t hst a ha ↦ hst.trans ha) _)
          (ae_of_all _ fun t ↦ measureReal_nonneg)
          (ae_of_all _ (Ioc_subset_Ioc_right (hg.trans (le_add_of_nonneg_right hε0)))))
      intro a ha
      obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 ha
      have h3 : t ≤ f b + C := hb
      have h4 := (abs_le.1 (hε a b hab)).1
      change t ≤ f a + C + ε
      linarith
    have h3 : ∫ x, (f x + C + ε) ∂Q = ∫ t in Ioc 0 (2 * C + ε), Q.real {a | t ≤ f a + C + ε} :=
      Integrable.integral_eq_integral_Ioc_meas_le
        (((hint Q).add (integrable_const C)).add (integrable_const ε))
        (ae_of_all _ fun x ↦ add_nonneg (hg0 x) hε0)
        (ae_of_all _ fun x ↦ by linarith [(abs_le.1 (hC x)).2])
    have h4 (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
        ∫ x, (f x + c) ∂P = ∫ x, f x ∂P + c := by
      rw [integral_add (hint P) (integrable_const c)]; simp
    have h5 : ∫ x, g x ∂P = ∫ x, f x ∂P + C := h4 P C
    simp only [add_assoc] at h3
    rw [h4 Q] at h3
    simp only [← add_assoc] at h3
    rw [h5] at h1
    have h6 : δ * ‖g‖ ≤ δ * (2 * C) := by gcongr
    linarith
  rw [abs_le]
  constructor
  · linarith [key ν μ (levyProkhorovEDist_comm μ ν ▸ hd)]
  · linarith [key μ ν hd]

/-- **Weak convergence is uniform over equicontinuous families.** Let the probability measures `P a`
on a separable metric space converge weakly to `P₀`, and let the functions `f i` be uniformly
equicontinuous and bounded by one constant. Then `∫ f i d(P a) → ∫ f i dP₀` uniformly in `i`. -/
theorem tendstoUniformly_integral_of_uniformEquicontinuous [TopologicalSpace.SeparableSpace Ω]
    {α ι : Type*} {l : Filter α} {P : α → ProbabilityMeasure Ω} {P₀ : ProbabilityMeasure Ω}
    (hP : Tendsto P l (𝓝 P₀)) {f : ι → Ω → ℝ} (hf : UniformEquicontinuous f) {C : ℝ}
    (hC : ∀ i x, |f i x| ≤ C) :
    TendstoUniformly (fun a i ↦ ∫ x, f i x ∂(P a : Measure Ω))
      (fun i ↦ ∫ x, f i x ∂(P₀ : Measure Ω)) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact Eventually.of_forall fun _ i ↦ (hι.false i).elim
  obtain ⟨x₀⟩ : Nonempty Ω := (P₀ : Measure Ω).nonempty_of_neZero
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC i₀ x₀)
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformEquicontinuous_iff.1 hf (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδδ, hδε⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ 2 * C * δ < ε / 2 := by
    refine ⟨min δ₀ (ε / (8 * (C + 1))), by positivity, min_le_left _ _, ?_⟩
    calc 2 * C * min δ₀ (ε / (8 * (C + 1))) ≤ 2 * (C + 1) * (ε / (8 * (C + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = ε / 4 := by field_simp; norm_num
      _ < ε / 2 := by linarith
  have hlim := ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := Ω)).tendsto P₀).comp hP
  filter_upwards [(Metric.tendsto_nhds.1 hlim) δ hδ] with a ha i
  have hd : levyProkhorovEDist (P₀ : Measure Ω) (P a : Measure Ω) < ENNReal.ofReal δ := by
    rw [dist_comm, Function.comp_apply, LevyProkhorov.dist_probabilityMeasure_def,
      levyProkhorovDist] at ha
    exact (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).2 ha
  rw [Real.dist_eq]
  have := abs_integral_sub_integral_le_of_levyProkhorovEDist_lt hδ hd
    (hf.uniformContinuous i).continuous (hC i) fun x y hxy ↦
      (hmod x y (hxy.trans_le hδδ) i).le
  linarith

end MathFinLib
