/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.CompleteMonotonicity.Mixtures
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# A normal family of positive mixture transforms

Uniform positive mass bounds give a locally uniform analytic subsequential limit on
the lower half-plane. The limit has nonpositive imaginary part there.

## Main results

* `mix_normal`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickNormal.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFinLib.CompleteMonotonicity

open MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter Set Metric
open scoped Topology

variable {A : ℕ → ℕ → ℝ} {C : ℝ}

private theorem denominator_bound {z : ℂ} (hz : z ∈ lowerDomain) (r : ℝ) :
    -z.im ≤ ‖(r : ℂ) - z‖ := by
  have h := Complex.abs_im_le_norm ((r : ℂ) - z)
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub,
    abs_of_nonneg (neg_nonneg.mpr (show z.im < 0 from hz).le)] using h

private theorem denominator_ne {z : ℂ} (hz : z ∈ lowerDomain) (r : ℝ) :
    (r : ℂ) - z ≠ 0 :=
  norm_pos_iff.mp ((neg_pos.mpr (show z.im < 0 from hz)).trans_le (denominator_bound hz r))

private theorem mix_majorize (hb : MixtureBound A C) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ A n j * d) :
    ‖∑ j ∈ Finset.range (n^2+1), f j‖ ≤ C * d := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hf j).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hb.bound n) hd

private theorem mix_norm (hb : MixtureBound A C) (n : ℕ) {z : ℂ} (hz : z ∈ lowerDomain) :
    ‖mixTransform A n z‖ ≤ C * (1 / -z.im) := by
  have hp := neg_pos.mpr (show z.im < 0 from hz)
  refine mix_majorize hb n (by positivity) (fun j ↦ ?_)
  rw [norm_div, Complex.norm_of_nonneg (hb.nonneg n j), ← mul_div_assoc, mul_one]
  exact div_le_div₀ (hb.nonneg n j) le_rfl hp (denominator_bound hz _)

private theorem mix_im (hb : MixtureBound A C) (n : ℕ) {z : ℂ} (hz : z ∈ lowerDomain) :
    (mixTransform A n z).im ≤ 0 := by
  rw [mixTransform, Complex.im_sum]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  simp only [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im,
    zero_mul, zero_div, zero_sub]
  exact neg_nonpos.mpr (div_nonneg
    (mul_nonneg (hb.nonneg n j) (neg_nonneg.mpr (show z.im < 0 from hz).le))
    (Complex.normSq_nonneg _))

private theorem mix_dist (hb : MixtureBound A C) (n : ℕ) {z w : ℂ}
    (hz : z ∈ lowerDomain) (hw : w ∈ lowerDomain) :
    dist (mixTransform A n w) (mixTransform A n z) ≤
      C * (dist w z / ((-w.im) * (-z.im))) := by
  have hp := neg_pos.mpr (show z.im < 0 from hz)
  have hq := neg_pos.mpr (show w.im < 0 from hw)
  rw [dist_eq_norm, mixTransform, mixTransform, ← Finset.sum_sub_distrib]
  refine mix_majorize hb n (by positivity) (fun j ↦ ?_)
  let r : ℝ := j / (n : ℝ)
  rw [div_sub_div _ _ (denominator_ne hw r) (denominator_ne hz r)]
  rw [show (A n j : ℂ) * ((r : ℂ) - z) - ((r : ℂ) - w) * (A n j : ℂ) =
      (A n j : ℂ) * (w - z) by ring]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg (hb.nonneg n j),
    ← mul_div_assoc, dist_eq_norm]
  exact div_le_div₀ (mul_nonneg (hb.nonneg n j) (norm_nonneg _)) le_rfl (mul_pos hq hp)
    (mul_le_mul (denominator_bound hw r) (denominator_bound hz r) hp.le (norm_nonneg _))

private theorem mix_diff (A : ℕ → ℕ → ℝ) (n : ℕ) :
    DifferentiableOn ℂ (mixTransform A n) lowerDomain := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold mixTransform
  exact DifferentiableAt.fun_sum fun j _ =>
    differentiableAt_const _ |>.fun_div ((differentiableAt_const _).sub differentiableAt_id)
      (denominator_ne hz _)


/-- On the lower half-plane the resolvent distance estimate is uniform in
the number of atoms. A pointwise limit therefore converges locally uniformly. -/
private theorem mix_locally_uniform (hb : MixtureBound A C) {P : ℂ → ℂ}
    {L : Filter ℕ} [L.NeBot]
    (hP : ∀ z ∈ lowerDomain, Tendsto (fun n ↦ mixTransform A n z) L (𝓝 (P z))) :
    TendstoLocallyUniformlyOn (mixTransform A) P L lowerDomain := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  let D := fun w : ℂ ↦ C * (dist w z / ((-w.im) * (-z.im)))
  have hp := neg_pos.mpr (show z.im < 0 from hz)
  have hc : ContinuousAt D z := by
    unfold D
    have hne : -z.im * -z.im ≠ 0 := (mul_pos hp hp).ne'
    fun_prop
  have hdz : D z < ε/3 := by simpa [D] using (by positivity : (0 : ℝ) < ε/3)
  refine ⟨{w | D w < ε/3} ∩ lowerDomain, ?_, ?_⟩
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds (hc (gt_mem_nhds hdz))) self_mem_nhdsWithin
  filter_upwards [(hP z hz).eventually (ball_mem_nhds _ (by positivity : (0 : ℝ) < ε/3))]
    with n hn w hw
  have hlim : dist (P w) (P z) ≤ D w :=
    le_of_tendsto ((hP w hw.2).dist (hP z hz))
      (Eventually.of_forall fun k ↦ mix_dist hb k hz hw.2)
  have hf : dist (mixTransform A n w) (mixTransform A n z) ≤ D w := mix_dist hb n hz hw.2
  calc
    _ ≤ dist (P w) (P z) + dist (P z) (mixTransform A n w) := dist_triangle _ _ _
    _ ≤ dist (P w) (P z) + (dist (P z) (mixTransform A n z) +
          dist (mixTransform A n z) (mixTransform A n w)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      rw [dist_comm (P z), dist_comm (mixTransform A n z) (mixTransform A n w)]
      have hc' := mem_ball.mp hn
      linarith [show D w < ε/3 from hw.1]

/-- A common bound on the total mass of positive atomic mixtures yields an
analytic limit with nonpositive imaginary part along a refinement of F. -/
theorem mix_normal_with (hb : MixtureBound A C) (F : Filter ℕ) [F.NeBot] :
    ∃ (P : ℂ → ℂ) (L : Filter ℕ), L.NeBot ∧ L ≤ F ∧
      AnalyticOnNhd ℂ P lowerDomain ∧ (∀ z ∈ lowerDomain, (P z).im ≤ 0) ∧
      ∀ z ∈ lowerDomain, Tendsto (fun n ↦ mixTransform A n z) L (𝓝 (P z)) := by
  let U := Ultrafilter.of F
  have hpoint (z : ℂ) :
      ∃ p : ℂ, z ∈ lowerDomain → Tendsto (fun n ↦ mixTransform A n z) (U : Filter ℕ) (𝓝 p) := by
    by_cases hz : z ∈ lowerDomain
    · let f := fun n ↦ mixTransform A n z
      have hcompact := isCompact_closedBall (0 : ℂ) (C * (1 / -z.im))
      have hle : (Ultrafilter.map f U : Filter ℂ) ≤ 𝓟 (closedBall 0 (C * (1 / -z.im))) := by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact Eventually.of_forall fun n ↦ by
          simpa only [mem_preimage, mem_closedBall, dist_zero_right, f] using mix_norm hb n hz
      obtain ⟨p, _, hp⟩ := hcompact.ultrafilter_le_nhds (Ultrafilter.map f U) hle
      rw [Ultrafilter.coe_map] at hp
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ (hz h).elim⟩
  choose P hP using hpoint
  refine ⟨P, U, inferInstance, Ultrafilter.of_le _, ?_, ?_, hP⟩
  · have hopen : IsOpen lowerDomain := isOpen_lt Complex.continuous_im continuous_const
    exact ((mix_locally_uniform hb hP).differentiableOn
      (Eventually.of_forall (mix_diff A)) hopen).analyticOnNhd hopen
  · intro z hz
    exact le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (hP z hz))
      (Eventually.of_forall fun n ↦ mix_im hb n hz)

/-- Extract an analytic limit along one filter at infinity. -/
theorem mix_normal (hb : MixtureBound A C) :
    ∃ (P : ℂ → ℂ) (L : Filter ℕ), L.NeBot ∧ L ≤ atTop ∧
      AnalyticOnNhd ℂ P lowerDomain ∧ (∀ z ∈ lowerDomain, (P z).im ≤ 0) ∧
      ∀ z ∈ lowerDomain, Tendsto (fun n ↦ mixTransform A n z) L (𝓝 (P z)) :=
  mix_normal_with hb atTop

end MathFinLib.CompleteMonotonicity
