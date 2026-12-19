/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.CompleteMonotonicity.Mixtures

/-!
# Taylor bounds for completely monotone functions

Sign conditions on the alternating derivatives bound the finite Taylor approximations.

## Main results

* `cm_taylor_bound`
* `setIntegral_pow_shift_le`: the weighted integral comparison used in the remainder bound.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickTaylor.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFinLib.CompleteMonotonicity

open MathFinLib.BlackScholes.AmericanPut.Hyper
open MeasureTheory Set
open scoped ContDiff

variable {f : ℝ → ℝ} {T R x : ℝ}

private theorem cm_remainder (hf : CompletelyMonotoneFrom f T)
    (hR : 0 < R) {y : ℝ} (hy : T ≤ y) (hy' : y < T + R) (n : ℕ) :
    f y - (∑ j ∈ Finset.range (n+1),
      (R^j / (j.factorial : ℝ) * ((-1 : ℝ)^j * iteratedDeriv j f (T+R))) *
        ((T+R-y)/R)^j) =
    ∫ s in Ioc y (T+R), (s-y)^n *
      ((-1 : ℝ)^(n+1) * iteratedDeriv (n+1) f s / n.factorial) := by
  have hd (z : ℝ) (hz : z ∈ Icc y (T+R)) (j : ℕ) :
      ContDiffAt ℝ j f z :=
    (hf z (hy.trans hz.1)).1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc (T+R) y) := by
    rw [uIcc_of_ge hy'.le]
    exact fun z hz ↦ (hd z hz (n+1)).contDiffWithinAt
  have ht := taylor_integral_remainder hdiff
  rw [uIcc_of_ge hy'.le, taylor_within_apply, intervalIntegral.integral_of_ge hy'.le,
    ← integral_neg] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hy')
      (hd _ (right_mem_Icc.mpr hy'.le) j) (right_mem_Icc.mpr hy'.le), smul_eq_mul,
      div_pow, show y - (T+R) = (-1 : ℝ) * (T+R-y) by ring, mul_pow]
    field_simp
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hy')
      (hd s (Ioc_subset_Icc_self hs) _) (Ioc_subset_Icc_self hs), smul_eq_mul,
      show y - s = (-1 : ℝ) * (s - y) by ring, mul_pow, pow_succ (-1 : ℝ) n]
    ring

/-- For a nonnegative weight, shortening an interval from length `R` to `x` by moving its
left endpoint bounds the shifted-power integral by `(x / R) ^ n` times the original integral. -/
theorem setIntegral_pow_shift_le {g : ℝ → ℝ} (hR : 0 < R) (hx : 0 < x) (hxr : x ≤ R)
    (hg : ContinuousOn g (Icc T (T + R))) (hpos : ∀ s, T ≤ s → 0 ≤ g s) (n : ℕ) :
    (∫ s in Ioc (T+R-x) (T+R), (s-(T+R-x))^n * g s) ≤
      (x/R)^n * ∫ s in Ioc T (T+R), (s-T)^n * g s := by
  let y := T + R - x
  have hy : T ≤ y := by unfold y; linarith
  have hsub : Ioc y (T+R) ⊆ Ioc T (T+R) := Ioc_subset_Ioc_left hy
  have hi (z : ℝ) : IntegrableOn (fun s ↦ (s-z)^n * g s) (Ioc T (T+R)) := by
    have hcont : ContinuousOn (fun s ↦ (s-z)^n * g s) (Icc T (T+R)) :=
      ((continuousOn_id.sub continuousOn_const).pow _).mul hg
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc T (T+R))] (fun s ↦ (s-T)^n * g s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hs.1.le) _) (hpos s hs.1.le)
  calc
    _ ≤ ∫ s in Ioc y (T+R), (x/R)^n * ((s-T)^n * g s) := by
      refine setIntegral_mono_on ((hi y).mono_set hsub)
        (Integrable.const_mul ((hi T).mono_set hsub) _) measurableSet_Ioc ?_
      intro s hs
      have hs' : s - y ≤ x / R * (s-T) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR]
        unfold y
        nlinarith [mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr hs.2)]
      have hw := pow_le_pow_left₀ (sub_nonneg.mpr hs.1.le) hs' n
      rw [mul_pow] at hw
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw (hpos s (hy.trans hs.1.le))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi T) hn
        (Filter.Eventually.of_forall hsub)) (by positivity)

/-- Positive coefficients of the backward Taylor polynomial have bounded
total mass. The error at distance `x` is at most `(x/R)^n * f T`. -/
theorem cm_taylor_bound (hf : CompletelyMonotoneFrom f T) (hR : 0 < R)
    (hx : 0 < x) (hxr : x ≤ R) (n : ℕ) :
    let A := fun j : ℕ ↦ R^j / (j.factorial : ℝ) *
      ((-1 : ℝ)^j * iteratedDeriv j f (T+R))
    (∑ j ∈ Finset.range (n+1), A j) ≤ f T ∧
      0 ≤ f (T+R-x) - (∑ j ∈ Finset.range (n+1), A j * (x/R)^j) ∧
      f (T+R-x) - (∑ j ∈ Finset.range (n+1), A j * (x/R)^j) ≤ (x/R)^n * f T := by
  intro A
  let g := fun s ↦ (-1 : ℝ)^(n+1) * iteratedDeriv (n+1) f s / n.factorial
  have hpos : ∀ s, T ≤ s → 0 ≤ g s := fun s hs =>
    div_nonneg ((hf s hs).2 (n+1)) (by positivity)
  have ht : T < T+R := by linarith
  have hy : T ≤ T+R-x := by linarith
  have hg : ContinuousOn g (Icc T (T+R)) := by
    have hd : ContDiffOn ℝ ∞ f (Icc T (T+R)) := fun s hs =>
      (hf s hs.1).1.contDiffWithinAt
    have hc : ContinuousOn (iteratedDeriv (n+1) f) (Icc T (T+R)) := by
      refine (hd.continuousOn_iteratedDerivWithin (m := n+1)
        (WithTop.coe_le_coe.mpr le_top) (uniqueDiffOn_Icc ht)).congr ?_
      intro s hs
      exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
        ((hf s hs.1).1.of_le (WithTop.coe_le_coe.mpr le_top)) hs).symm
    exact (continuousOn_const.mul hc).div_const _
  have hnn (y : ℝ) (hy : T ≤ y) : 0 ≤ ∫ s in Ioc y (T+R), (s-y)^n * g s := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro s hs
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hs.1.le) _) (hpos s (hy.trans hs.1.le))
  have hbig : f T - (∑ j ∈ Finset.range (n+1), A j) =
      ∫ s in Ioc T (T+R), (s-T)^n * g s := by
    simpa only [add_sub_cancel_left, div_self hR.ne', one_pow, mul_one, A, g] using
      cm_remainder hf hR le_rfl ht n
  have hsmall : f (T+R-x) - (∑ j ∈ Finset.range (n+1), A j * (x/R)^j) =
      ∫ s in Ioc (T+R-x) (T+R), (s-(T+R-x))^n * g s := by
    simpa only [sub_sub_cancel, A, g] using
      cm_remainder hf hR hy (sub_lt_self _ hx) n
  rw [hsmall]
  refine ⟨sub_nonneg.mp (hbig.symm ▸ hnn T le_rfl), hnn _ hy, ?_⟩
  refine (setIntegral_pow_shift_le hR hx hxr hg hpos n).trans ?_
  rw [← hbig]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_self
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) ((hf _ ht.le).2 j)

end MathFinLib.CompleteMonotonicity
