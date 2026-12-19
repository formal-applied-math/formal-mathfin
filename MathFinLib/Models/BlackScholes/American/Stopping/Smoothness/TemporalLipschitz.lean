/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Smoothness.TemporalDerivativeBound

/-!
# An increment bound from a derivative bound on the positive set

A continuous function that starts nonnegative and whose derivative is bounded by `M` wherever
the function is positive grows by at most `M` per unit time. No derivative is needed where the
function vanishes.

## Main results

* `increment_le_of_deriv_bound_on_positive`: a continuous `f` on `[s, t]` with `f s ≥ 0`, whose
  derivative is at most `M ≥ 0` wherever `f > 0`, satisfies `f t - f s ≤ M * (t - s)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, Lipschitz continuity, time regularity, maximum principle, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter Boundary
open scoped Topology ContDiff

theorem increment_le_of_deriv_bound_on_positive {f : ℝ → ℝ} {s t M : ℝ}
    (hst : s ≤ t) (hM : 0 ≤ M) (hf : ContinuousOn f (Icc s t)) (hfs : 0 ≤ f s)
    (hd : ∀ y ∈ Ioc s t, 0 < f y → DifferentiableAt ℝ f y ∧ deriv f y ≤ M) :
    f t-f s ≤ M*(t-s) := by
  rcases hst.eq_or_lt with he | hst
  · simp only [he,sub_self,mul_zero,le_refl]
  apply le_of_forall_pos_le_add
  intro ε hε
  by_contra! hpos
  let N := M+ε/(t-s)
  have hNM : M < N := lt_add_of_pos_right M (div_pos hε (sub_pos.mpr hst))
  have hN : 0 ≤ N := (hM.trans_lt hNM).le
  have hNt : N*(t-s) = M*(t-s)+ε := by
    dsimp only [N]
    rw [add_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne')]
  let F : ℝ → ℝ := fun y => f y-N*(y-s)
  have hF : ContinuousOn F (Icc s t) := hf.sub (by fun_prop)
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,le_rfl,hst.le⟩ hF
  have hlarge : f s < F y := by
    have he : F t ≤ F y := hmax (show t ∈ Icc s t from ⟨hst.le,le_rfl⟩)
    dsimp only [F] at he ⊢
    rw [hNt] at he
    linarith
  have hsy : s < y := by
    by_contra! hn
    have he : y = s := le_antisymm hn hy.1
    simp only [he,F,sub_self,mul_zero,sub_zero,lt_self_iff_false] at hlarge
  have hfy : 0 < f y := by
    have hn := mul_nonneg hN (sub_nonneg.mpr hy.1)
    dsimp only [F] at hlarge
    linarith
  obtain ⟨hdy,hle⟩ := hd y ⟨hsy,hy.2⟩ hfy
  have hlin : HasDerivAt (fun z => N*(z-s)) N y := by
    convert! (((hasDerivAt_id y).sub_const s).const_mul N) using 1
    simp
  have hdf : DifferentiableAt ℝ F y := hdy.sub hlin.differentiableAt
  have htm : ∀ᶠ z in 𝓝[<] y, F z ≤ F y := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsy),self_mem_nhdsWithin] with z hz hzy
    exact hmax ⟨hz.le,(show z < y from hzy).le.trans hy.2⟩
  have hder := deriv_nonneg_at_left_max hdf htm
  change 0 ≤ deriv (fun z => f z-N*(z-s)) y at hder
  rw [deriv_fun_sub hdy hlin.differentiableAt,hlin.deriv] at hder
  linarith

end MathFinLib.BlackScholes.AmericanPut.Stopping
