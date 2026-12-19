/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Solve
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Uniform charts along the future wall

Under the wall `Model`, fix a starting time `a > 0`. The closed real interval `[0, F a]` swept
out by the gap after time `a` avoids the zeros of the entire continued cost `Q`. A compact
neighborhood of it therefore gives one radius `b > 0` and one bound `B ≥ 1` such that `Q` has a
`Chart` of radius `b` and bound `B` at `F T` for every `T ≥ a`: `Q` and `1 / Q` are bounded by
`B` and `B`-Lipschitz on the closed disk.

## Main results

* `Wall.Data.charts`: uniform charts at `F T` for all `T ≥ a`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, free boundary, entire function, compactness, uniform bounds,
MSC 35R35, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall

open Set Metric

theorem Data.charts {D : Data} {Q : ℂ → ℂ} (hm : D.Model Q) {a : ℝ} (ha : 0 < a) :
    ∃ b B : ℝ, 0 < b ∧ 1 ≤ B ∧ ∀ T, a ≤ T → Chart Q (D.F T) b B := by
  have chart_bounds {U K : Set ℂ} {f : ℂ → ℂ}
      (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hf : DifferentiableOn ℂ f U) :
      ∃ C : ℝ, ∀ z ∈ K, ‖f z‖ ≤ C ∧ ‖deriv f z‖ ≤ C := by
    have h₀ := hf.continuousOn.norm.mono hs
    have h₁ := (hf.deriv hu).continuousOn.norm.mono hs
    obtain ⟨C,hC⟩ := hk.bddAbove_image (h₀.add h₁)
    refine ⟨C,fun z hz => ?_⟩
    have hb : ‖f z‖ + ‖deriv f z‖ ≤ C := hC ⟨z,hz,rfl⟩
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hb,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hb⟩
  let S := Complex.ofReal '' Icc 0 (D.F a)
  let U := {z : ℂ | Q z ≠ 0}
  have hs : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hu : IsOpen U := isOpen_ne_fun hm.entire.continuous continuous_const
  have hsu : S ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    change Q (y:ℂ) ≠ 0
    rw [hm.extends_q]
    apply Complex.ofReal_ne_zero.mpr
    rcases hy.1.eq_or_lt with he | he
    · rw [← he, D.q0]
      exact one_ne_zero
    have hτ : 0 < D.τ y := ha.trans_le
      (le_of_not_gt (fun hlt => hy.2.not_gt ((D.east he ha).mp hlt)))
    have hq := D.qp hτ
    rw [D.hit he hτ] at hq
    exact hq.ne'
  obtain ⟨b,hb,hsub⟩ := hs.exists_cthickening_subset_open hu hsu
  have hQ : DifferentiableOn ℂ Q U := hm.entire.differentiableOn
  obtain ⟨C,hC⟩ := chart_bounds hu hs.cthickening hsub hQ
  obtain ⟨E,hE⟩ := chart_bounds hu hs.cthickening hsub (hQ.fun_inv (fun _ hz => hz))
  let B := max 1 (max C E)
  have hCB : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hEB : E ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b,B,hb,le_max_left _ _,fun T hT => ?_⟩
  have ht := ha.trans_le hT
  have hp : (D.F T : ℂ) ∈ S :=
    ⟨D.F T, ⟨(D.pos ht).le, D.anti.antitoneOn ha ht hT⟩, rfl⟩
  have hi := closedBall_subset_cthickening hp b
  have hmemb {z : ℂ} (hz : ‖z - D.F T‖ ≤ b) : z ∈ closedBall (D.F T : ℂ) b := by
    rwa [mem_closedBall, dist_eq_norm]
  refine ⟨fun {_} _ => hm.entire _, fun {_} hz => hsub (hi (hmemb hz)),
    fun {_} hz => (hC _ (hi (hmemb hz))).1.trans hCB,
    fun {_} hz => (hE _ (hi (hmemb hz))).1.trans hEB, ?_, ?_⟩
  · intro z u hz hu'
    exact (convex_closedBall _ b).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hm.entire y) (fun y hy => (hC y (hi hy)).2.trans hCB) (hmemb hu') (hmemb hz)
  · intro z u hz hu'
    exact (convex_closedBall _ b).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (hm.entire y).fun_inv (hsub (hi hy)))
      (fun y hy => (hE y (hi hy)).2.trans hEB) (hmemb hu') (hmemb hz)

end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
