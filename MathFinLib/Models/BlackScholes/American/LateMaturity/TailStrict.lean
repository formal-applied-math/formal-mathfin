/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailIncrement
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailRecovery

/-!
# Strict exercise boundary monotonicity at all positive maturities

For the canonical American put with `0 < k` and `0 ≤ h`, the log exercise boundary is
strictly decreasing on `(0, ∞)`. When `h > k`, a flat interval of the boundary would give a
time increment with zero value and zero spatial derivative on the common wall. A moving strip
in the continuation region then contradicts the terminal Hopf lemma.

## Main results

* `canonicalLogBoundary_strictAntiOn_pos`: the log-boundary is strictly decreasing on `(0, ∞)`.
* `canonicalStockBoundary_strictAntiOn_pos`: the same for the boundary in the stock coordinate.
* `mul_canonicalStockBoundary_lt_rate`: `h * canonicalStockBoundary k h t < k` for `t > 0`.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, strict monotonicity, Hopf lemma, dividend yield, MSC 35R35,
MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Stopping Boundary Hyper
open scoped Topology ContDiff

private theorem no_flat_slice {k h A U : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hhk : k < h) (hA : 0 < A) (hAU : A < U) :
    ¬ (∀ s ∈ Icc A U, canonicalLogBoundary k h s = canonicalLogBoundary k h A) := by
  intro hflat
  let b := canonicalLogBoundary k h
  let δ := (U-A)/3
  have hδ : 0 < δ := div_pos (sub_pos.mpr hAU) (by norm_num)
  let F := canonicalIncrementGauge k h δ
  let a := A + δ
  let T := A + 2*δ
  have hTU : T + δ = U := by unfold T δ; ring
  have hTU' : T ≤ U := by linarith
  let d := b A+T
  let u := movingLineTransform F 1 d
  let D := fun x t => incrementDrift k h (x+(d-1*t))-1
  have ha : A < a := by dsimp [a]; linarith
  have haT : a < T := by dsimp [a,T]; linarith
  have hT : 0 < T := hA.trans (ha.trans haT)
  have hpoint (x t : ℝ) (hx : 0 ≤ x) (htT : t ≤ T) (hi : 0 < x ∨ t < T) :
      b A < x+(d-1*t) := by
    dsimp [d]
    rcases hi with hi | hi <;> linarith
  have hU : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (movingStrip (fun _ => 0) 1 a T) :=
    ((canonicalIncrementGauge_continuous hk δ).comp
      (show Continuous (fun z : ℝ × ℝ => (z.1+(d-1*z.2),z.2)) by fun_prop)).continuousOn
  have hbase (x t : ℝ) (hx : 0 < x) (hat : a < t) (htT : t ≤ T) :
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ => F z.1 z.2) (x+(d-1*t),t) :=
    Geometry.canonicalIncrementGauge_contDiffAt hk hh hhk hδ.le (hA.trans (ha.trans hat))
      (by
        rw [hflat t ⟨ha.le.trans hat.le, htT.trans hTU'⟩]
        exact hpoint x t hx.le htT (Or.inl hx))
  have hs (x t : ℝ) (hx : 0 < x) (hat : a < t) (htT : t ≤ T) :
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ => u z.1 z.2) (x,t) := by
    simpa only [Function.comp_def,u,movingLineTransform] using (hbase x t hx hat htT).comp (x,t)
      (show ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (z.1+(d-1*z.2),z.2)) (x,t) by fun_prop)
  have heq (x t : ℝ) (hx : 0 < x) (hat : a < t) (htT : t ≤ T) :
      deriv (u x) t = deriv (deriv (fun y => u y t)) x+D x t*deriv (fun y => u y t) x := by
    exact movingLineTransform_equation (D := fun x _ => incrementDrift k h x)
      ((hbase x t hx hat htT).differentiableAt (by norm_num))
      (Geometry.canonicalIncrementGauge_equation hk hh hhk hδ.le
        (hA.trans (ha.trans hat))
        (by
          rw [hflat t ⟨ha.le.trans hat.le, htT.trans hTU'⟩]
          exact hpoint x t hx.le htT (Or.inl hx)))
  have hpos (x t : ℝ) (hx : 0 ≤ x) (hat : a ≤ t) (htT : t ≤ T) (hi : 0 < x ∨ t < T) :
      0 < u x t :=
    canonicalIncrementGauge_pos_on_flat_slice hk hh hhk hδ hA hflat
      (hpoint x t hx htT hi) (ha.trans_le hat) (by linarith)
  have hflatT := hflat T ⟨ha.le.trans haT.le, hTU'⟩
  have hfit := Geometry.canonicalIncrementGauge_fit_of_same_boundary hk hh hhk hδ.le hT
    (by rw [hTU, hflat U ⟨hAU.le, le_rfl⟩, hflatT])
  rw [hflatT] at hfit
  have huT : (fun y => u y T) = fun y => F (y+b A) T := by
    funext y
    dsimp [u,movingLineTransform,d]
    congr 2
    ring
  have hzero : u 0 T = 0 := by rw [congrFun huT 0,zero_add]; exact hfit.1
  have hd : HasDerivWithinAt (fun y => u y T) 0 (Ici 0) 0 := by
    rw [huT]
    have hder : HasDerivAt (fun y => F (y+b A) T) 0 0 := by
      convert! hfit.2.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const (b A)) (by simp [b]) using 1
      simp
    exact hder.hasDerivWithinAt
  obtain ⟨M,hM⟩ := incrementDrift_bounded (h := h) hk
  have hhopf := terminal_hopf (u := u) (D := D) (L := 1) (M := M+1)
    (by norm_num) haT.le hU
    (by
      intro x t hx _ hat htT
      simpa only [Function.comp_def] using (hs x t hx hat htT).comp x
        (show ContDiffAt ℝ 2 (fun y : ℝ => (y,t)) x by fun_prop))
    (fun x t hx _ hat htT =>
      ((hs x t hx hat htT).comp t
        (show ContDiffAt ℝ 2 (fun s : ℝ => (x,s)) t by fun_prop)).differentiableAt
          (by norm_num))
    (fun x t hx _ hat htT => (heq x t hx hat htT).ge)
    (by
      intro x t _ _ _ _
      have hbound := (abs_le.mp (hM (x+(d-1*t)))).1
      dsimp [D]
      linarith)
    (fun x hx => hpos x a hx.1 le_rfl haT.le (Or.inr haT))
    (fun t _ _ => canonicalIncrementGauge_nonneg hk hδ.le _ t)
    (fun t ht => hpos 1 t (by norm_num) ht.1 ht.2 (Or.inl (by norm_num))) hzero hd
  exact (lt_irrefl 0) hhopf

/-- The log exercise boundary decreases strictly for every nonnegative yield. -/
theorem canonicalLogBoundary_strictAntiOn_pos {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    StrictAntiOn (canonicalLogBoundary k h) (Ioi 0) := by
  rcases le_or_gt h k with hhk | hkh
  · exact canonicalLogBoundary_strictAntiOn hk hh hhk
  have ha := canonicalLogBoundary_antitoneOn_pos hk hh
  intro A hA U hU hAU
  refine lt_of_le_of_ne (ha hA hU hAU.le) fun he => no_flat_slice hk hh hkh hA hAU ?_
  intro s hs
  have hs' : s ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hA hs.1
  exact le_antisymm (ha hA hs' hs.1) (he.symm.trans_le (ha hs' hU hs.2))

/-- Strict decrease in the stock coordinate. -/
theorem canonicalStockBoundary_strictAntiOn_pos {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    StrictAntiOn (canonicalStockBoundary k h) (Ioi 0) := by
  intro s hs t ht hst
  rw [← weak_exp_boundary hk hh ht, ← weak_exp_boundary hk hh hs]
  exact Real.exp_lt_exp.mpr (canonicalLogBoundary_strictAntiOn_pos hk hh hs ht hst)

/-- The carrying-cost bound is strict at every positive maturity. -/
theorem mul_canonicalStockBoundary_lt_rate {k h t : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    h * canonicalStockBoundary k h t < k := by
  rcases hh.eq_or_lt with rfl | hh'
  · simpa using hk
  have hs := canonicalStockBoundary_strictAntiOn_pos hk hh (half_pos ht) ht (half_lt_self ht)
  exact (mul_lt_mul_of_pos_left hs hh').trans_le (weak_carry hk hh (half_pos ht))

end MathFinLib.BlackScholes.AmericanPut.Geometry
