/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.RCLike.Basic

/-! # Derivative-free convexity from line intervals

The near-zero condition on `b` first makes `b(t)/t` monotone. Every chord then has
nonpositive intercept, so the line-interval property controls all chords.
A floor and an intercept cap also give a sufficient time beyond which the secant
criterion holds.

## Main results

* `boundaryRatio_monotone_of_line_intervals`: if `b < 0` on `(0, ∞)`, `b (v) < −c v` for some
  small `v` for every slope `c`, and every set `{t > 0 | b t < d − c t}` (`c > 0`, `d ≤ 0`) is
  order-connected, then `t ↦ b t / t` is monotone on `(0, ∞)`.
* `convexOn_of_ratio_monotone_and_line_intervals`: if `b` is antitone and `b t / t` is monotone
  on `(0, ∞)` and the line-interval sets are order-connected, then `b` is convex on `(0, ∞)`.
* `convexOn_of_negative_line_intervals`: the combination: negativity, antitonicity, the
  near-zero condition and the line-interval property together give convexity of `b` on
  `(0, ∞)`.

* `convexOn_of_low_intercepts`: a floor and one value below the intercept cap give an explicit
  sufficient deadline for convexity.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailChords.lean`.

## Tags

convexity without derivatives, line intervals, chord, negative intercept, convex function,
MSC 26A51
-/

@[expose] public section

namespace MathFinLib

open Set

/-- A secant with intercept strictly below the cap bounds the function between its
endpoints when all intervening strict sublevel sets are order-connected. -/
theorem le_secant_of_line_intervals {b : ℝ → ℝ} {D x y z c : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hc : 0 ≤ c)
    (he : c * (z-x) = b x - b z) (hd : b z + c*z < D) :
    b y ≤ b z + c * (z-y) := by
  rcases hc.eq_or_lt with h | h
  · subst c
    have hm := hb hx (hx.trans_le hxy) hxy
    linarith
  by_contra! hbad
  obtain ⟨d, hlow, hhigh⟩ := exists_between
    (show b z + c*z < min D (b y + c*y) from lt_min hd (by linarith))
  have hleft : x ∈ {t | 0 < t ∧ b t < d - c * t} := ⟨hx, by linarith⟩
  have hright : z ∈ {t | 0 < t ∧ b t < d - c * t} :=
    ⟨hx.trans_le (hxy.trans hyz), by linarith⟩
  have hmid := ((hi c d h (lt_min_iff.mp hhigh).1.le).out hleft hright
    (show y ∈ Icc x z from ⟨hxy, hyz⟩)).2
  linarith [(lt_min_iff.mp hhigh).2]

theorem boundaryRatio_monotone_of_line_intervals {b : ℝ → ℝ}
    (hneg : ∀ t, 0 < t → b t < 0)
    (hnear : ∀ c T : ℝ, 0 < c → 0 < T → ∃ v, 0 < v ∧ v < T ∧ b v < -c*v)
    (hline : ∀ c d : ℝ, 0 < c → d ≤ 0 → OrdConnected {t | 0 < t ∧ b t < d-c*t}) :
    MonotoneOn (fun t => b t/t) (Ioi 0) := by
  intro s hs u hu hsu
  change 0 < s at hs
  change 0 < u at hu
  by_contra! hn
  let c := -b s/s
  have hc : 0 < c := div_pos (neg_pos.mpr (hneg s hs)) hs
  have hcs : c*s = -b s := div_mul_cancel₀ _ hs.ne'
  have hru : b u/u < -c := by simpa only [c,neg_div,neg_neg] using hn
  have hbu : b u+c*u < 0 := by
    have he := (div_lt_iff₀ hu).mp hru
    linarith
  obtain ⟨v,hv,hvs,hbv⟩ := hnear c s hc hs
  have hfv : b v+c*v < 0 := by linarith
  obtain ⟨d,hdlo,hd⟩ := exists_between (max_lt hfv hbu)
  have hvl : b v < d-c*v := by have := (le_max_left _ _).trans_lt hdlo; linarith
  have hul : b u < d-c*u := by have := (le_max_right _ _).trans_lt hdlo; linarith
  have hmid := (hline c d hc hd.le).out ⟨hv,hvl⟩ ⟨hu,hul⟩
    (show s ∈ Icc v u from ⟨hvs.le,hsu⟩)
  have hmid' : b s < d-c*s := hmid.2
  linarith

theorem convexOn_of_ratio_monotone_and_line_intervals {b : ℝ → ℝ}
    (hanti : AntitoneOn b (Ioi 0))
    (hratio : MonotoneOn (fun t => b t / t) (Ioi 0))
    (hline : ∀ c d : ℝ, 0 < c → d ≤ 0 → OrdConnected {t | 0 < t ∧ b t < d-c*t}) :
    ConvexOn ℝ (Ioi 0) b := by
  apply convexOn_of_slope_mono_adjacent (convex_Ioi (0 : ℝ))
  intro x y z hx hz hxy hyz
  change 0 < x at hx
  change 0 < z at hz
  have hy : 0 < y := hx.trans hxy
  have hxz : x < z := hxy.trans hyz
  have hbxz := hanti hx hz hxz.le
  have hrxz := (div_le_div_iff₀ hx hz).mp (hratio hx hz hxz.le)
  let c := (b x-b z)/(z-x)
  let d := b x+c*x
  have hcxz : c*(z-x) = b x-b z := div_mul_cancel₀ _ (sub_pos.mpr hxz).ne'
  have hd : d ≤ 0 := by
    have hdprod : d*(z-x) = b x*z-b z*x := by dsimp [d]; nlinarith
    have hp : d*(z-x) ≤ 0 := by rw [hdprod]; linarith
    exact nonpos_of_mul_nonpos_left hp (sub_pos.mpr hxz)
  have hxfit : b x = d-c*x := by dsimp [d]; ring
  have hzfit : b z = d-c*z := by dsimp [d]; nlinarith
  have hby : b y ≤ d-c*y := by
    rcases hbxz.eq_or_lt with he | he
    · have hmid := hanti hx hy hxy.le
      have hc0 : c = 0 := by simp only [c,he,sub_self,zero_div]
      simpa only [d,hc0,zero_mul,add_zero,sub_zero] using hmid
    · have hc : 0 < c := div_pos (sub_pos.mpr he) (sub_pos.mpr hxz)
      rcases hd.eq_or_lt with hde | hdn
      · have hyr := (div_le_div_iff₀ hy hz).mp (hratio hy hz hyz.le)
        rw [hde,zero_sub] at hzfit
        have hp : (b y+c*y)*z ≤ 0 := by rw [hzfit] at hyr; nlinarith
        have hn := nonpos_of_mul_nonpos_left hp hz
        rw [hde]
        linarith
      · have hintercept : b z + c * z < 0 := by rw [hzfit]; linarith
        calc
          b y ≤ b z + c * (z - y) :=
            le_secant_of_line_intervals hanti hline hx hxy.le hyz.le hc.le hcxz hintercept
          _ = d - c * y := by rw [hzfit]; ring
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mpr
  have hm := mul_le_mul_of_nonneg_right hby (sub_pos.mpr hxz).le
  rw [hxfit,hzfit]
  nlinarith

theorem convexOn_of_negative_line_intervals {b : ℝ → ℝ}
    (hneg : ∀ t, 0 < t → b t < 0) (hanti : AntitoneOn b (Ioi 0))
    (hnear : ∀ c T : ℝ, 0 < c → 0 < T → ∃ v, 0 < v ∧ v < T ∧ b v < -c*v)
    (hline : ∀ c d : ℝ, 0 < c → d ≤ 0 → OrdConnected {t | 0 < t ∧ b t < d-c*t}) :
    ConvexOn ℝ (Ioi 0) b :=
  convexOn_of_ratio_monotone_and_line_intervals hanti
    (boundaryRatio_monotone_of_line_intervals hneg hnear hline) hline

/-- A floor below one function value yields a deadline no earlier than that date. -/
theorem deadline_ge_start {l D T u : ℝ} (hT : 0 < T) (hu : l ≤ u) (hD : u < D) :
    T ≤ T * (D-l) / (D-u) := by
  rw [le_div_iff₀ (sub_pos.mpr hD)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) hT.le

/-- A secant below the intercept cap controls every shorter secant with the same right end. -/
theorem low_intercept_of_subsecant {b : ℝ → ℝ} {D T x z : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hT : 0 < T) (hTx : T ≤ x) (hxz : x < z)
    (hd : b z + ((b T - b z)/(z-T))*z < D) :
    b z + ((b x - b z)/(z-x))*z < D := by
  have hTz := hTx.trans_lt hxz
  have hz0 := hT.trans hTz
  let c := (b T - b z) / (z-T)
  have hc : 0 ≤ c :=
    div_nonneg (sub_nonneg.mpr (hb hT hz0 hTz.le)) (sub_nonneg.mpr hTz.le)
  have he : c * (z-T) = b T - b z := div_mul_cancel₀ _ (sub_pos.mpr hTz).ne'
  have hbound := le_secant_of_line_intervals hb hi hT hTx hxz.le hc he hd
  have hrc : (b x - b z)/(z-x) ≤ c := (div_le_iff₀ (sub_pos.mpr hxz)).mpr (by linarith)
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right hrc hz0.le) (b z)) hd

/-- The adjacent slopes are ordered when the outer secant has intercept below the cap. -/
theorem slopes_of_low_secant {b : ℝ → ℝ} {D x y z : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hx0 : 0 < x) (hxy : x < y) (hyz : y < z)
    (hdr : b z + ((b x - b z)/(z-x))*z < D) :
    (b y - b x)/(y-x) ≤ (b z - b y)/(z-y) := by
  have hxz := hxy.trans hyz
  have hz0 := hx0.trans hxz
  let r := (b x - b z) / (z-x)
  have hr : 0 ≤ r :=
    div_nonneg (sub_nonneg.mpr (hb hx0 hz0 hxz.le)) (sub_nonneg.mpr hxz.le)
  have her : r * (z-x) = b x - b z := div_mul_cancel₀ _ (sub_pos.mpr hxz).ne'
  have hm := le_secant_of_line_intervals hb hi hx0 hxy.le hyz.le hr her hdr
  apply le_trans (b := -r)
  · rw [div_le_iff₀ (sub_pos.mpr hxy)]
    linarith
  · rw [le_div_iff₀ (sub_pos.mpr hyz)]
    linarith

/-- Every secant starting beyond the deadline has intercept strictly below the cap. -/
theorem low_intercept_of_one_level {b : ℝ → ℝ} {l D T x z : ℝ}
    (hb : AntitoneOn b (Ioi 0)) (hl : ∀ t, 0 < t → l ≤ b t)
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hT : 0 < T) (hD : b T < D) (hx : T * (D-l) / (D-b T) < x) (hxz : x < z) :
    b z + ((b x-b z)/(z-x))*z < D := by
  have hTx := (deadline_ge_start hT (hl T hT) hD).trans_lt hx
  have hTz := hTx.trans hxz
  have hz0 := hT.trans hTz
  apply low_intercept_of_subsecant hb hi hT hTx.le hxz
  let c := (b T - b z) / (z-T)
  have he : c * (z-T) = b T - b z := div_mul_cancel₀ _ (sub_pos.mpr hTz).ne'
  change b z + c*z < D
  have h1 := (div_lt_iff₀ (sub_pos.mpr hD)).mp (hx.trans hxz)
  have h2 := mul_le_mul_of_nonneg_left (hl z hz0) hT.le
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hTz).le
  linarith [congrArg (fun a ↦ z * a) he]

/-- The intercept cap and the floor give an explicit time after which
every chord lies above the graph. -/
theorem convexOn_of_low_intercepts {b : ℝ → ℝ} {l D T : ℝ}
    (hb : AntitoneOn b (Ioi 0)) (hl : ∀ t, 0 < t → l ≤ b t)
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hT : 0 < T) (hD : b T < D) :
    ConvexOn ℝ (Ioi (T * (D-l) / (D-b T))) b := by
  apply convexOn_of_slope_mono_adjacent (convex_Ioi _)
  intro x y z hx _ hxy hyz
  have hTx := (deadline_ge_start hT (hl T hT) hD).trans_lt (mem_Ioi.mp hx)
  exact slopes_of_low_secant hb hi (hT.trans hTx) hxy hyz
    (low_intercept_of_one_level hb hl hi hT hD hx (hxy.trans hyz))

end MathFinLib
