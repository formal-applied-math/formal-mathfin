/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.LateMaturity.TailData

/-!
# A secant test for late convexity

A lower bound and one level below the intercept cap control the intercepts of
later chords. The interval property for those lines gives convexity.

## Main results

* `convexOn_of_low_intercepts`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailChords.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Geometry

open Set Filter
open scoped Topology

theorem deadline_ge_start {l D T u : ℝ} (hT : 0 < T) (hu : l ≤ u) (hD : u < D) :
    T ≤ T * (D-l) / (D-u) := by
  rw [le_div_iff₀ (sub_pos.mpr hD)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) hT.le

private theorem below_low_secant {b : ℝ → ℝ} {D x y z c : ℝ}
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

-- The secant from T controls every shorter secant with the same right end.
private theorem low_intercept_of_subsecant {b : ℝ → ℝ} {D T x z : ℝ}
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
  have hbound := below_low_secant hb hi hT hTx hxz.le hc he hd
  have hrc : (b x - b z)/(z-x) ≤ c := (div_le_iff₀ (sub_pos.mpr hxz)).mpr (by linarith)
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right hrc hz0.le) (b z)) hd

private theorem slopes_of_low_secant {b : ℝ → ℝ} {D x y z : ℝ}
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
  have hm := below_low_secant hb hi hx0 hxy.le hyz.le hr her hdr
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

end MathFin.BlackScholes.AmericanPut.Geometry
