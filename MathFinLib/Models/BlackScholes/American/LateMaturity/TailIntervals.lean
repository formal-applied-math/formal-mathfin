/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailMaximum
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailHopf

/-!
# Time intervals below a comparison line

The positive part of the comparison propagates from the initial slice. The
maximum principle and the contact derivative rule prevent a return to the line.

## Main results

* `tail_below_line_interval`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailIntervals.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

variable {k h c d : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

private theorem tail_initial {α : ℝ} {f g : ℝ → ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : TailSolution k h p b) (hf : ProfileData (α - c) k f)
    (d : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    normalizedDifference p f g c d x 0 = initialDifference f g d x := by
  have hp0 : p x 0 = 0 := by
    rw [hp.initial]
    exact max_eq_right (by have := Real.one_le_exp_iff.mpr hx; linarith)
  rw [initialDifference_eq_price hf]
  simp [normalizedDifference, hp0]

private theorem tail_initial_superlevel {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : TailSolution k h p b) (hc : 0 < c) {ε : ℝ} (hε : -1 < ε) (d : ℝ) :
    Set.OrdConnected {x | 0 < x ∧ ε < normalizedDifference p
      (profile (k - h - 1 - c) k) (profile (k - h - 1 + 2 - c) h) c d x 0} := by
  convert straight_initial_superlevel_ordConnected hp.rate_pos hp.dividend_nonneg hc hε d using 1
  ext x
  by_cases hx : 0 < x
  · simp only [Set.mem_ofPred_eq, hx, true_and]
    rw [tail_initial hp (profile_data hp.rate_pos.le) d hx.le]
  · simp [hx]

theorem tail_three_point_bound (hp : TailSolution k h p b)
    (hc : 0 < c) (hd : d ≤ expiryWall k h)
    (hin : ∀ x ∈ Icc (expiryWall k h) 0, straightDifference p k h c d x 0 ≤ 0)
    {x y z t : ℝ} (ht : 0 < t)
    (hx : b t ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    min (straightDifference p k h c d x t) (straightDifference p k h c d z t) ≤
      max (straightDifference p k h c d y t) 0 := by
  obtain ⟨X,hX,htail⟩ := hp.straightDifference_right_negative hc
    (hd.trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le)
  let R := max X (z+1)
  have hR : 0 < R := hX.trans_le (le_max_left _ _)
  have hzR : z ≤ R := by dsimp [R]; linarith [le_max_right X (z+1)]
  let f := profile (k-h-1-c) k
  let g := profile (k-h-1+2-c) h
  have hf : ProfileData (k-h-1-c) k f := profile_data hp.rate_pos.le
  have hg : ProfileData (k-h-1+2-c) h g := profile_data hp.dividend_nonneg
  have hb : ContinuousOn b (Icc 0 t) := hp.boundary_continuous.mono (fun _ hs ↦ hs.1)
  have hbR : ∀ s ∈ Icc 0 t, b s ≤ R := by
    intro s hs
    exact (hp.wall_bound s hs.1).trans ((wall_neg hp.rate_pos hp.dividend_gt_rate).le.trans hR.le)
  have hinit : ∀ a m e, b 0 ≤ a → a ≤ m → m ≤ e → e ≤ R →
      min (straightDifference p k h c d a 0) (straightDifference p k h c d e 0) ≤
        max (straightDifference p k h c d m 0) 0 := by
    intro a m e ha ham hme _
    rw [hp.boundary_initial] at ha
    rcases le_or_gt a 0 with he | he
    · exact (min_le_left _ _).trans ((hin a ⟨ha,he⟩).trans (le_max_right _ _))
    · apply three_point_bound_of_positive_superlevels
        (S := Ioi (0 : ℝ)) (F := fun a ↦ straightDifference p k h c d a 0) _ he
        (he.trans_le (ham.trans hme)) ham hme
      intro ε hε
      exact tail_initial_superlevel hp hc (by linarith) d
  exact parabolic_three_point_bound (U := straightDifference p k h c d)
    (D := fun a s ↦ k-h-1+2*deriv f (a+c*s-d)/f (a+c*s-d)) hb hbR
    ((normalizedDifference_continuousOn (c := c) (d := d) hp hf hg).mono (fun _ hs ↦ hs.1))
    (fun a s hs _ hba _ ↦ (normalizedDifference_contDiffAt hp hf hg hs hba).of_le
      (WithTop.coe_le_coe.mpr le_top))
    (fun a s hs _ hba _ ↦ normalizedDifference_equation hp hf hg hs hba)
    (fun s hs _ ↦ straightDifference_boundary_nonpos hp hc.le hd hs)
    (fun s hs _ ↦ (htail R (le_max_left _ _) s hs).le)
    hinit ht.le le_rfl hx hxy hyz hzR

/-- All nonnegative strict superlevel sets of the actual comparison are
intervals. This is the propagation invariant, with no unproved analytic input. -/
theorem tail_superlevel_interval (hp : TailSolution k h p b)
    (hc : 0 < c) (hd : d ≤ expiryWall k h)
    (hin : ∀ x ∈ Icc (expiryWall k h) 0, straightDifference p k h c d x 0 ≤ 0)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) :
    OrdConnected {x | b t < x ∧ ε < straightDifference p k h c d x t} := by
  rw [ordConnected_iff]
  intro x hx z hz _ y hy
  refine ⟨hx.1.trans_le hy.1,?_⟩
  by_contra hn
  have hmid : straightDifference p k h c d y t ≤ ε := le_of_not_gt hn
  have hh := tail_three_point_bound hp hc hd hin ht hx.1.le hy.1 hy.2
  have hlo := lt_min hx.2 hz.2
  have hhi : max (straightDifference p k h c d y t) 0 ≤ ε := max_le hmid hε
  linarith

theorem tail_positive_interval (hp : TailSolution k h p b)
    (hc : 0 < c) (hd : d ≤ expiryWall k h)
    (hin : ∀ x ∈ Icc (expiryWall k h) 0, straightDifference p k h c d x 0 ≤ 0)
    {t : ℝ} (ht : 0 < t) :
    OrdConnected {x | b t < x ∧ 0 < straightDifference p k h c d x t} :=
  tail_superlevel_interval hp hc hd hin ht le_rfl

theorem tail_no_return_contact {a T U : ℝ}
    (hp : TailSolution k h p b) (hc : 0 < c) (hd : d ≤ expiryWall k h)
    (hin : ∀ x ∈ Icc (expiryWall k h) 0, straightDifference p k h c d x 0 ≤ 0)
    (ha : 0 < a) (haT : a < T) (hTU : T < U)
    (hcontact : b T = d - c * T)
    (hpast : ∀ t ∈ Ico a T, b t < d - c * t)
    (hfuture : b U < d - c * U) : False := by
  have hU : 0 < U := (ha.trans haT).trans hTU
  have hpos : 0 < straightDifference p k h c d (d-c*U) U := by
    simpa only [lineDifference,movingLineTransform,zero_add] using
      lineDifference_on_line_pos hp hU hfuture
  obtain ⟨x,hx,hpx⟩ := straightDifference_positive_at_earlier_time hp hc hd
    (ha.trans haT).le hTU.le hfuture.le hpos
  exact no_contact_of_past_line_below_and_terminal_positive hp ha haT hcontact hpast hx hpx
    (fun _ ht ↦ tail_positive_interval hp hc hd hin ht)

theorem tail_below_line_interval
    (hp : TailSolution k h p b) (hc : 0 < c) (hd : d ≤ expiryWall k h)
    (hin : ∀ x ∈ Icc (expiryWall k h) 0, straightDifference p k h c d x 0 ≤ 0) :
    OrdConnected {t | 0 < t ∧ b t < d-c*t} := by
  rw [ordConnected_iff]
  intro a ha U hU _ m hm
  refine ⟨ha.1.trans_le hm.1,?_⟩
  by_contra! hn
  let f : ℝ → ℝ := fun t ↦ b t-(d-c*t)
  have hf : ContinuousOn f (Icc a m) :=
    (hp.boundary_continuous.mono
      (fun t (ht : t ∈ Icc a m) ↦ ha.1.le.trans ht.1)).sub (by fun_prop)
  obtain ⟨T,haT,hTm,hzero,hpast⟩ := exists_first_nonnegative_contact hm.1 hf
    (show f a < 0 from sub_neg.mpr ha.2) (show 0 ≤ f m from sub_nonneg.mpr hn)
  have hmU : m < U := lt_of_le_of_ne hm.2 (by
    intro he
    rw [he] at hn
    exact not_le_of_gt hU.2 hn)
  apply tail_no_return_contact hp hc hd hin ha.1 haT (hTm.trans_lt hmU)
    (sub_eq_zero.mp hzero) ?_ hU.2
  intro t ht
  exact sub_neg.mp (hpast t ht)

end

end MathFinLib.BlackScholes.AmericanPut.Geometry
