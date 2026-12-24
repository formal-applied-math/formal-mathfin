/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailGauge
public import MathFinLib.Models.BlackScholes.American.Boundary.Comparison.ComparisonHopf

/-!
# Contact comparison for the high-dividend put

The moving-line change of variables puts a boundary contact at a fixed spatial
point so the parabolic boundary derivative comparison applies.

## Main results

* `no_contact_of_interval_positive`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailHopf.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Filter Boundary
open Boundary.Comparison (profile_data profile straightDifference straightPrice
  straightPrice_fit ProfileData logSlope shiftedProfile_hasDeriv_x lineDifference
  profile_slope_bounds)
open scoped Topology ContDiff

variable {k h c d : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem tail_lineDifference_continuousOn (hp : TailSolution k h p b) :
    ContinuousOn (fun z : ℝ × ℝ ↦ lineDifference p k h c d z.1 z.2) {z | 0 ≤ z.2} := by
  exact (normalizedDifference_continuousOn (d := d) hp
    (profile_data hp.rate_pos.le) (profile_data hp.dividend_nonneg)).comp
      (show ContinuousOn (fun z : ℝ × ℝ ↦ (z.1 + (d - c * z.2),z.2)) {z | 0 ≤ z.2} by fun_prop)
      (fun _ hz ↦ hz)

theorem tail_lineDifference_contDiffAt (hp : TailSolution k h p b) {y t : ℝ}
    (ht : 0 < t) (hx : b t < y + (d - c * t)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ lineDifference p k h c d z.1 z.2) (y,t) := by
  exact (normalizedDifference_contDiffAt hp (profile_data hp.rate_pos.le)
    (profile_data hp.dividend_nonneg) ht hx).comp (y,t)
      (show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1 + (d - c * z.2),z.2)) (y,t) by fun_prop)

theorem tail_lineDifference_equation (hp : TailSolution k h p b) {y t : ℝ}
    (ht : 0 < t) (hx : b t < y + (d - c * t)) :
    deriv (lineDifference p k h c d y) t =
      deriv (deriv (fun z ↦ lineDifference p k h c d z t)) y +
        (k - h - 1 - c + 2 * logSlope (profile (k - h - 1 - c) k) y) *
          deriv (fun z ↦ lineDifference p k h c d z t) y := by
  have hs := normalizedDifference_contDiffAt (c := c) (d := d) hp (profile_data hp.rate_pos.le)
    (profile_data hp.dividend_nonneg) ht hx
  have he := movingLineTransform_equation (V := straightDifference p k h c d) (c := c) (d := d)
    (D := fun x s ↦ k - h - 1 + 2 * deriv (profile (k - h - 1 - c) k) (x + c * s - d) /
      profile (k - h - 1 - c) k (x + c * s - d))
    (hs.differentiableAt (by simp))
    (normalizedDifference_equation (c := c) (d := d) hp (profile_data hp.rate_pos.le)
      (profile_data hp.dividend_nonneg) ht hx)
  have hz : y + (d - c * t) + c * t - d = y := by ring
  rw [hz] at he
  convert! he using 1
  dsimp [lineDifference, logSlope]
  ring

/-- Value matching and right smooth fit of the difference at contact. -/
theorem tail_lineDifference_fit (hp : TailSolution k h p b) {T : ℝ} (hT : 0 < T)
    (hcontact : b T = d - c * T) :
    lineDifference p k h c d 0 T = 0 ∧
      HasDerivWithinAt (fun y ↦ lineDifference p k h c d y T) 0 (Ici 0) 0 := by
  let f := profile (k - h - 1 - c) k
  have hf : ProfileData (k - h - 1 - c) k f := profile_data hp.rate_pos.le
  obtain ⟨hq,hqd⟩ := straightPrice_fit hp.rate_pos hp.dividend_nonneg c d T
  rw [← hcontact] at hq hqd
  have hn : p (b T) T - straightPrice k h c d (b T) T = 0 := by
    rw [hp.exercise (b T) T hT le_rfl, hq, sub_self]
  have hv : straightDifference p k h c d (b T) T = 0 := by
    change (p (b T) T - straightPrice k h c d (b T) T) / f (b T + c * T - d) = 0
    rw [hn, zero_div]
  have hnum := (hp.smooth_fit T hT).sub hqd.hasDerivWithinAt
  have hden := (shiftedProfile_hasDeriv_x (d := d) hf (b T) T).hasDerivWithinAt (s := Ici (b T))
  have hquot : HasDerivWithinAt (fun x ↦ straightDifference p k h c d x T) 0 (Ici (b T)) (b T) := by
    convert! hnum.div hden (hf.pos _).ne' using 1
    simp only [Pi.sub_apply, sub_self, zero_mul, hn, zero_div]
  refine ⟨?_, ?_⟩
  · simpa only [lineDifference, movingLineTransform, zero_add, ← hcontact] using hv
  · convert! hquot.comp_of_eq 0 (((hasDerivAt_id 0).add_const (d - c * T)).hasDerivWithinAt)
      (show MapsTo (fun y : ℝ ↦ y + (d - c * T)) (Ici 0) (Ici (b T)) by
        intro y hy; change 0 ≤ y at hy
        change b T ≤ y + (d - c * T); rw [hcontact]; linarith)
      (by simp [hcontact]) using 1
    simp only [zero_mul]

/-- The comparison equals the intrinsic expression on its own line, whereas
the American value dominates that expression. This needs no line/boundary
ordering and supplies the left edge of the Hopf rectangle automatically. -/
private theorem lineDifference_on_line_nonneg (hp : TailSolution k h p b) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ lineDifference p k h c d 0 t := by
  have hq := (straightPrice_fit hp.rate_pos hp.dividend_nonneg c d t).1
  have hpbound : 1 - Real.exp (d - c * t) ≤ p (d - c * t) t :=
    (le_max_left _ _).trans (hp.dominates (d - c * t) t ht)
  change 0 ≤ (p (0 + (d - c * t)) t - straightPrice k h c d (0 + (d - c * t)) t) /
    profile (k - h - 1 - c) k (0 + (d - c * t) + c * t - d)
  rw [zero_add, hq]
  exact div_nonneg (sub_nonneg.mpr hpbound) ((profile_data hp.rate_pos.le).pos _).le

/-- The terminal Hopf lemma forces a positive right derivative at contact
when the bottom and right edges are positive. This contradicts smooth fit. -/
private theorem lineDifference_no_positive_rectangle (hp : TailSolution k h p b)
    {L a T : ℝ} (hL : 0 < L) (ha : 0 < a) (haT : a ≤ T)
    (hline : ∀ t ∈ Icc a T, b t ≤ d - c * t)
    (hcontact : b T = d - c * T)
    (hbottom : ∀ y ∈ Icc 0 L, 0 < lineDifference p k h c d y a)
    (hright : ∀ t ∈ Icc a T, 0 < lineDifference p k h c d L t) : False := by
  let u := lineDifference p k h c d
  let D : ℝ → ℝ → ℝ := fun y _ ↦ k - h - 1 - c + 2 * logSlope (profile (k - h - 1 - c) k) y
  have hinside (y t : ℝ) (hy : 0 < y) (hat : a < t) (htT : t ≤ T) : b t < y + (d - c * t) := by
    have := hline t ⟨hat.le,htT⟩
    linarith
  have hu : ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2) (movingStrip (fun _ ↦ 0) L a T) :=
    (tail_lineDifference_continuousOn hp).mono (fun _ hz ↦ (ha.le.trans hz.1))
  have hux (y t : ℝ) (hy : 0 < y) (_ : y < L) (hat : a < t) (htT : t ≤ T) :
      ContDiffAt ℝ 2 (fun z ↦ u z t) y := by
    have hs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ u z.1 z.2) (y,t) :=
      (tail_lineDifference_contDiffAt hp (ha.trans hat) (hinside y t hy hat htT)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact hs.comp y (show ContDiffAt ℝ 2 (fun z : ℝ ↦ (z,t)) y by fun_prop)
  have hut (y t : ℝ) (hy : 0 < y) (_ : y < L) (hat : a < t) (htT : t ≤ T) :
      DifferentiableAt ℝ (u y) t := by
    have hs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ u z.1 z.2) (y,t) :=
      (tail_lineDifference_contDiffAt hp (ha.trans hat) (hinside y t hy hat htT)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact (hs.comp t (show ContDiffAt ℝ 2 (fun s : ℝ ↦ (y,s)) t by fun_prop)).differentiableAt
      (by norm_num)
  obtain ⟨hzero,hd⟩ := tail_lineDifference_fit hp (ha.trans_le haT) hcontact
  have hpos := terminal_hopf (D := D)
    (M := -(k - h - 1 - c + 2 * negativeRoot (k - h - 1 - c) k)) hL haT hu hux hut
    (fun y t hy _ hat htT ↦
      (tail_lineDifference_equation hp (ha.trans hat) (hinside y t hy hat htT)).ge)
    (fun y t _ _ _ _ ↦ by
      have := (profile_slope_bounds (β := k - h - 1 - c) hp.rate_pos y).1
      dsimp [D]
      linarith)
    hbottom (fun t hat _ ↦ lineDifference_on_line_nonneg hp (ha.le.trans hat)) hright hzero hd
  exact (lt_irrefl 0) hpos

/-- Where the line is strictly in continuation, the American value exceeds
the comparison price on the line. -/
theorem lineDifference_on_line_pos (hp : TailSolution k h p b) {t : ℝ}
    (ht : 0 < t) (hline : b t < d - c * t) : 0 < lineDifference p k h c d 0 t := by
  have hq := (straightPrice_fit hp.rate_pos hp.dividend_nonneg c d t).1
  have hpbound : 1 - Real.exp (d - c * t) < p (d - c * t) t :=
    (le_max_left _ _).trans_lt (hp.continuation (d - c * t) t ht hline)
  change 0 < (p (0 + (d - c * t)) t - straightPrice k h c d (0 + (d - c * t)) t) /
    profile (k - h - 1 - c) k (0 + (d - c * t) + c * t - d)
  rw [zero_add, hq]
  exact div_pos (sub_pos.mpr hpbound) ((profile_data hp.rate_pos.le).pos _)

/-- Construct the forbidden rectangle from positivity at the terminal slice,
strict line inclusion just before contact, and the interval hypothesis. -/
theorem no_contact_of_interval_positive
    (hp : TailSolution k h p b) {A T x₁ : ℝ}
    (hA : 0 < A) (hAT : A < T) (hcontact : b T = d - c * T)
    (hline : ∀ t ∈ Ico A T, b t < d - c * t)
    (hx₁ : b T < x₁) (hpos : 0 < straightDifference p k h c d x₁ T)
    (hinterval : ∀ t ∈ Ioo A T,
      OrdConnected {x | b t < x ∧ 0 < straightDifference p k h c d x t}) : False := by
  let L := x₁ - (d - c * T)
  have hL : 0 < L := by dsimp [L]; rw [hcontact] at hx₁; linarith
  have hLT : 0 < lineDifference p k h c d L T := by
    simpa only [lineDifference, movingLineTransform, L, sub_add_cancel] using hpos
  have hT : 0 < T := hA.trans hAT
  have hcont : ContinuousAt (lineDifference p k h c d L) T := by
    have hs := (tail_lineDifference_continuousOn (c := c) (d := d) hp) (L,T) hT.le
    have hmap : Tendsto (fun s : ℝ ↦ (L,s)) (𝓝 T) (𝓝[{z : ℝ × ℝ | 0 ≤ z.2}] (L,T)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_const.prodMk continuousAt_id, Ici_mem_nhds hT⟩
    exact Tendsto.comp (g := fun z : ℝ × ℝ ↦ lineDifference p k h c d z.1 z.2)
      (f := fun s : ℝ ↦ (L,s)) hs hmap
  obtain ⟨l,r,⟨hl,hr⟩,hnear⟩ := (hcont.eventually (Ioi_mem_nhds hLT)).exists_Ioo_subset
  obtain ⟨a,haa,haT⟩ := exists_between (max_lt hAT hl)
  have hAa : A < a := (le_max_left _ _).trans_lt haa
  have hla : l < a := (le_max_right _ _).trans_lt haa
  have ha : 0 < a := hA.trans hAa
  have hright : ∀ t ∈ Icc a T, 0 < lineDifference p k h c d L t := by
    intro t ht
    exact hnear ⟨hla.trans_le ht.1, ht.2.trans_lt hr⟩
  have hlefta : b a < d - c * a := hline a ⟨hAa.le,haT⟩
  have hline' : ∀ t ∈ Icc a T, b t ≤ d - c * t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with he | he
    · simpa [he] using hcontact.le
    · exact (hline t ⟨hAa.le.trans ht.1,he⟩).le
  apply lineDifference_no_positive_rectangle hp hL ha haT.le hline' hcontact ?_ hright
  intro y hy
  have hleftpos : 0 < straightDifference p k h c d (d - c * a) a := by
    simpa only [lineDifference, movingLineTransform, zero_add] using
      lineDifference_on_line_pos hp ha hlefta
  have hrpos : 0 < straightDifference p k h c d (L + (d - c * a)) a :=
    hright a ⟨le_rfl,haT.le⟩
  have hrightmem : L + (d - c * a) ∈ {x | b a < x ∧ 0 < straightDifference p k h c d x a} :=
    ⟨by linarith,hrpos⟩
  have hm := (hinterval a ⟨hAa,haT⟩).out ⟨hlefta,hleftpos⟩ hrightmem
    (show y + (d - c * a) ∈ Icc (d - c * a) (L + (d - c * a)) from
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  exact hm.2

/-- The original all-positive-times criterion follows from the local interval criterion. -/
theorem no_contact_of_past_line_below_and_terminal_positive
    (hp : TailSolution k h p b) {A T x₁ : ℝ}
    (hA : 0 < A) (hAT : A < T) (hcontact : b T = d - c * T)
    (hline : ∀ t ∈ Ico A T, b t < d - c * t)
    (hx₁ : b T < x₁) (hpos : 0 < straightDifference p k h c d x₁ T)
    (hinterval : ∀ t, 0 < t →
      OrdConnected {x | b t < x ∧ 0 < straightDifference p k h c d x t}) : False :=
  no_contact_of_interval_positive hp hA hAT hcontact hline hx₁ hpos
    (fun t ht ↦ hinterval t (hA.trans ht.1))

end MathFinLib.BlackScholes.AmericanPut.Geometry
