/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailGauge
public import MathFinLib.Models.BlackScholes.American.Boundary.Comparison.ComparisonTail
public import MathFinLib.Probability.Analysis.Parabolic.Maximum

/-!
# Maximum comparison below the expiry wall

Initial and lateral data control the normalized difference on a moving strip.
The right lateral bound follows from the decay estimate for the ratio of the profiles.

## Main results

* `straightDifference_le_of_initial_le`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailMaximum.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Filter Boundary Boundary.Comparison
open scoped Topology ContDiff

/-- The high-dividend continuation comparison uses the same right-hand bound. -/
theorem TailSolution.straightDifference_right_negative {k h c d : ℝ} {p : ℝ → ℝ → ℝ}
    {b : ℝ → ℝ} (hp : TailSolution k h p b) (hc : 0 < c) (hd : d ≤ 0) :
    ∃ X : ℝ, 0 < X ∧ ∀ x, X ≤ x → ∀ t, 0 ≤ t → straightDifference p k h c d x t < 0 :=
  straightDifference_right_negative_of_price_bounds hp.rate_pos hp.dividend_nonneg hc hd
    (fun x t ht ↦ (putPayoff_nonneg x).trans (hp.dominates x t ht)) hp.bounded

private theorem tail_excess_nonneg {k h c ℓ z : ℝ} {f g : ℝ → ℝ}
    (hk : 0 < k) (hkh : k < h)
    (hf : ProfileData (k - h - 1 - c) k f)
    (hg : ProfileData (k - h - 1 + 2 - c) h g)
    (hc : 0 ≤ c) (hℓ : ℓ ≤ expiryWall k h) (hx : ℓ + z ≤ expiryWall k h) :
    0 ≤ excess f g ℓ z := by
  have hfs := hf.smooth
  have hgs := hg.smooth
  have hH : ContDiff ℝ ∞ (excess f g ℓ) := by unfold excess; fun_prop
  obtain ⟨hsum, hprod⟩ := roots_sum_product (β := k - h - 1 - c) hk.le
  obtain ⟨hzero, hslope⟩ := excess_initial hf hg ℓ
  apply ode_nonneg_of_factored_forcing (u := positiveRoot (k - h - 1 - c) k)
    (v := negativeRoot (k - h - 1 - c) k) hH (min_le_left 0 z) (le_max_left 0 z)
      hzero hslope ?_ ⟨min_le_right 0 z, le_max_right 0 z⟩
  intro y hy
  have hxy : ℓ + y ≤ expiryWall k h := by
    have hm : max 0 z ≤ expiryWall k h - ℓ := max_le (by linarith) (by linarith)
    linarith [hy.2.trans hm]
  have hw := Real.exp_le_exp.mpr hxy
  rw [wall_exp hk hkh] at hw
  have hforce := (le_div_iff₀ (hk.trans hkh)).mp hw
  have hpos := mul_nonneg (mul_nonneg hc (Real.exp_pos (ℓ + y)).le)
    (sub_nonneg.mpr (hg.ge_one y))
  rw [hsum, hprod]
  linarith [excess_equation rfl hf hg ℓ y]

/-- Both points used by the two-sided ODE comparison lie below the expiry wall. -/
theorem straightPrice_dominates {k h c d x t : ℝ}
    (hk : 0 < k) (hkh : k < h) (hc : 0 ≤ c) (hd : d ≤ expiryWall k h)
    (ht : 0 ≤ t) (hx : x ≤ expiryWall k h) :
    1 - Real.exp x ≤ straightPrice k h c d x t := by
  have hℓ : d - c * t ≤ expiryWall k h := (sub_le_self d (mul_nonneg hc ht)).trans hd
  have hcoord : d - c * t + (x + c * t - d) = x := by ring
  have hH := tail_excess_nonneg hk hkh (profile_data hk.le)
    (profile_data (hk.trans hkh).le) hc hℓ (show
      d - c * t + (x + c * t - d) ≤ expiryWall k h by rwa [hcoord])
  dsimp [excess] at hH
  rw [hcoord] at hH
  dsimp [straightPrice, price]
  linarith

variable {k h c d : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem straightDifference_boundary_nonpos (hp : TailSolution k h p b)
    (hc : 0 ≤ c) (hd : d ≤ expiryWall k h) {t : ℝ} (ht : 0 ≤ t) :
    straightDifference p k h c d (b t) t ≤ 0 := by
  have hb := hp.wall_bound t ht
  have hpfit : p (b t) t = 1 - Real.exp (b t) := by
    rcases eq_or_lt_of_le ht with he | he
    · rw [← he, hp.initial, putPayoff_of_nonpos]
      exact (hp.wall_bound 0 le_rfl).trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le
    · exact hp.exercise (b t) t he le_rfl
  have hbound := straightPrice_dominates hp.rate_pos hp.dividend_gt_rate hc hd ht hb
  apply div_nonpos_of_nonpos_of_nonneg _ ((profile_data hp.rate_pos.le).pos _).le
  change p (b t) t - straightPrice k h c d (b t) t ≤ 0
  exact sub_nonpos.mpr (hpfit.trans_le hbound)

/-- All nonnegative upper levels are preserved if they bound an entire time
slice. This is the no-positive-data branch of Step 4, including `a=0`. -/
theorem straightDifference_le_of_initial_le (hp : TailSolution k h p b)
    (hc : 0 < c) (hd : d ≤ expiryWall k h) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hinit : ∀ x, b a ≤ x → straightDifference p k h c d x a ≤ ε)
    {x T : ℝ} (haT : a ≤ T) (hx : b T ≤ x) :
    straightDifference p k h c d x T ≤ ε := by
  obtain ⟨X, hX, htail⟩ := hp.straightDifference_right_negative hc
    (hd.trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le)
  let R := max X x
  let v := straightDifference p k h c d
  let f := profile (k - h - 1 - c) k
  let g := profile (k - h - 1 + 2 - c) h
  have hf : ProfileData (k - h - 1 - c) k f := profile_data hp.rate_pos.le
  have hg : ProfileData (k - h - 1 + 2 - c) h g := profile_data hp.dividend_nonneg
  have hRpos : 0 < R := hX.trans_le (le_max_left _ _)
  have hb : ContinuousOn b (Icc a T) := hp.boundary_continuous.mono (fun _ ht ↦ ha.trans ht.1)
  have hR : ∀ t ∈ Icc a T, b t ≤ R := by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    exact ((hp.wall_bound t ht0).trans (wall_neg hp.rate_pos hp.dividend_gt_rate).le).trans
      hRpos.le
  have hv : ContinuousOn (fun z : ℝ × ℝ ↦ v z.1 z.2 - ε) (movingStrip b R a T) :=
    ((normalizedDifference_continuousOn (d := d) hp hf hg).mono
      (show movingStrip b R a T ⊆ {z | 0 ≤ z.2} from fun _ ht ↦ ha.trans ht.1)).sub
      continuousOn_const
  have hdt (y t : ℝ) (hat : a < t) (_ : t ≤ T) (hby : b t < y) (_ : y < R) :
      DifferentiableAt ℝ (fun s ↦ v y s - ε) t := by
    have hs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ v z.1 z.2) (y,t) :=
      (normalizedDifference_contDiffAt hp hf hg (ha.trans_lt hat) hby).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact ((hs.comp t (show ContDiffAt ℝ 2 (fun s : ℝ ↦ (y,s)) t by fun_prop)).differentiableAt
      (by norm_num)).sub_const ε
  have hresult := parabolic_maximum (u := fun y t ↦ v y t - ε)
    (D := fun y t ↦ k - h - 1 + 2 * deriv f (y + c * t - d) / f (y + c * t - d))
    hb hR hv hdt
    (fun y t hat _ hby _ ↦ (normalizedDifference_shifted_equation (ε := ε)
      hp hf hg (ha.trans_lt hat) hby).le)
    (fun y hby _ ↦ sub_nonpos.mpr (hinit y hby))
    (fun t hat _ ↦ sub_nonpos.mpr
      ((straightDifference_boundary_nonpos hp hc.le hd (ha.trans hat)).trans hε))
    (fun t hat _ ↦ sub_nonpos.mpr
      ((htail R (le_max_left _ _) t (ha.trans hat)).le.trans hε))
    (x,T) ⟨haT, le_rfl, hx, le_max_right _ _⟩
  exact sub_nonpos.mp hresult

/-- The positive point required in Step 5 exists at every earlier time slice
if a positive continuation value exists later. No zero-count premise is used. -/
theorem straightDifference_positive_at_earlier_time (hp : TailSolution k h p b)
    (hc : 0 < c) (hd : d ≤ expiryWall k h) {a T x : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hx : b T ≤ x) (hpos : 0 < straightDifference p k h c d x T) :
    ∃ y, b a < y ∧ 0 < straightDifference p k h c d y a := by
  by_contra hn
  push Not at hn
  have hinit (y : ℝ) (hy : b a ≤ y) : straightDifference p k h c d y a ≤ 0 := by
    rcases eq_or_lt_of_le hy with he | he
    · rw [← he]
      exact straightDifference_boundary_nonpos hp hc.le hd ha
    · exact hn y he
  have := straightDifference_le_of_initial_le hp hc hd ha le_rfl hinit haT hx
  linarith

end MathFinLib.BlackScholes.AmericanPut.Geometry
