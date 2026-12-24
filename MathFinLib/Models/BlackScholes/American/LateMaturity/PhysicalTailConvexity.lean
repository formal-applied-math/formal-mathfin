/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailClock
public import MathFinLib.Models.BlackScholes.American.LateMaturity.StrictLogConvexity
public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailUsual
public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice

/-!
# Strict convexity of the put exercise boundary beyond an explicit maturity

The interest rate, dividend yield, and volatility give an explicit sufficient deadline
for strict convexity of both the exercise boundary and its logarithm in original market units.
The deadline is zero when the dividend yield is at most the rate.

## Main definitions

* `physicalDeadline`: the normalized recovery deadline rescaled by `σ²/2`.

## Main results

* `physical_strict_recovery`: both physical boundaries are strictly convex after the deadline.
* `brownianUsualMarketExerciseBoundary_strictConvexOn_afterDeadline`: the same result for
  the market's exercise boundary.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailUsual.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Set Stopping Boundary

noncomputable section

variable {K r q σ : ℝ}

/-- A sufficient maturity deadline in the original model units. -/
def physicalDeadline (r q σ : ℝ) : ℝ :=
  recoveryDeadline (normalizedRate r σ) (normalizedRate q σ) / (σ ^ 2 / 2)

/-- When the dividend yield is at most the rate, the sufficient deadline is zero. -/
theorem physicalDeadline_eq_zero (hqr : q ≤ r) : physicalDeadline r q σ = 0 := by
  have h : normalizedRate q σ ≤ normalizedRate r σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqr (by norm_num)) (sq_nonneg σ)
  simp [physicalDeadline, recoveryDeadline, h]

private theorem physical_strict_transfer {S : Set ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (hS : S ⊆ Ioi 0) (hc : Convex ℝ S)
    (hb : StrictConvexOn ℝ ((fun t : ℝ ↦ σ^2/2*t) '' S)
      (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ))) :
    StrictConvexOn ℝ S (physicalLog K r q σ) ∧
    StrictConvexOn ℝ S (physicalStock K r q σ) := by
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  have hp {τ : ℝ} (hτ : τ ∈ S) : physicalLog K r q σ τ =
      canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ) :=
    brownianUsualLogBoundary_normalization hK hr.le hσ (hS hτ)
  have hl : StrictConvexOn ℝ S (physicalLog K r q σ) := by
    refine ⟨hc,?_⟩
    intro x hx y hy hxy a b hax hby hab
    have hn : σ^2/2*x ≠ σ^2/2*y := fun he ↦ hxy (mul_left_cancel₀ ha.ne' he)
    have he := hb.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hn hax hby hab
    rw [hp (hc hx hy hax.le hby.le hab),hp hx,hp hy]
    simpa only [smul_eq_mul,mul_add,mul_left_comm] using he
  have hs : StrictAntiOn (physicalLog K r q σ) S := by
    intro s hs t ht hst
    rw [hp hs,hp ht]
    exact canonicalLogBoundary_strictAntiOn_pos hk hh (mul_pos ha (hS hs)) (mul_pos ha (hS ht))
      (mul_lt_mul_of_pos_left hst ha)
  have he := strictConvexOn_exp_of_convex_injective hl.convexOn hs.injOn
  refine ⟨hl,hc,?_⟩
  have hstock {τ : ℝ} (hτ : τ ∈ S) : physicalStock K r q σ τ =
      K * Real.exp (physicalLog K r q σ τ) := by
    rw [physicalStock,hp hτ]
    exact physical_normalization hK hr hq hσ (hS hτ)
  intro x hx y hy hxy a b hax hby hab
  have hi := mul_lt_mul_of_pos_left (he.2 hx hy hxy hax hby hab) hK
  rw [hstock (hc hx hy hax.le hby.le hab),hstock hx,hstock hy]
  simpa only [smul_eq_mul,mul_add,mul_left_comm] using hi

theorem physical_strict_recovery (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ)) (physicalLog K r q σ) ∧
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ)) (physicalStock K r q σ) := by
  have hk := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  apply physical_strict_transfer hK hr hq hσ
    (Ioi_subset_Ioi (div_nonneg (recoveryDeadline_nonneg hk _) ha.le)) (convex_Ioi _)
  have hconv := canonicalLogBoundary_convexOn_after_recoveryDeadline hk hh
  have hstrict := canonicalLogBoundary_strictConvexOn_of_convexOn hk hh
    (Ioi_subset_Ioi (recoveryDeadline_nonneg hk _)) hconv
  apply hstrict.subset _
    ((convex_Ioi _).linear_image (LinearMap.mul ℝ ℝ (σ^2/2)))
  rintro _ ⟨t, ht, rfl⟩
  exact (div_lt_iff₀' ha).mp ht

/-- The exercise boundary and its normalized logarithm in the usual-filtration market
are strictly convex beyond the sufficient physical maturity deadline. -/
theorem brownianUsualMarketExerciseBoundary_strictConvexOn_afterDeadline
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ))
      (fun τ : ℝ ↦ Real.log (brownianUsualMarketExerciseBoundary K r q σ τ.toNNReal / K)) ∧
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ))
      (fun τ : ℝ ↦ brownianUsualMarketExerciseBoundary K r q σ τ.toNNReal) := by
  have h := physical_strict_recovery hK hr hq hσ
  unfold physicalLog physicalStock at h
  simpa only [brownianUsualMarketExerciseBoundary_eq] using h

end

end MathFinLib.BlackScholes.AmericanPut.Geometry
