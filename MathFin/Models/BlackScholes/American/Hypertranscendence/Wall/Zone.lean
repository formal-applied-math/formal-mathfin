/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Estimates
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Travel
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Hol

/-! # One radial domain for local and global continuation

The domain `zone ρ T δ` is open and radial. A `Candidate` on a set `E` is a continuous function
with a weighted bound whose radial integral `travel ρ T U` is continuous on `E`. Candidates give
motion and smallness bounds for `travel`, for single functions and for differences.

## Main definitions

* `Candidate E ρ T M U`: `U` and `travel ρ T U` are continuous on `E`, and `Bounded E M U`.

## Main results

* `small_mono`, `small_le`: `small` is monotone and at most `1`.
* `zone_open`, `zone_radial`: `zone ρ T δ` is open and radial.
* `Candidate.of_hol`: on an open radial set, a complex differentiable `U` with `Bounded E M U`
  is a candidate.
* `Candidate.motion`: for `ρ > 0` and `M ≥ 0`, `travel ρ T U` has motion constant
  `2 exp (-ρ T) M`.
* `travel_small`: for `ρ > 0`, `M ≥ 0` and continuous `U` with `Bounded E M U` on a radial
  subset `E` of `zone ρ T δ`, `‖travel ρ T U w‖ ≤ 2 δ M small ‖w‖` on `E`.
* `Candidate.sub_motion`, `Candidate.sub_small`: the same bounds for the difference of the
  radial integrals of two candidates, with `M` replaced by a weighted bound `r` on `U - W`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

radial domain, holomorphic continuation, weighted bound, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {E : Set ℂ} {ρ T δ r s M : ℝ} {U W : ℂ → ℂ}

theorem small_mono (hrs : r ≤ s) : small r ≤ small s :=
  Real.sqrt_le_sqrt (min_le_min_right _ hrs)

theorem small_le (r : ℝ) : small r ≤ 1 :=
  (Real.sqrt_le_sqrt (min_le_right r 1)).trans_eq Real.sqrt_one

theorem zone_open (ρ T δ : ℝ) : IsOpen (zone ρ T δ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (show Continuous (fun w : ℂ => Real.exp (-ρ*T) * small ‖w‖) by
      unfold small; fun_prop) (continuous_const (y := δ)))

theorem zone_radial (ρ T δ : ℝ) : Radial (zone ρ T δ) := by
  refine ⟨fun {_} hw => hw.1, ?_⟩
  intro w hw t ht
  have hp := hw.1
  have h : ‖(t:ℂ)*w‖ ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact ⟨by simpa using mul_pos ht.1 hp,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (small_mono h) (Real.exp_pos _).le) hw.2⟩

theorem Smooth.cont (h : Smooth E U) : ContinuousOn U E :=
  fun _ hw => (h hw).continuousAt.continuousWithinAt

theorem Bounded.restrict {S : Set ℂ} (h : Bounded E M U) (hs : S ⊆ E) : Bounded S M U :=
  fun _ hw => h (hs hw)

/-- `U` is continuous on `E` with `Bounded E M U`, and its radial integral `travel ρ T U` is
continuous on `E`. -/
structure Candidate (E : Set ℂ) (ρ T M : ℝ) (U : ℂ → ℂ) : Prop where
  cont : ContinuousOn U E
  bound : Bounded E M U
  path : ContinuousOn (travel ρ T U) E

theorem Candidate.restrict {S : Set ℂ} (h : Candidate E ρ T M U) (hs : S ⊆ E) :
    Candidate S ρ T M U := ⟨h.cont.mono hs,h.bound.restrict hs,h.path.mono hs⟩

theorem Candidate.of_hol (ho : IsOpen E) (he : Radial E) (hu : Smooth E U)
    (hb : Bounded E M U) :
    Candidate E ρ T M U := ⟨hu.cont,hb,(travel_smooth ho he hu hb).cont⟩

theorem Candidate.motion (hu : Candidate E ρ T M U) (hr : 0 < ρ) (hm : 0 ≤ M)
    (he : Radial E) : Motion E (2 * Real.exp (-ρ*T) * M) (travel ρ T U) :=
  fun _ hw => (travel_est hr hm he hu.cont hu.bound hw).2

theorem travel_small (hr : 0 < ρ) (hm : 0 ≤ M) (he : Radial E) (hez : E ⊆ zone ρ T δ)
    (hc : ContinuousOn U E) (hb : Bounded E M U) {w : ℂ} (hw : w ∈ E) :
    ‖travel ρ T U w‖ ≤ 2*δ*M * small ‖w‖ := by
  have hs : 0 ≤ small ‖w‖ := Real.sqrt_nonneg _
  have hs' : min ‖w‖ 1 = small ‖w‖ * small ‖w‖ :=
    (Real.mul_self_sqrt (le_min (norm_nonneg _) zero_le_one)).symm
  apply (travel_est hr hm he hc hb (T := T) hw).1.trans
  rw [hs']
  linarith [mul_le_mul_of_nonneg_right (hez hw).2.le (mul_nonneg hm hs)]

theorem Candidate.sub_motion (hu : Candidate E ρ T M U) (hv : Candidate E ρ T M W)
    (hr : 0 < ρ) (he : Radial E) (hd : 0 ≤ r) (hb : Bounded E r (U-W)) :
    Motion E (2 * Real.exp (-ρ*T) * r) (travel ρ T U - travel ρ T W) := by
  intro w hw t ht
  have H := (travel_est hr hd he (hu.cont.sub hv.cont) hb (T := T) hw).2 t ht
  unfold hover at *
  rw [travel_sub he hu.cont hv.cont hw hu.bound hv.bound,
      travel_sub he hu.cont hv.cont (he.seg hw t ⟨ht.1,ht.2.le⟩) hu.bound hv.bound] at H
  exact H

theorem Candidate.sub_small (hu : Candidate E ρ T M U) (hv : Candidate E ρ T M W)
    (hr : 0 < ρ) (he : Radial E) (hez : E ⊆ zone ρ T δ) (hd : 0 ≤ r)
    (hb : Bounded E r (U-W)) {w : ℂ} (hw : w ∈ E) :
    ‖travel ρ T U w - travel ρ T W w‖ ≤ 2*δ*r * small ‖w‖ := by
  rw [← travel_sub he hu.cont hv.cont hw hu.bound hv.bound]
  exact travel_small hr hd he hez (hu.cont.sub hv.cont) hb hw

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
