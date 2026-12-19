/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.Tauberian.Average
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Edge.Put
public import MathFinLib.Models.BlackScholes.American.LateMaturity.MixedTail

/-!
# The pointwise sharp tail of the stopping boundary

For the canonical put with `k > 0` and `h ≥ 0`, let `ρ = speed k h ^ 2` and let `u` be the log
gap of the exercise boundary above its perpetual level. The weighted gap
`t^(3/2) exp (ρ t) u t` converges as `t → ∞` to `putEdge k h > 0`.

## Main definitions

* `putEdge k h`: the real part of the edge coefficient of the first sheet, the amplitude of the
  tail of the log gap.

## Main results

* `edge_put_fourier`: the scaled log gap has an edge branch with germ the first sheet.
* `logGap_firstEdgeAsymptotic`: `t^(3/2) exp (ρ t) u t → putEdge k h`.
* `putEdge_pos`: `putEdge k h > 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, exercise boundary, asymptotics, Tauberian theorem, finite differences, MSC 35R35,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

open Geometry Stopping
variable {k h : ℝ}

/-- The amplitude of the tail of the log gap: the real part of the edge coefficient of the first
sheet, in normalized time. -/
def putEdge (k h : ℝ) : ℝ :=
  (edgeCoefficient (firstSheet k h (balanceEntire k h))).re

theorem edge_put_fourier (hk : 0 < k) (hh : 0 ≤ h) :
    EdgeBranch (edgeSignal (speed k h ^ 2) (realLogGap k h))
      (firstSheet k h (balanceEntire k h)) := by
  obtain ⟨hm,_,_,⟨_,hb⟩,hi⟩ := edge_put_bounds hk hh
  refine edge_transfer ?_ hi hb ?_ (pow_pos (speed_pos hk h) 2)
    (edge_put_analytic hk hh) (edge_put_match hk hh)
  · unfold edgeSignal
    apply Measurable.ite measurableSet_Ioi _ measurable_const
    exact Complex.measurable_ofReal.comp
      (((measurable_const.mul measurable_id').exp).mul hm)
  · intro t ht
    simp [edgeSignal,not_lt.mpr ht]

theorem logGap_firstEdgeAsymptotic (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (fun t => tailWeight (speed k h ^ 2) t * realLogGap k h t)
      atTop (𝓝 (putEdge k h)) := by
  obtain ⟨hm,hf,hp,⟨_,hb⟩,hi⟩ := edge_put_bounds hk hh
  have hu := edge_tauberian (pow_pos (speed_pos hk h) 2) hf hm hp hb hi
    (edge_put_fourier hk hh)
  have hratio := (rayWeight_ratio (3/2) 1).inv₀ one_ne_zero
  rw [inv_one] at hratio
  rw [putEdge]
  have hlim := hratio.mul hu
  rw [one_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp' : 0 < t := zero_lt_one.trans ht
  have he : rayWeight (3/2) (t-1) = t * Real.sqrt t := by
    rw [rayWeight, max_eq_left (sub_nonneg.mpr ht.le),
      show 1+(t-1) = t by ring, show (3/2:ℝ) = 1 + 1/2 by ring,
      Real.rpow_add hp',Real.rpow_one,Real.sqrt_eq_rpow]
  have hn : rayWeight (3/2) t ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith [le_max_right t (0:ℝ)] : 0 < 1 + max t 0) _).ne'
  rw [he,edgeSignal,ite_eq_left hp',Complex.ofReal_re,edgeWeight,tailWeight,inv_div]
  field_simp

theorem putEdge_pos (hk : 0 < k) (hh : 0 ≤ h) : 0 < putEdge k h := by
  obtain ⟨c,hc,hl⟩ := exists_pos_le_weighted_logGap hk hh
  refine hc.trans_le (ge_of_tendsto (logGap_firstEdgeAsymptotic hk hh) ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact hl t ht (zero_lt_one.trans_le ht)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
