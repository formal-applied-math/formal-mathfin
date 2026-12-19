/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Core

/-! # Continuity of the inverse hitting time, including inactive levels

The inverse hitting time `τ` of layer data is continuous at every positive level. This includes
levels the gap never crosses, where `τ` is zero.

## Main results

* `Data.tau_continuousAt`: `D.τ` is continuous at every `y > 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

hitting time, inverse function, continuity, free boundary, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall.Data

open Filter Set
open scoped Topology

theorem tau_continuousAt (D : Data) {y : ℝ} (hy : 0 < y) : ContinuousAt D.τ y := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with hn | hn
    · exact Eventually.of_forall fun x => hn.trans_le (D.nonneg x)
    obtain ⟨s, has, hs⟩ := exists_between ha
    have hsp := hn.trans_lt has
    have hF := (D.before hy hsp).mp hs
    filter_upwards [eventually_gt_nhds hy, eventually_lt_nhds hF] with x hx hfx
    exact has.trans ((D.before hx hsp).mpr hfx)
  · intro b hb
    have hbp := (D.nonneg y).trans_lt hb
    have hF := (D.east hy hbp).mp hb
    filter_upwards [eventually_gt_nhds hy, eventually_gt_nhds hF] with x hx hfx
    exact (D.east hx hbp).mpr hfx

end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall.Data
