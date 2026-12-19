/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.CompleteMonotonicity.Approximation
public import MathFinLib.Probability.Analysis.CompleteMonotonicity.NormalFamily
public import MathFinLib.Probability.Analysis.CompleteMonotonicity.IntegralLimit

/-!
# A Pick extension from complete monotonicity

Finite positive-mixture approximations yield a Pick extension of the tail transform.

## Main results

* `CompletelyMonotoneFrom.lowerPick`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickObstruction.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFinLib.CompleteMonotonicity

open MathFinLib.BlackScholes.AmericanPut.Hyper
open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {T C : ℝ} {f : ℝ → ℝ}

theorem lowerPick_of_approximation {A : ℕ → ℕ → ℝ} (hb : MixtureBound A C)
    (hf : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ mixSum A n t) atTop (𝓝 (f t))) :
    HasLowerPick f := by
  obtain ⟨P,L,hL,hLa,hP,hs,hlim⟩ := mix_normal hb
  refine ⟨P,hP,hs,?_⟩
  intro z hz hz'
  exact tendsto_nhds_unique (hlim z hz) ((mix_converges hb hf hz').mono_left hLa)

theorem CompletelyMonotoneFrom.lowerPick (hf : CompletelyMonotoneFrom f T) :
    HasLowerPick (fun t ↦ f (T+t)) := by
  obtain ⟨_,_,hb,hg⟩ := cm_approximation hf
  exact lowerPick_of_approximation hb hg

end MathFinLib.CompleteMonotonicity
