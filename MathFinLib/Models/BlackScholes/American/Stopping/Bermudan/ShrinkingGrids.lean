/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.UsualGridMarkov

/-! # Convergence along any positive shrinking exercise mesh

Time rescaling changes the mesh `1/(n+1)` to a constant multiple of it. The grid values converge
for every positive mesh tending to zero (`gridValue_tendsto_americanValue`), with no nesting
assumption and no classical pricing contract, and so do the Brownian grid prices.

## Main results

* `brownianGridPrice_tendsto_usual_of_mesh`: for `0 ≤ K`, `0 ≤ r` and positive meshes `δ n → 0`,
  the Brownian grid price converges to the usual-filtration Brownian American put price at
  spot `exp x`.

## Tags

mesh refinement, exercise grid, Bermudan convergence,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

theorem brownianGridPrice_tendsto_usual_of_mesh {K r q σ : ℝ} {δ : ℕ → ℝ≥0}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (T : ℝ≥0) (x : ℝ)
    (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => brownianGridPrice K r q σ T (δ n) x) atTop
      (𝓝 (brownianUsualAmericanPut K r q σ (Real.exp x) T)) := by
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have he : (fun n => brownianGridPrice K r q σ T (δ n) x) =
      fun n => gridAmericanPutValue μ brownianUsualFiltration brownian
        K r q σ (Real.exp x) T (δ n) :=
    funext (fun n => brownianGridPrice_eq_usualGridValue hK hr T (hδ n) x)
  rw [he]
  exact gridValue_tendsto_americanValue brownian_completed_measurable continuous_brownian
    hK hr (Real.exp_pos x).le hδ hlim

end MathFinLib.BlackScholes.AmericanPut.Stopping
