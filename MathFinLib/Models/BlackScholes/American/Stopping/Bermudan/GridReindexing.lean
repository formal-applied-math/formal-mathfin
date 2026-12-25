/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.BermudanConvergence

/-! # Reindexing capped physical-time exercise grids

Both conversions preserve the original filtration's information at the actual
exercise time. The possibly shorter last interval and maturity zero are included.

## Main definitions

* `gridReward`: the put reward collected at the deterministic capped grid time `min (i*δ) T`.

## Main results

* `rounded_grid_time_eq`: for `0 < δ` and `t` in the exercise grid, rounding `t` up to a
  multiple of `δ` and capping at `T` returns `t`.
* `StoppingRule.toGridIndexRule_time`: for `0 < δ` and a rule `θ` valued in the exercise grid,
  reading `θ` as a grid-index rule and back gives `θ.time`.
* `stoppingValue_valuedIn_exerciseGrid`: for `0 < δ` and any reward, the value over the rules valued
  in the exercise grid is the discrete `stoppingValue` of the sampled reward on
  `cappedGridFiltration` with horizon `⌈T/δ⌉₊`; `gridValue_eq_discreteValue` is the put.

## Tags

grid reindexing, capped grid, physical time, discrete value, exercise grid, MSC 60G40, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

theorem rounded_grid_time_eq {T δ t : ℝ≥0} (hδ : 0 < δ) (ht : t ∈ exerciseGrid T δ) :
    min ((⌈t/δ⌉₊ : ℝ≥0)*δ) T = t := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  by_cases hj : (j : ℝ≥0)*δ ≤ T
  · simp [cappedGridTime,min_eq_left hj,hδ.ne']
  · have hT : T ≤ (⌈T/δ⌉₊ : ℝ≥0)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (T/δ))
    simp only [cappedGridTime,min_eq_right (le_of_not_ge hj),min_eq_right hT]

variable {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T δ : ℝ≥0}

theorem _root_.MathFinLib.StoppingRule.toGridIndexRule_time (θ : StoppingRule 𝓕 T)
    (hθ : θ ∈ StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ)) (hδ : 0 < δ) (ω : Ω) :
    cappedGridTime T δ ((θ.toGridIndexRule hδ).time ω) = θ.time ω :=
  rounded_grid_time_eq hδ (hθ ω)

/-- **Stopping at the dates of the grid is stopping in discrete time.** For any reward `Z` and
`0 < δ`, the value over the rules valued in `exerciseGrid T δ` is the discrete `stoppingValue` of
the reward sampled at the capped grid times, for `cappedGridFiltration` and the horizon
`⌈T/δ⌉₊`. -/
theorem stoppingValue_valuedIn_exerciseGrid (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (hδ : 0 < δ) :
    stoppingValue P 𝓕 Z T (StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ)) =
      stoppingValue P (cappedGridFiltration 𝓕 T δ) (fun i => Z (cappedGridTime T δ i)) ⌈T/δ⌉₊ := by
  unfold stoppingValue
  congr 1
  ext v
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    refine ⟨θ.toGridIndexRule hδ,mem_univ _,?_⟩
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    simp only [θ.toGridIndexRule_time hθ hδ ω]
  · rintro ⟨η,-,rfl⟩
    exact ⟨η.toPhysicalRule hδ,η.toPhysicalRule_mem_grid hδ,rfl⟩

/-- The put reward collected at the deterministic capped grid time `min (i*δ) T`. -/
noncomputable def gridReward (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (T δ : ℝ≥0)
    (i : ℕ) : Ω → ℝ :=
  putRewardAt W K r q σ S (cappedGridTime T δ i)

theorem gridValue_eq_discreteValue (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (K r q σ S : ℝ) (hδ : 0 < δ) :
    gridAmericanPutValue P 𝓕 W K r q σ S T δ =
      stoppingValue P (cappedGridFiltration 𝓕 T δ) (gridReward W K r q σ S T δ) ⌈T/δ⌉₊ :=
  stoppingValue_valuedIn_exerciseGrid P _ hδ

end MathFinLib.BlackScholes.AmericanPut.Stopping
