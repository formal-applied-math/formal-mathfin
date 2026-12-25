/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.BermudanConvergence

/-! # Reindexing capped physical-time exercise grids

The capped grid times are a strictly increasing finite schedule, so this is a case of the rules on
a finite schedule (`Grid/SampledRules.lean`). The possibly shorter last interval and maturity zero
are included.

## Main definitions

* `gridReward`: the put reward collected at the deterministic capped grid time `min (i*δ) T`.

## Main results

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

variable {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T δ : ℝ≥0}

/-- **Stopping at the dates of the grid is stopping in discrete time.** For any reward `Z` and
`0 < δ`, the value over the rules valued in `exerciseGrid T δ` is the discrete `stoppingValue` of
the reward sampled at the capped grid times, for `cappedGridFiltration` and the horizon
`⌈T/δ⌉₊`. This is `stoppingValue_valuedIn_range` for the schedule of the capped grid times. -/
theorem stoppingValue_valuedIn_exerciseGrid (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (hδ : 0 < δ) :
    stoppingValue P 𝓕 Z T (StoppingRule.valuedIn 𝓕 T (exerciseGrid T δ)) =
      stoppingValue P (cappedGridFiltration 𝓕 T δ) (fun i => Z (cappedGridTime T δ i)) ⌈T/δ⌉₊ := by
  have he : StrictMono fun k : Fin (⌈T/δ⌉₊+1) => cappedGridTime T δ k := by
    intro a b hab
    have hab' : (a : ℕ) < b := hab
    have ha : (a : ℕ) < ⌈T/δ⌉₊ := lt_of_lt_of_le hab' (Nat.le_of_lt_succ b.2)
    have h1 : ((a : ℕ) : ℝ≥0)*δ < T := (lt_div_iff₀ hδ).mp (Nat.lt_ceil.mp ha)
    change min (((a : ℕ) : ℝ≥0)*δ) T < min (((b : ℕ) : ℝ≥0)*δ) T
    rw [min_eq_left h1.le]
    exact lt_min (mul_lt_mul_of_pos_right (by exact_mod_cast hab') hδ) h1
  have heT : (fun k : Fin (⌈T/δ⌉₊+1) => cappedGridTime T δ k) (Fin.last _) = T := by
    simpa only [Fin.val_last] using cappedGridTime_ceil T hδ
  have hr : (exerciseGrid T δ : Set ℝ≥0) =
      Set.range fun k : Fin (⌈T/δ⌉₊+1) => cappedGridTime T δ k := by
    ext t
    simp only [exerciseGrid, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, mem_range]
    exact ⟨fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩, fun ⟨k, h⟩ => ⟨k, k.2, h⟩⟩
  have hs : sampleTimes (fun k : Fin (⌈T/δ⌉₊+1) => cappedGridTime T δ k) = cappedGridTime T δ := by
    funext n
    change cappedGridTime T δ (Fin.clamp n ⌈T/δ⌉₊ : ℕ) = cappedGridTime T δ n
    rw [Fin.coe_clamp]
    rcases le_total n ⌈T/δ⌉₊ with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, cappedGridTime_ceil T hδ]
      exact le_antisymm ((cappedGridTime_ceil T hδ).symm.le.trans (cappedGridTime_mono T δ h))
        (min_le_right _ _)
  have key : ∀ (s : ℕ → ℝ≥0) (hs' : Monotone s), s = cappedGridTime T δ →
      stoppingValue P (ContinuousMarket.sampledFiltration 𝓕 hs') (fun n => Z (s n)) ⌈T/δ⌉₊ =
        stoppingValue P (cappedGridFiltration 𝓕 T δ) (fun i => Z (cappedGridTime T δ i))
          ⌈T/δ⌉₊ := by
    rintro s hs' rfl
    rfl
  rw [hr]
  exact (stoppingValue_valuedIn_range he heT P Z).trans (key _ _ hs)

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
