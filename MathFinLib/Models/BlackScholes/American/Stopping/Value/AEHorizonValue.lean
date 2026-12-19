/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Value.ExerciseRegion

/-! # Almost-sure versus pointwise finite-horizon stopping rules

The financial convention permits a stopping time to exceed maturity on a
null set. Clipping at maturity gives a pointwise bounded rule with the same
reward almost everywhere. Consequently the stopping value and exercise
threshold are unchanged. No PDE or boundary regularity is used.

## Main definitions

* `AEBoundedRule`: a stopping time for `𝓕`, valued in `WithTop ℝ≥0`, that is bounded by the
  horizon `T` only `P`-almost surely.
* `AEBoundedRule.finiteTime`: the stopping time read in `ℝ≥0`; its value at infinity is
  immaterial because infinity occurs only on a null set.
* `AEBoundedRule.clip`: the rule truncated at the horizon, a pointwise bounded `StoppingRule`.
* `toAEBoundedRule`: a pointwise bounded rule read as an almost-surely bounded one.
* `aeStoppingValue`: the supremum of the expected payoffs of a process over almost-surely bounded
  rules.
* `aeAmericanPutValue`: `aeStoppingValue` of the discounted put payoff process.
* `aeExerciseThreshold`: the supremum of the spots `S ∈ [0, K]` at which `aeAmericanPutValue`
  equals the immediate payoff `K − S`.

## Main results

* `clip_integral`: clipping an almost-surely bounded rule at the horizon does not change the
  expected payoff of any process.
* `aeStoppingValue_eq`: `aeStoppingValue P 𝓕 Z T = stoppingValue P 𝓕 Z T`.
* `aeAmericanPutValue_eq`: `aeAmericanPutValue` is `americanPutValue`.
* `aeExerciseThreshold_eq`: `aeExerciseThreshold` is `exerciseThreshold`.

## References

* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006],
  Ch. I

## Tags

almost-sure stopping time, finite horizon, exercise threshold, stopping value, clipping at maturity,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A stopping time for `𝓕`, valued in `WithTop ℝ≥0`, that is bounded by the horizon `T`
only `P`-almost surely. -/
structure AEBoundedRule (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (T : ℝ≥0) where
  /-- The stopping time, possibly infinite. -/
  time : Ω → WithTop ℝ≥0
  stopping : IsStoppingTime 𝓕 time
  ae_le_horizon : ∀ᵐ ω ∂P, time ω ≤ T

namespace AEBoundedRule

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T : ℝ≥0}

/-- The value at infinity is immaterial, since infinity occurs only on a null set. -/
noncomputable def finiteTime (θ : AEBoundedRule P 𝓕 T) (ω : Ω) : ℝ≥0 :=
  (θ.time ω).untopD 0

/-- The rule truncated at the horizon: the pointwise bounded rule with time
`min (θ.time ω) T`. -/
noncomputable def clip (θ : AEBoundedRule P 𝓕 T) : StoppingRule 𝓕 T :=
  StoppingRule.ofWithTop (fun ω => min (θ.time ω) T)
    (θ.stopping.min_const T) (fun ω => min_le_right (θ.time ω) T)

theorem clip_time_coe (θ : AEBoundedRule P 𝓕 T) (ω : Ω) :
    ((θ.clip.time ω : ℝ≥0) : WithTop ℝ≥0) = min (θ.time ω) T :=
  StoppingRule.ofWithTop_coe_time _ _ _ ω

theorem clip_time_coe_ae_eq (θ : AEBoundedRule P 𝓕 T) :
    (fun ω => ((θ.clip.time ω : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P] θ.time := by
  filter_upwards [θ.ae_le_horizon] with ω hω
  rw [θ.clip_time_coe,min_eq_left hω]

theorem clip_time_ae_eq (θ : AEBoundedRule P 𝓕 T) : θ.clip.time =ᵐ[P] θ.finiteTime := by
  filter_upwards [θ.clip_time_coe_ae_eq] with ω hω
  have he := congrArg (fun x : WithTop ℝ≥0 => x.untopD 0) hω
  simpa only [WithTop.untopD_coe,finiteTime] using he

/-- Clipping at the horizon does not change the expected payoff of any process `Z`. -/
theorem clip_integral (θ : AEBoundedRule P 𝓕 T) (Z : ℝ≥0 → Ω → ℝ) :
    (∫ ω, Z (θ.clip.time ω) ω ∂P) = ∫ ω, Z (θ.finiteTime ω) ω ∂P :=
  integral_congr_ae (θ.clip_time_ae_eq.mono fun ω hω ↦ congrArg (Z · ω) hω)

end AEBoundedRule

section ToAEBoundedRule

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T : ℝ≥0}

/-- A pointwise bounded rule read as an almost-surely bounded one. -/
def _root_.MathFinLib.StoppingRule.toAEBoundedRule (θ : StoppingRule 𝓕 T) : AEBoundedRule P 𝓕 T
    where
  time := fun ω => θ.time ω
  stopping := θ.stopping
  ae_le_horizon := Filter.Eventually.of_forall (fun ω => WithTop.coe_le_coe.mpr (θ.le_horizon ω))

theorem _root_.MathFinLib.StoppingRule.toAEBoundedRule_finiteTime (θ : StoppingRule 𝓕 T) :
    (θ.toAEBoundedRule (P := P)).finiteTime = θ.time := by
  funext ω
  simp only [AEBoundedRule.finiteTime,StoppingRule.toAEBoundedRule,WithTop.untopD_coe]

end ToAEBoundedRule

/-- The value of the payoff process `Z` over almost-surely bounded rules: the supremum of the
expected payoffs `∫ Z (θ.finiteTime ω) ω`.

Like `stoppingValue` this is Mathlib's junk-valued `sSup` and Bochner integral: it is the
optimal-stopping value only when the rule class is nonempty and the expected payoffs are
integrable and bounded above (`aeStoppingValue_eq` identifies it with `stoppingValue`). -/
noncomputable def aeStoppingValue (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ :=
  sSup (range fun θ : AEBoundedRule P 𝓕 T => ∫ ω, Z (θ.finiteTime ω) ω ∂P)

/-- Clipping at the horizon and reading a bounded rule as an almost-surely bounded one realise
the same expected payoffs, so the almost-sure value is `stoppingValue`. -/
theorem aeStoppingValue_eq (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : aeStoppingValue P 𝓕 Z T = stoppingValue P 𝓕 Z T := by
  unfold aeStoppingValue stoppingValue
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨θ,rfl⟩
    exact ⟨θ.clip,mem_univ _,θ.clip_integral Z⟩
  · rintro _ ⟨θ,-,rfl⟩
    refine ⟨θ.toAEBoundedRule,?_⟩
    change (∫ ω, Z ((θ.toAEBoundedRule (P := P)).finiteTime ω) ω ∂P) = _
    rw [θ.toAEBoundedRule_finiteTime]

/-- The American put value over almost-surely bounded rules: `aeStoppingValue` of the discounted
put payoff process. -/
noncomputable def aeAmericanPutValue (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (T : ℝ≥0) : ℝ :=
  aeStoppingValue P 𝓕 (putRewardAt W K r q σ S) T

/-- The almost-sure American put value is `americanPutValue`. -/
theorem aeAmericanPutValue_eq (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (T : ℝ≥0) :
    aeAmericanPutValue P 𝓕 W K r q σ S T = americanPutValue P 𝓕 W K r q σ S T :=
  aeStoppingValue_eq P 𝓕 _ T

/-- Supremum of the spots `S` in `[0,K]` at which `aeAmericanPutValue` equals the immediate
payoff `K-S`. -/
noncomputable def aeExerciseThreshold (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (K r q σ : ℝ) (T : ℝ≥0) : ℝ :=
  sSup {S | 0 ≤ S ∧ S ≤ K ∧ aeAmericanPutValue P 𝓕 W K r q σ S T = K-S}

theorem aeExerciseThreshold_eq (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (K r q σ : ℝ) (T : ℝ≥0) :
    aeExerciseThreshold P 𝓕 W K r q σ T = exerciseThreshold P 𝓕 W K r q σ T := by
  unfold aeExerciseThreshold exerciseThreshold exerciseSet
  simp only [aeAmericanPutValue_eq]

end MathFinLib.BlackScholes.AmericanPut.Stopping
