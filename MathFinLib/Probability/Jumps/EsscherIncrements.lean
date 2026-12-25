/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.Esscher
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.Adapted

/-!
# The Esscher transform of a process with independent increments

Let `X` be a process with values in an additive group `E`, adapted to a filtration, each increment
of which is independent of the past. For a measurable additive `L : E → ℝ` and a horizon `T` the
Esscher measure is `P` with a density proportional to `exp (L X_T)`, in Mathlib
`P.tilted (L ∘ X_T)`. Up to the time `T` the increments of `X` are again independent of the past for
this measure, and the law of `X_t - X_s` is the old one, tilted by `exp L`. So the transform acts on
each increment by itself. The theorems do not ask for `t ≤ T` but for what they need from it, that
`X_T - X_t` is independent of the past at `t`.

The reason is a statement on two independent sources. Let `u` be known in the σ-algebra `𝒢`, and
let `D` be independent of `𝒢`. If the density is proportional to `exp (u + f D)`, then `D` stays
independent of `𝒢`, its law is tilted by `exp f`, and on `𝒢` only the factor `exp u` counts. The
last point says that the Esscher measures of all the horizons are one family: on the events known
at `t` the measure for the horizon `T ≥ t` is the one for the horizon `t`.

For `E = ℝ` and `L x = θ x` this is the transform of Gerber and Shiu for a price `exp X`.

The statement on two sources is in `Probability/Laws/Esscher.lean` (`tilted_add_inter_preimage`,
`indep_tilted_add`, `map_tilted_add`, `trim_tilted_add`).

## Main results

* `trim_tilted_eq_of_indep_increments`: the Esscher measures of two horizons agree on the past of
  the earlier one.
* `indep_increment_tilted`, `map_increment_tilted`: the increments under the Esscher measure.

## References

* [H. U. Gerber and E. S. W. Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

Esscher transform, exponential tilting, independent increments, change of measure, MSC 60G51,
MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-! ### Processes -/

section Process

variable {ι : Type*} [Preorder ι] [AddCommGroup E] [MeasurableSub₂ E] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {L : E →+ ℝ} {s t T : ι}

/-- **The Esscher measures of all horizons are one family.** Let `X` be adapted, let `X_T - X_t` be
independent of `𝓕_t`, and let `exp (L X_T)` have a finite mean. On the events known at `t` the
measure tilted by `L X_T` is the measure tilted by `L X_t`. -/
theorem trim_tilted_eq_of_indep_increments (hX : Adapted 𝓕 X) (hL : Measurable L)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ X T ω - X t ω) inferInstance) (𝓕 t) P)
    (hint : Integrable (fun ω ↦ Real.exp (L (X T ω))) P) :
    (P.tilted fun ω ↦ L (X T ω)).trim (𝓕.le t) = (P.tilted fun ω ↦ L (X t ω)).trim (𝓕.le t) := by
  have h (ω : Ω) : L (X T ω) = L (X t ω) + L (X T ω - X t ω) := by rw [← map_add, add_sub_cancel]
  simp only [h] at hint ⊢
  exact trim_tilted_add (𝓕.le t) (hL.comp (hX t))
    (((hX T).mono (𝓕.le T) le_rfl).sub ((hX t).mono (𝓕.le t) le_rfl)) hL hind hint

/-- If `exp (L X_T)` has a finite mean, so has `exp (L X_t)` at the earlier times. -/
theorem integrable_exp_of_indep_increment (hX : Adapted 𝓕 X) (hL : Measurable L)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ X T ω - X t ω) inferInstance) (𝓕 t) P)
    (hint : Integrable (fun ω ↦ Real.exp (L (X T ω))) P) :
    Integrable (fun ω ↦ Real.exp (L (X t ω))) P := by
  by_contra h
  have h1 := trim_tilted_eq_of_indep_increments hX hL hind hint
  have := isProbabilityMeasure_tilted hint
  have h2 := congrArg (fun m ↦ m Set.univ) h1
  simp [tilted_of_not_integrable h, trim_measurableSet_eq] at h2

variable (hX : Adapted 𝓕 X) (hL : Measurable L) (hst : s ≤ t)
  (hs : Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P)
  (ht : Indep (MeasurableSpace.comap (fun ω ↦ X T ω - X t ω) inferInstance) (𝓕 t) P)
  (hint : Integrable (fun ω ↦ Real.exp (L (X T ω))) P)

include hX hL hst hs ht hint

/-- **The increments stay independent of the past.** Let `X` be adapted and `s ≤ t`, let `X_t - X_s`
be independent of `𝓕_s` and `X_T - X_t` independent of `𝓕_t`, and let `exp (L X_T)` have a finite
mean. Then `X_t - X_s` is independent of `𝓕_s` also under the measure tilted by `L X_T`. -/
theorem indep_increment_tilted :
    Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s)
      (P.tilted fun ω ↦ L (X T ω)) := by
  have hD : Measurable[𝓕 t] fun ω ↦ X t ω - X s ω :=
    (hX t).sub ((hX s).mono (𝓕.mono hst) le_rfl)
  have h (ω : Ω) : L (X t ω) = L (X s ω) + L (X t ω - X s ω) := by rw [← map_add, add_sub_cancel]
  have h1 := integrable_exp_of_indep_increment hX hL ht hint
  have h2 (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) :
      P.tilted (fun ω ↦ L (X T ω)) A = P.tilted (fun ω ↦ L (X t ω)) A := by
    rw [← trim_measurableSet_eq (𝓕.le t) hA, trim_tilted_eq_of_indep_increments hX hL ht hint,
      trim_measurableSet_eq (𝓕.le t) hA]
  simp only [h] at h1 h2
  refine (Indep_iff _ _ _).2 fun A B hA hB ↦ ?_
  have hA' := hD.comap_le _ hA
  have hB' := 𝓕.mono hst _ hB
  rw [h2 _ (hA'.inter hB'), h2 _ hA', h2 _ hB']
  exact (Indep_iff _ _ _).1 (indep_tilted_add (𝓕.le s) (hL.comp (hX s))
    (hD.mono (𝓕.le t) le_rfl) hL hs h1) A B hA hB

/-- **The law of an increment is tilted.** Let `X` be adapted and `s ≤ t`, let `X_t - X_s` be
independent of `𝓕_s` and `X_T - X_t` independent of `𝓕_t`, and let `exp (L X_T)` have a finite mean.
Under the measure tilted by `L X_T` the law of `X_t - X_s` is the old law tilted by `L`. -/
theorem map_increment_tilted :
    (P.tilted fun ω ↦ L (X T ω)).map (fun ω ↦ X t ω - X s ω)
      = (P.map fun ω ↦ X t ω - X s ω).tilted L := by
  have hD : Measurable[𝓕 t] fun ω ↦ X t ω - X s ω :=
    (hX t).sub ((hX s).mono (𝓕.mono hst) le_rfl)
  have h (ω : Ω) : L (X t ω) = L (X s ω) + L (X t ω - X s ω) := by rw [← map_add, add_sub_cancel]
  have h1 := integrable_exp_of_indep_increment hX hL ht hint
  have hD' := hD.mono (𝓕.le t) le_rfl
  trans (P.tilted fun ω ↦ L (X t ω)).map fun ω ↦ X t ω - X s ω
  · ext B hB
    rw [Measure.map_apply hD' hB, Measure.map_apply hD' hB,
      ← trim_measurableSet_eq (𝓕.le t) (hD hB), trim_tilted_eq_of_indep_increments hX hL ht hint,
      trim_measurableSet_eq (𝓕.le t) (hD hB)]
  · simp only [h] at h1 ⊢
    exact map_tilted_add (𝓕.le s) (hL.comp (hX s)) hD' hL hs h1

end Process

end MathFinLib
