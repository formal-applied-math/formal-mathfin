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

## Main results

* `tilted_add_inter_preimage`, `indep_tilted_add`, `map_tilted_add`, `trim_tilted_add`: tilting by a
  sum of two independent terms.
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

variable {Ω E : Type*} {𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-! ### Two independent sources -/

section Sum

variable {μ : Measure Ω} {u : Ω → ℝ} {D : Ω → E} {f : E → ℝ}

/-- **The tilted measure of a sum factorises.** Let `u` be measurable for `𝒢` and `D` independent of
`𝒢`. For `A ∈ 𝒢` and a measurable `B` the measure tilted by `u + f D` gives `A ∩ {D ∈ B}` the
product of the mass of `A` for the measure tilted by `u` and the mass of `{D ∈ B}` for the measure
tilted by `f D`. -/
theorem tilted_add_inter_preimage (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ) {A : Set Ω}
    (hA : MeasurableSet[𝒢] A) {B : Set E} (hB : MeasurableSet B) :
    μ.tilted (fun ω ↦ u ω + f (D ω)) (A ∩ D ⁻¹' B)
      = μ.tilted u A * μ.tilted (fun ω ↦ f (D ω)) (D ⁻¹' B) := by
  have hDB := hD hB
  have hfD : Measurable[MeasurableSpace.comap D inferInstance] fun ω ↦ Real.exp (f (D ω)) :=
    (Real.measurable_exp.comp hf).comp (comap_measurable D)
  have hu' : Measurable[𝒢] fun ω ↦ Real.exp (u ω) := Real.measurable_exp.comp hu
  have hint : ∫ ω, Real.exp (u ω + f (D ω)) ∂μ
      = (∫ ω, Real.exp (u ω) ∂μ) * ∫ ω, Real.exp (f (D ω)) ∂μ := by
    simp only [Real.exp_add]
    exact IndepFun.integral_fun_mul_eq_mul_integral
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind.symm hfD.comap_le) hu'.comap_le)
      (hu'.mono h𝒢 le_rfl).aestronglyMeasurable (hfD.mono hD.comap_le le_rfl).aestronglyMeasurable
  have hmul : (fun ω ↦
        ENNReal.ofReal (Real.exp (u ω + f (D ω)) / ∫ ω, Real.exp (u ω + f (D ω)) ∂μ))
      = fun ω ↦ ENNReal.ofReal (Real.exp (u ω) / ∫ ω, Real.exp (u ω) ∂μ)
        * ENNReal.ofReal (Real.exp (f (D ω)) / ∫ ω, Real.exp (f (D ω)) ∂μ) := by
    ext ω
    rw [hint, Real.exp_add, ← ENNReal.ofReal_mul (by positivity), div_mul_div_comm]
  rw [tilted_apply' _ _ ((h𝒢 _ hA).inter hDB), tilted_apply' _ _ (h𝒢 _ hA), tilted_apply' _ _ hDB,
    ← lintegral_indicator ((h𝒢 _ hA).inter hDB), ← lintegral_indicator (h𝒢 _ hA),
    ← lintegral_indicator hDB, hmul]
  refine (lintegral_congr fun ω ↦ Set.inter_indicator_mul _ _ ω).trans ?_
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h𝒢 hD.comap_le
    hind.symm ((hu'.div_const _).ennreal_ofReal.indicator hA)
    ((hfD.div_const _).ennreal_ofReal.indicator ⟨B, hB, rfl⟩)

variable [IsProbabilityMeasure μ]

/-- Let `u` be measurable for `𝒢` and `D` independent of `𝒢`. If `exp (u + f D)` has a finite mean,
then the measures tilted by `u` and by `f D` are probability measures. -/
theorem isProbabilityMeasure_tilted_of_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    IsProbabilityMeasure (μ.tilted u) ∧ IsProbabilityMeasure (μ.tilted fun ω ↦ f (D ω)) := by
  have := isProbabilityMeasure_tilted hint
  have h1 := tilted_add_inter_preimage h𝒢 hu hD hf hind .univ (B := Set.univ) .univ
  rw [Set.preimage_univ, Set.univ_inter, measure_univ] at h1
  constructor
  · by_cases h : Integrable (fun ω ↦ Real.exp (u ω)) μ
    · exact isProbabilityMeasure_tilted h
    · simp [tilted_of_not_integrable h] at h1
  · by_cases h : Integrable (fun ω ↦ Real.exp (f (D ω))) μ
    · exact isProbabilityMeasure_tilted h
    · simp [tilted_of_not_integrable h] at h1

/-- **On the known events only the known factor of the density counts.** Let `u` be measurable for
`𝒢` and `D` independent of `𝒢`, and let `exp (u + f D)` have a finite mean. On `𝒢` the measure
tilted by `u + f D` is the measure tilted by `u`. -/
theorem trim_tilted_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    (μ.tilted fun ω ↦ u ω + f (D ω)).trim h𝒢 = (μ.tilted u).trim h𝒢 := by
  refine @Measure.ext _ 𝒢 _ _ fun A hA ↦ ?_
  have h1 := tilted_add_inter_preimage h𝒢 hu hD hf hind hA (B := Set.univ) .univ
  have := (isProbabilityMeasure_tilted_of_add h𝒢 hu hD hf hind hint).2
  rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h1
  rw [trim_measurableSet_eq h𝒢 hA, trim_measurableSet_eq h𝒢 hA, h1]

/-- **The law of the new term is tilted by its own factor.** Let `u` be measurable for `𝒢` and `D`
independent of `𝒢`, and let `exp (u + f D)` have a finite mean. Under the measure tilted by
`u + f D` the law of `D` is the old law tilted by `f`. -/
theorem map_tilted_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    (μ.tilted fun ω ↦ u ω + f (D ω)).map D = (μ.map D).tilted f := by
  rw [← map_tilted_comp μ hD hf]
  ext B hB
  have h1 := tilted_add_inter_preimage h𝒢 hu hD hf hind (A := Set.univ) .univ hB
  have := (isProbabilityMeasure_tilted_of_add h𝒢 hu hD hf hind hint).1
  rwa [Set.univ_inter, measure_univ, one_mul, ← Measure.map_apply hD hB,
    ← Measure.map_apply hD hB] at h1

/-- **A new term stays independent of the past.** Let `u` be measurable for `𝒢` and `D`
independent of `𝒢`, and let `exp (u + f D)` have a finite mean. Then `D` is independent of `𝒢` also
under the measure tilted by `u + f D`. -/
theorem indep_tilted_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    Indep (MeasurableSpace.comap D inferInstance) 𝒢 (μ.tilted fun ω ↦ u ω + f (D ω)) := by
  refine Indep.symm ((Indep_iff _ _ _).2 ?_)
  rintro A - hA ⟨B, hB, rfl⟩
  obtain ⟨h1, h2⟩ := isProbabilityMeasure_tilted_of_add h𝒢 hu hD hf hind hint
  have h3 := tilted_add_inter_preimage h𝒢 hu hD hf hind hA (B := Set.univ) .univ
  have h4 := tilted_add_inter_preimage h𝒢 hu hD hf hind (A := Set.univ) .univ hB
  rw [Set.preimage_univ, Set.inter_univ, h2.measure_univ, mul_one] at h3
  rw [Set.univ_inter, h1.measure_univ, one_mul] at h4
  rw [tilted_add_inter_preimage h𝒢 hu hD hf hind hA hB, h3, h4]

end Sum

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
