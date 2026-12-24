/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.IntegrationByParts
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoSecondMoment
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear

/-!
# Itô processes with square integrable integrands

`IsItoProcess hB T c α γ w` says that `w` is the Itô process `c + ∫ α ds + ∑ⱼ ∫ γⱼ dBʲ` on `[0, T]`,
with a random initial value `c`, for a drift and integrands of finite mean energy. The equality is
required almost surely at each time. The predicate carries the conditions that integration by parts
and the second moment need, so that these two results can be composed with sums and differences.

## Main definitions

* `IsItoProcess`: the representation of a process as an Itô process.

## Main results

* `IsItoProcess.add`, `IsItoProcess.sub`: sums and differences.
* `isItoProcess_mul_sub_integral`: for an Itô process `X` and an adapted right-continuous `v` with
  paths of finite variation, bounded by a constant, `v_t X_t - ∫ X dv` is an Itô process on the same
  horizon.
* `IsItoProcess.integral_eq`, `IsItoProcess.integral_sq`: the mean and the second moment.
* `IsItoProcess.integral_sq_add_sq`: the expected sum of the squares of two Itô processes with
  deterministic initial values.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §§3.2–3.3, for continuous semimartingales
* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003], for
  semimartingales with jumps

## Tags

Itô process, integration by parts, second moment, MSC 60H05
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open Function (leftLim)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable
open scoped ENNReal NNReal

namespace MathFinLib

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ P} {T : ℝ≥0}

/-- The process `w` is the Itô process `c + ∫ α ds + ∑ⱼ ∫ γⱼ dBʲ` on `[0, T]`, almost surely at each
time. The drift and the integrands have finite mean energy. -/
structure IsItoProcess (hB : IsBrownianFamily B ℱ P) (T : ℝ≥0) (c : Ω → ℝ) (α : ℝ≥0 → Ω → ℝ)
    (γ : J → ℝ≥0 → Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) : Prop where
  drift : IsSquareIntegrableDrift ℱ P T α
  integrand : ∀ j, PathwiseSquareIntegrable ℱ T (γ j)
  energy : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞
  eq : ∀ t ≤ T, ∀ᵐ ω ∂P, w t ω = c ω + ∫ s in Ioc 0 t, α s ω ∂timeMeasure
    + ∑ j, localItoMod (hB.filtered j) (integrand j) t ω

namespace IsItoProcess

variable {c c₁ c₂ : Ω → ℝ} {α α₁ α₂ w w₁ w₂ : ℝ≥0 → Ω → ℝ} {γ γ₁ γ₂ : J → ℝ≥0 → Ω → ℝ}

/-- The initial value and the process matter only up to null sets. -/
lemma congr (h : IsItoProcess hB T c₁ α γ w₁) (hc : c₁ =ᵐ[P] c₂)
    (hw : ∀ t ≤ T, w₂ t =ᵐ[P] w₁ t) : IsItoProcess hB T c₂ α γ w₂ where
  drift := h.drift
  integrand := h.integrand
  energy := h.energy
  eq t ht := by
    filter_upwards [h.eq t ht, hc, hw t ht] with ω h₁ h₂ h₃
    rw [h₃, h₁, h₂]

/-- The sum of two Itô processes. -/
lemma add (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h₁ : IsItoProcess hB T c₁ α₁ γ₁ w₁)
    (h₂ : IsItoProcess hB T c₂ α₂ γ₂ w₂) :
    IsItoProcess hB T (fun ω ↦ c₁ ω + c₂ ω) (fun s ω ↦ α₁ s ω + α₂ s ω)
      (fun j s ω ↦ γ₁ j s ω + γ₂ j s ω) fun s ω ↦ w₁ s ω + w₂ s ω where
  drift := h₁.drift.add h₂.drift
  integrand j := (h₁.integrand j).add (h₂.integrand j)
  energy j := energy_add_lt_top
    ((h₁.integrand j).predictable.mono ℱ.predictable_le_prod).measurable (h₁.energy j) (h₂.energy j)
  eq t ht := by
    filter_upwards [h₁.eq t ht, h₂.eq t ht, ae_all_iff.2 fun j ↦ localItoMod_add (hB.filtered j)
      (hBc j) (h₁.integrand j) (h₂.integrand j) ((h₁.integrand j).add (h₂.integrand j))]
      with ω e₁ e₂ e₃
    rw [e₁, e₂, Finset.sum_congr rfl fun j _ ↦ e₃ j t ht, Finset.sum_add_distrib,
      integral_add (h₁.drift.integrableOn ω t) (h₂.drift.integrableOn ω t)]
    ring

/-- The negative of an Itô process. -/
lemma neg (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : IsItoProcess hB T c α γ w) :
    IsItoProcess hB T (fun ω ↦ -c ω) (fun s ω ↦ -α s ω) (fun j s ω ↦ -γ j s ω)
      fun s ω ↦ -w s ω where
  drift := h.drift.neg
  integrand j := by simpa only [neg_one_mul] using (h.integrand j).const_mul (-1)
  energy j := by simpa only [neg_sq] using h.energy j
  eq t ht := by
    have hn (j : J) : PathwiseSquareIntegrable ℱ T fun s ω ↦ -γ j s ω := by
      simpa only [neg_one_mul] using (h.integrand j).const_mul (-1)
    filter_upwards [h.eq t ht, ae_all_iff.2 fun j ↦ localItoMod_linearCombination (hB.filtered j)
      (hBc j) (h.integrand j) (h.integrand j) (hn j) (-1) 0
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring)] with ω e₁ e₂
    simp only [e₁, fun j ↦ e₂ j t ht, neg_one_mul, zero_mul, add_zero, Finset.sum_neg_distrib,
      integral_neg]
    ring

/-- The difference of two Itô processes. -/
lemma sub (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h₁ : IsItoProcess hB T c₁ α₁ γ₁ w₁)
    (h₂ : IsItoProcess hB T c₂ α₂ γ₂ w₂) :
    IsItoProcess hB T (fun ω ↦ c₁ ω - c₂ ω) (fun s ω ↦ α₁ s ω - α₂ s ω)
      (fun j s ω ↦ γ₁ j s ω - γ₂ j s ω) fun s ω ↦ w₁ s ω - w₂ s ω := by
  simpa only [sub_eq_add_neg] using h₁.add hBc (h₂.neg hBc)

end IsItoProcess

/-! ### Integration by parts on one horizon -/

/-- **Integration by parts on one horizon.** Let `X = c + ∫ α ds + ∑ⱼ ∫ γⱼ dBʲ` on `[0, T]`, with
drift and integrands of finite mean energy, and let `v` be an adapted right-continuous process with
paths of finite variation, bounded by a constant, with left limits `v_{s-}`. Then
`v_t X_t - ∫_{(0,t]} X dv` is the Itô process with initial value `v₀ c`, drift `v α` and integrands
`v_{s-} γⱼ`. -/
theorem isItoProcess_mul_sub_integral (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {c : Ω → ℝ}
    {α v : ℝ≥0 → Ω → ℝ} {γ : J → ℝ≥0 → Ω → ℝ} (hα : IsSquareIntegrableDrift ℱ P T α)
    (hγ : ∀ j, PathwiseSquareIntegrable ℱ T (γ j))
    (hE : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞)
    (hv : ∀ ω, BoundedVariationOn (fun s ↦ v s ω) univ)
    (hva : ∀ s, Measurable[ℱ s] (v s)) {C : ℝ} (hvC : ∀ s ω, |v s ω| ≤ C)
    (hr : ∀ ω s, ContinuousWithinAt (fun r ↦ v r ω) (Ici s) s) :
    let X := fun s ω ↦ c ω + ∫ r in Ioc 0 s, α r ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hγ j) s ω
    IsItoProcess hB T (fun ω ↦ v 0 ω * c ω) (fun s ω ↦ v s ω * α s ω)
      (fun j s ω ↦ leftLim (fun r ↦ v r ω) s * γ j s ω)
      fun t ω ↦ v t ω * X t ω - ∫ᵛ s in Ioc 0 t, X s ω ∂•(hv ω).vectorMeasure := by
  intro X
  have hvj := measurable_uncurry_of_rightContinuous (fun s ↦ (hva s).mono (ℱ.le s) le_rfl) hr
  have hvl (ω : Ω) (s : ℝ≥0) := (hv ω).tendsto_leftLim s
  have hvC' (s : ℝ≥0) (ω : Ω) := abs_leftLim_le (s := s) fun r ↦ hvC r ω
  have hvγ (j : J) : PathwiseSquareIntegrable ℱ T fun s ω ↦ leftLim (fun r ↦ v r ω) s * γ j s ω :=
    (hγ j).bdd_mul (FilteredIto.CommonRiemann.isStronglyPredictable_leftLim
      (fun s ↦ (hva s).stronglyMeasurable) hvl) hvC'
  refine ⟨hα.bdd_mul hvj hva hvC, hvγ, fun j ↦ energy_bdd_mul_lt_top hvC' (hE j), fun t ht ↦ ?_⟩
  -- integration by parts on the horizon `t`, then the change of horizon in both integrals
  have hEt (j : J) : ∫⁻ ω, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono_set (Ioc_subset_Ioc_right ht)) (hE j)
  have h := ae_mul_itoProcess_sub_integral_eq hB hBc c (fun j ↦ (hγ j).mono_horizon ht)
    (fun j ↦ (hvγ j).mono_horizon ht) hv hEt (fun ω ↦ hα.integrableOn ω t) hva hvC
    hr
  filter_upwards [h, ae_all_iff.2 fun j ↦ localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j)
      ((hγ j).mono_horizon ht) (hγ j) ht,
    ae_all_iff.2 fun j ↦ localItoMod_eq_of_le_horizon (hB.filtered j) (hBc j)
      ((hvγ j).mono_horizon ht) (hvγ j) ht] with ω h₁ h₂ h₃
  have hX (s : ℝ≥0) (hs : s ≤ t) : X s ω = c ω + ∫ r in Ioc 0 s, α r ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) ((hγ j).mono_horizon ht) s ω := by
    simp only [X, fun j ↦ h₂ j s hs]
  simp only [fun j ↦ h₃ j t le_rfl] at h₁
  rw [← h₁, hX t le_rfl]
  congr 1
  exact VectorMeasure.setIntegral_congr_fun fun s hs ↦ hX s hs.2

/-! ### Moments -/

namespace IsItoProcess

variable {c c₁ c₂ : ℝ} {α α₁ α₂ w w₁ w₂ : ℝ≥0 → Ω → ℝ} {γ γ₁ γ₂ : J → ℝ≥0 → Ω → ℝ}

/-- **The mean of an Itô process** with deterministic initial value. -/
theorem integral_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsItoProcess hB T (fun _ ↦ c) α γ w) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, w t ω ∂P = c + ∫ s in Ioc 0 t, ∫ ω, α s ω ∂P ∂timeMeasure :=
  integral_itoProcess hB hBc h.integrand h.energy h.drift.measurable h.drift.lintegral_sq_lt_top ht
    (h.eq t ht)

/-- **The second moment of an Itô process** with deterministic initial value. -/
theorem integral_sq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsItoProcess hB T (fun _ ↦ c) α γ w) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, w t ω ^ 2 ∂P = c ^ 2
      + ∫ s in Ioc 0 t, ∫ ω, (2 * w s ω * α s ω + ∑ j, γ j s ω ^ 2) ∂P ∂timeMeasure :=
  integral_sq_itoProcess hB hBc h.integrand h.energy h.drift.measurable h.drift.adapted
    h.drift.lintegral_sq_lt_top h.eq ht

/-- The integrand of the second moment is integrable in time and probability. -/
lemma integrable_sq_form (h : IsItoProcess hB T (fun _ ↦ c) α γ w)
    (hw : IsSquareIntegrableDrift ℱ P T w) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun p : ℝ≥0 × Ω ↦ 2 * w p.1 p.2 * α p.1 p.2 + ∑ j, γ j p.1 p.2 ^ 2)
      ((timeMeasureT t).prod P) := by
  have hle : (timeMeasureT t).prod P ≤ (timeMeasureT T).prod P :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl
  have h₁ := (memLp_prod_of_energy_lt_top hw.measurable.stronglyMeasurable
    hw.lintegral_sq_lt_top).mono_measure hle
  have h₂ := (memLp_prod_of_energy_lt_top h.drift.measurable.stronglyMeasurable
    h.drift.lintegral_sq_lt_top).mono_measure hle
  have h₃ (j : J) := ((memLp_prod_of_energy_lt_top
    ((h.integrand j).predictable.mono ℱ.predictable_le_prod)
    (h.energy j)).mono_measure hle).integrable_sq
  refine ((h₁.const_mul 2).integrable_mul h₂).add (integrable_finsetSum _ fun j _ ↦ h₃ j)

/-- **The second moment of a pair of Itô processes** with deterministic initial values. -/
theorem integral_sq_add_sq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h₁ : IsItoProcess hB T (fun _ ↦ c₁) α₁ γ₁ w₁) (h₂ : IsItoProcess hB T (fun _ ↦ c₂) α₂ γ₂ w₂)
    (hw₁ : IsSquareIntegrableDrift ℱ P T w₁) (hw₂ : IsSquareIntegrableDrift ℱ P T w₂)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (w₁ t ω ^ 2 + w₂ t ω ^ 2) ∂P = c₁ ^ 2 + c₂ ^ 2
      + ∫ s in Ioc 0 t, ∫ ω, ((2 * w₁ s ω * α₁ s ω + ∑ j, γ₁ j s ω ^ 2)
          + (2 * w₂ s ω * α₂ s ω + ∑ j, γ₂ j s ω ^ 2)) ∂P ∂timeMeasure := by
  have hm₁ := memLp_itoProcess hB hBc h₁.integrand h₁.energy h₁.drift.measurable
    h₁.drift.lintegral_sq_lt_top ht (h₁.eq t ht)
  have hm₂ := memLp_itoProcess hB hBc h₂.integrand h₂.energy h₂.drift.measurable
    h₂.drift.lintegral_sq_lt_top ht (h₂.eq t ht)
  have hi₁ := h₁.integrable_sq_form hw₁ ht
  have hi₂ := h₂.integrable_sq_form hw₂ ht
  rw [timeMeasureT] at hi₁ hi₂
  have hs : ∫ s in Ioc 0 t, ∫ ω, ((2 * w₁ s ω * α₁ s ω + ∑ j, γ₁ j s ω ^ 2)
        + (2 * w₂ s ω * α₂ s ω + ∑ j, γ₂ j s ω ^ 2)) ∂P ∂timeMeasure
      = ∫ s in Ioc 0 t, (∫ ω, (2 * w₁ s ω * α₁ s ω + ∑ j, γ₁ j s ω ^ 2) ∂P
        + ∫ ω, (2 * w₂ s ω * α₂ s ω + ∑ j, γ₂ j s ω ^ 2) ∂P) ∂timeMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hi₁.prod_right_ae, hi₂.prod_right_ae] with s e₁ e₂
    exact integral_add e₁ e₂
  rw [integral_add hm₁.integrable_sq hm₂.integrable_sq, hs,
    integral_add hi₁.integral_prod_left hi₂.integral_prod_left,
    h₁.integral_sq hBc ht, h₂.integral_sq hBc ht]
  ring

end IsItoProcess

end MathFinLib
