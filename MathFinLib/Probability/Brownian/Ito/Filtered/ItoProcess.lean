/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.IntegrationByParts
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoSecondMoment
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear

/-!
# Itô processes with square integrable integrands, and the other forms of an Itô process

`IsItoProcess hB T c α γ w` says that `w` is the Itô process `c + ∫ α ds + ∑ⱼ ∫ γⱼ dBʲ` on `[0, T]`,
with a random initial value `c`, for a drift and integrands of finite mean energy. The equality is
required almost surely at each time. The predicate carries the conditions that integration by parts
and the second moment need, so that these two results can be composed with sums and differences.

The library writes `dX = a dt + ∑ⱼ σⱼ dBʲ` in four ways, each with the conditions of the theorems
it serves. `HasItoDifferential` is the general one: predictable coefficients, integrable along
almost every path. `ItoProc` has continuous coefficients and `L²` kernels, `IsItoProcessUntil` holds
up to a stopping time, and `IsItoProcess` has finite mean energy. The last section proves that each
of the three gives the first, so the rules of the calculus apply to all of them. It also proves that
a process with an Itô differential is a continuous semimartingale: its martingale part is the sum of
the Itô integrals and its part of finite variation is the integral of the drift.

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
* `ItoProc.hasItoDifferential`, `IsItoProcessUntil.hasItoDifferential`,
  `IsItoProcess.hasItoDifferential`: each form of an Itô process has an Itô differential.
* `HasItoDifferential.exists_isSemimartingaleDecomposition`: a process with an Itô differential is a
  continuous semimartingale.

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

/-! ### The forms of an Itô process -/

section Forms

open ItoLocalMartingale AdaptedDrift

variable {ι : Type*} {X a : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ}

/-- **An Itô process with continuous coefficients and `L²` kernels has an Itô differential.** The
structure `ItoProc` does not say that the drift is predictable, so this is a hypothesis. -/
theorem FilteredIto.CommonIto.ItoProc.hasItoDifferential
    {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := P) T ℱ)}
    (hX : FilteredIto.CommonIto.ItoProc hB T X y a σ φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ P ≤ ℱ 0) {i : ι}
    (ha : PredictableMemLp ℱ P T 1 (a i)) : HasItoDifferential hB T (X i) (a i) (σ i) := by
  have hL (j : J) : PredictableMemLp ℱ P T 2 (σ i j) := by
    refine .of_ae h0 (hX.diff i j).pred.stronglyMeasurable ?_
    filter_upwards [(hX.diff i j).cont] with ω h
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
    exact .of_bound ((h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s (Ioc_subset_Icc_self hs))
  choose v hv hvσ using fun j ↦ (hL j).exists_pathwiseSquareIntegrable
  have hφ (j : J) : ⇑(φ i j) =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry (v j) := by
    have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | v j z.1 z.2 = σ i j z.1 z.2} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_eq_fun (hv j).predictable.measurable (hX.diff i j).pred
    filter_upwards [hX.ker i j, ae_trimMeasureT_of_ae_ae hm (hvσ j)] with z h1 h2
    exact h1.trans h2.symm
  refine .of_eq ((hX.proc i).adapted 0) ha hv hvσ ?_
  filter_upwards [hX.eq, hX.initial_ae hBc i, ae_all_iff.2 fun j ↦ localItoMod_eq_continuousMod
    (hB.filtered j) (hBc j) (hv j) (φ i j) (hφ j)] with ω h1 h2 h3 t ht
  rw [h1 i t ht, h2, Finset.sum_congr rfl fun j _ ↦ h3 j t ht]
  rfl

/-- **An Itô process up to the horizon has an Itô differential.** -/
theorem FilteredIto.CommonIto.IsItoProcessUntil.hasItoDifferential
    (hX : FilteredIto.CommonIto.IsItoProcessUntil hB T (fun _ ↦ T) y a σ X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ P ≤ ℱ 0) (i : ι) :
    HasItoDifferential hB T (X i) (a i) (σ i) := by
  have ha : PredictableMemLp ℱ P T 1 (a i) := .of_ae h0 (hX.drift i)
    (hX.integrableOn_drift.mono fun ω h ↦ memLp_one_iff_integrable.2 (h i))
  refine .of_eq (hX.adapted i 0).measurable ha (hX.noise i)
    (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
  filter_upwards [hX.eq_integral, ae_all_iff.2 fun j ↦
    localItoMod_zero_ae (hB.filtered j) (hBc j) (hX.noise i j)] with ω h1 h2 t ht
  have h3 : X i 0 ω = y i ω := by
    rw [h1 0 zero_le i]
    simp [h2]
  rw [h1 t ht i, h3]
  rfl

/-- **An Itô process of finite mean energy has an Itô differential**, if its paths are continuous
and its initial value is known at time zero. In `IsItoProcess` the drift is adapted and jointly
measurable, and its predictable version is a hypothesis here. -/
theorem IsItoProcess.hasItoDifferential {c : Ω → ℝ} {α w : ℝ≥0 → Ω → ℝ} {γ : J → ℝ≥0 → Ω → ℝ}
    (h : IsItoProcess hB T c α γ w) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : Measurable[ℱ 0] c) (hα : PredictableMemLp ℱ P T 1 α)
    (hw : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ w t ω) (Icc 0 T)) : HasItoDifferential hB T w α γ := by
  refine .of_eq hc hα h.integrand (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    (FilteredIto.ae_forall_eq_of_continuousOn T hw ?_ h.eq)
  filter_upwards [ae_all_iff.2 fun j ↦
    localItoMod_continuousOn (hB.filtered j) (hBc j) (h.integrand j)] with ω hω
  exact (continuousOn_const.add (continuousOn_setIntegral_Ioc (h.drift.integrableOn ω T))).add
    (continuousOn_finsetSum _ fun j _ ↦ hω j)

/-- The integral of a predictable rate that is integrable on `(0, T]`, stopped at `T`, is a
continuous process of finite variation. -/
theorem isFiniteVariationProcess_driftPath_min {b : ℝ≥0 → Ω → ℝ} (hb : IsStronglyPredictable ℱ b)
    (hbi : ∀ ω, IntegrableOn (fun s ↦ b s ω) (Ioc 0 T) timeMeasure) :
    IsFiniteVariationProcess ℱ fun t ω ↦ driftPath b (min t T) ω where
  adapted t := (stronglyAdapted_driftPath_of_isStronglyProgressive hb.isStronglyProgressive
    (min t T)).mono (ℱ.mono (min_le_left t T))
  continuous ω := continuous_setIntegral_Ioc_min_timeMeasure (hbi ω)
  zero ω := by
    show driftPath b (min 0 T) ω = 0
    rw [min_eq_left zero_le, driftPath_zero]
  boundedVariation ω := by
    -- the positive and the negative part of the rate have monotone integrals
    have key {c : ℝ≥0 → ℝ} (hc : IntegrableOn c (Ioc 0 T) timeMeasure) (h0 : ∀ s, 0 ≤ c s) :
        LocallyBoundedVariationOn (fun t ↦ ∫ s in Ioc 0 (min t T), c s ∂timeMeasure) univ := by
      have hm : Monotone fun t ↦ ∫ s in Ioc 0 (min t T), c s ∂timeMeasure := fun s t hst ↦
        setIntegral_mono_set (hc.mono_set (Ioc_subset_Ioc_right (min_le_right t T)))
          (ae_of_all _ h0) (Ioc_subset_Ioc_right (min_le_min_right T hst)).eventuallySubset
      exact (hm.monotoneOn _).locallyBoundedVariationOn
    have e : (fun t ↦ driftPath b (min t T) ω) = fun t ↦
        (∫ s in Ioc 0 (min t T), max (b s ω) 0 ∂timeMeasure)
          - ∫ s in Ioc 0 (min t T), max (-b s ω) 0 ∂timeMeasure := by
      funext t
      have hi : IntegrableOn (fun s ↦ b s ω) (Ioc 0 (min t T)) timeMeasure :=
        (hbi ω).mono_set (Ioc_subset_Ioc_right (min_le_right t T))
      rw [← integral_sub (Integrable.pos_part hi) (Integrable.neg_part hi)]
      exact integral_congr_ae (ae_of_all _ fun s ↦ (max_zero_sub_max_neg_zero_eq_self _).symm)
    rw [e]
    exact locallyBoundedVariationOn_sub
      (key (Integrable.pos_part (hbi ω)) fun _ ↦ le_max_right _ _)
      (key (Integrable.neg_part (hbi ω)) fun _ ↦ le_max_right _ _)

/-- **A process with an Itô differential is a continuous semimartingale.** Let
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`. Then `X` agrees on `[0, T]` with the sum of an initial value, a
continuous local martingale and a continuous process of finite variation. The local martingale is
`∑ⱼ ∫ σⱼ dBʲ` and the process of finite variation is `∫ a dt`, both stopped at `T`. -/
theorem HasItoDifferential.exists_isSemimartingaleDecomposition {X a : ℝ≥0 → Ω → ℝ}
    {σ : J → ℝ≥0 → Ω → ℝ} (h : HasItoDifferential hB T X a σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ P ≤ ℱ 0) :
    ∃ Z M F : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition ℱ P Z M F ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = X t ω) ∧ (∀ᵐ ω ∂P, ∀ t, F t ω = driftPath a (min t T) ω) ∧
      ∃ (σ' : J → ℝ≥0 → Ω → ℝ) (hσ' : ∀ j, PathwiseSquareIntegrable ℱ T (σ' j)),
        (∀ j, ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, σ' j s ω = σ j s ω) ∧
        ∀ᵐ ω ∂P, ∀ t, M t ω = ∑ j, localItoMod (hB.filtered j) (hσ' j) (min t T) ω := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := h
  obtain ⟨M, hMc, hMa, hM, hMe⟩ :=
    FilteredIto.CommonIto.exists_isLocalMartingale_sum_localItoMod h0 hB.filtered hBc hσ'
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [hMe, ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)] with ω h1 h2
    simp [h1, h2]
  -- a version of the martingale part that starts from zero on every path
  obtain ⟨N, hNc, hNa, hN, hN0, hNM⟩ : ∃ N : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ N t ω) ∧
      StronglyAdapted ℱ N ∧ IsLocalMartingale N ℱ P ∧ (∀ ω, N 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, N t ω = M t ω := by
    have hG : MeasurableSet[ℱ 0] {ω | M 0 ω = 0} := (hMa 0).measurable (measurableSet_singleton 0)
    have hGa : StronglyAdapted ℱ fun t ↦ {ω | M 0 ω = 0}.indicator (M t) := fun t ↦
      (hMa t).indicator (ℱ.mono zero_le _ hG)
    have hGc (ω : Ω) : Continuous fun t ↦ {ω | M 0 ω = 0}.indicator (M t) ω := by
      by_cases hω : ω ∈ {ω | M 0 ω = 0}
      · simpa only [indicator_of_mem hω] using hMc ω
      · simpa only [indicator_of_notMem hω] using continuous_const
    have hGe : ∀ᵐ ω ∂P, ∀ t, {ω | M 0 ω = 0}.indicator (M t) ω = M t ω :=
      hM0.mono fun ω h t ↦ indicator_of_mem (s := {ω | M 0 ω = 0}) h _
    refine ⟨fun t ↦ {ω | M 0 ω = 0}.indicator (M t), hGc, hGa, isLocalMartingale_congr_ae hM hGa
      (fun ω ↦ (hGc ω).isCadlag) (hGe.mono fun ω h t ↦ (h t).symm), fun ω ↦ ?_, hGe⟩
    by_cases hω : ω ∈ {ω | M 0 ω = 0}
    · exact (indicator_of_mem hω _).trans hω
    · exact indicator_of_notMem hω _
  have hF := isFiniteVariationProcess_driftPath_min (T := T) ha' fun ω ↦ hai ω
  have hF0 (ω : Ω) : driftPath a' (min 0 T) ω = 0 := hF.zero ω
  refine ⟨fun t ω ↦ x ω + N t ω + driftPath a' (min t T) ω, N, _,
    ⟨hN, hNa, hNc, hN0, hF, fun t ω ↦ ?_⟩, ?_, ?_, σ', hσ', hσe, ?_⟩
  · simp only [hN0, hF0, add_zero]
  · filter_upwards [he, hNM, hMe] with ω h1 h2 h3 t ht
    rw [h1 t ht, h2 t, h3 t, min_eq_left ht]
    ring
  · filter_upwards [hae] with ω h t
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (min_le_right t T)) h)
  · filter_upwards [hNM, hMe] with ω h2 h3 t
    rw [h2 t, h3 t]

end Forms

end MathFinLib
