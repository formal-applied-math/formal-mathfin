/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.IntegrationByParts
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoSecondMoment
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
public import MathFinLib.Probability.Martingales.DriftUniqueness
public import MathFinLib.Probability.Martingales.StoppedMartingaleTests

/-!
# Itô processes with square integrable integrands, and the other forms of an Itô process

`IsItoProcess hB T c α γ w` says that `w` is the Itô process `c + ∫ α ds + ∑ⱼ ∫ γⱼ dBʲ` on `[0, T]`,
with a random initial value `c`, for a drift and integrands of finite mean energy. The equality is
required almost surely at each time. The predicate carries the conditions that integration by parts
and the second moment need, so that these two results can be composed with sums and differences.

The library writes `dX = a dt + ∑ⱼ σⱼ dBʲ` in four ways, each with the conditions of the theorems
it serves.

* `HasItoDifferential` is the general one. The coefficients have predictable versions; along almost
  every path the drift is integrable and the noise is square integrable on `(0, T]`.
* `ItoProc` has a drift with continuous paths, not necessarily predictable, and a noise with
  continuous adapted paths that is square integrable in time and probability.
* `IsItoProcessUntil` has predictable coefficients, continuous adapted paths of `X`, and the
  equation up to a random time.
* `IsItoProcess` has an adapted drift and predictable noise of finite mean energy, and the equation
  almost surely at each time.

Each of the other three gives the first, for Brownian motions with continuous paths: the second when
its drift is predictable, the third when the equation holds up to `T`, and the last when its drift
has a predictable version, its paths are continuous and its start is known at time zero. The second
and the third also ask that the filtration contain the null sets at time zero.

For a filtration with those null sets a process with an Itô differential agrees on `[0, T]` with a
continuous semimartingale. Its martingale part is the sum of the Itô integrals and its part of
finite variation is the integral of the drift.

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
* `HasItoDifferential.exists_isLocalMartingale`: the noise is a continuous local martingale.
* `HasItoDifferential.isLocalMartingale_iff`: a process with an Itô differential is a local
  martingale if and only if its drift vanishes.
* `HasItoDifferential.isLocalMartingale`: a process with a differential without drift on every
  horizon is a local martingale on `[0, ∞)`.
* `HasItoDifferential.lintegral_sq_ne_top_of_martingale`: the integrands of a square-integrable
  martingale are square integrable in time and outcome.
* `HasItoDifferential.exists_isSemimartingaleDecomposition`: a process with an Itô differential
  agrees on the horizon with a continuous semimartingale.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §§3.2–3.3, for continuous semimartingales
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Proposition IV.1.2,
  for the uniqueness of the decomposition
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
structure `ItoProc` asks for a drift with continuous paths and does not say that it is predictable,
so this is a hypothesis. The filtration contains the null sets at time zero. -/
theorem FilteredIto.CommonIto.ItoProc.hasItoDifferential
    {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := P) T ℱ)}
    (hX : FilteredIto.CommonIto.ItoProc hB T X y a σ φ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ P ≤ ℱ 0) {i : ι}
    (hap : IsStronglyPredictable ℱ (a i)) : HasItoDifferential hB T (X i) (a i) (σ i) := by
  have ha : PredictableMemLp ℱ P T 1 (a i) := .of_ae h0 hap (hX.drift.mono fun ω h ↦
    memLp_one_iff_integrable.2 ((h i).integrableOn_Icc.mono_set Ioc_subset_Icc_self))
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

/-- **An Itô process up to the horizon has an Itô differential**, for a filtration that contains the
null sets at time zero. -/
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

end Forms

/-! ### Itô processes are continuous semimartingales -/

section Semimartingale

open ItoLocalMartingale AdaptedDrift

variable {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}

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
  boundedVariation ω := DriftUniqueness.locallyBoundedVariationOn_driftPath_comp
    (τ := fun t ↦ min t T) (fun _ _ h ↦ min_le_min_right T h) fun t ↦
      (hbi ω).mono_set (Ioc_subset_Ioc_right (min_le_right t T))

/-- **The noise of an Itô process is a continuous local martingale.** For `dX = a dt + ∑ⱼ σⱼ dBʲ` on
`[0, T]` there is a continuous local martingale `M` from `0`, frozen after `T`, with
`X_t = X_0 + ∫_0^t a ds + M_t` for all `t ≤ T`, almost surely. -/
theorem HasItoDifferential.exists_isLocalMartingale (h0 : nullsAlg mΩ P ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : HasItoDifferential hB T X a σ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ P ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (HasItoDifferential hB T M (fun _ _ ↦ 0) σ) ∧
      ∀ᵐ ω ∂P, ∀ t, X (min t T) ω = X 0 ω + driftPath a (min t T) ω + M t ω := by
  obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := hX
  obtain ⟨N, hNc, hNa, hN, hNe⟩ := FilteredIto.CommonIto.exists_isLocalMartingale_sum_localItoMod h0
    (fun j ↦ hB.filtered j) hBc hσ'
  have hN0 : ∀ᵐ ω ∂P, N 0 ω = 0 := by
    filter_upwards [hNe, ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)]
      with ω h1 h2
    rw [h1, min_eq_left zero_le]
    exact Finset.sum_eq_zero fun j _ ↦ h2 j
  have hMa : StronglyAdapted ℱ fun t ω ↦ N t ω - N 0 ω := fun t ↦
    (hNa t).sub ((hNa 0).mono (ℱ.mono zero_le))
  have hMc (ω : Ω) : Continuous fun t ↦ N t ω - N 0 ω := (hNc ω).sub continuous_const
  refine ⟨fun t ω ↦ N t ω - N 0 ω, isLocalMartingale_congr_ae hN hMa (fun ω ↦ (hMc ω).isCadlag) ?_,
    hMa, hMc, fun ω ↦ sub_self _, ?_, ?_⟩
  · filter_upwards [hN0] with ω h1 t
    rw [h1, sub_zero]
  · refine HasItoDifferential.of_eq (x := fun _ ↦ 0) measurable_const (.const 0) hσ' hσe ?_
    filter_upwards [hNe, hN0] with ω h1 h2 t ht
    rw [h1, h2, min_eq_left ht]
    simp [driftPath]
  · filter_upwards [he, hNe, hN0, hae] with ω h1 h2 h3 h4 t
    have h5 := h1 0 zero_le
    have h6 := h2 0
    rw [min_eq_left zero_le] at h6
    rw [← h6, h3] at h5
    rw [h1 _ (min_le_right t T), h2, h5, h3, driftPath_congr_ae h4 (min_le_right t T)]
    simp [driftPath]

/-- **An Itô process is a local martingale if and only if its drift vanishes.** Let
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, for a process `X` that is adapted with every path continuous.
Then `X - X_0`, stopped at `T`, is a local martingale if and only if, for almost every path,
`a_s = 0` for almost every `s ≤ T`. The integral of the drift would be a continuous local martingale
of finite variation. -/
theorem HasItoDifferential.isLocalMartingale_iff (h0 : nullsAlg mΩ P ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : HasItoDifferential hB T X a σ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    IsLocalMartingale (fun t ω ↦ X (min t T) ω - X 0 ω) ℱ P ↔
      ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, a s ω = 0 := by
  obtain ⟨a', ha', hai, hae⟩ := hX.drift
  obtain ⟨M, hM, hMa, hMc, hM0, -, hXM⟩ := hX.exists_isLocalMartingale h0 hBc
  have hF := isFiniteVariationProcess_driftPath_min (T := T) ha' fun ω ↦
    memLp_one_iff_integrable.1 (hai ω)
  have hYa : StronglyAdapted ℱ fun t ω ↦ X (min t T) ω - X 0 ω := fun t ↦
    ((hXa _).mono (ℱ.mono (min_le_left t T))).sub ((hXa 0).mono (ℱ.mono zero_le))
  have hYc (ω : Ω) : Continuous fun t ↦ X (min t T) ω - X 0 ω :=
    ((hXc ω).comp (continuous_id.min continuous_const)).sub continuous_const
  have hdec : ∀ᵐ ω ∂P, ∀ t, X (min t T) ω - X 0 ω = driftPath a' (min t T) ω + M t ω := by
    filter_upwards [hXM, hae] with ω h1 h2 t
    rw [h1 t, driftPath_congr_ae h2 (min_le_right t T)]
    ring
  refine ⟨fun hY ↦ ?_, fun ha ↦ isLocalMartingale_congr_ae hM hYa (fun ω ↦ (hYc ω).isCadlag) ?_⟩
  · have hFm : IsLocalMartingale (fun t ω ↦ driftPath a' (min t T) ω) ℱ P := by
      refine isLocalMartingale_congr_ae (isLocalMartingale_sub hY hM) hF.adapted
        (fun ω ↦ (hF.continuous ω).isCadlag) ?_
      filter_upwards [hdec] with ω h1 t
      rw [h1 t, add_sub_cancel_right]
    filter_upwards [ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation hFm hF.adapted
      hF.continuous hF.boundedVariation hF.zero, hae] with ω h1 h2
    filter_upwards [h2, ae_eq_zero_of_driftPath_eq_zero (memLp_one_iff_integrable.1 (hai ω))
      fun t ht ↦ by simpa only [min_eq_left ht] using h1 t] with s h3 h4 using h3.symm.trans h4
  · filter_upwards [hdec, ha, hae] with ω h1 h2 h3 t
    have h4 : driftPath a' (min t T) ω = 0 := by
      rw [driftPath_congr_ae (v := fun _ _ ↦ 0) (by
        filter_upwards [h2, h3] with s h5 h6 using h6.trans h5) (min_le_right t T)]
      simp [driftPath]
    rw [h1 t, h4, zero_add]

/-- **Integrals against a Brownian family are local martingales.** An adapted càdlàg process that
has an Itô differential without drift on every `[0, T]` is a local martingale. The coefficients may
depend on `T`. The filtration contains the null sets. -/
theorem HasItoDifferential.isLocalMartingale (h0 : nullsAlg mΩ P ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (h : ∀ T, ∃ σ, HasItoDifferential hB T X (fun _ _ ↦ 0) σ) :
    IsLocalMartingale X ℱ P := by
  choose σ hσ using h
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ (hσ n).ae_continuousOn hBc] with ω h1
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact (h1 n).continuousAt (mem_of_superset (Iio_mem_nhds hn) fun s hs ↦ ⟨zero_le, hs.le⟩)
  -- a version with every path continuous
  obtain ⟨G, hG, hGc, hGood⟩ := exists_nullsAlg_of_ae (μ := P) hc
  let Y (t : ℝ≥0) : Ω → ℝ := G.indicator (X t)
  have hYa : StronglyAdapted ℱ Y := fun t ↦ (hXa t).indicator (ℱ.mono zero_le _ (h0 _ hG))
  have hYc (ω : Ω) : Continuous fun t ↦ Y t ω := by
    by_cases hω : ω ∈ G
    · simpa only [Y, indicator_of_mem hω] using hGood ω hω
    · simpa only [Y, indicator_of_notMem hω] using continuous_const
  have hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
    filter_upwards [ae_iff.2 hGc] with ω hω t
    exact indicator_of_mem hω _
  refine isLocalMartingale_congr_ae
    ((isLocalMartingale_iff_forall_min hYa hYc).2 fun n ↦ ?_) hXa hXc hYX
  obtain ⟨M, hM, -, -, -, -, hXM⟩ := (hσ n).exists_isLocalMartingale h0 hBc
  refine isLocalMartingale_congr_ae (isLocalMartingale_add (isLocalMartingale_const (hYa 0)) hM)
    (fun t ↦ (hYa (min t n)).mono (ℱ.mono (min_le_left _ _)))
    (fun ω ↦ ((hYc ω).comp (continuous_id.min continuous_const)).isCadlag) ?_
  filter_upwards [hXM, hYX] with ω h1 h2 t
  rw [h2, h2, h1, driftPath, integral_zero, add_zero]

/-- **The integrand of a square-integrable martingale** is square integrable in time and outcome: if
a continuous martingale has the differential `dX = ∑ⱼ σⱼ dBʲ` on `[0, T]` and `X_T` is square
integrable, then `E ∫₀ᵀ σⱼ² ds < ∞`. -/
theorem HasItoDifferential.lintegral_sq_ne_top_of_martingale
    (hd : HasItoDifferential hB T X (fun _ _ ↦ 0) σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : Martingale X ℱ P) (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hX2 : MemLp (X T) 2 P) (j : J) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂P ≠ ∞ := by
  have hsq (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  choose γ hγ hγe using fun j ↦ (hd.noise j).exists_pathwiseSquareIntegrable
  choose ρ hρ hρT hρn hρm using fun n ↦ exists_common_energyStop hγ n Finset.univ
  let D (t : ℝ≥0) (ω : Ω) : ℝ := X t ω - X 0 ω
  have hD : Martingale D ℱ P :=
    hX.sub (martingale_const_fun ℱ P (hX.stronglyAdapted 0) (hX.integrable 0))
  -- Doob's inequality bounds the energy up to each stop
  have hdoob := hD.lintegral_iSup_le_enorm_rpow_le T
    (fun ω ↦ ((hXc ω).sub continuous_const).isRightContinuous) (p := 2) one_lt_two
  set C : ℝ≥0∞ := ENNReal.ofReal ((2 / (2 - 1)) ^ (2 : ℝ)) * ∫⁻ ω, ‖D T ω‖ₑ ^ (2 : ℝ) ∂P
  have hC : C ≠ ∞ := by
    have h1 : MemLp (X 0) 2 P :=
      (memLp_congr_ae (hX.condExp_ae_eq (zero_le (a := T)))).1 (hX2.condExp one_le_two)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        (hX2.sub h1).eLpNorm_lt_top).ne
  have hle (n : ℕ) :
      ∫⁻ ω, ∫⁻ s in Ioc 0 (ρ n ω), ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P ≤ C := by
    have h1 := lintegral_sq_add_sum_localItoMod hB hBc hγ n (hρ n) (hρT n)
      (fun j ↦ hρn n j (Finset.mem_univ j)) 0
    simp only [zero_add, zero_pow two_ne_zero, ENNReal.ofReal_zero] at h1
    refine (Finset.single_le_sum (f := fun j ↦ ∫⁻ ω, ∫⁻ s in Ioc 0 (ρ n ω),
      ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure ∂P) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j)).trans (h1.symm.trans_le (le_trans (lintegral_mono_ae ?_) hdoob))
    filter_upwards [hd.ae_forall_eq hBc hγ hγe] with ω h2
    have h3 : ∑ j, localItoMod (hB.filtered j) (hγ j) (ρ n ω) ω = D (ρ n ω) ω := by
      simp only [D, h2 _ (hρT n ω), driftPath, integral_zero]
      ring
    rw [h3, hsq, ENNReal.rpow_two]
    gcongr
    exact le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖D t ω‖ₑ) (ρ n ω) (hρT n ω)
  -- the stops reach the horizon
  let E (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, ENNReal.ofReal (γ j s ω ^ 2) ∂timeMeasure
  have hE : Measurable E := Measurable.lintegral_prod_left'
    (f := fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (γ j p.1 p.2 ^ 2))
    (((hγ j).predictable.mono ℱ.predictable_le_prod).measurable.pow_const 2).ennreal_ofReal
  have hA (n : ℕ) : MeasurableSet {ω | T ≤ ρ n ω} := measurableSet_le measurable_const
    (measurable_of_Iic fun r ↦ ℱ.le r _ (hρ n r))
  have hlim (ω : Ω) : E ω ≤ liminf (fun n ↦ {ω | T ≤ ρ n ω}.indicator E ω) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have h1 : ∀ᶠ n : ℕ in atTop, ∀ i, energy T (γ i) T ω < n + 1 := by
      refine eventually_all.2 fun i ↦ ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (energy T (γ i) T ω)]
        with n hn
      exact hn.trans (lt_add_one _)
    filter_upwards [h1] with n hn
    rw [indicator_of_mem]
    exact hρm n ω T le_rfl fun i _ ↦ le_energyStop_of_lt (hγ i) n le_rfl (hn i)
  refine ne_top_of_le_ne_top hC ?_
  calc ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂P
      = ∫⁻ ω, E ω ∂P := lintegral_congr_ae ((hγe j).mono fun ω h1 ↦
        lintegral_congr_ae (h1.mono fun s h2 ↦ by simp only [hsq, h2]))
    _ ≤ ∫⁻ ω, liminf (fun n ↦ {ω | T ≤ ρ n ω}.indicator E ω) atTop ∂P := lintegral_mono hlim
    _ ≤ liminf (fun n ↦ ∫⁻ ω, {ω | T ≤ ρ n ω}.indicator E ω ∂P) atTop :=
        lintegral_liminf_le fun n ↦ hE.indicator (hA n)
    _ ≤ liminf (fun _ : ℕ ↦ C) atTop := by
        refine liminf_le_liminf (.of_forall fun n ↦ (lintegral_mono fun ω ↦ ?_).trans (hle n))
        by_cases hω : T ≤ ρ n ω
        · rw [indicator_of_mem hω, le_antisymm (hρT n ω) hω]
        · rw [indicator_of_notMem hω]
          exact zero_le
    _ = C := liminf_const _

/-- **A process with an Itô differential is a continuous semimartingale.** Let
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]`, for Brownian motions with continuous paths and a filtration
that contains the null sets at time zero. Then for almost every path `X` agrees on `[0, T]` with the
sum of an initial value known at time zero, a continuous local martingale and a continuous process
of finite variation. The local martingale has the differential `∑ⱼ σⱼ dBʲ`, so on `[0, T]` it is the
sum of the Itô integrals, and the process of finite variation is `∫ a dt`, stopped at `T`. -/
theorem HasItoDifferential.exists_isSemimartingaleDecomposition (h0 : nullsAlg mΩ P ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : HasItoDifferential hB T X a σ) :
    ∃ Z M F : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition ℱ P Z M F ∧
      StronglyMeasurable[ℱ 0] (Z 0) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = X t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, F t ω = driftPath a (min t T) ω) ∧
      HasItoDifferential hB T M (fun _ _ ↦ 0) σ := by
  obtain ⟨Y, hYa, -, hYX⟩ := hX.exists_version hBc h0
  obtain ⟨a', ha', hai, hae⟩ := hX.drift
  obtain ⟨M, hM, hMa, hMc, hM0, hMσ, hXM⟩ := hX.exists_isLocalMartingale h0 hBc
  have hF := isFiniteVariationProcess_driftPath_min (T := T) ha' fun ω ↦
    memLp_one_iff_integrable.1 (hai ω)
  have hFa : ∀ᵐ ω ∂P, ∀ t, driftPath a' (min t T) ω = driftPath a (min t T) ω :=
    hae.mono fun ω h t ↦ driftPath_congr_ae h (min_le_right t T)
  have hZ (ω : Ω) : Y 0 ω + M 0 ω + driftPath a' (min 0 T) ω = Y 0 ω := by
    rw [hM0, show driftPath a' (min 0 T) ω = 0 from hF.zero ω, add_zero, add_zero]
  refine ⟨fun t ω ↦ Y 0 ω + M t ω + driftPath a' (min t T) ω, M, _,
    ⟨hM, hMa, hMc, hM0, hF, fun t ω ↦ by rw [hZ]⟩, ?_, ?_, hFa, hMσ⟩
  · simpa only [hZ] using hYa 0
  · filter_upwards [hYX, hFa, hXM] with ω h1 h2 h3 t ht
    have h4 := h3 t
    rw [min_eq_left ht] at h4
    rw [h4, h1 0 zero_le, h2 t, min_eq_left ht]
    ring

end Semimartingale

end MathFinLib
