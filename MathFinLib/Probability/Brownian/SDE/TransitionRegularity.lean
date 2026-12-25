/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.FlowDependence
public import MathFinLib.Probability.Brownian.SDE.KolmogorovBackward

/-!
# Regularity of the transition law in the time and the place of the start

Let `X` solve `dX = b(t, X) dt + σ(t, X) dB` for a finite Brownian family, and let
`w(s, x) = E[g(X_T)]` for the solution that is at `x` at the time `s`. This file proves:

* `w` is continuous in `s` and `x` together, if the coefficients are Lipschitz in the state and `g`
  is continuous and of polynomial growth;
* `w` has partial derivatives in `x` of the orders one and two that are bounded on `[0, T] × ℝ^ι`
  and continuous in `s` and `x` together, if `b`, `σ` and `g` have bounded continuous derivatives in
  the state of the orders one and two.

The derivatives are the means of `g'(X) Y` and `g''(X) Y Y + g'(X) Z`, with the first and the second
derivative `Y` and `Z` of the solution in its start. For the continuity in the starting time all
solutions are put on one space and one interval, with coefficients that vanish before the starting
time (`MathFinLib.Probability.Brownian.SDE.FlowDependence`). Nothing is asked of the coefficients as
functions of time but that they are measurable and that their bounds hold uniformly on bounded
intervals.

The diffusion matrix may be degenerate, so the regularity of `w` comes from `g` alone. If the
diffusion matrix is bounded away from zero, the theory of parabolic equations gives derivatives of
`w` before the time `T` also for a `g` without derivatives. That is a different argument, and it is
not here.

## Main results

* `FilteredIto.continuous_integral_transitionKernel_of_growth`: the joint continuity of `w`.
* `FilteredIto.IsTangentFlow.hasFDerivAt_integral_transitionKernel`: for differentiable
  coefficients and a differentiable Lipschitz `g`, the derivative of `x ↦ ∫ g d(transition
  kernel)` through the linearised flow.
* `FilteredIto.IsTwiceDifferentiableCoeff.exists_hasBoundedSpaceDerivs`: its derivatives in the
  state.

## References

* [A. Friedman, *Stochastic Differential Equations and Applications*, Volume 1][Friedman1975SDE],
  chapter 5
* [P. E. Protter, *Stochastic Integration and Differential Equations*][Protter2005], §V.7
* [H. Kunita, *Stochastic differential equations and stochastic flows of
  diffeomorphisms*][Kunita1984], chapter II

## Tags

transition kernel, stochastic flow, Feller property, regularity, dependence on the initial
condition, backward Kolmogorov equation, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open scoped NNReal ENNReal

namespace MathFinLib.FilteredIto

variable {ι J Ω : Type*} [Fintype ι] [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
  {g : (ι → ℝ) → ℝ} {T K L : ℝ≥0}

/-! ### Coefficients that start late

The solution from `x` at the time `s` is compared for different `s`. For that all of them are put on
one space and on one interval: the coefficients are zero before `s`, so the solution from `x` at the
time zero stays at `x` until `s`. -/

section LateStart

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ≥0 → (ι → ℝ) → W} {s t : ℝ≥0}

/-- The coefficient `f` from the time `s` on, and zero before. -/
private def lateStart (s : ℝ≥0) (f : ℝ≥0 → (ι → ℝ) → W) : ℝ≥0 → (ι → ℝ) → W := (Ici s).indicator f

omit [Fintype ι] [NormedSpace ℝ W] in
private theorem lateStart_of_le (h : s ≤ t) : lateStart s f t = f t := indicator_of_mem h f

omit [Fintype ι] [NormedSpace ℝ W] in
private theorem lateStart_of_lt (h : t < s) : lateStart s f t = 0 :=
  indicator_of_notMem (notMem_Ici.2 h) f

omit [Fintype ι] [NormedSpace ℝ W] in
private theorem lateStart_induction {P : ((ι → ℝ) → W) → Prop} (hf : P (f t)) (h0 : P 0) :
    P (lateStart s f t) := by
  rcases le_or_gt s t with h | h
  · rwa [lateStart_of_le h]
  · rwa [lateStart_of_lt h]

omit [Fintype ι] [NormedSpace ℝ W] in
private theorem eventually_lateStart_eq (h : t ≠ s) :
    ∀ᶠ r in 𝓝 s, lateStart r f t = lateStart s f t := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [lt_mem_nhds h] with r hr
    rw [lateStart_of_lt h, lateStart_of_lt hr]
  · filter_upwards [gt_mem_nhds h] with r hr
    rw [lateStart_of_le h.le, lateStart_of_le (le_of_lt hr)]

private theorem fderiv_lateStart :
    fderiv ℝ (lateStart s f t) = lateStart s (fun t ↦ fderiv ℝ (f t)) t := by
  rcases le_or_gt s t with h | h
  · rw [lateStart_of_le h, lateStart_of_le h]
  · rw [lateStart_of_lt h, lateStart_of_lt h, fderiv_zero]

omit [Fintype ι] [NormedSpace ℝ W] in
private theorem measurable_lateStart [MeasurableSpace W] (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (lateStart s f)) := by
  have h : Function.uncurry (lateStart s f)
      = (Prod.fst ⁻¹' Ici s).indicator (Function.uncurry f) := by
    ext p
    simp only [Function.uncurry, lateStart, indicator, mem_preimage]
    split_ifs <;> rfl
  rw [h]
  exact hf.indicator (measurable_fst measurableSet_Ici)

omit [Fintype ι] in
private theorem continuous_fderiv_fderiv_lateStart [Finite ι]
    (hf : ∀ t, Continuous (fderiv ℝ (fderiv ℝ (f t)))) (t : ℝ≥0) :
    Continuous (fderiv ℝ (fderiv ℝ (lateStart s f t))) := by
  have := Fintype.ofFinite ι
  rw [fderiv_lateStart, fderiv_lateStart]
  exact lateStart_induction (hf t) continuous_const

private theorem LipschitzCoeff.lateStart (hK : LipschitzCoeff b σ T K) (s : ℝ≥0) :
    LipschitzCoeff (lateStart s b) (lateStart s σ) T K where
  measurable_drift := measurable_lateStart hK.measurable_drift
  measurable_diffusion := measurable_lateStart hK.measurable_diffusion
  lipschitz_drift t ht := lateStart_induction (hK.lipschitz_drift t ht) (.const' 0)
  lipschitz_diffusion t ht := lateStart_induction (hK.lipschitz_diffusion t ht) (.const' 0)
  norm_drift_zero_le t ht := lateStart_induction (P := fun f ↦ ‖f 0‖ ≤ K)
    (hK.norm_drift_zero_le t ht) (by simp)
  norm_diffusion_zero_le t ht := lateStart_induction (P := fun f ↦ ‖f 0‖ ≤ K)
    (hK.norm_diffusion_zero_le t ht) (by simp)

private theorem IsLipschitzCoeff.lateStart (hc : IsLipschitzCoeff b σ) (s : ℝ≥0) :
    IsLipschitzCoeff (lateStart s b) (lateStart s σ) := fun T ↦
  (hc T).imp fun _ hK ↦ hK.lateStart s

private theorem lipschitzWith_fderiv_lateStart
    (hL : ∀ t ≤ T, LipschitzWith L (fderiv ℝ (b t)) ∧ LipschitzWith L (fderiv ℝ (σ t))) (s : ℝ≥0) :
    ∀ t ≤ T, LipschitzWith L (fderiv ℝ (lateStart s b t)) ∧
      LipschitzWith L (fderiv ℝ (lateStart s σ t)) := fun t ht ↦ by
  rw [fderiv_lateStart, fderiv_lateStart]
  exact ⟨lateStart_induction (hL t ht).1 (.const' 0), lateStart_induction (hL t ht).2 (.const' 0)⟩

private theorem IsTwiceDifferentiableCoeff.lateStart (hc : IsTwiceDifferentiableCoeff b σ)
    (s : ℝ≥0) : IsTwiceDifferentiableCoeff (lateStart s b) (lateStart s σ) where
  isLipschitzCoeff := hc.isLipschitzCoeff.lateStart s
  differentiable_drift t := lateStart_induction (hc.differentiable_drift t) (differentiable_const 0)
  differentiable_diffusion t :=
    lateStart_induction (hc.differentiable_diffusion t) (differentiable_const 0)
  differentiable_fderiv_drift t := by
    rw [fderiv_lateStart]
    exact lateStart_induction (hc.differentiable_fderiv_drift t) (differentiable_const 0)
  differentiable_fderiv_diffusion t := by
    rw [fderiv_lateStart]
    exact lateStart_induction (hc.differentiable_fderiv_diffusion t) (differentiable_const 0)
  lipschitzWith_fderiv T := (hc.lipschitzWith_fderiv T).imp fun _ hL ↦
    lipschitzWith_fderiv_lateStart hL s

private theorem ae_timeMeasureT_ne (T s : ℝ≥0) : ∀ᵐ r ∂timeMeasureT T, r ≠ s :=
  ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (ItoIntegralL2.timeMeasure_singleton s))

/-- The solution of the equation that starts late, at a time after `s`, has the transition law. -/
private theorem map_eq_transitionKernel_of_lateStart (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {U : Ω → C(ℝ≥0, ι → ℝ)}
    (hU : SolvesSDE hB (lateStart s b) (lateStart s σ) U) {x : ι → ℝ} (hx : ∀ᵐ ω ∂μ, U ω 0 = x)
    (hst : s ≤ t) : μ.map (fun ω ↦ U ω t) = transitionKernel hc s t x := by
  obtain ⟨K, hK⟩ := hc s
  have hK' := hK.lateStart s
  have hC : IsSDESolution hB (fun _ _ ↦ 0) (fun _ _ ↦ 0) s (fun _ ↦ x) fun _ _ ↦ x :=
    (isSDESolution_iff_hasItoDifferential hBc (IsPathIntegrableCoeff.of_continuous
      (b := fun _ ↦ 0) (σ := fun _ ↦ 0) continuous_const continuous_const s)).2
        ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ continuous_const, ae_of_all _ fun _ ↦ rfl,
          fun i ↦ .const hB hBc s (x i)⟩
  have hlt : ∀ᵐ r ∂timeMeasureT s, r < s := by
    filter_upwards [ae_timeMeasureT_ne s s, ae_restrict_mem measurableSet_Ioc] with r hr hrs
    exact hrs.2.lt_of_ne hr
  have hs : ∀ᵐ ω ∂μ, U ω s = x := by
    have h1 := ((hU s).congr_start hx).lintegral_runningSup_sub_rpow_le (G := fun _ _ ↦ 0) hBc
      le_rfl hK'.measurable_drift measurable_const hK'.lipschitz_drift hK'.lipschitz_diffusion hC
      (ae_of_all _ fun ω ↦ hlt.mono fun r hr ↦ by simp [lateStart_of_lt hr])
      (ae_of_all _ fun ω ↦ hlt.mono fun r hr ↦ by simp [lateStart_of_lt hr])
    simp only [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two, lintegral_const,
      zero_mul, add_zero, mul_zero, ENNReal.rpow_two, nonpos_iff_eq_zero] at h1
    refine (ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero (Y := fun _ _ ↦ x)
      (fun r ↦ (((hU s).adapted r).mono (ℱ.le r)).aestronglyMeasurable)
      (fun _ ↦ aestronglyMeasurable_const) (hU s).continuous (fun _ ↦ continuous_const)
      h1).mono fun ω hω ↦ hω s le_rfl
  have h1 := (hU.restart hBc s)
  simp only [lateStart_of_le (le_self_add : s ≤ s + _)] at h1
  have h2 := h1.map_eq_transitionKernel hc (IsBrownianFamily.continuous_shift hBc s) (x := x)
    (hs.mono fun ω hω ↦ by simpa using hω) t
  rw [← h2]
  simp only [pathAfter_apply, add_tsub_cancel_of_le hst]

/-- A family of processes that converges uniformly on `[0, T]` in every `Lᵖ` converges as functions
of the outcome and of the time, and at the time `T`. -/
private theorem tendstoInEveryLp_prod_and_apply {𝒜 : Type*} {l : Filter 𝒜}
    {D : 𝒜 → ℝ≥0 → Ω → ι → ℝ} {D₀ : ℝ≥0 → Ω → ι → ℝ}
    (h : IsLpNull μ l fun q ω ↦ runningSup (fun t ↦ D q t ω - D₀ t ω) T)
    (hD : ∀ q, StronglyAdapted ℱ (D q)) (hDc : ∀ q ω, Continuous fun t ↦ D q t ω)
    (hD₀ : StronglyAdapted ℱ D₀) (hD₀c : ∀ ω, Continuous fun t ↦ D₀ t ω)
    (hfin : ∀ p : ℝ, 0 < p → ∫⁻ ω, runningSup (fun t ↦ D₀ t ω) T ^ p ∂μ ≠ ∞) :
    TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun q z ↦ D q z.2 z.1) l (fun z ↦ D₀ z.2 z.1) ∧
      TendstoInEveryLp μ (fun q ω ↦ D q T ω) l (D₀ T) := by
  have h1 {η : Measure ℝ≥0} [IsFiniteMeasure η] (hη : ∀ᵐ r ∂η, r ≤ T) :=
    TendstoInEveryLp.of_runningSup h (fun q t ↦ (hD q t).mono (ℱ.le t)) hDc
      (fun t ↦ (hD₀ t).mono (ℱ.le t)) hD₀c hfin hη
  have h2 := h1 (η := Measure.dirac T) (by rw [ae_dirac_eq]; exact le_rfl)
  rw [Measure.prod_dirac] at h2
  exact ⟨h1 ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr ↦ hr.2), h2.comp_map (by fun_prop)⟩

private theorem ae_eventually_lateStart_eq (T s : ℝ≥0) (x : ι → ℝ) :
    ∀ᵐ r ∂timeMeasureT T, ∀ᶠ q : ℝ≥0 × (ι → ℝ) in 𝓝 (s, x),
      lateStart q.1 b r = lateStart s b r ∧ lateStart q.1 σ r = lateStart s σ r :=
  (ae_timeMeasureT_ne T s).mono fun _ hr ↦ (continuous_fst.tendsto (s, x)).eventually
    ((eventually_lateStart_eq hr).and (eventually_lateStart_eq hr))

variable {X : ℝ≥0 → (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)}
  {Y : ℝ≥0 → (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))}
  {Z : ℝ≥0 → (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ))}

/-- **The solution depends continuously on the time and the place of the start**, in every `Lᵖ`: as
a function of the outcome and of the time on `[0, T]`, and at the time `T`. The coefficients are
Lipschitz in the state; they need not be continuous in time. -/
private theorem tendstoInEveryLp_solution_lateStart (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ s x, SolvesSDE hB (lateStart s b) (lateStart s σ) (X s x))
    (hX0 : ∀ s x, ∀ᵐ ω ∂μ, X s x ω 0 = x) (T s : ℝ≥0) (x : ι → ℝ) :
    TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun q z ↦ X q.1 q.2 z.1 z.2) (𝓝 (s, x))
        (fun z ↦ X s x z.1 z.2) ∧
      TendstoInEveryLp μ (fun q ω ↦ X q.1 q.2 ω T) (𝓝 (s, x)) fun ω ↦ X s x ω T := by
  obtain ⟨K, hK⟩ := hc T
  have hfX (p : ℝ) (hp : 0 < p) : ∫⁻ ω, runningSup (fun t ↦ X s x ω t) T ^ p ∂μ ≠ ∞ := by
    obtain ⟨M, hM⟩ := (hc.lateStart s).exists_forall_lintegral_runningSup_rpow_le hB hBc hp T ‖x‖₊
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hM x le_rfl _ (hX s x) (hX0 s x))
  exact tendstoInEveryLp_prod_and_apply (D := fun q t ω ↦ X q.1 q.2 ω t)
    (D₀ := fun t ω ↦ X s x ω t)
    (isLpNull_runningSup_sub_of_isSDESolution hBc (ae_eventually_lateStart_eq T s x)
      (fun q ↦ hK.lateStart q.1) (hK.lateStart s) (continuous_snd.tendsto (s, x))
      (fun q ↦ (hX q.1 q.2 T).congr_start (hX0 _ _)) ((hX s x T).congr_start (hX0 s x)))
    (fun q ↦ (hX q.1 q.2 T).adapted) (fun q ω ↦ (X q.1 q.2 ω).continuous) (hX s x T).adapted
    (fun ω ↦ (X s x ω).continuous) hfX

/-- **Joint continuity of the derivatives in the time and the place of the start.** The linearised
flow and the twice linearised flow at the time `T` depend continuously, in every `Lᵖ`, on the time
and the place of the start. The coefficients need not be continuous in time. -/
private theorem tendstoInEveryLp_tangent_lateStart (hc : IsTwiceDifferentiableCoeff b σ)
    (hb2 : ∀ t, Continuous (fderiv ℝ (fderiv ℝ (b t))))
    (hσ2 : ∀ t, Continuous (fderiv ℝ (fderiv ℝ (σ t)))) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ s x, SolvesSDE hB (lateStart s b) (lateStart s σ) (X s x))
    (hX0 : ∀ s x, ∀ᵐ ω ∂μ, X s x ω 0 = x)
    (hY : ∀ s, IsTangentFlow hB (lateStart s b) (lateStart s σ) (X s) (Y s))
    (hZ : ∀ s, IsSecondTangentFlow hB (lateStart s b) (lateStart s σ) (X s) (Y s) (Z s))
    (T s : ℝ≥0) (x : ι → ℝ) :
    (∀ v, TendstoInEveryLp μ (fun q ω ↦ Y q.1 q.2 ω T v) (𝓝 (s, x)) fun ω ↦ Y s x ω T v) ∧
      ∀ v w, TendstoInEveryLp μ (fun q ω ↦ Z q.1 q.2 ω T v w) (𝓝 (s, x))
        fun ω ↦ Z s x ω T v w := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  obtain ⟨L, hL⟩ := hc.lipschitzWith_fderiv T
  have hl := ae_eventually_lateStart_eq (b := b) (σ := σ) T s x
  have hX1 := (tendstoInEveryLp_solution_lateStart hc.isLipschitzCoeff hBc hX hX0 T s x).1
  have hfY (v : ι → ℝ) (p : ℝ) (hp : 0 < p) :=
    (hY s).lintegral_runningSup_apply_ne_top hBc (hc.lateStart s).isLipschitzCoeff hp T x v
  have hY' (v : ι → ℝ) := tendstoInEveryLp_prod_and_apply (D := fun q t ω ↦ Y q.1 q.2 ω t v)
    (D₀ := fun t ω ↦ Y s x ω t v)
    (isLpNull_runningSup_sub_of_isTangentProcess hBc hl
      (fun q ↦ (hc.lateStart q.1).toIsDifferentiableCoeff) (fun q ↦ hK.lateStart q.1)
      (hc.lateStart s).toIsDifferentiableCoeff (hK.lateStart s)
      (fun t ↦ ((hc.lateStart s).differentiable_fderiv_drift t).continuous)
      (fun t ↦ ((hc.lateStart s).differentiable_fderiv_diffusion t).continuous) hX1
      (fun q ↦ (hY q.1).isTangentProcess q.2 v T) ((hY s).isTangentProcess x v T)
      (fun q ↦ ae_of_all _ fun ω ↦ by simp [(hY _).start]) (hfY v))
    (fun q ↦ ((hY q.1).isTangentProcess q.2 v T).adapted)
    (fun q ↦ ((hY q.1).isTangentProcess q.2 v T).continuous)
    ((hY s).isTangentProcess x v T).adapted ((hY s).isTangentProcess x v T).continuous (hfY v)
  have hfZ (v w : ι → ℝ) (p : ℝ) (hp : 0 < p) :=
    (hZ s).lintegral_runningSup_apply_ne_top (hY s) hBc (hc.lateStart s) hp T x v w
  exact ⟨fun v ↦ (hY' v).2, fun v w ↦ (tendstoInEveryLp_prod_and_apply
    (D := fun q t ω ↦ Z q.1 q.2 ω t v w) (D₀ := fun t ω ↦ Z s x ω t v w)
    (isLpNull_runningSup_sub_of_isSecondTangentProcess hBc hl (fun q ↦ hc.lateStart q.1)
      (fun q ↦ hK.lateStart q.1) (fun q ↦ lipschitzWith_fderiv_lateStart hL q.1) (hc.lateStart s)
      (hK.lateStart s) (lipschitzWith_fderiv_lateStart hL s)
      (continuous_fderiv_fderiv_lateStart hb2) (continuous_fderiv_fderiv_lateStart hσ2) hX1
      (hY' v).1 (hY' w).1 (fun q ↦ (hZ q.1).isSecondTangentProcess q.2 v w T)
      ((hZ s).isSecondTangentProcess x v w T)
      (fun q ↦ ae_of_all _ fun ω ↦ by simp [(hZ _).start]) (hfZ v w))
    (fun q ↦ ((hZ q.1).isSecondTangentProcess q.2 v w T).adapted)
    (fun q ↦ ((hZ q.1).isSecondTangentProcess q.2 v w T).continuous)
    ((hZ s).isSecondTangentProcess x v w T).adapted
    ((hZ s).isSecondTangentProcess x v w T).continuous (hfZ v w)).2⟩

/-- The first derivative of the mean is bounded, by a constant that depends on the coefficients only
through their Lipschitz constant on `[0, T]`. -/
private theorem IsTangentFlow.abs_integral_fderiv_le {U : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)}
    {V : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))} (hV : IsTangentFlow hB b σ U V)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hK : LipschitzCoeff b σ T K)
    (hgL : LipschitzWith L g) (x : ι → ℝ) {v : ι → ℝ} (hv : ‖v‖ₑ ≤ 1) :
    |∫ ω, fderiv ℝ g (U x ω T) (V x ω T v) ∂μ| ≤ (L * (1 + lpConst ι J T K 2) : ℝ≥0) := by
  let S (ω : Ω) : ℝ≥0∞ := runningSup (fun t ↦ V x ω t v) T
  have hS := hV.lintegral_runningSup_apply_rpow_le hBc hK le_rfl x v
  simp only [ENNReal.rpow_two] at hS
  rw [← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe, ← eNorm_le_coe]
  calc _ ≤ ∫⁻ ω, L * (1 + S ω ^ 2) ∂μ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω ↦ ?_)
        refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul'
          (eNorm_le_coe.2 (norm_fderiv_le_of_lipschitz ℝ hgL))
            ((enorm_le_runningSup (fun t ↦ V x ω t v) le_rfl).trans ?_))
        exact (le_total (S ω) 1).elim (·.trans le_self_add)
          fun h ↦ (le_self_pow₀ h two_ne_zero).trans le_add_self
    _ = L * (1 + ∫⁻ ω, S ω ^ 2 ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ L * (1 + lpConst ι J T K 2 * 1) := by
        gcongr
        refine hS.trans ?_
        gcongr
        exact pow_le_one' hv 2
    _ = _ := by push_cast; ring

private theorem IsSecondTangentFlow.abs_integral_fderiv_le {U : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)}
    {V : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))}
    {R : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ))}
    (hR : IsSecondTangentFlow hB b σ U V R) (hV : IsTangentFlow hB b σ U V)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hK : LipschitzCoeff b σ T K) {L₁ L' : ℝ≥0}
    (hL : ∀ t ≤ T, LipschitzWith L₁ (fderiv ℝ (b t)) ∧ LipschitzWith L₁ (fderiv ℝ (σ t)))
    (hgL : LipschitzWith L g) (hgL' : LipschitzWith L' (fderiv ℝ g)) (x : ι → ℝ) {v w : ι → ℝ}
    (hv : ‖v‖ₑ ≤ 1) (hw : ‖w‖ₑ ≤ 1) :
    |∫ ω, (fderiv ℝ (fderiv ℝ g) (U x ω T) (V x ω T v) (V x ω T w)
      + fderiv ℝ g (U x ω T) (R x ω T v w)) ∂μ|
      ≤ (L' * (2 * lpConst ι J T K 2) + L * (1 + lpConstTwo ι J T K L₁ 2) : ℝ≥0) := by
  let S (v : ι → ℝ) (ω : Ω) : ℝ≥0∞ := runningSup (fun t ↦ V x ω t v) T
  let Q (ω : Ω) : ℝ≥0∞ := runningSup (fun t ↦ R x ω t v w) T
  have hSm (v : ι → ℝ) : Measurable (S v) := measurable_runningSup
    (fun s ↦ ((hV.isTangentProcess x v T).adapted s).mono (ℱ.le s))
    (hV.isTangentProcess x v T).continuous measurable_const measurable_id
  have hS {v : ι → ℝ} (hv : ‖v‖ₑ ≤ 1) : ∫⁻ ω, S v ω ^ 2 ∂μ ≤ lpConst ι J T K 2 := by
    have h1 := hV.lintegral_runningSup_apply_rpow_le hBc hK le_rfl x v
    simp only [ENNReal.rpow_two] at h1
    exact h1.trans (mul_le_of_le_one_right' (pow_le_one' hv 2))
  have hQ : ∫⁻ ω, Q ω ^ 2 ∂μ ≤ lpConstTwo ι J T K L₁ 2 := by
    have h1 := hR.lintegral_runningSup_apply_rpow_le hV hBc hK hL le_rfl x v w
    simp only [ENNReal.rpow_two] at h1
    exact h1.trans (mul_le_of_le_one_right' (mul_le_one' (pow_le_one' hv 2) (pow_le_one' hw 2)))
  rw [← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe, ← eNorm_le_coe]
  calc _ ≤ ∫⁻ ω, (L' * (S v ω ^ 2 + S w ω ^ 2) + L * (1 + Q ω ^ 2)) ∂μ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω ↦
          (eNorm_add_le _ _).trans (add_le_add ?_ ?_))
        · refine (ContinuousLinearMap.le_opENorm _ _).trans ((mul_le_mul' (
            (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul'
              (eNorm_le_coe.2 (norm_fderiv_le_of_lipschitz ℝ hgL'))
              (enorm_le_runningSup (fun t ↦ V x ω t v) le_rfl)))
              (enorm_le_runningSup (fun t ↦ V x ω t w) le_rfl)).trans ?_)
          rw [mul_assoc]
          gcongr
          rcases le_total (S v ω) (S w ω) with h | h
          · exact ((mul_le_mul_left h _).trans_eq (sq _).symm).trans le_add_self
          · exact ((mul_le_mul_right h _).trans_eq (sq _).symm).trans le_self_add
        · refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul'
            (eNorm_le_coe.2 (norm_fderiv_le_of_lipschitz ℝ hgL))
              ((enorm_le_runningSup (fun t ↦ R x ω t v w) le_rfl).trans ?_))
          exact (le_total (Q ω) 1).elim (·.trans le_self_add)
            fun h ↦ (le_self_pow₀ h two_ne_zero).trans le_add_self
    _ = L' * (∫⁻ ω, S v ω ^ 2 ∂μ + ∫⁻ ω, S w ω ^ 2 ∂μ) + L * (1 + ∫⁻ ω, Q ω ^ 2 ∂μ) := by
        have hm : Measurable fun ω ↦ (L' : ℝ≥0∞) * (S v ω ^ 2 + S w ω ^ 2) := by fun_prop
        rw [lintegral_add_left hm,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_add_left ((hSm v).pow_const 2), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ L' * (lpConst ι J T K 2 + lpConst ι J T K 2) + L * (1 + lpConstTwo ι J T K L₁ 2) := by
        gcongr
        · exact hS hv
        · exact hS hw
    _ = _ := by push_cast; ring

end LateStart

/-- **The mean of a continuous function of the solution is continuous in the time and the place of
the start together**, for Lipschitz coefficients and a function of polynomial growth. For a start
after the horizon the transition law is the point mass, and the mean is the value of the function.
The coefficients need not be continuous in time. -/
theorem continuous_integral_transitionKernel_of_growth (hc : IsLipschitzCoeff b σ)
    (hg : Continuous g) {A : ℝ} {m : ℕ} (hA : ∀ z, |g z| ≤ A * (‖z‖ + 1) ^ m) (T : ℝ≥0) :
    Continuous fun q : ℝ≥0 × (ι → ℝ) ↦ ∫ z, g z ∂transitionKernel hc q.1 T q.2 := by
  obtain ⟨Ω, _, P, _, ℱ, B, hB, hBc, -⟩ := exists_isBrownianFamily J
  choose X hX hX0 using fun s ↦ (hc.lateStart s).exists_solvesSDE_forall_start
    (le_sup_right : nullsAlg _ P ≤ ItoLocalMartingale.nullAugmentation ℱ P 0)
    hB.nullAugmentation hBc
  have h1 : ContinuousOn (fun q : ℝ≥0 × (ι → ℝ) ↦ ∫ z, g z ∂transitionKernel hc q.1 T q.2)
      {q | q.1 ≤ T} := by
    refine ContinuousOn.congr (f := fun q ↦ ∫ ω, g (X q.1 q.2 ω T) ∂P)
      (continuous_iff_continuousAt.2 fun q ↦ ?_).continuousOn fun q hq ↦ ?_
    · exact ((tendstoInEveryLp_solution_lateStart hc hBc hX (fun s x ↦ ae_of_all _ (hX0 s x)) T q.1
        q.2).2.comp_of_growth hg hA).tendsto_integral
    · simp only
      rw [← map_eq_transitionKernel_of_lateStart hc hBc (hX _ _) (ae_of_all _ (hX0 q.1 q.2)) hq,
        integral_map (((hX _ _ T).adapted T).mono (Filtration.le _ T)).measurable.aemeasurable
          hg.aestronglyMeasurable]
  have h2 : ContinuousOn (fun q : ℝ≥0 × (ι → ℝ) ↦ ∫ z, g z ∂transitionKernel hc q.1 T q.2)
      {q | T ≤ q.1} := (hg.comp continuous_snd).continuousOn.congr fun q hq ↦ by
    rw [transitionKernel_of_le hc hq, integral_dirac, Function.comp_apply]
  refine continuousOn_univ.1 ((h1.union_of_isClosed h2 (isClosed_le continuous_fst
    continuous_const) (isClosed_le continuous_const continuous_fst)).mono fun q _ ↦ ?_)
  exact le_total q.1 T

/-- **The derivative of the transition expectation in the place of the start.** Let `X x` solve the
equation with the coefficients from the time `s` on, from `x`, and let `Y x` be its derivative in
`x`. For differentiable coefficients and a differentiable Lipschitz `g`, the map
`x ↦ ∫ g d(transitionKernel s t x)` is differentiable, with derivative
`∫ Dg(X x (t - s)) ∘ Y x (t - s) dμ`. -/
theorem IsTangentFlow.hasFDerivAt_integral_transitionKernel {s : ℝ≥0}
    {X : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)} {Y : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))}
    (hY : IsTangentFlow hB (fun t ↦ b (s + t)) (fun t ↦ σ (s + t)) X Y)
    (hX : ∀ x, SolvesSDE hB (fun t ↦ b (s + t)) (fun t ↦ σ (s + t)) (X x))
    (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x) (hc : IsDifferentiableCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hg : Differentiable ℝ g) (hgL : LipschitzWith L g)
    (t : ℝ≥0) (x : ι → ℝ) :
    HasFDerivAt (fun y ↦ ∫ z, g z ∂transitionKernel hc.isLipschitzCoeff s t y)
      (∫ ω, (fderiv ℝ g (X x ω (t - s))).comp (Y x ω (t - s)) ∂μ) x := by
  have hc' : IsDifferentiableCoeff (fun t ↦ b (s + t)) fun t ↦ σ (s + t) :=
    ⟨hc.isLipschitzCoeff.shift s, fun _ ↦ hc.differentiable_drift _,
      fun _ ↦ hc.differentiable_diffusion _⟩
  refine (hY.hasFDerivAt_integral_comp hX hX0 hc' hBc hgL (t - s) x
    (.of_forall fun _ ↦ hg _)).2.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← (hX y).map_eq_transitionKernel hc.isLipschitzCoeff hBc (hX0 y) t]
  exact integral_map ((ContinuousMap.measurable_eval _).comp (hX y).measurable).aemeasurable
    hg.continuous.aestronglyMeasurable

/-- **The mean of a function of the solution is `C²` in the start**, with bounds that hold for all
starting times. If the coefficients have continuous derivatives of the orders one and two in the
state, bounded on each `[0, T] × ℝ^ι`, and `g` has bounded continuous ones, then
`(s, x) ↦ ∫ g d(transitionKernel s T x)` has bounded partial derivatives in `x` of the orders one
and two on `[0, T] × ℝ^ι`, and they are continuous in `s` and `x` together. The coefficients need
not be continuous in time. -/
theorem IsTwiceDifferentiableCoeff.exists_hasBoundedSpaceDerivs [DecidableEq ι]
    (hc : IsTwiceDifferentiableCoeff b σ) (hb2 : ∀ t, Continuous (fderiv ℝ (fderiv ℝ (b t))))
    (hσ2 : ∀ t, Continuous (fderiv ℝ (fderiv ℝ (σ t)))) (hg : ContDiff ℝ 2 g) {A : ℝ}
    (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ A) (hg2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ A) (T : ℝ≥0) :
    ∃ w_x w_xx C, HasBoundedSpaceDerivs (fun p : ℝ × (ι → ℝ) ↦
      ∫ z, g z ∂transitionKernel hc.isLipschitzCoeff p.1.toNNReal T p.2) w_x w_xx
        (Icc 0 (T : ℝ) ×ˢ univ) C := by
  have hgd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hgd' : Differentiable ℝ (fderiv ℝ g) := hg'.differentiable one_ne_zero
  have hg'' : Continuous (fderiv ℝ (fderiv ℝ g)) := hg'.continuous_fderiv one_ne_zero
  have hgL : LipschitzWith A.toNNReal g := lipschitzWith_of_nnNorm_fderiv_le hgd fun x ↦
    NNReal.le_toNNReal_of_coe_le (x := ‖fderiv ℝ g x‖₊) (hg1 x)
  have hgL' : LipschitzWith A.toNNReal (fderiv ℝ g) := lipschitzWith_of_nnNorm_fderiv_le hgd'
    fun x ↦ NNReal.le_toNNReal_of_coe_le (x := ‖fderiv ℝ (fderiv ℝ g) x‖₊) (hg2 x)
  have hA1 (x : ι → ℝ) : ‖fderiv ℝ g x‖ ≤ A.toNNReal := (hg1 x).trans (Real.le_coe_toNNReal A)
  have hA2 (x : ι → ℝ) : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ A.toNNReal :=
    (hg2 x).trans (Real.le_coe_toNNReal A)
  obtain ⟨Ω, _, P, _, ℱ, B, hB, hBc, -⟩ := exists_isBrownianFamily J
  choose X Y Z hX hY hZ _ _ _ using fun s ↦
    (hc.lateStart s).exists_isSDEFlow_isTangentFlow_isSecondTangentFlow
      (le_sup_right : nullsAlg _ P ≤ ItoLocalMartingale.nullAugmentation ℱ P 0)
      hB.nullAugmentation hBc
  have hX' (s : ℝ≥0) (x : ι → ℝ) := (hX s).solves x
  have hX0 (s : ℝ≥0) (x : ι → ℝ) : ∀ᵐ ω ∂P, X s x ω 0 = x := ae_of_all _ ((hX s).start x)
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  obtain ⟨L, hL⟩ := hc.lipschitzWith_fderiv T
  have hw {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) (x : ι → ℝ) :
      ∫ z, g z ∂transitionKernel hc.isLipschitzCoeff s.toNNReal T x
        = ∫ ω, g (X s.toNNReal x ω T) ∂P := by
    rw [← map_eq_transitionKernel_of_lateStart hc.isLipschitzCoeff hBc (hX' _ x) (hX0 _ x)
      (Real.toNNReal_le_iff_le_coe.2 hs.2), integral_map
        ((((hX _).solves x T).adapted T).mono (Filtration.le _ T)).measurable.aemeasurable
          hg.continuous.aestronglyMeasurable]
  have hp : Continuous fun p : ℝ × (ι → ℝ) ↦ (p.1.toNNReal, p.2) := by fun_prop
  have hlim (p : ℝ × (ι → ℝ)) := And.intro
    (tendstoInEveryLp_solution_lateStart hc.isLipschitzCoeff hBc hX' hX0 T p.1.toNNReal p.2).2
    (tendstoInEveryLp_tangent_lateStart hc hb2 hσ2 hBc hX' hX0 hY hZ T p.1.toNNReal p.2)
  have he (i : ι) : ‖(Pi.single i 1 : ι → ℝ)‖ₑ ≤ 1 := by simp [eNorm_eq_nnNorm, Pi.nnNorm_single]
  refine ⟨fun i p ↦ ∫ ω, fderiv ℝ g (X p.1.toNNReal p.2 ω T)
      (Y p.1.toNNReal p.2 ω T (Pi.single i 1)) ∂P,
    fun i k p ↦ ∫ ω, (fderiv ℝ (fderiv ℝ g) (X p.1.toNNReal p.2 ω T)
      (Y p.1.toNNReal p.2 ω T (Pi.single k 1)) (Y p.1.toNNReal p.2 ω T (Pi.single i 1))
        + fderiv ℝ g (X p.1.toNNReal p.2 ω T)
          (Z p.1.toNNReal p.2 ω T (Pi.single k 1) (Pi.single i 1))) ∂P, _,
    { space := ?_
      space_space := ?_
      continuousOn_space := fun i ↦ (continuous_iff_continuousAt.2 fun p ↦ ((((hlim p).1
        |>.comp_of_bounded hgL'.continuous hA1).clm_apply ((hlim p).2.1 _)).tendsto_integral).comp
          (hp.tendsto p)).continuousOn
      continuousOn_space_space := fun i k ↦ (continuous_iff_continuousAt.2 fun p ↦
        (((((hlim p).1.comp_of_bounded hg'' hA2).clm_apply ((hlim p).2.1 _)).clm_apply
          ((hlim p).2.1 _)).add (((hlim p).1.comp_of_bounded hgL'.continuous hA1).clm_apply
            ((hlim p).2.2 _ _))).tendsto_integral.comp (hp.tendsto p)).continuousOn
      abs_space_le := fun i p _ ↦ ((hY _).abs_integral_fderiv_le hBc (hK.lateStart _) hgL p.2
        (he i)).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
      abs_space_space_le := fun i k p _ ↦ ((hZ _).abs_integral_fderiv_le (hY _) hBc
        (hK.lateStart _) (lipschitzWith_fderiv_lateStart hL _) hgL hgL' p.2 (he k)
          (he i)).trans (NNReal.coe_le_coe.2 (le_max_right _ _)) }⟩
  · rintro i ⟨s, x⟩ ⟨hs, -⟩
    have h1 := (hY s.toNNReal).hasLineDerivAt_integral_comp (hX' _) (hX0 _)
      (hc.lateStart _).toIsDifferentiableCoeff hBc hgL T x (Pi.single i 1)
      (ae_of_all _ fun _ ↦ hgd _)
    simp only [← hw hs] at h1
    simpa [HasLineDerivAt] using h1
  · rintro i k ⟨s, x⟩ ⟨hs, -⟩
    have h1 := (hZ s.toNNReal).hasLineDerivAt_integral_fderiv_comp (hY _) (hX' _) (hX0 _)
      (hc.lateStart _) hBc hgL hgd' hgL' T x (Pi.single i 1) (Pi.single k 1)
    simpa [HasLineDerivAt] using h1

end MathFinLib.FilteredIto
