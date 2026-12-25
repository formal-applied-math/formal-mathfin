/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.EveryLpLimit
public import MathFinLib.Probability.Brownian.SDE.FlowSecondDerivative

/-!
# The solution and its derivatives as functions of the coefficients, and the pathwise gamma

Let `X x` be the solution of `dX = b(t, X) dt + σ(t, X) dB` from the point `x`, for a finite
Brownian family, with its first and second derivative `Y x` and `Z x` in the start
(`MathFinLib.Probability.Brownian.SDE.FlowDerivative` and
`MathFinLib.Probability.Brownian.SDE.FlowSecondDerivative`). This file proves two facts about them.

* **Convergence.** If the start converges and the coefficients agree in the end, at almost every
  time, with those of a limit equation, then the solution and its two derivatives converge to those
  of the limit equation, uniformly on `[0, T]` in every `Lᵖ`. The coefficients along the filter have
  one Lipschitz constant. For the first derivative the first derivatives of the limit coefficients
  in the state have to be continuous, for the second derivative also the second ones.
* **The second derivative of a mean.** The derivative of `x ↦ E g(X x T)` is
  `E g'(X x T) ∘ Y x T` (`IsTangentFlow.hasFDerivAt_integral_comp`). For `g` with bounded
  derivatives of the orders one and two this mean is differentiated once more.

The coefficients in the first part are not close to the limit coefficients, they are equal to them
from some point of the filter on, at each time outside a null set. This is the case of equations
that start at a time `s`, as functions of `s`: the coefficients are zero before `s`.

## Main results

* `isLpNull_runningSup_sub_of_linear`: the solutions of linear equations with random coefficients.
* `isLpNull_runningSup_sub_of_isSDESolution`, `isLpNull_runningSup_sub_of_isTangentProcess`,
  `isLpNull_runningSup_sub_of_isSecondTangentProcess`: the solution and its two derivatives.
* `IsSecondTangentFlow.hasFDerivAt_integral_fderiv_comp`: the second derivative of the mean, the
  pathwise gamma, and in one direction `IsSecondTangentFlow.hasLineDerivAt_integral_fderiv_comp`.

## References

* [P. E. Protter, *Stochastic Integration and Differential Equations*][Protter2005], §V.7

## Tags

stochastic differential equation, stability, dependence on coefficients, stochastic flow, second
variation process, gamma, sensitivity, differentiation under the integral, MSC 60H10, MSC 91G20
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- A function with values in the linear maps on a finite-dimensional space is integrable if all its
values at vectors are. -/
theorem integrable_clm_of_forall_apply {α V W : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {D : α → V →L[ℝ] W} (h : ∀ v, Integrable (fun z ↦ D z v) ν) :
    Integrable D ν := by
  rw [funext fun z ↦ clm_eq_sum_smulRightL (D z)]
  exact integrable_finsetSum _ fun i _ ↦ ContinuousLinearMap.integrable_comp _ (h _)

namespace FilteredIto

open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable

variable {ι J Ω : Type*} [Fintype ι] [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T K : ℝ≥0} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}

/-! ### Dependence on the coefficients -/

section Dependence

variable {𝒜 : Type*} {l : Filter 𝒜}

/-- **Stability of linear equations.** Let `dU a = (A a (U a) + g a) dt + (C a (U a) + c a) dB` on
`[0, T]` with linear maps `A a` and `C a` of norm at most `K`, and let `U₀` solve such an equation
with `A₀`, `g₀`, `C₀`, `c₀` from the same start. If `A a`, `C a`, `g a` and `c a` converge to `A₀`,
`C₀`, `g₀` and `c₀` in every `Lᵖ` as functions of the outcome and of the time, and the maximum of
`‖U₀‖` on `[0, T]` has moments of every order, then `sup_{t ≤ T} ‖U a t - U₀ t‖` tends to zero in
every `Lᵖ`. -/
theorem isLpNull_runningSup_sub_of_linear (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {U : 𝒜 → ℝ≥0 → Ω → ι → ℝ} {U₀ : ℝ≥0 → Ω → ι → ℝ} {g : 𝒜 → ℝ≥0 → Ω → ι → ℝ}
    {g₀ : ℝ≥0 → Ω → ι → ℝ} {c : 𝒜 → ℝ≥0 → Ω → ι → J → ℝ} {c₀ : ℝ≥0 → Ω → ι → J → ℝ}
    {A : 𝒜 → ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → ℝ)} {A₀ : ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {C : 𝒜 → ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → J → ℝ)} {C₀ : ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → J → ℝ)}
    (hUa : ∀ a, StronglyAdapted ℱ (U a)) (hUc : ∀ a ω, Continuous fun t ↦ U a t ω)
    (hU₀a : StronglyAdapted ℱ U₀) (hU₀c : ∀ ω, Continuous fun t ↦ U₀ t ω)
    (h0 : ∀ a, U a 0 =ᵐ[μ] U₀ 0)
    (hU : ∀ a i, HasItoDifferential hB T (fun t ω ↦ U a t ω i)
      (fun s ω ↦ (A a s ω (U a s ω) + g a s ω) i) fun j s ω ↦ (C a s ω (U a s ω) + c a s ω) i j)
    (hU₀ : ∀ i, HasItoDifferential hB T (fun t ω ↦ U₀ t ω i)
      (fun s ω ↦ (A₀ s ω (U₀ s ω) + g₀ s ω) i) fun j s ω ↦ (C₀ s ω (U₀ s ω) + c₀ s ω) i j)
    (hAK : ∀ a, ∀ s ≤ T, ∀ ω, ‖A a s ω‖ ≤ K) (hCK : ∀ a, ∀ s ≤ T, ∀ ω, ‖C a s ω‖ ≤ K)
    (hfin : ∀ p : ℝ, 0 < p → ∫⁻ ω, runningSup (fun s ↦ U₀ s ω) T ^ p ∂μ ≠ ∞)
    (hA : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ A a z.2 z.1) l fun z ↦ A₀ z.2 z.1)
    (hC : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ C a z.2 z.1) l fun z ↦ C₀ z.2 z.1)
    (hg : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ g a z.2 z.1) l fun z ↦ g₀ z.2 z.1)
    (hc : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ c a z.2 z.1) l
      fun z ↦ c₀ z.2 z.1) :
    IsLpNull μ l fun a ω ↦ runningSup (fun s ↦ U a s ω - U₀ s ω) T := by
  have hT : ∀ᵐ s ∂timeMeasureT T, s ≤ T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
  have hU₀t : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun (_ : 𝒜) z ↦ U₀ z.2 z.1) l
      fun z ↦ U₀ z.2 z.1 :=
    .of_runningSup (D := fun _ ↦ U₀) (by simpa [runningSup] using isLpNull_zero)
      (fun _ s ↦ (hU₀a s).mono (ℱ.le s)) (fun _ ↦ hU₀c) (fun s ↦ (hU₀a s).mono (ℱ.le s)) hU₀c
        hfin hT
  have h1 := isLpNull_runningSup_of_linear (hB := hB) (K := K) (l := l) (r := fun _ ↦ 1) hBc
    (D := fun a s ω ↦ U a s ω - U₀ s ω) (A := A) (C := C)
    (g := fun a s ω ↦ A a s ω (U₀ s ω) + g a s ω - (A₀ s ω (U₀ s ω) + g₀ s ω))
    (c := fun a s ω ↦ C a s ω (U₀ s ω) + c a s ω - (C₀ s ω (U₀ s ω) + c₀ s ω))
    (fun a ↦ (hUa a).sub hU₀a) (fun a ω ↦ (hUc a ω).sub (hU₀c ω))
    (fun a ↦ (h0 a).mono fun ω hω ↦ by simp [hω]) (fun a i ↦ ?_) hAK hCK
    (by simpa using ((hA.clm_apply hU₀t).add hg).isLpNull)
    (by simpa using ((hC.clm_apply hU₀t).add hc).isLpNull)
  · simpa using h1
  · refine ((hU a i).sub (hU₀ i) hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_ <;>
    · simp only [map_sub, Pi.add_apply, Pi.sub_apply]
      ring

variable {bf : 𝒜 → ℝ≥0 → (ι → ℝ) → ι → ℝ} {σf : 𝒜 → ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
  {Xf Yf Vf Zf : 𝒜 → ℝ≥0 → Ω → ι → ℝ} {X₀ Y₀ V₀ Z₀ : ℝ≥0 → Ω → ι → ℝ}

/-- **Stability of the solutions.** Let the coefficients `bf a` and `σf a` have one Lipschitz
constant on `[0, T]` and agree, at almost every time, with `b` and `σ` for all `a` far enough along
the filter, which is countably generated. If the starts `xf a` converge to `x`, then the solutions
from `xf a` converge to the solution from `x`, uniformly on `[0, T]` in every `Lᵖ`. -/
theorem isLpNull_runningSup_sub_of_isSDESolution [l.IsCountablyGenerated]
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hl : ∀ᵐ s ∂timeMeasureT T, ∀ᶠ a in l, bf a s = b s ∧ σf a s = σ s)
    (hKf : ∀ a, LipschitzCoeff (bf a) (σf a) T K) (hK : LipschitzCoeff b σ T K)
    {xf : 𝒜 → ι → ℝ} {x : ι → ℝ} (hx : Tendsto xf l (𝓝 x))
    (hXf : ∀ a, IsSDESolution hB (bf a) (σf a) T (fun _ ↦ xf a) (Xf a))
    (hX : IsSDESolution hB b σ T (fun _ ↦ x) X₀) :
    IsLpNull μ l fun a ω ↦ runningSup (fun s ↦ Xf a s ω - X₀ s ω) T := by
  have hfin (p : ℝ) (hp : 0 < p) : ∫⁻ ω, runningSup (fun s ↦ X₀ s ω) T ^ p ∂μ ≠ ∞ := by
    have hp2 : 0 ≤ max 2 p := zero_le_two.trans (le_max_left 2 p)
    have h1 := hX.lintegral_runningSup_rpow_le hBc (le_max_left 2 p) hK
    simp only [lintegral_const, measure_univ, mul_one] at h1
    exact ne_top_of_le_ne_top (by finiteness) ((lintegral_rpow_le_one_add μ _ hp.le
      (le_max_right 2 p)).trans (add_le_add_right h1 _))
  have hT : ∀ᵐ s ∂timeMeasureT T, s ≤ T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
  have hS {D : ℝ≥0 → Ω → ι → ℝ} (hD : StronglyAdapted ℱ D) (hDc : ∀ ω, Continuous fun s ↦ D s ω) :
      Measurable fun ω ↦ runningSup (fun s ↦ D s ω) T :=
    measurable_runningSup (fun s ↦ (hD s).mono (ℱ.le s)) hDc measurable_const measurable_id
  have hXm : Measurable fun z : Ω × ℝ≥0 ↦ (z.2, X₀ z.2 z.1) :=
    measurable_snd.prodMk ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      hX.continuous fun s ↦ (hX.adapted s).mono (ℱ.le s)).comp_measurable
        measurable_swap).measurable
  let G (a : 𝒜) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
    ‖bf a s (X₀ s ω) - b s (X₀ s ω)‖ₑ + ‖σf a s (X₀ s ω) - σ s (X₀ s ω)‖ₑ
  let D (z : Ω × ℝ≥0) : ℝ≥0∞ :=
    (runningSup (fun s ↦ X₀ s z.1) T + (1 : ℝ≥0)) * ((4 * K : ℝ≥0) : ℝ≥0∞)
  have hD : IsLpBounded (μ.prod (timeMeasureT T)) (⊤ : Filter Unit) fun _ ↦ D := by
    refine (((isLpBounded_const (hS hX.adapted hX.continuous).aemeasurable hfin).add
      (isLpBounded_of_le (C := 1) (fun _ ↦ aemeasurable_const) (Eventually.of_forall fun _ ↦
        ae_of_all _ fun _ ↦ le_rfl))).mul (isLpBounded_of_le (C := 4 * K)
          (fun _ ↦ aemeasurable_const) (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦
            le_rfl))).comp_fst _
  have hG : IsLpNull (μ.prod (timeMeasureT T)) l fun a z ↦ G a z.2 z.1 := by
    refine .of_tendsto isLpNull_zero (fun p hp ↦ hD.lintegral_ne_top hp) (fun a ↦ ?_)
      (Eventually.of_forall fun a ↦ ?_) ?_
    · exact ((((hKf a).measurable_drift.comp hXm).sub (hK.measurable_drift.comp hXm)).eNorm.add
        (((hKf a).measurable_diffusion.comp hXm).sub
          (hK.measurable_diffusion.comp hXm)).eNorm).aemeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hT] with z hz
      have h1 : ‖X₀ z.2 z.1‖ₑ ≤ runningSup (fun s ↦ X₀ s z.1) T :=
        enorm_le_runningSup (fun s ↦ X₀ s z.1) hz
      calc G a z.2 z.1 ≤ (K * (‖X₀ z.2 z.1‖ₑ + (1 : ℝ≥0)) + K * (‖X₀ z.2 z.1‖ₑ + (1 : ℝ≥0)))
            + (K * (‖X₀ z.2 z.1‖ₑ + (1 : ℝ≥0)) + K * (‖X₀ z.2 z.1‖ₑ + (1 : ℝ≥0))) :=
            add_le_add (eNorm_sub_le.trans (add_le_add ((hKf a).enorm_drift_le hz _)
              (hK.enorm_drift_le hz _))) (eNorm_sub_le.trans (add_le_add
                ((hKf a).enorm_diffusion_le hz _) (hK.enorm_diffusion_le hz _)))
        _ = (‖X₀ z.2 z.1‖ₑ + (1 : ℝ≥0)) * ((4 * K : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
        _ ≤ (runningSup (fun s ↦ X₀ s z.1) T + (1 : ℝ≥0)) * ((4 * K : ℝ≥0) : ℝ≥0∞) := by gcongr
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hl] with z hz
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
      filter_upwards [mem_inf_of_left hz] with a ha
      simp [G, ha.1, ha.2]
  refine .of_two_le (fun a ↦ (hS ((hXf a).adapted.sub hX.adapted)
    fun ω ↦ ((hXf a).continuous ω).sub (hX.continuous ω)).aemeasurable) fun p hp ↦ ?_
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have h1 : Tendsto (fun a ↦ ‖xf a - x‖ₑ ^ p) l (𝓝 0) := by
    have h2 := (tendsto_iff_edist_tendsto_0.1 hx).ennrpow_const p
    simpa only [eDist_eq_eNorm_sub, ENNReal.zero_rpow_of_pos hp0] using h2
  have h2 := ENNReal.Tendsto.const_mul (a := (lpConst ι J T K p : ℝ≥0∞))
    (h1.add (hG.tendsto p hp0)) (.inr (by finiteness))
  rw [add_zero, mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun a ↦ ?_
  have h3 := (hXf a).lintegral_runningSup_sub_rpow_le (G := G a) hBc hp (hKf a).measurable_drift
    hK.measurable_drift (hKf a).lipschitz_drift (hKf a).lipschitz_diffusion hX
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_self_add)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_add_self)
  rw [lintegral_const, measure_univ, mul_one] at h3
  dsimp only
  rwa [lintegral_prod _ ((hG.aemeasurable a).pow_const p)]

omit [IsProbabilityMeasure μ] [Fintype J] in
/-- **Bounded coefficients along converging processes.** Let the processes `Xf a` converge to `X₀`
in every `Lᵖ`, as functions of the outcome and of the time, for a finite measure `η` on `[0, T]`.
Let `φ a t x` be coefficients below one number that agree, at `η`-almost every time, with `φ₀` for
all `a` far enough along the filter, and let `φ₀ t` be continuous. Then `φ a t (Xf a t)` converges
to `φ₀ t (X₀ t)` in every `Lᵖ`. -/
theorem tendstoInEveryLp_comp_process [IsFiniteMeasure μ] [l.IsCountablyGenerated] {W : Type*}
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {φ : 𝒜 → ℝ≥0 → (ι → ℝ) → W} {φ₀ : ℝ≥0 → (ι → ℝ) → W}
    (hφ : ∀ a, Measurable (Function.uncurry (φ a))) (hφ₀ : Measurable (Function.uncurry φ₀))
    {C : ℝ≥0} (hC : ∀ a, ∀ s ≤ T, ∀ x, ‖φ a s x‖ ≤ C) (hC₀ : ∀ s ≤ T, ∀ x, ‖φ₀ s x‖ ≤ C)
    {η : Measure ℝ≥0} [IsFiniteMeasure η] (hη : ∀ᵐ s ∂η, s ≤ T)
    (hl : ∀ᵐ s ∂η, ∀ᶠ a in l, φ a s = φ₀ s) (hcont : ∀ s, Continuous (φ₀ s))
    (hX : TendstoInEveryLp (μ.prod η) (fun a z ↦ Xf a z.2 z.1) l fun z ↦ X₀ z.2 z.1) :
    TendstoInEveryLp (μ.prod η) (fun a z ↦ φ a z.2 (Xf a z.2 z.1)) l
      fun z ↦ φ₀ z.2 (X₀ z.2 z.1) := by
  have hm {ψ : ℝ≥0 → (ι → ℝ) → W} (hψ : Measurable (Function.uncurry ψ)) {U : Ω × ℝ≥0 → ι → ℝ}
      (hU : AEStronglyMeasurable U (μ.prod η)) :
      AEStronglyMeasurable (fun z ↦ ψ z.2 (U z)) (μ.prod η) :=
    (hψ.comp_aemeasurable (measurable_snd.aemeasurable.prodMk hU.aemeasurable)).aestronglyMeasurable
  have hT := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae hη
  refine hX.comp (φ := fun a z ↦ φ a z.2) (φ₀ := fun z ↦ φ₀ z.2) (C := C)
    (fun a ↦ hm (hφ a) (hX.aestronglyMeasurable a)) (hm hφ₀ hX.aestronglyMeasurable_limit)
    (fun a ↦ hT.mono fun z hz ↦ eNorm_le_coe.2 (hC a _ hz _))
    (hT.mono fun z hz ↦ eNorm_le_coe.2 (hC₀ _ hz _)) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae hl] with z hz
  refine (((hcont z.2).tendsto _).comp tendsto_snd).congr' ?_
  filter_upwards [tendsto_fst.eventually hz] with p hp
  simp only [Function.comp_apply, hp]

omit [IsProbabilityMeasure μ] [Fintype J] in
/-- **Derivatives of coefficients along converging processes.** Let the processes `Xf a` converge to
`X₀` in every `Lᵖ`, as functions of the outcome and of the time. Let `φ a t` be differentiable, with
one Lipschitz constant on `[0, T]`, and equal, at almost every time, to `φ₀ t` for all `a` far
enough along the filter, and let `φ₀ t` be continuously differentiable. Then the derivative of
`φ a t` at `Xf a t` converges to the derivative of `φ₀ t` at `X₀ t` in every `Lᵖ`. -/
theorem tendstoInEveryLp_fderiv_comp_process [IsFiniteMeasure μ] [l.IsCountablyGenerated]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {φ : 𝒜 → ℝ≥0 → (ι → ℝ) → W} {φ₀ : ℝ≥0 → (ι → ℝ) → W} {C : ℝ≥0}
    (hφ : ∀ a, Measurable (Function.uncurry (φ a))) (hφ₀ : Measurable (Function.uncurry φ₀))
    (hd : ∀ a s, Differentiable ℝ (φ a s)) (hd₀ : ∀ s, Differentiable ℝ (φ₀ s))
    (hC : ∀ a, ∀ s ≤ T, LipschitzWith C (φ a s)) (hC₀ : ∀ s ≤ T, LipschitzWith C (φ₀ s))
    (hl : ∀ᵐ s ∂timeMeasureT T, ∀ᶠ a in l, φ a s = φ₀ s)
    (hcont : ∀ s, Continuous (fderiv ℝ (φ₀ s)))
    (hX : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ Xf a z.2 z.1) l
      fun z ↦ X₀ z.2 z.1) :
    TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ fderiv ℝ (φ a z.2) (Xf a z.2 z.1)) l
      fun z ↦ fderiv ℝ (φ₀ z.2) (X₀ z.2 z.1) :=
  tendstoInEveryLp_comp_process (φ := fun a s ↦ fderiv ℝ (φ a s)) (φ₀ := fun s ↦ fderiv ℝ (φ₀ s))
    (fun a ↦ measurable_fderiv_uncurry (hφ a) (hd a)) (measurable_fderiv_uncurry hφ₀ hd₀)
    (fun a s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hC a s hs))
    (fun s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hC₀ s hs))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2)
    (hl.mono fun _ hs ↦ hs.mono fun a ha ↦ by rw [ha]) hcont hX

/-- **Stability of the linearised equation.** Under the hypotheses of the stability of the
solutions, let the processes `Yf a` solve the equations linearised along `Xf a`, from the start of
`Y₀`, which solves the equation linearised along `X₀`, and let the maximum of `‖Y₀‖` on `[0, T]`
have moments of every order. If the first derivatives of `b` and `σ` are continuous and `Xf a`
converges to `X₀` in every `Lᵖ`, then so does `Yf a` to `Y₀`, uniformly on `[0, T]`. -/
theorem isLpNull_runningSup_sub_of_isTangentProcess [l.IsCountablyGenerated]
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hl : ∀ᵐ s ∂timeMeasureT T, ∀ᶠ a in l, bf a s = b s ∧ σf a s = σ s)
    (hcf : ∀ a, IsDifferentiableCoeff (bf a) (σf a)) (hKf : ∀ a, LipschitzCoeff (bf a) (σf a) T K)
    (hc : IsDifferentiableCoeff b σ) (hK : LipschitzCoeff b σ T K)
    (hb1 : ∀ s, Continuous (fderiv ℝ (b s))) (hσ1 : ∀ s, Continuous (fderiv ℝ (σ s)))
    (hX : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ Xf a z.2 z.1) l
      fun z ↦ X₀ z.2 z.1)
    (hYf : ∀ a, IsTangentProcess hB (bf a) (σf a) T (Xf a) (Yf a))
    (hY : IsTangentProcess hB b σ T X₀ Y₀) (h0 : ∀ a, Yf a 0 =ᵐ[μ] Y₀ 0)
    (hfin : ∀ p : ℝ, 0 < p → ∫⁻ ω, runningSup (fun s ↦ Y₀ s ω) T ^ p ∂μ ≠ ∞) :
    IsLpNull μ l fun a ω ↦ runningSup (fun s ↦ Yf a s ω - Y₀ s ω) T := by
  refine isLpNull_runningSup_sub_of_linear (K := K) (g := fun _ _ _ ↦ 0) (g₀ := fun _ _ ↦ 0)
    (c := fun _ _ _ ↦ 0) (c₀ := fun _ _ ↦ 0) (A := fun a s ω ↦ fderiv ℝ (bf a s) (Xf a s ω))
    (A₀ := fun s ω ↦ fderiv ℝ (b s) (X₀ s ω)) (C := fun a s ω ↦ fderiv ℝ (σf a s) (Xf a s ω))
    (C₀ := fun s ω ↦ fderiv ℝ (σ s) (X₀ s ω)) hBc (fun a ↦ (hYf a).adapted)
    (fun a ↦ (hYf a).continuous) hY.adapted hY.continuous h0
    (fun a i ↦ by simpa only [add_zero] using (hYf a).differential i)
    (fun i ↦ by simpa only [add_zero] using hY.differential i)
    (fun a s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ ((hKf a).lipschitz_drift s hs))
    (fun a s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ ((hKf a).lipschitz_diffusion s hs)) hfin ?_ ?_
    ?_ ?_
  · exact tendstoInEveryLp_fderiv_comp_process (fun a ↦ (hcf a).measurable_drift)
      hc.measurable_drift (fun a ↦ (hcf a).differentiable_drift) hc.differentiable_drift
      (fun a ↦ (hKf a).lipschitz_drift) hK.lipschitz_drift
      (hl.mono fun _ hs ↦ hs.mono fun _ ha ↦ ha.1) hb1 hX
  · exact tendstoInEveryLp_fderiv_comp_process (fun a ↦ (hcf a).measurable_diffusion)
      hc.measurable_diffusion (fun a ↦ (hcf a).differentiable_diffusion) hc.differentiable_diffusion
      (fun a ↦ (hKf a).lipschitz_diffusion) hK.lipschitz_diffusion
      (hl.mono fun _ hs ↦ hs.mono fun _ ha ↦ ha.2) hσ1 hX
  · exact .const aestronglyMeasurable_const fun p hp ↦ by simp [ENNReal.zero_rpow_of_pos hp]
  · exact .const aestronglyMeasurable_const fun p hp ↦ by simp [ENNReal.zero_rpow_of_pos hp]

/-- **Stability of the twice linearised equation.** Let the coefficients `bf a`, `σf a` have one
Lipschitz constant for themselves and one for their first derivatives, on `[0, T]`, and agree at
almost every time with `b` and `σ` for all `a` far enough along the filter; let the second
derivatives of `b` and `σ` in the state be continuous. Let `Xf a`, `Yf a` and `Vf a` converge to
`X₀`, `Y₀` and `V₀` in every `Lᵖ`. Let `Z₀` solve the equation linearised twice along `X₀`, `Y₀` and
`V₀`, with moments of every order of the maximum of `‖Z₀‖` on `[0, T]`. Then the solutions `Zf a` of
the equations linearised twice along `Xf a`, `Yf a` and `Vf a`, from the start of `Z₀`, converge to
`Z₀`, uniformly on `[0, T]` in every `Lᵖ`. -/
theorem isLpNull_runningSup_sub_of_isSecondTangentProcess [l.IsCountablyGenerated] {L : ℝ≥0}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hl : ∀ᵐ s ∂timeMeasureT T, ∀ᶠ a in l, bf a s = b s ∧ σf a s = σ s)
    (hcf : ∀ a, IsTwiceDifferentiableCoeff (bf a) (σf a))
    (hKf : ∀ a, LipschitzCoeff (bf a) (σf a) T K)
    (hLf : ∀ a, ∀ s ≤ T, LipschitzWith L (fderiv ℝ (bf a s)) ∧ LipschitzWith L (fderiv ℝ (σf a s)))
    (hc : IsTwiceDifferentiableCoeff b σ) (hK : LipschitzCoeff b σ T K)
    (hL : ∀ s ≤ T, LipschitzWith L (fderiv ℝ (b s)) ∧ LipschitzWith L (fderiv ℝ (σ s)))
    (hb2 : ∀ s, Continuous (fderiv ℝ (fderiv ℝ (b s))))
    (hσ2 : ∀ s, Continuous (fderiv ℝ (fderiv ℝ (σ s))))
    (hX : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ Xf a z.2 z.1) l
      fun z ↦ X₀ z.2 z.1)
    (hY : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ Yf a z.2 z.1) l
      fun z ↦ Y₀ z.2 z.1)
    (hV : TendstoInEveryLp (μ.prod (timeMeasureT T)) (fun a z ↦ Vf a z.2 z.1) l
      fun z ↦ V₀ z.2 z.1)
    (hZf : ∀ a, IsSecondTangentProcess hB (bf a) (σf a) T (Xf a) (Yf a) (Vf a) (Zf a))
    (hZ : IsSecondTangentProcess hB b σ T X₀ Y₀ V₀ Z₀) (h0 : ∀ a, Zf a 0 =ᵐ[μ] Z₀ 0)
    (hfin : ∀ p : ℝ, 0 < p → ∫⁻ ω, runningSup (fun s ↦ Z₀ s ω) T ^ p ∂μ ≠ ∞) :
    IsLpNull μ l fun a ω ↦ runningSup (fun s ↦ Zf a s ω - Z₀ s ω) T := by
  have hlb : ∀ᵐ s ∂timeMeasureT T, ∀ᶠ a in l, bf a s = b s :=
    hl.mono fun _ hs ↦ hs.mono fun _ ↦ And.left
  have hlσ : ∀ᵐ s ∂timeMeasureT T, ∀ᶠ a in l, σf a s = σ s :=
    hl.mono fun _ hs ↦ hs.mono fun _ ↦ And.right
  refine isLpNull_runningSup_sub_of_linear (K := K)
    (g := fun a s ω ↦ fderiv ℝ (fderiv ℝ (bf a s)) (Xf a s ω) (Yf a s ω) (Vf a s ω))
    (g₀ := fun s ω ↦ fderiv ℝ (fderiv ℝ (b s)) (X₀ s ω) (Y₀ s ω) (V₀ s ω))
    (c := fun a s ω ↦ fderiv ℝ (fderiv ℝ (σf a s)) (Xf a s ω) (Yf a s ω) (Vf a s ω))
    (c₀ := fun s ω ↦ fderiv ℝ (fderiv ℝ (σ s)) (X₀ s ω) (Y₀ s ω) (V₀ s ω))
    (A := fun a s ω ↦ fderiv ℝ (bf a s) (Xf a s ω))
    (A₀ := fun s ω ↦ fderiv ℝ (b s) (X₀ s ω)) (C := fun a s ω ↦ fderiv ℝ (σf a s) (Xf a s ω))
    (C₀ := fun s ω ↦ fderiv ℝ (σ s) (X₀ s ω)) hBc (fun a ↦ (hZf a).adapted)
    (fun a ↦ (hZf a).continuous) hZ.adapted hZ.continuous h0
    (fun a i ↦ (hZf a).differential i) hZ.differential
    (fun a s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ ((hKf a).lipschitz_drift s hs))
    (fun a s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ ((hKf a).lipschitz_diffusion s hs)) hfin ?_ ?_
    ?_ ?_
  · exact tendstoInEveryLp_fderiv_comp_process (fun a ↦ (hcf a).measurable_drift)
      hc.measurable_drift (fun a ↦ (hcf a).differentiable_drift) hc.differentiable_drift
      (fun a ↦ (hKf a).lipschitz_drift) hK.lipschitz_drift hlb
      (fun s ↦ (hc.differentiable_fderiv_drift s).continuous) hX
  · exact tendstoInEveryLp_fderiv_comp_process (fun a ↦ (hcf a).measurable_diffusion)
      hc.measurable_diffusion (fun a ↦ (hcf a).differentiable_diffusion) hc.differentiable_diffusion
      (fun a ↦ (hKf a).lipschitz_diffusion) hK.lipschitz_diffusion hlσ
      (fun s ↦ (hc.differentiable_fderiv_diffusion s).continuous) hX
  · exact ((tendstoInEveryLp_fderiv_comp_process (φ := fun a s ↦ fderiv ℝ (bf a s))
      (φ₀ := fun s ↦ fderiv ℝ (b s))
      (fun a ↦ measurable_fderiv_uncurry (hcf a).measurable_drift (hcf a).differentiable_drift)
      (measurable_fderiv_uncurry hc.measurable_drift hc.differentiable_drift)
      (fun a ↦ (hcf a).differentiable_fderiv_drift) hc.differentiable_fderiv_drift
      (fun a s hs ↦ (hLf a s hs).1) (fun s hs ↦ (hL s hs).1)
      (hlb.mono fun _ hs ↦ hs.mono fun _ ha ↦ by rw [ha]) hb2 hX).clm_apply hY).clm_apply hV
  · exact ((tendstoInEveryLp_fderiv_comp_process (φ := fun a s ↦ fderiv ℝ (σf a s))
      (φ₀ := fun s ↦ fderiv ℝ (σ s))
      (fun a ↦ measurable_fderiv_uncurry (hcf a).measurable_diffusion
        (hcf a).differentiable_diffusion)
      (measurable_fderiv_uncurry hc.measurable_diffusion hc.differentiable_diffusion)
      (fun a ↦ (hcf a).differentiable_fderiv_diffusion) hc.differentiable_fderiv_diffusion
      (fun a s hs ↦ (hLf a s hs).2) (fun s hs ↦ (hL s hs).2)
      (hlσ.mono fun _ hs ↦ hs.mono fun _ ha ↦ by rw [ha]) hσ2 hX).clm_apply hY).clm_apply hV

end Dependence

/-! ### The second derivative of a mean -/

section Mean

variable {X : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)} {Y : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))}
  {Z : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ))} {g : (ι → ℝ) → ℝ} {L : ℝ≥0}

theorem IsSecondTangentFlow.lintegral_runningSup_apply_ne_top
    (hZ : IsSecondTangentFlow hB b σ X Y Z) (hY : IsTangentFlow hB b σ X Y)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : IsTwiceDifferentiableCoeff b σ) {p : ℝ}
    (hp : 0 < p) (T : ℝ≥0) (x h k : ι → ℝ) :
    ∫⁻ ω, runningSup (fun t ↦ Z x ω t h k) T ^ p ∂μ ≠ ∞ := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  obtain ⟨L, hL⟩ := hc.lipschitzWith_fderiv T
  have hp2 : 0 ≤ max 2 p := zero_le_two.trans (le_max_left 2 p)
  refine ne_top_of_le_ne_top (by finiteness) ((lintegral_rpow_le_one_add μ _ hp.le
    (le_max_right 2 p)).trans (add_le_add_right
      (hZ.lintegral_runningSup_apply_rpow_le hY hBc hK hL (le_max_left 2 p) x h k) _))

/-- **The second derivative of the mean.** With the linearised flow `Y` and the twice linearised
flow `Z`, the derivative of `x ↦ E g'(X x T) (Y x T k)` is the linear map
`v ↦ E (g''(X x T) (Y x T v) (Y x T k) + g'(X x T) (Z x T v k))`. The function `g` is twice
differentiable, with `g` and `g'` Lipschitz. For a mean that is a price this is the pathwise gamma,
up to discounting. A payoff with a kink, such as a call, is not covered. -/
theorem IsSecondTangentFlow.hasFDerivAt_integral_fderiv_comp
    (hZ : IsSecondTangentFlow hB b σ X Y Z) (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsTwiceDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {L' : ℝ≥0}
    (hgL : LipschitzWith L g) (hg' : Differentiable ℝ (fderiv ℝ g))
    (hgL' : LipschitzWith L' (fderiv ℝ g)) (T : ℝ≥0) (x k : ι → ℝ) :
    let D (ω : Ω) : (ι → ℝ) →L[ℝ] ℝ :=
      ((fderiv ℝ (fderiv ℝ g) (X x ω T)).comp (Y x ω T)).flip (Y x ω T k)
        + (fderiv ℝ g (X x ω T)).comp ((Z x ω T).flip k)
    Integrable D μ ∧
      HasFDerivAt (fun y ↦ ∫ ω, fderiv ℝ g (X y ω T) (Y y ω T k) ∂μ) (∫ ω, D ω ∂μ) x := by
  intro D
  have hT : ∀ᵐ s ∂Measure.dirac T, s ≤ T := by rw [ae_dirac_eq]; exact le_rfl
  have hm : AEMeasurable (fun ω ↦ (ω, T)) μ := by fun_prop
  have hX1 (y : ι → ℝ) := tendstoInEveryLp_and_isLpBounded_div_of_solvesSDE hX hX0 hBc
    hc.isLipschitzCoeff hT y
  have hY1 := hY.isLpNull_and_isLpBounded_div hX hX0 hc.toIsDifferentiableCoeff hBc hT x
  have hY2 (y v : ι → ℝ) := hY.tendstoInEveryLp_apply hX hX0 hc hBc hT y v
  simp only [Measure.prod_dirac] at hX1 hY1 hY2
  have hX' (y : ι → ℝ) := (hX1 y).1.comp_map hm
  have hY' (y v : ι → ℝ) := (hY2 y v).comp_map hm
  have hZm (y v k : ι → ℝ) : AEStronglyMeasurable (fun ω ↦ Z y ω T v k) μ :=
    (((hZ.isSecondTangentProcess y v k 0).adapted T).mono (ℱ.le T)).aestronglyMeasurable
  have hZ' (v : ι → ℝ) : TendstoInEveryLp μ (fun (_ : ι → ℝ) ω ↦ Z x ω T v k) (𝓝 0)
      fun ω ↦ Z x ω T v k := .const (hZm x v k) fun p hp ↦ ne_top_of_le_ne_top
        (hZ.lintegral_runningSup_apply_ne_top hY hBc hc hp T x v k) (lintegral_mono fun ω ↦
          ENNReal.rpow_le_rpow (enorm_le_runningSup (fun t ↦ Z x ω t v k) le_rfl) hp.le)
  have hg1 (y : ι → ℝ) : ‖fderiv ℝ g y‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hgL
  have hgm : Measurable (fderiv ℝ g) := hgL'.continuous.measurable
  have hA (y : ι → ℝ) := (((hX' y).comp_of_bounded hgL'.continuous hg1).clm_apply
    (hY' y k)).integrable_limit
  have hB1 (v : ι → ℝ) : Integrable
      (fun ω ↦ fderiv ℝ (fderiv ℝ g) (X x ω T) (Y x ω T v) (Y x ω T k)) μ := by
    have hi := ((hY' x v).isLpBounded_limit.mul (hY' x k).isLpBounded_limit).lintegral_ne_top
      one_pos
    simp only [ENNReal.rpow_one] at hi
    refine ⟨(ContinuousLinearMap.id ℝ _).aestronglyMeasurable_comp₂ ((ContinuousLinearMap.id ℝ
      _).aestronglyMeasurable_comp₂ ((measurable_fderiv ℝ (fderiv ℝ g)).comp_aemeasurable
        (hX' x).aestronglyMeasurable_limit.aemeasurable).aestronglyMeasurable
          (hY' x v).aestronglyMeasurable_limit) (hY' x k).aestronglyMeasurable_limit,
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := L')) hi)
        ((lintegral_mono fun ω ↦ ?_).trans_eq (lintegral_const_mul' _ _
          ENNReal.coe_ne_top))).lt_top⟩
    refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
    rw [← mul_assoc]
    gcongr
    refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
    gcongr
    exact eNorm_le_coe.2 (norm_fderiv_le_of_lipschitz ℝ hgL')
  have hB2 (v : ι → ℝ) := (((hX' x).comp_of_bounded hgL'.continuous hg1).clm_apply
    (hZ' v)).integrable_limit
  have hD : Integrable D μ := integrable_clm_of_forall_apply fun v ↦ (hB1 v).add (hB2 v)
  refine ⟨hD, IsLpNull.hasFDerivAt_integral hA hD ?_⟩
  have h1 := (IsLpNull.sub_apply_sub_fderiv_apply (φ := fun _ ↦ fderiv ℝ g)
    (hgm.comp measurable_snd) (fun _ ↦ hg') (ae_of_all _ fun _ ↦ hgL') (hX1 x).1 (hX1 x).2
    (fun v ↦ (hY2 x v).aestronglyMeasurable_limit) hY1.2 hY1.1 (hY2 x k)).comp hm
  have h2 := (hZ.isLpNull_runningSup_apply hX hX0 hY hc hBc T x k).mul (g := fun _ _ ↦ (L : ℝ≥0∞))
    (isLpBounded_of_le (fun _ ↦ aemeasurable_const) (.of_forall fun _ ↦ ae_of_all _
      fun _ ↦ le_rfl))
  refine (h1.add h2).mono (fun v ↦ (((hA (x + v)).sub (hA x)).sub ((hB1 v).add
    (hB2 v))).aestronglyMeasurable.eNorm.div_const _) (.of_forall fun v ↦ ae_of_all _ fun ω ↦ ?_)
  have h3 : fderiv ℝ g (X (x + v) ω T) (Y (x + v) ω T k) - fderiv ℝ g (X x ω T) (Y x ω T k)
      - D ω v
      = ((fderiv ℝ g (X (x + v) ω T) - fderiv ℝ g (X x ω T)) (Y (x + v) ω T k)
          - fderiv ℝ (fderiv ℝ g) (X x ω T) (Y x ω T v) (Y x ω T k))
        + fderiv ℝ g (X x ω T) (Y (x + v) ω T k - Y x ω T k - Z x ω T v k) := by
    simp only [D, add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      sub_apply, map_sub]
    ring
  rw [h3, ENNReal.div_eq_inv_mul]
  refine (mul_le_mul_right (eNorm_add_le _ _) _).trans ?_
  rw [mul_add, ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul]
  refine add_le_add le_rfl ?_
  rw [ENNReal.mul_comm_div, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ((ContinuousLinearMap.le_opENorm _ _).trans ?_) _
  rw [mul_comm]
  exact mul_le_mul' (enorm_le_runningSup (fun t ↦ Y (x + v) ω t k - Y x ω t k - Z x ω t v k) le_rfl)
    (eNorm_le_coe.2 (hg1 _))

/-- **The second derivative of the mean in the directions** `k` and `v`: the derivative of
`x ↦ E g'(X x T) (Y x T k)` along `v` is
`E (g''(X x T) (Y x T v) (Y x T k) + g'(X x T) (Z x T v k))`. -/
theorem IsSecondTangentFlow.hasLineDerivAt_integral_fderiv_comp
    (hZ : IsSecondTangentFlow hB b σ X Y Z) (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsTwiceDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {L' : ℝ≥0}
    (hgL : LipschitzWith L g) (hg' : Differentiable ℝ (fderiv ℝ g))
    (hgL' : LipschitzWith L' (fderiv ℝ g)) (T : ℝ≥0) (x k v : ι → ℝ) :
    HasLineDerivAt ℝ (fun y ↦ ∫ ω, fderiv ℝ g (X y ω T) (Y y ω T k) ∂μ)
      (∫ ω, (fderiv ℝ (fderiv ℝ g) (X x ω T) (Y x ω T v) (Y x ω T k)
        + fderiv ℝ g (X x ω T) (Z x ω T v k)) ∂μ) x v := by
  obtain ⟨hD, h⟩ := hZ.hasFDerivAt_integral_fderiv_comp hY hX hX0 hc hBc hgL hg' hgL' T x k
  simpa only [ContinuousLinearMap.integral_apply hD, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply] using h.hasLineDerivAt v

end Mean

end FilteredIto

end MathFinLib
