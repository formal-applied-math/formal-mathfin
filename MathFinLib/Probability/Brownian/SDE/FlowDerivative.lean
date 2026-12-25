/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.EveryLp
public import MathFinLib.Probability.Brownian.SDE.ContinuousFlow

/-!
# The derivative of the solution of a stochastic differential equation in its start

Let `X x` be the solution of `dX = b(t, X) dt + σ(t, X) dB` from the point `x`, for a finite
Brownian family with continuous paths. If one differentiates the equation formally in `x`, the
derivative `Y x` solves the linear equation

`dY = b'(t, X x) Y dt + σ'(t, X x) Y dB`, `Y 0 = 1`,

where `b'` and `σ'` are the derivatives in the state. This file proves that this is right, in two
senses.

**In `Lᵖ`** the coefficients need only be Lipschitz and differentiable in the state. The error
`X (x + h) - X x - Y x h` solves the linear equation with an inhomogeneity: the first-order
remainder of the coefficients, at the points `X x s` and with the increments `X (x + h) s - X x s`.
The ratio of the remainder to the increment is bounded and tends to zero, so the error is `o(‖h‖)`
in every `Lᵖ`, uniformly on bounded intervals. Here `X x` may be any solutions that start at `x`
almost surely; they need not depend continuously on `x`.

**For every path** one needs a version of `Y` that is continuous in `x`. Kolmogorov's criterion
gives it if `b'` and `σ'` are Hölder continuous in the state, with any exponent `α > 0`; for
`α > 1` the condition forces a constant derivative. By differentiability in `L¹` the field `X` is
then almost surely the integral of `Y` along each segment, first for countably many segments and, as
both sides are continuous, for all. So `x ↦ X x ω t` is continuously differentiable. On one event of
probability zero the version is replaced by the constant path `X x ω t = x`, with the identity as
derivative; for this the filtration must contain the null sets at time zero.

Every solution starts at time zero. The composition property of a flow in two times is not stated,
and neither is that `x ↦ X x ω t` is injective, open or a diffeomorphism, nor that `Y x ω t` is
invertible.

The mean of a function of the solution can be differentiated path by path. For a price this is the
pathwise delta. The equations of the asset price in the Black–Scholes model, of the
Ornstein–Uhlenbeck process and of the short rate of Vasicek are of this kind, and so is that of a
local volatility model whose diffusion coefficient has a bounded derivative in the price. The
coefficients of the models of Cox, Ingersoll and Ross and of Heston, and of the CEV model with an
exponent strictly between zero and one, are not Lipschitz.

## Main definitions

* `tangentCoeff`: the coefficients of the equation for the pair `(X, Y)`.
* `IsTangentProcess`: a solution of the equation linearised along a process.
* `IsSDEFlow`, `IsTangentFlow`: a field of solutions from all points, continuous in the point, and
  its linearised flow, a field of paths of linear maps.
* `IsDifferentiableCoeff`, `IsHolderDifferentiableCoeff`: Lipschitz coefficients that are
  differentiable in the state, without and with Hölder continuous derivatives.

## Main results

* `IsDifferentiableCoeff.exists_isTangentFlow`: the linearised flow exists.
* `IsTangentProcess.ae_forall_eq`: the linearised equation has at most one solution from a given
  start.
* `IsTangentFlow.exists_lintegral_runningSup_rpow_le`: the linearised flow has moments of every
  order, bounded uniformly in the point.
* `IsTangentFlow.hasLpFDerivAt`: the solution is differentiable in the start in every `Lᵖ`, and its
  derivative is the linearised flow.
* `IsTangentFlow.hasFDerivAt_integral_comp`: the derivative of `x ↦ E g(X x T)` is
  `E g'(X x T) ∘ Y x T`.
* `IsHolderDifferentiableCoeff.exists_isSDEFlow_hasFDerivAt`: for a suitable version the solution is
  continuously differentiable in the start on every path, with the linearised flow as derivative.

## References

* [H. Kunita, *Stochastic differential equations and stochastic flows of
  diffeomorphisms*][Kunita1984], chapter II
* [P. E. Protter, *Stochastic Integration and Differential Equations*][Protter2005], §V.7

## Tags

stochastic differential equation, stochastic flow, first variation process, linearised equation,
derivative with respect to the initial condition, Kolmogorov continuity theorem, pathwise
derivative, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace FilteredIto

open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg nullsAlg_le exists_nullsAlg_of_ae
  stronglyAdapted_of_ae_eq)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping

variable {ι J Ω : Type*} [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {T K : ℝ≥0} {p : ℝ}

/-! ### The linearised equation -/

variable [Fintype ι] {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}

/-- **The linearised coefficient.** For a coefficient `f t x` of an equation with states in `ι → ℝ`,
the map `(x, v) ↦ (f t x, f' t x v)` on the pairs of a state and a direction, where `f'` is the
derivative in the state. The pair is a function on `ι ⊕ ι`. The equation with the coefficients
`tangentCoeff b` and `tangentCoeff σ` is the original equation for `X` together with the linear
equation `dY = b' t X Y dt + σ' t X Y dB`. -/
def tangentCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → (ι → ℝ) → ι → E) (t : ℝ≥0) (z : ι ⊕ ι → ℝ) : ι ⊕ ι → E :=
  Sum.elim (f t (z ∘ Sum.inl)) (fderiv ℝ (f t) (z ∘ Sum.inl) (z ∘ Sum.inr))

/-- **Differentiable coefficients**: Lipschitz coefficients that are differentiable in the state at
every time. The derivative is then bounded on each `[0, T]`. It need not be continuous. -/
structure IsDifferentiableCoeff (b : ℝ≥0 → (ι → ℝ) → ι → ℝ) (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) :
    Prop where
  isLipschitzCoeff : IsLipschitzCoeff b σ
  differentiable_drift : ∀ t, Differentiable ℝ (b t)
  differentiable_diffusion : ∀ t, Differentiable ℝ (σ t)

theorem IsDifferentiableCoeff.measurable_drift (hc : IsDifferentiableCoeff b σ) :
    Measurable (Function.uncurry b) :=
  (hc.isLipschitzCoeff 0).choose_spec.measurable_drift

theorem IsDifferentiableCoeff.measurable_diffusion (hc : IsDifferentiableCoeff b σ) :
    Measurable (Function.uncurry σ) :=
  (hc.isLipschitzCoeff 0).choose_spec.measurable_diffusion

omit [Fintype ι] in
theorem measurable_tangentCoeff [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : ℝ≥0 → (ι → ℝ) → ι → E}
    (hf : Measurable (Function.uncurry f)) (hd : ∀ t, Differentiable ℝ (f t)) :
    Measurable (Function.uncurry (tangentCoeff f)) := by
  have := Fintype.ofFinite ι
  have h1 (l : ι → ι ⊕ ι) : Measurable fun p : ℝ≥0 × (ι ⊕ ι → ℝ) ↦ p.2 ∘ l :=
    measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (l i)).comp measurable_snd
  have h2 := hf.comp (measurable_fst.prodMk (h1 Sum.inl))
  have h3 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ι → ℝ)
    (F := ι → E)).continuous.measurable.comp (((measurable_fderiv_uncurry hf hd).comp
      (measurable_fst.prodMk (h1 Sum.inl))).prodMk (h1 Sum.inr))
  refine measurable_pi_iff.2 (Sum.forall.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
  · exact (measurable_pi_apply i).comp h2
  · exact (measurable_pi_apply i).comp h3

/-- **A process that solves the equation linearised along `X`**, on `[0, T]`: `Y` is adapted with
continuous paths and has the Itô differential `b' s (X s) (Y s) ds + σ' s (X s) (Y s) dB`, where
`b'` and `σ'` are the derivatives in the state. No start is prescribed and `X` need not be a
solution. -/
structure IsTangentProcess (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (T : ℝ≥0) (X Y : ℝ≥0 → Ω → ι → ℝ) : Prop where
  adapted : StronglyAdapted ℱ Y
  continuous : ∀ ω, Continuous fun t ↦ Y t ω
  differential : ∀ i, HasItoDifferential hB T (fun t ω ↦ Y t ω i)
    (fun s ω ↦ fderiv ℝ (b s) (X s ω) (Y s ω) i) fun j s ω ↦ fderiv ℝ (σ s) (X s ω) (Y s ω) i j

section Bounds

variable {L : ℝ≥0}

theorem LipschitzCoeff.norm_tangentCoeff_le (hc : LipschitzCoeff b σ T K) {t : ℝ≥0}
    (ht : t ≤ T) (z : ι ⊕ ι → ℝ) :
    ‖tangentCoeff b t z‖ ≤ K * (‖z‖ + 1) ∧ ‖tangentCoeff σ t z‖ ≤ K * (‖z‖ + 1) := by
  have h1 (l : ι → ι ⊕ ι) : ‖z ∘ l‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ norm_le_pi_norm z _
  have h0 : 0 ≤ (K : ℝ) * (‖z‖ + 1) := by positivity
  constructor
  · refine (pi_norm_le_iff_of_nonneg h0).2 (Sum.forall.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
    · refine (norm_le_pi_norm (b t (z ∘ Sum.inl)) i).trans ((hc.norm_drift_le ht _).trans ?_)
      gcongr
      exact h1 _
    · refine (norm_le_pi_norm (fderiv ℝ (b t) (z ∘ Sum.inl) (z ∘ Sum.inr)) i).trans
        ((norm_fderiv_apply_le_of_lipschitzWith (hc.lipschitz_drift t ht) _ _).trans ?_)
      gcongr
      exact (h1 _).trans (le_add_of_nonneg_right zero_le_one)
  · refine (pi_norm_le_iff_of_nonneg h0).2 (Sum.forall.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
    · refine (norm_le_pi_norm (σ t (z ∘ Sum.inl)) i).trans ((hc.norm_diffusion_le ht _).trans ?_)
      gcongr
      exact h1 _
    · refine (norm_le_pi_norm (fderiv ℝ (σ t) (z ∘ Sum.inl) (z ∘ Sum.inr)) i).trans
        ((norm_fderiv_apply_le_of_lipschitzWith (hc.lipschitz_diffusion t ht) _ _).trans ?_)
      gcongr
      exact (h1 _).trans (le_add_of_nonneg_right zero_le_one)

/-- The linearised coefficients are integrable along continuous paths. -/
theorem IsDifferentiableCoeff.isPathIntegrableCoeff_tangent (hc : IsDifferentiableCoeff b σ) :
    IsPathIntegrableCoeff (tangentCoeff b) (tangentCoeff σ) := by
  refine .of_locallyBounded (measurable_tangentCoeff hc.measurable_drift hc.differentiable_drift)
    (measurable_tangentCoeff hc.measurable_diffusion hc.differentiable_diffusion) fun T R ↦ ?_
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  refine ⟨K * (R + 1), fun t ht z hz ↦ ?_⟩
  have h1 := LipschitzCoeff.norm_tangentCoeff_le hK ht z
  constructor
  · exact h1.1.trans (by gcongr)
  · exact h1.2.trans (by gcongr)

end Bounds

variable {hB : IsBrownianFamily B ℱ μ} {X X' Y Y' : ℝ≥0 → Ω → ι → ℝ} {x v : Ω → ι → ℝ}

/-- **The two blocks of the linearised equation.** The pair `(X, Y)` solves the equation with the
coefficients `tangentCoeff b` and `tangentCoeff σ` from `(x, v)` exactly when `X` solves the
original equation from `x` and `Y` solves the equation linearised along `X`, with the start `v`. -/
theorem IsDifferentiableCoeff.isSDESolution_tangentCoeff_iff (hc : IsDifferentiableCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    IsSDESolution hB (tangentCoeff b) (tangentCoeff σ) T (fun ω ↦ Sum.elim (x ω) (v ω))
      (fun t ω ↦ Sum.elim (X t ω) (Y t ω)) ↔
    IsSDESolution hB b σ T x X ∧ IsTangentProcess hB b σ T X Y ∧ Y 0 =ᵐ[μ] v := by
  have hc1 : Continuous fun q : (ι → ℝ) × (ι → ℝ) ↦ (Sum.elim q.1 q.2 : ι ⊕ ι → ℝ) :=
    continuous_pi (Sum.forall.2 ⟨fun i ↦ (continuous_apply i).comp continuous_fst,
      fun i ↦ (continuous_apply i).comp continuous_snd⟩)
  have hc2 (l : ι → ι ⊕ ι) : Continuous fun z : ι ⊕ ι → ℝ ↦ z ∘ l :=
    continuous_pi fun i ↦ continuous_apply (l i)
  rw [isSDESolution_iff_hasItoDifferential hBc (hc.isPathIntegrableCoeff_tangent T),
    isSDESolution_iff_hasItoDifferential hBc (hc.isLipschitzCoeff.isPathIntegrableCoeff T)]
  constructor
  · rintro ⟨ha, hcont, h0, hd⟩
    refine ⟨⟨fun t ↦ (hc2 Sum.inl).comp_stronglyMeasurable (ha t),
      fun ω ↦ (hc2 Sum.inl).comp (hcont ω), ?_, fun i ↦ hd (.inl i)⟩,
      ⟨fun t ↦ (hc2 Sum.inr).comp_stronglyMeasurable (ha t),
      fun ω ↦ (hc2 Sum.inr).comp (hcont ω), fun i ↦ hd (.inr i)⟩, ?_⟩
    · exact h0.mono fun ω h ↦ congrArg (· ∘ Sum.inl) h
    · exact h0.mono fun ω h ↦ congrArg (· ∘ Sum.inr) h
  · rintro ⟨⟨ha, hcont, h0, hd⟩, hY, hY0⟩
    refine ⟨fun t ↦ hc1.comp_stronglyMeasurable ((ha t).prodMk (hY.adapted t)),
      fun ω ↦ hc1.comp ((hcont ω).prodMk (hY.continuous ω)), ?_,
      Sum.forall.2 ⟨hd, hY.differential⟩⟩
    filter_upwards [h0, hY0] with ω h1 h2
    rw [h1, h2]

omit [IsProbabilityMeasure μ] in
theorem IsDifferentiableCoeff.predictableMemLp_fderiv (hc : IsDifferentiableCoeff b σ) (T : ℝ≥0)
    {q : ℝ≥0∞} (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hY : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω) :
    (∀ i, PredictableMemLp ℱ μ T q fun s ω ↦ fderiv ℝ (b s) (X s ω) (Y s ω) i) ∧
      ∀ i j, PredictableMemLp ℱ μ T q fun s ω ↦ fderiv ℝ (σ s) (X s ω) (Y s ω) i j := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  have hg (ω : Ω) : ContinuousOn (fun s ↦ K * ‖Y s ω‖) (Icc 0 T) :=
    (continuous_const.mul (hYc ω).norm).continuousOn
  have hXY : StronglyAdapted ℱ fun t ω ↦ (X t ω, Y t ω) := fun t ↦ (hX t).prodMk (hY t)
  have hXYc (ω : Ω) : Continuous fun t ↦ (X t ω, Y t ω) := (hXc ω).prodMk (hYc ω)
  constructor
  · refine fun i ↦ .of_norm_le (isStronglyPredictable_comp
      (f := fun s (z : (ι → ℝ) × (ι → ℝ)) ↦ fderiv ℝ (b s) z.1 z.2 i) ?_ hXY hXYc) hg
      fun ω s hs ↦ (norm_le_pi_norm _ i).trans
        (norm_fderiv_apply_le_of_lipschitzWith (hK.lipschitz_drift s hs) _ _)
    exact (measurable_pi_apply i).comp <| isBoundedBilinearMap_apply.continuous.measurable.comp
      (((measurable_fderiv_uncurry hc.measurable_drift hc.differentiable_drift).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
  · refine fun i j ↦ .of_norm_le (isStronglyPredictable_comp
      (f := fun s (z : (ι → ℝ) × (ι → ℝ)) ↦ fderiv ℝ (σ s) z.1 z.2 i j) ?_ hXY hXYc) hg
      fun ω s hs ↦ (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
        (norm_fderiv_apply_le_of_lipschitzWith (hK.lipschitz_diffusion s hs) _ _))
    exact (measurable_pi_apply j).comp <| (measurable_pi_apply i).comp <|
        isBoundedBilinearMap_apply.continuous.measurable.comp
        (((measurable_fderiv_uncurry hc.measurable_diffusion hc.differentiable_diffusion).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd))

omit [Fintype ι] in
/-- **Linear combinations** of solutions of the linearised equation are solutions. -/
theorem IsTangentProcess.sum_smul (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {κ : Type*}
    [Fintype κ] {Y : κ → ℝ≥0 → Ω → ι → ℝ} (h : ∀ k, IsTangentProcess hB b σ T X (Y k))
    (c : κ → ℝ) : IsTangentProcess hB b σ T X fun t ω ↦ ∑ k, c k • Y k t ω where
  adapted t := Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ((h k).adapted t).const_smul (c k)
  continuous ω := continuous_finsetSum _ fun k _ ↦ ((h k).continuous ω).const_smul (c k)
  differential i := by
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      HasItoDifferential.sum hBc Finset.univ fun k _ ↦ ((h k).differential i).const_mul hBc (c k)

/-- **Stability of the linearised equation.** Let `Y` and `Y'` solve the equations linearised along
`X` and `X'`, for two pairs of coefficients of which the first is `K`-Lipschitz. If `G` bounds
`(b' s (X s) - b₁' s (X' s)) (Y' s)` and the same for the diffusion coefficients, then, for `p ≥ 2`,
`E sup_{t ≤ T} ‖Y t - Y' t‖^p` is at most a constant times `E ‖Y 0 - Y' 0‖^p + E ∫₀ᵀ G^p ds`. -/
theorem IsTangentProcess.lintegral_runningSup_sub_rpow_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hp : 2 ≤ p) (hb : ∀ t ≤ T, LipschitzWith K (b t)) (hσ : ∀ t ≤ T, LipschitzWith K (σ t))
    {b₁ : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ₁ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    (hY : IsTangentProcess hB b σ T X Y) (hY' : IsTangentProcess hB b₁ σ₁ T X' Y')
    {G : ℝ≥0 → Ω → ℝ≥0∞}
    (hbG : ∀ᵐ ω ∂μ, ∀ s ≤ T,
      ‖(fderiv ℝ (b s) (X s ω) - fderiv ℝ (b₁ s) (X' s ω)) (Y' s ω)‖ₑ ≤ G s ω)
    (hσG : ∀ᵐ ω ∂μ, ∀ s ≤ T,
      ‖(fderiv ℝ (σ s) (X s ω) - fderiv ℝ (σ₁ s) (X' s ω)) (Y' s ω)‖ₑ ≤ G s ω) :
    ∫⁻ ω, runningSup (fun s ↦ Y s ω - Y' s ω) T ^ p ∂μ
      ≤ lpConst ι J T K p * (∫⁻ ω, ‖Y 0 ω - Y' 0 ω‖ₑ ^ p ∂μ
        + ∫⁻ ω, ∫⁻ s in Ioc 0 T, G s ω ^ p ∂timeMeasure ∂μ) := by
  refine lintegral_runningSup_rpow_le_of_linear (hB := hB) (D := fun s ω ↦ Y s ω - Y' s ω)
    (A := fun s ω ↦ fderiv ℝ (b s) (X s ω)) (C := fun s ω ↦ fderiv ℝ (σ s) (X s ω)) hBc hp
    (fun t ↦ (hY.adapted t).sub (hY'.adapted t))
    (fun ω ↦ (hY.continuous ω).sub (hY'.continuous ω)) (fun i ↦ ?_)
    (fun s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ (hb s hs))
    (fun s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ (hσ s hs)) hbG hσG
  refine ((hY.differential i).sub (hY'.differential i) hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [map_sub, sub_apply, Pi.add_apply, Pi.sub_apply]
    ring
  · simp only [map_sub, sub_apply, Pi.add_apply, Pi.sub_apply]
    ring

/-- **The moments of a solution of the linearised equation**: for `p ≥ 2`,
`E sup_{t ≤ T} ‖Y t‖^p ≤ C E ‖Y 0‖^p`, with a constant that does not depend on `X`. -/
theorem IsTangentProcess.lintegral_runningSup_rpow_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hp : 2 ≤ p) (hb : ∀ t ≤ T, LipschitzWith K (b t)) (hσ : ∀ t ≤ T, LipschitzWith K (σ t))
    (hY : IsTangentProcess hB b σ T X Y) :
    ∫⁻ ω, runningSup (fun s ↦ Y s ω) T ^ p ∂μ
      ≤ lpConst ι J T K p * ∫⁻ ω, ‖Y 0 ω‖ₑ ^ p ∂μ := by
  have h1 := lintegral_runningSup_rpow_le_of_linear (D := Y) (g := 0) (c := 0) (G := fun _ _ ↦ 0)
    (A := fun s ω ↦ fderiv ℝ (b s) (X s ω)) (C := fun s ω ↦ fderiv ℝ (σ s) (X s ω)) hBc hp
    hY.adapted hY.continuous (by simpa using hY.differential)
    (fun s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ (hb s hs))
    (fun s hs ω ↦ norm_fderiv_le_of_lipschitz ℝ (hσ s hs))
    (by simp) (by simp)
  simpa [ENNReal.zero_rpow_of_pos (zero_lt_two.trans_le hp)] using h1

/-- **Uniqueness for the linearised equation**: two solutions along one process, or along two that
agree almost surely, with the same start agree almost surely on `[0, T]`. -/
theorem IsTangentProcess.ae_forall_eq (hc : IsDifferentiableCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hY : IsTangentProcess hB b σ T X Y)
    (hY' : IsTangentProcess hB b σ T X' Y') (hX : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X' t ω)
    (h0 : Y 0 =ᵐ[μ] Y' 0) : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = Y' t ω := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  have h1 := hY.lintegral_runningSup_sub_rpow_le (G := fun _ _ ↦ 0) hBc le_rfl hK.lipschitz_drift
    hK.lipschitz_diffusion hY'
    (hX.mono fun ω h s hs ↦ by simp [h s hs]) (hX.mono fun ω h s hs ↦ by simp [h s hs])
  have h2 : ∫⁻ ω, ‖Y 0 ω - Y' 0 ω‖ₑ ^ (2 : ℝ) ∂μ = 0 := by
    rw [lintegral_congr_ae (g := fun _ ↦ 0) (h0.mono fun ω h ↦ by simp [h]), lintegral_zero]
  rw [h2] at h1
  refine ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero
    (fun s ↦ ((hY.adapted s).mono (ℱ.le s)).aestronglyMeasurable)
    (fun s ↦ ((hY'.adapted s).mono (ℱ.le s)).aestronglyMeasurable) hY.continuous hY'.continuous ?_
  simpa using h1

/-- **Existence for the linearised equation** along a continuous adapted process, on `[0, T]`, from
a vector `v`. -/
theorem IsDifferentiableCoeff.exists_isTangentProcess (hc : IsDifferentiableCoeff b σ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0) (hX : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (v : ι → ℝ) :
    ∃ Y, IsTangentProcess hB b σ T X Y ∧ Y 0 =ᵐ[μ] fun _ ↦ v := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  obtain ⟨Y, hY, hYc, hY0, hYd⟩ := exists_hasItoDifferential_of_lipschitzWith (T := T) (K := K)
    (β := fun s ω ↦ fderiv ℝ (b s) (X s ω)) (γ := fun s ω ↦ fderiv ℝ (σ s) (X s ω))
    (z := fun _ ↦ v) (G := fun _ _ ↦ K * ‖v‖ₑ) h0 hB hBc
    (fun s hs ω ↦ (fderiv ℝ (b s) (X s ω)).lipschitzWith.weaken
      (norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_drift s hs)))
    (fun s hs ω ↦ (fderiv ℝ (σ s) (X s ω)).lipschitzWith.weaken
      (norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_diffusion s hs)))
    (fun Z hZ hZc ↦ (hc.predictableMemLp_fderiv T hX hXc hZ hZc).1)
    (fun Z hZ hZc ↦ (hc.predictableMemLp_fderiv T hX hXc hZ hZc).2) measurable_const
    (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦
      enorm_fderiv_apply_le_of_lipschitzWith (hK.lipschitz_drift s hs.2) _ _)
    (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦
      enorm_fderiv_apply_le_of_lipschitzWith (hK.lipschitz_diffusion s hs.2) _ _)
    (by
      simp only [lintegral_const, Measure.restrict_apply_univ, timeMeasure_Ioc, measure_univ]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two
        (by finiteness)) ENNReal.ofReal_ne_top) ENNReal.one_ne_top)
  exact ⟨Y, ⟨hY, hYc, hYd⟩, hY0⟩

/-- **Existence for the linearised equation on `[0, ∞)`.** Along a solution `X` there is, for each
vector `v`, a process `Y` with `Y 0 = v` on every path such that the pair `(X, Y)` solves the
equation with the linearised coefficients. -/
theorem IsDifferentiableCoeff.exists_solvesSDE_tangentCoeff (hc : IsDifferentiableCoeff b σ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {X : Ω → C(ℝ≥0, ι → ℝ)} (hX : SolvesSDE hB b σ X) (v : ι → ℝ) :
    ∃ Y : Ω → C(ℝ≥0, ι → ℝ), Measurable Y ∧ (∀ ω, Y ω 0 = v) ∧
      SolvesSDE hB (tangentCoeff b) (tangentCoeff σ) fun ω ↦ sumPath (X ω) (Y ω) := by
  classical
  have hsplit (W : ℝ≥0 → Ω → ι ⊕ ι → ℝ) :
      W = fun t ω ↦ Sum.elim (W t ω ∘ Sum.inl) (W t ω ∘ Sum.inr) := by
    funext t ω
    exact (Sum.elim_comp_inl_inr _).symm
  obtain ⟨W, hW, hW0⟩ := exists_solvesSDE_of_forall_nat (hB := hB) h0 hBc
    hc.isPathIntegrableCoeff_tangent (y := fun ω ↦ Sum.elim (X ω 0) v)
    (fun n ↦ by
      obtain ⟨Y, hY, hY0⟩ := hc.exists_isTangentProcess h0 hB hBc n (hX n).adapted
        (hX n).continuous v
      exact ⟨_, (hc.isSDESolution_tangentCoeff_iff hBc).2 ⟨hX n, hY, hY0⟩⟩)
    fun n W W' h h' ↦ by
      rw [hsplit W, hc.isSDESolution_tangentCoeff_iff hBc] at h
      rw [hsplit W', hc.isSDESolution_tangentCoeff_iff hBc] at h'
      obtain ⟨K, hK⟩ := hc.isLipschitzCoeff n
      have h1 := h.1.ae_forall_eq_of_lipschitzWith hBc hK.lipschitz_drift hK.lipschitz_diffusion
        h'.1 .rfl
      filter_upwards [h1, h.2.1.ae_forall_eq hc hBc h'.2.1 h1 (h.2.2.trans h'.2.2.symm)]
        with ω h2 h3 t ht
      rw [hsplit W, hsplit W']
      simp only [h2 t ht, h3 t ht]
  have hW1 (T : ℝ≥0) := (hc.isSDESolution_tangentCoeff_iff hBc (x := fun ω ↦ W ω 0 ∘ Sum.inl)
    (v := fun ω ↦ W ω 0 ∘ Sum.inr) (X := fun t ω ↦ W ω t ∘ Sum.inl)
    (Y := fun t ω ↦ W ω t ∘ Sum.inr)).1 (by simpa only [Sum.elim_comp_inl_inr] using hW T)
  let l (l : ι → ι ⊕ ι) : C(ι ⊕ ι → ℝ, ι → ℝ) :=
    ⟨fun z ↦ z ∘ l, continuous_pi fun i ↦ continuous_apply (l i)⟩
  have hWX : ∀ᵐ ω ∂μ, (l Sum.inl).comp (W ω) = X ω :=
    SolvesSDE.ae_eq_of_lipschitzWith (X := fun ω ↦ (l Sum.inl).comp (W ω)) hBc
      (fun T ↦ (hc.isLipschitzCoeff T).imp fun K hK t ht ↦
        ⟨hK.lipschitz_drift t ht, hK.lipschitz_diffusion t ht⟩) (fun T ↦ (hW1 T).1) hX
      (hW0.mono fun ω h ↦ by
        change W ω 0 ∘ Sum.inl = _
        rw [h, Sum.elim_comp_inl])
  let S : Set Ω := {ω | W ω 0 ∘ Sum.inr = v}
  have hS : MeasurableSet S := ((l Sum.inr).continuous.measurable.comp
    ((ContinuousMap.measurable_eval 0).comp hW.measurable)) (measurableSet_singleton v)
  let Y (ω : Ω) : C(ℝ≥0, ι → ℝ) := if ω ∈ S then (l Sum.inr).comp (W ω) else .const _ v
  have hY : Measurable Y := .ite hS
    ((ContinuousMap.continuous_postcomp _).measurable.comp hW.measurable) measurable_const
  refine ⟨Y, hY, fun ω ↦ ?_, hW.congr_ae hBc h0 hc.isPathIntegrableCoeff_tangent ?_ ?_⟩
  · by_cases hω : ω ∈ S
    · simp only [Y, ite_eq_left hω]
      exact hω
    · simp only [Y, ite_eq_right hω, ContinuousMap.const_apply]
  · refine ContinuousMap.measurable_iff_eval.2 fun t ↦ measurable_pi_iff.2
      (Sum.forall.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
    · exact (measurable_pi_apply i).comp ((ContinuousMap.measurable_eval t).comp hX.measurable)
    · exact (measurable_pi_apply i).comp ((ContinuousMap.measurable_eval t).comp hY)
  · filter_upwards [hWX, hW0] with ω h1 h2
    have hω : ω ∈ S := by
      change W ω 0 ∘ Sum.inr = v
      rw [h2, Sum.elim_comp_inr]
    ext t i
    rw [← h1]
    simp only [Y, ite_eq_left hω]
    cases i <;> rfl

/-! ### A linear equation with a small inhomogeneity -/

/-- **A linear equation with a small inhomogeneity.** Let `D a` solve a linear equation on `[0, T]`
from zero, for each `a`, with linear parts of norm at most `K` and with the inhomogeneities `g a`
and `c a`. If `g a / r a` and `c a / r a` are null in every `Lᵖ`, as functions of the outcome and of
the time, for numbers `r a`, then `sup_{t ≤ T} ‖D a t‖ / r a` is null in every `Lᵖ`. -/
theorem isLpNull_runningSup_of_linear {𝒜 : Type*} {l : Filter 𝒜}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {r : 𝒜 → ℝ≥0∞} {D g : 𝒜 → ℝ≥0 → Ω → ι → ℝ}
    {c : 𝒜 → ℝ≥0 → Ω → ι → J → ℝ} {A : 𝒜 → ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {C : 𝒜 → ℝ≥0 → Ω → (ι → ℝ) →L[ℝ] (ι → J → ℝ)} (hDa : ∀ a, StronglyAdapted ℱ (D a))
    (hDc : ∀ a ω, Continuous fun t ↦ D a t ω) (hD0 : ∀ a, D a 0 =ᵐ[μ] 0)
    (hD : ∀ a i, HasItoDifferential hB T (fun t ω ↦ D a t ω i)
      (fun s ω ↦ (A a s ω (D a s ω) + g a s ω) i) fun j s ω ↦ (C a s ω (D a s ω) + c a s ω) i j)
    (hA : ∀ a, ∀ s ≤ T, ∀ ω, ‖A a s ω‖ ≤ K) (hC : ∀ a, ∀ s ≤ T, ∀ ω, ‖C a s ω‖ ≤ K)
    (hg : IsLpNull (μ.prod (timeMeasureT T)) l fun a z ↦ ‖g a z.2 z.1‖ₑ / r a)
    (hc : IsLpNull (μ.prod (timeMeasureT T)) l fun a z ↦ ‖c a z.2 z.1‖ₑ / r a) :
    IsLpNull μ l fun a ω ↦ runningSup (fun s ↦ D a s ω) T / r a := by
  have hS (a : 𝒜) : Measurable fun ω ↦ runningSup (fun s ↦ D a s ω) T :=
    measurable_runningSup (fun s ↦ (hDa a s).mono (ℱ.le s)) (hDc a) measurable_const measurable_id
  have hG := hg.add hc
  refine .of_two_le (fun a ↦ (hS a).aemeasurable.div_const _) fun p hp ↦ ?_
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have h1 := ENNReal.Tendsto.const_mul (a := (lpConst ι J T K p : ℝ≥0∞)) (hG.tendsto p hp0)
    (.inr (by finiteness))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun a ↦ ?_
  have h2 := lintegral_runningSup_rpow_le_of_linear (G := fun s ω ↦ ‖g a s ω‖ₑ + ‖c a s ω‖ₑ) hBc hp
    (hDa a) (hDc a) (hD a) (hA a) (hC a) (ae_of_all _ fun _ _ _ ↦ le_self_add)
    (ae_of_all _ fun _ _ _ ↦ le_add_self)
  have h3 : ∫⁻ ω, ‖D a 0 ω‖ₑ ^ p ∂μ = 0 := by
    rw [lintegral_congr_ae (g := fun _ ↦ 0) ((hD0 a).mono fun ω h ↦ by simp [h, hp0]),
      lintegral_zero]
  rw [h3, zero_add] at h2
  simp only [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_mul_const _ ((hS a).pow_const p)]
  refine (mul_le_mul_left h2 _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [lintegral_prod _ (by simpa only [div_eq_mul_inv] using (hG.aemeasurable a).pow_const p)]
  refine (lintegral_mul_const_le _ _).trans (lintegral_mono fun ω ↦
    (lintegral_mul_const_le _ _).trans_eq (lintegral_congr fun s ↦ ?_))
  dsimp only
  rw [← add_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]

/-! ### The flow and the linearised flow -/

variable {X X' : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)} {Y Y' : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))}

/-- **A flow of solutions**: `X x` solves the equation on `[0, ∞)` and starts at `x` on every path,
and `x ↦ X x ω` is continuous for every `ω`, for the uniform convergence of paths on bounded
intervals. The name refers to the dependence on the start only. -/
structure IsSDEFlow (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (X : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)) : Prop where
  solves : ∀ x, SolvesSDE hB b σ (X x)
  start : ∀ x ω, X x ω 0 = x
  continuous : ∀ ω, Continuous fun x ↦ X x ω

/-- **The linearised flow** along a field `X` of random paths: `Y x ω t` is a linear map, the
identity at time zero, and for every vector `v` the process `Y x v` solves the equation linearised
along `X x` on every `[0, T]`. -/
structure IsTangentFlow (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (X : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ))
    (Y : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))) : Prop where
  start : ∀ x ω, Y x ω 0 = .id ℝ (ι → ℝ)
  isTangentProcess : ∀ x v T, IsTangentProcess hB b σ T (fun t ω ↦ X x ω t) fun t ω ↦ Y x ω t v

/-- The moments of the linearised flow: of every order `p ≥ 2`, uniformly in the point. -/
theorem IsTangentFlow.lintegral_runningSup_apply_rpow_le (hY : IsTangentFlow hB b σ X Y)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hK : LipschitzCoeff b σ T K) (hp : 2 ≤ p)
    (x v : ι → ℝ) :
    ∫⁻ ω, runningSup (fun t ↦ Y x ω t v) T ^ p ∂μ ≤ lpConst ι J T K p * ‖v‖ₑ ^ p := by
  have h1 := (hY.isTangentProcess x v T).lintegral_runningSup_rpow_le hBc hp hK.lipschitz_drift
    hK.lipschitz_diffusion
  simpa only [hY.start, ContinuousLinearMap.id_apply, lintegral_const, measure_univ, mul_one]
    using h1

omit [Fintype ι] in
/-- A random path that agrees almost surely with a solution of the linearised equation is a
solution, along any process that agrees almost surely with the first one, if the filtration contains
the null sets at time zero. -/
theorem IsTangentProcess.congr_ae [Finite ι] (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {X X' Y Y' : ℝ≥0 → Ω → ι → ℝ} (h : IsTangentProcess hB b σ T X Y)
    (hX : ∀ᵐ ω ∂μ, ∀ t, X t ω = X' t ω) (hY' : ∀ t, Measurable (Y' t))
    (hYc : ∀ ω, Continuous fun t ↦ Y' t ω) (hY : ∀ᵐ ω ∂μ, ∀ t, Y t ω = Y' t ω) :
    IsTangentProcess hB b σ T X' Y' := by
  refine ⟨stronglyAdapted_of_ae_eq h0 h.adapted hY' fun t ↦ hY.mono fun ω hω ↦ (hω t).symm, hYc,
    fun i ↦ (h.differential i).congr (hY.mono fun ω hω t _ ↦ by simp only [hω t]) ?_ fun j ↦ ?_⟩ <;>
  · filter_upwards [hX, hY] with ω h1 h2
    exact ae_of_all _ fun s ↦ by simp only [h1 s, h2 s]

omit [Fintype ι] in
/-- The random path `Y x` of a linearised flow is measurable. -/
theorem IsTangentFlow.measurable [Finite ι] (hY : IsTangentFlow hB b σ X Y) (x : ι → ℝ) :
    Measurable (Y x) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : Y x = fun ω ↦ columnPath fun i ↦
      ⟨fun t ↦ Y x ω t (Pi.single i 1), (Y x ω).continuous.clm_apply continuous_const⟩ :=
    funext fun ω ↦ (columnPath_apply_single _).symm
  rw [h1]
  refine continuous_columnPath.measurable.comp (measurable_pi_iff.2 fun i ↦
    ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_)
  exact (((hY.isTangentProcess x (Pi.single i 1) t).adapted t).mono (ℱ.le t)).measurable

omit [Fintype ι] in
/-- A field of random paths of linear maps that agrees almost surely at each point with a linearised
flow is one, if it starts at the identity and if the filtration contains the null sets at time
zero. -/
theorem IsTangentFlow.congr_ae [Finite ι] (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, ∀ᵐ ω ∂μ, X x ω = X' x ω) (hY'm : ∀ x, Measurable (Y' x))
    (hYY' : ∀ x, ∀ᵐ ω ∂μ, Y x ω = Y' x ω) (hY'0 : ∀ x ω, Y' x ω 0 = .id ℝ (ι → ℝ)) :
    IsTangentFlow hB b σ X' Y' := by
  have := Fintype.ofFinite ι
  exact ⟨hY'0, fun x v T ↦ (hY.isTangentProcess x v T).congr_ae h0
    ((hX x).mono fun ω hω t ↦ by rw [hω])
    (fun t ↦ (ContinuousLinearMap.measurable_apply v).comp
      ((ContinuousMap.measurable_eval t).comp (hY'm x)))
    (fun ω ↦ (Y' x ω).continuous.clm_apply continuous_const)
    ((hYY' x).mono fun ω hω t ↦ by rw [hω])⟩

/-- **The linearised flow exists** along every field `X x` of solutions, for Lipschitz coefficients
that are differentiable in the state, if the filtration contains the null sets at time zero.
Continuity in the point needs more, see
`IsHolderDifferentiableCoeff.exists_continuous_isTangentFlow`. -/
theorem IsDifferentiableCoeff.exists_isTangentFlow (hc : IsDifferentiableCoeff b σ)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) : ∃ Y, IsTangentFlow hB b σ X Y := by
  classical
  choose W hWm hW0 hW using fun x (i : ι) ↦
    hc.exists_solvesSDE_tangentCoeff h0 hBc (hX x) (Pi.single i 1)
  refine ⟨fun x ω ↦ columnPath fun i ↦ W x i ω, fun x ω ↦ ?_, fun x v T ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [columnPath_apply, hW0, ContinuousLinearMap.id_apply]
    exact (pi_eq_sum_univ' v).symm
  · simp only [columnPath_apply]
    exact .sum_smul hBc (fun i ↦ ((hc.isSDESolution_tangentCoeff_iff hBc
      (x := fun ω ↦ X x ω 0) (v := fun ω ↦ W x i ω 0) (X := fun t ω ↦ X x ω t)
      (Y := fun t ω ↦ W x i ω t)).1 (hW x i T)).2.1) v

/-- **The moments of the linearised flow**: for the operator norm, of every order `p > 0`, and
bounded uniformly in the point. -/
theorem IsTangentFlow.exists_lintegral_runningSup_rpow_le (hY : IsTangentFlow hB b σ X Y)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : IsLipschitzCoeff b σ) (hp : 0 < p) (T : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ x, ∫⁻ ω, runningSup (fun t ↦ Y x ω t) T ^ p ∂μ ≤ M := by
  classical
  obtain ⟨K, hK⟩ := hc T
  set q : ℝ := max 2 p
  have hq : 1 ≤ q := one_le_two.trans (le_max_left _ _)
  let M : ℝ≥0∞ := 1 + (Fintype.card ι : ℝ≥0∞) ^ (q - 1)
    * ∑ i : ι, lpConst ι J T K q * ‖(Pi.single i 1 : ι → ℝ)‖ₑ ^ q
  have hM : M ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq) (ENNReal.natCast_ne_top _))
    (ENNReal.sum_ne_top.2 fun i _ ↦ by finiteness)⟩
  refine ⟨M.toNNReal, fun x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM]
  have h1 (ω : Ω) : runningSup (fun t ↦ Y x ω t) T
      ≤ ∑ i, runningSup (fun t ↦ Y x ω t (Pi.single i 1)) T := by
    refine runningSup_le fun t ht ↦ (enorm_le_sum_enorm_apply_single _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      enorm_le_runningSup (fun t ↦ Y x ω t (Pi.single i 1)) ht
  refine (lintegral_rpow_le_one_add μ _ hp.le (le_max_right 2 p)).trans ?_
  refine add_le_add_right ?_ _
  have hm (i : ι) : Measurable fun ω ↦ runningSup (fun t ↦ Y x ω t (Pi.single i 1)) T ^ q :=
    (measurable_runningSup (X := fun t ω ↦ Y x ω t (Pi.single i 1))
      (fun s ↦ ((hY.isTangentProcess x _ 0).adapted s).mono (ℱ.le s))
      (hY.isTangentProcess x _ 0).continuous measurable_const measurable_id).pow_const q
  calc ∫⁻ ω, runningSup (fun t ↦ Y x ω t) T ^ q ∂μ
      ≤ ∫⁻ ω, (Fintype.card ι : ℝ≥0∞) ^ (q - 1)
          * ∑ i, runningSup (fun t ↦ Y x ω t (Pi.single i 1)) T ^ q ∂μ :=
        lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (h1 ω) (by linarith)).trans
          (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hq)
    _ = (Fintype.card ι : ℝ≥0∞) ^ (q - 1)
          * ∑ i, ∫⁻ ω, runningSup (fun t ↦ Y x ω t (Pi.single i 1)) T ^ q ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hm i),
          lintegral_finsetSum _ fun i _ ↦ hm i]
    _ ≤ _ := by
        gcongr with i
        exact hY.lintegral_runningSup_apply_rpow_le hBc hK (le_max_left 2 p) x _

/-! ### Differentiability in every `Lᵖ` -/

section EveryLp

variable {L : ℝ≥0} {η : Measure ℝ≥0}

/-- The increments in the start of the solutions `X x` from the points `x`: they are null in every
`Lᵖ`, uniformly on `[0, T]`, and their ratios to the increment of the start are bounded in every
`Lᵖ`. -/
theorem isLpNull_and_isLpBounded_div_of_solvesSDE (hX : ∀ x, SolvesSDE hB b σ (X x))
    (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : IsLipschitzCoeff b σ) (T : ℝ≥0) (x : ι → ℝ) :
    IsLpNull μ (𝓝 0) (fun h ω ↦ runningSup (fun t ↦ X (x + h) ω t - X x ω t) T) ∧
      IsLpBounded μ (𝓝 0) fun h ω ↦ runningSup (fun t ↦ X (x + h) ω t - X x ω t) T / ‖h‖ₑ := by
  obtain ⟨K, hK⟩ := hc T
  refine isLpNull_and_isLpBounded_div_of_le (fun h ↦ (measurable_runningSup
    (X := fun t ω ↦ X (x + h) ω t - X x ω t)
    (fun s ↦ (((hX _ 0).adapted s).sub ((hX _ 0).adapted s)).mono (ℱ.le s))
    (fun ω ↦ (X _ ω).continuous.sub (X _ ω).continuous) measurable_const
      measurable_id).aemeasurable) fun p hp ↦ ⟨lpConst ι J T K p, fun h ↦ ?_⟩
  simpa using (hX (x + h)).lintegral_runningSup_sub_rpow_le (hX x) hBc hK hp (hX0 _) (hX0 _)

/-- The solutions `X x` from the points `x` as functions of the outcome and of the time, for a
finite measure `η` on `[0, T]`: as `h` tends to zero, `X (x + h)` tends to `X x` in every `Lᵖ`, and
the ratio of the difference to `h` is bounded in every `Lᵖ`. -/
theorem tendstoInEveryLp_and_isLpBounded_div_of_solvesSDE (hX : ∀ x, SolvesSDE hB b σ (X x))
    (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : IsLipschitzCoeff b σ) [IsFiniteMeasure η] (hη : ∀ᵐ s ∂η, s ≤ T) (x : ι → ℝ) :
    TendstoInEveryLp (μ.prod η) (fun h z ↦ X (x + h) z.1 z.2) (𝓝 0) (fun z ↦ X x z.1 z.2) ∧
      IsLpBounded (μ.prod η) (𝓝 0) fun h z ↦ ‖X (x + h) z.1 z.2 - X x z.1 z.2‖ₑ / ‖h‖ₑ := by
  have hXm (x : ι → ℝ) (s : ℝ≥0) : StronglyMeasurable fun ω ↦ X x ω s :=
    ((hX x 0).adapted s).mono (ℱ.le s)
  obtain ⟨h1, h2⟩ := isLpNull_and_isLpBounded_div_of_solvesSDE hX hX0 hBc hc T x
  refine ⟨.of_runningSup (D := fun h s ω ↦ X (x + h) ω s) (D₀ := fun s ω ↦ X x ω s) h1
    (fun h ↦ hXm (x + h)) (fun h ω ↦ (X (x + h) ω).continuous) (hXm x)
    (fun ω ↦ (X x ω).continuous) (fun p hp ↦ ?_) hη,
    .of_runningSup (D := fun h s ω ↦ X (x + h) ω s - X x ω s) h2
      (fun h s ↦ (hXm (x + h) s).sub (hXm x s))
      (fun h ω ↦ (X (x + h) ω).continuous.sub (X x ω).continuous) hη⟩
  obtain ⟨M, hM⟩ := hc.exists_forall_lintegral_runningSup_rpow_le hB hBc hp T ‖x‖₊
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hM x le_rfl _ (hX x) (hX0 x))

/-- **The error of the first order.** Let `X x` be solutions from the points `x`, for Lipschitz
coefficients that are differentiable in the state, and let `Y` be the linearised flow along them.
Then the ratio of `sup_{t ≤ T} ‖X (x + h) t - X x t - Y x t h‖` to `‖h‖` is null in every `Lᵖ`. The
derivatives of the coefficients need not be continuous, and `X x` need not depend continuously on
`x` for a fixed outcome. -/
theorem IsTangentFlow.isLpNull_runningSup_sub_sub (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0)
    (x : ι → ℝ) : IsLpNull μ (𝓝 0) fun h ω ↦
      runningSup (fun t ↦ X (x + h) ω t - X x ω t - Y x ω t h) T / ‖h‖ₑ := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  have hT : ∀ᵐ s ∂timeMeasureT T, s ≤ T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
  have hT' : ∀ᵐ z ∂μ.prod (timeMeasureT T), z.2 ≤ T := Measure.quasiMeasurePreserving_snd.ae hT
  obtain ⟨hXt, hXb⟩ := tendstoInEveryLp_and_isLpBounded_div_of_solvesSDE hX hX0 hBc
    hc.isLipschitzCoeff hT x
  have hv (h : ι → ℝ) := (hXt.aestronglyMeasurable h).sub hXt.aestronglyMeasurable_limit
  have h0 : IsLpNull (μ.prod (timeMeasureT T)) (𝓝 0) fun h z ↦
      ‖X (x + h) z.1 z.2 - X x z.1 z.2 - (X (x + h) z.1 z.2 - X x z.1 z.2)‖ₑ / ‖h‖ₑ := by
    simpa using isLpNull_zero
  refine isLpNull_runningSup_of_linear (hB := hB) (K := K) hBc
    (D := fun h s ω ↦ X (x + h) ω s - X x ω s - Y x ω s h)
    (A := fun h s ω ↦ fderiv ℝ (b s) (X x ω s)) (C := fun h s ω ↦ fderiv ℝ (σ s) (X x ω s))
    (g := fun h s ω ↦ b s (X (x + h) ω s) - b s (X x ω s)
      - fderiv ℝ (b s) (X x ω s) (X (x + h) ω s - X x ω s))
    (c := fun h s ω ↦ σ s (X (x + h) ω s) - σ s (X x ω s)
      - fderiv ℝ (σ s) (X x ω s) (X (x + h) ω s - X x ω s))
    (fun h ↦ ((hX (x + h) T).adapted.sub (hX x T).adapted).sub (hY.isTangentProcess x h T).adapted)
    (fun h ω ↦ ((X (x + h) ω).continuous.sub (X x ω).continuous).sub
      ((hY.isTangentProcess x h T).continuous ω)) (fun h ↦ ?_) (fun h i ↦ ?_)
    (fun _ s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_drift s hs))
    (fun _ s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_diffusion s hs))
    (.sub_sub_fderiv (K := K) (φ := fun z : Ω × ℝ≥0 ↦ b z.2)
      (hc.measurable_drift.comp (measurable_snd.prodMap measurable_id))
      (measurable_fderiv_uncurry (hc.measurable_drift.comp (measurable_snd.prodMap measurable_id))
        fun z : Ω × ℝ≥0 ↦ hc.differentiable_drift z.2)
      (ae_of_all _ fun z ↦ hc.differentiable_drift z.2 _)
      (hT'.mono fun z hz ↦ hK.lipschitz_drift z.2 hz) hXt hXb
      hv h0)
    (.sub_sub_fderiv (K := K) (φ := fun z : Ω × ℝ≥0 ↦ σ z.2)
      (hc.measurable_diffusion.comp (measurable_snd.prodMap measurable_id))
      (measurable_fderiv_uncurry
        (hc.measurable_diffusion.comp (measurable_snd.prodMap measurable_id))
        fun z : Ω × ℝ≥0 ↦ hc.differentiable_diffusion z.2)
      (ae_of_all _ fun z ↦ hc.differentiable_diffusion z.2 _)
      (hT'.mono fun z hz ↦ hK.lipschitz_diffusion z.2 hz) hXt hXb hv h0)
  · filter_upwards [hX0 (x + h), hX0 x] with ω h1 h2
    simp [h1, h2, hY.start]
  · refine ((((hX (x + h) T).hasItoDifferential hBc hK.measurable_drift i).sub
      ((hX x T).hasItoDifferential hBc hK.measurable_drift i) hBc).sub
        ((hY.isTangentProcess x h T).differential i) hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
        (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
        fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_ <;>
    · simp only [map_sub, Pi.add_apply, Pi.sub_apply]
      ring

/-- **The solution is differentiable in the start in every `Lᵖ`**, `p > 0`, uniformly on bounded
intervals, and its derivative is the linearised flow. The coefficients are Lipschitz and
differentiable in the state; their derivatives need not be continuous. The solutions `X x` start at
`x` almost surely, and nothing is assumed on `x ↦ X x ω`. -/
theorem IsTangentFlow.hasLpFDerivAt (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p)
    (T : ℝ≥0) (x : ι → ℝ) : HasLpFDerivAt μ p T X (Y x) x := by
  refine (forall_hasLpFDerivAt_iff fun h ↦ (measurable_runningSup
    (X := fun t ω ↦ X (x + h) ω t - X x ω t - Y x ω t h) (fun s ↦ ?_) (fun ω ↦ ?_) measurable_const
      measurable_id).aemeasurable).2 (hY.isLpNull_runningSup_sub_sub hX hX0 hc hBc T x) p hp
  · exact ((((hX _ 0).adapted s).sub ((hX _ 0).adapted s)).sub
      ((hY.isTangentProcess x h 0).adapted s)).mono (ℱ.le s)
  · exact ((X _ ω).continuous.sub (X _ ω).continuous).sub
      ((hY.isTangentProcess x h 0).continuous ω)

/-- **What Taylor's formula needs along the solutions.** Let `X x` be solutions from the points `x`
and let `Y` be the linearised flow along them. As functions of the outcome and of the time, for a
finite measure `η` on `[0, T]`, as `h` tends to zero and in every `Lᵖ`: the ratio of
`X (x + h) - X x - Y x h` to `h` tends to zero, and the ratio of `Y x h` to `h` is bounded. -/
theorem IsTangentFlow.isLpNull_and_isLpBounded_div (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    [IsFiniteMeasure η] (hη : ∀ᵐ s ∂η, s ≤ T) (x : ι → ℝ) :
    IsLpNull (μ.prod η) (𝓝 0)
      (fun h z ↦ ‖X (x + h) z.1 z.2 - X x z.1 z.2 - Y x z.1 z.2 h‖ₑ / ‖h‖ₑ) ∧
    IsLpBounded (μ.prod η) (𝓝 0) fun h z ↦ ‖Y x z.1 z.2 h‖ₑ / ‖h‖ₑ := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  have hYm (v : ι → ℝ) (s : ℝ≥0) : StronglyMeasurable fun ω ↦ Y x ω s v :=
    ((hY.isTangentProcess x v 0).adapted s).mono (ℱ.le s)
  have hYc (v : ι → ℝ) (ω : Ω) : Continuous fun s ↦ Y x ω s v :=
    (hY.isTangentProcess x v 0).continuous ω
  constructor
  · exact .of_runningSup (D := fun h s ω ↦ X (x + h) ω s - X x ω s - Y x ω s h)
      (hY.isLpNull_runningSup_sub_sub hX hX0 hc hBc T x)
      (fun h s ↦ ((((hX _ 0).adapted s).sub ((hX _ 0).adapted s)).mono (ℱ.le s)).sub (hYm h s))
      (fun h ω ↦ ((X _ ω).continuous.sub (X _ ω).continuous).sub (hYc h ω)) hη
  · exact .of_runningSup (D := fun h s ω ↦ Y x ω s h) (isLpNull_and_isLpBounded_div_of_le
      (fun h ↦ (measurable_runningSup (hYm h) (hYc h) measurable_const measurable_id).aemeasurable)
      fun p hp ↦ ⟨lpConst ι J T K p, fun h ↦
        hY.lintegral_runningSup_apply_rpow_le hBc hK hp x h⟩).2 hYm hYc hη

/-- **The mean of a function of the solution is differentiable in the start**, and the derivative
can be taken path by path: with the linearised flow `Y`, the derivative of `x ↦ E g(X x T)` is
`E g'(X x T) ∘ Y x T`, a linear map of the direction. The function `g` is Lipschitz, and
differentiable at `X x T` almost surely: it may fail to be differentiable on a set that `X x T`
does not charge, as the payoff of a call does at its strike. The coefficients are Lipschitz and
differentiable in the state. For the price of a payoff this is the pathwise delta, the gradient in
the prices of several assets. -/
theorem IsTangentFlow.hasFDerivAt_integral_comp {g : (ι → ℝ) → ℝ} (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hgL : LipschitzWith L g) (T : ℝ≥0) (x : ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, DifferentiableAt ℝ g (X x ω T)) :
    Integrable (fun ω ↦ (fderiv ℝ g (X x ω T)).comp (Y x ω T)) μ ∧
      HasFDerivAt (fun y ↦ ∫ ω, g (X y ω T) ∂μ) (∫ ω, (fderiv ℝ g (X x ω T)).comp (Y x ω T) ∂μ)
        x := by
  have hT : ∀ᵐ s ∂Measure.dirac T, s ≤ T := by rw [ae_dirac_eq]; exact le_rfl
  have hm : AEMeasurable (fun ω ↦ (ω, T)) μ := by fun_prop
  have h1 (x : ι → ℝ) := tendstoInEveryLp_and_isLpBounded_div_of_solvesSDE hX hX0 hBc
    hc.isLipschitzCoeff hT x
  have h2 := hY.isLpNull_and_isLpBounded_div hX hX0 hc hBc hT x
  have hYT : Measurable fun ω ↦ Y x ω T := (ContinuousMap.measurable_eval T).comp (hY.measurable x)
  have hYv (v : ι → ℝ) : AEStronglyMeasurable (fun z : Ω × ℝ≥0 ↦ Y x z.1 z.2 v)
      (μ.prod (Measure.dirac T)) :=
    ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (hY.isTangentProcess x v 0).continuous fun s ↦ ((hY.isTangentProcess x v 0).adapted s).mono
        (ℱ.le s)).comp_measurable measurable_swap).aestronglyMeasurable
  have hD : Integrable (fun ω ↦ (fderiv ℝ g (X x ω T)).comp (Y x ω T)) μ := by
    obtain ⟨M, hM⟩ := hY.exists_lintegral_runningSup_rpow_le hBc hc.isLipschitzCoeff one_pos T
    have hYi : Integrable (fun ω ↦ Y x ω T) μ := by
      refine ⟨hYT.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2
        (lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) ((hM x).trans_lt ENNReal.coe_lt_top))⟩
      rw [ENNReal.rpow_one]
      exact enorm_le_runningSup (fun t ↦ Y x ω t) le_rfl
    refine Integrable.mono' (hYi.norm.const_mul L)
      ((ContinuousLinearMap.compL ℝ _ _ _).aestronglyMeasurable_comp₂
        ((measurable_fderiv ℝ g).comp ((ContinuousMap.measurable_eval T).comp
          (hX x).measurable)).aestronglyMeasurable hYT.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hgL) (norm_nonneg _)))
  have hgT : ∀ᵐ z ∂μ.map (fun ω ↦ (ω, T)), DifferentiableAt ℝ g (X x z.1 z.2) :=
    (measurableEmbedding_prod_mk_right T).ae_map_iff.2 hg
  simp only [Measure.prod_dirac] at h1 h2 hYv
  refine ⟨hD, IsLpNull.hasFDerivAt_integral
    (fun y ↦ (((h1 y).1.comp_map hm).comp_lipschitzWith hgL).integrable_limit) hD ?_⟩
  exact (IsLpNull.sub_sub_fderiv (φ := fun _ ↦ g) (hgL.continuous.measurable.comp measurable_snd)
    ((measurable_fderiv ℝ g).comp measurable_snd)
    hgT
    (ae_of_all _ fun _ ↦ hgL) (h1 x).1 (h1 x).2 hYv h2.1).comp hm

/-- **The derivative of the mean in one direction** `v`: it is `E g'(X x T) (Y x T v)`. -/
theorem IsTangentFlow.hasLineDerivAt_integral_comp {g : (ι → ℝ) → ℝ}
    (hY : IsTangentFlow hB b σ X Y) (hX : ∀ x, SolvesSDE hB b σ (X x))
    (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x) (hc : IsDifferentiableCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hgL : LipschitzWith L g) (T : ℝ≥0) (x v : ι → ℝ)
    (hg : ∀ᵐ ω ∂μ, DifferentiableAt ℝ g (X x ω T)) : HasLineDerivAt ℝ (fun y ↦ ∫ ω, g (X y ω T) ∂μ)
      (∫ ω, fderiv ℝ g (X x ω T) (Y x ω T v) ∂μ) x v := by
  obtain ⟨hD, h⟩ := hY.hasFDerivAt_integral_comp hX hX0 hc hBc hgL T x hg
  simpa only [ContinuousLinearMap.integral_apply hD, ContinuousLinearMap.comp_apply] using
    h.hasLineDerivAt v

end EveryLp

/-! ### Hölder continuous derivatives -/

/-- Lipschitz coefficients that are differentiable in the state with **Hölder continuous
derivatives**: on each `[0, T]` there are a constant and an exponent `α > 0` for the derivatives of
both coefficients. Coefficients with bounded derivatives of the first two orders are of this kind,
with `α = 1`. The Hölder condition is global in the state, uniformly on `[0, T]`. A derivative that
is Hölder only on compacts, such as `sin (x²)`, is not covered. -/
structure IsHolderDifferentiableCoeff (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) : Prop extends IsDifferentiableCoeff b σ where
  holder : ∀ T, ∃ L α : ℝ≥0, 0 < α ∧ ∀ t ≤ T,
    HolderWith L α (fderiv ℝ (b t)) ∧ HolderWith L α (fderiv ℝ (σ t))

/-- **The derivative of a flow is Hölder continuous in the point, in `Lᵖ`.** If the derivatives of
the coefficients are Hölder continuous with the exponent `α`, then
`E sup_{t ≤ T} ‖Y x t v - Y y t v‖^p ≤ M ‖x - y‖^{α p}`, for `p ≥ 2` with `α p ≥ 1`. -/
theorem IsTangentFlow.exists_lintegral_runningSup_sub_apply_rpow_le (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hK : LipschitzCoeff b σ T K) {L α : ℝ≥0}
    (hL : ∀ t ≤ T, HolderWith L α (fderiv ℝ (b t)) ∧ HolderWith L α (fderiv ℝ (σ t)))
    (hp : 2 ≤ p) (hαp : 1 ≤ α * p) (v : ι → ℝ) :
    ∃ M : ℝ≥0, ∀ x y, ∫⁻ ω, runningSup (fun t ↦ Y x ω t v - Y y ω t v) T ^ p ∂μ
      ≤ M * ‖x - y‖ₑ ^ (α * p) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  let M : ℝ≥0∞ := lpConst ι J T K p * (T * (L : ℝ≥0∞) ^ p
    * ((lpConst ι J T K (2 * (α * p)) : ℝ≥0∞) ^ (2⁻¹ : ℝ)
      * (lpConst ι J T K (2 * p) * ‖v‖ₑ ^ (2 * p)) ^ (2⁻¹ : ℝ)))
  have hM : M ≠ ∞ := by finiteness
  refine ⟨M.toNNReal, fun x y ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM]
  have hm (Z : ℝ≥0 → Ω → ι → ℝ) (hZ : StronglyAdapted ℱ Z)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω) : Measurable fun ω ↦ runningSup (fun t ↦ Z t ω) T :=
    measurable_runningSup (fun s ↦ (hZ s).mono (ℱ.le s)) hZc measurable_const measurable_id
  let S (ω : Ω) : ℝ≥0∞ := runningSup (fun t ↦ X x ω t - X y ω t) T
  let R (ω : Ω) : ℝ≥0∞ := runningSup (fun t ↦ Y y ω t v) T
  have hS : Measurable S := hm (fun t ω ↦ X x ω t - X y ω t)
    (fun s ↦ ((hX x 0).adapted s).sub ((hX y 0).adapted s))
    fun ω ↦ (X x ω).continuous.sub (X y ω).continuous
  have hR : Measurable R := hm (fun t ω ↦ Y y ω t v) (hY.isTangentProcess y v 0).adapted
    (hY.isTangentProcess y v 0).continuous
  have h1 := (hY.isTangentProcess x v T).lintegral_runningSup_sub_rpow_le hBc hp hK.lipschitz_drift
    hK.lipschitz_diffusion (hY.isTangentProcess y v T)
    (G := fun _ ω ↦ L * (S ω ^ (α : ℝ) * R ω))
    (ae_of_all _ fun ω s hs ↦ ?_) (ae_of_all _ fun ω s hs ↦ ?_)
  · simp only [hY.start, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, lintegral_const,
      zero_mul, zero_add, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.ofReal_coe_nnreal] at h1
    refine h1.trans ?_
    have h2 := lintegral_mul_rpow_le (ν := μ) (hS.pow_const (α : ℝ)).aemeasurable hR.aemeasurable
      hp0.le
    have h3 := (hX x).lintegral_runningSup_sub_rpow_le (hX y) hBc hK (p := 2 * (α * p))
      (by linarith) (hX0 x) (hX0 y)
    have h4 := hY.lintegral_runningSup_apply_rpow_le hBc hK (p := 2 * p) (by linarith) y v
    simp only [← ENNReal.rpow_mul] at h2
    rw [show (α : ℝ) * (2 * p) = 2 * (α * p) by ring] at h2
    have h5 : ∫⁻ ω, (L * (S ω ^ (α : ℝ) * R ω)) ^ p * T ∂μ
        = T * (L : ℝ≥0∞) ^ p * ∫⁻ ω, (S ω ^ (α : ℝ) * R ω) ^ p ∂μ := by
      have h6 : Measurable fun ω ↦ (S ω ^ (α : ℝ) * R ω) ^ p :=
        ((hS.pow_const _).mul hR).pow_const p
      rw [← lintegral_const_mul _ h6]
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      ring
    have h6 : (lpConst ι J T K (2 * (α * p)) * ‖x - y‖ₑ ^ (2 * (α * p))) ^ (2⁻¹ : ℝ)
        = (lpConst ι J T K (2 * (α * p)) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖x - y‖ₑ ^ (α * p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      congr 2
      ring
    rw [h5]
    calc _ ≤ lpConst ι J T K p * (T * (L : ℝ≥0∞) ^ p
          * ((lpConst ι J T K (2 * (α * p)) * ‖x - y‖ₑ ^ (2 * (α * p))) ^ (2⁻¹ : ℝ)
            * (lpConst ι J T K (2 * p) * ‖v‖ₑ ^ (2 * p)) ^ (2⁻¹ : ℝ))) := by
          refine mul_le_mul_right (mul_le_mul_right (h2.trans (mul_le_mul' ?_ ?_)) _) _
          · exact ENNReal.rpow_le_rpow h3 (by norm_num)
          · exact ENNReal.rpow_le_rpow h4 (by norm_num)
      _ = _ := by rw [h6]; simp only [M]; ring
  · exact enorm_sub_apply_le_of_holderWith (hL s hs).1
      (enorm_le_runningSup (fun t ↦ X x ω t - X y ω t) hs)
      (enorm_le_runningSup (fun t ↦ Y y ω t v) hs)
  · exact enorm_sub_apply_le_of_holderWith (hL s hs).2
      (enorm_le_runningSup (fun t ↦ X x ω t - X y ω t) hs)
      (enorm_le_runningSup (fun t ↦ Y y ω t v) hs)

/-- **The linearised flow, continuous in the point.** If the derivatives of the coefficients are
Hölder continuous, there is a linearised flow `Y` along each flow of solutions such that
`x ↦ Y x ω` is continuous for every `ω`. -/
theorem IsHolderDifferentiableCoeff.exists_continuous_isTangentFlow
    (hc : IsHolderDifferentiableCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : ∀ x, SolvesSDE hB b σ (X x))
    (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x) :
    ∃ Y, IsTangentFlow hB b σ X Y ∧ ∀ ω, Continuous fun x ↦ Y x ω := by
  classical
  obtain ⟨W, hW⟩ := hc.toIsDifferentiableCoeff.exists_isTangentFlow h0 hBc hX
  let e (A : C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))) (i : ι) : C(ℝ≥0, ι → ℝ) :=
    ⟨fun t ↦ A t (Pi.single i 1), A.continuous.clm_apply continuous_const⟩
  have hem (i : ι) (x : ι → ℝ) : Measurable fun ω ↦ e (W x ω) i :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦
      (((hW.isTangentProcess x (Pi.single i 1) t).adapted t).mono (ℱ.le t)).measurable
  have h1 (i : ι) := exists_continuous_modification_of_lintegral_runningSup_rpow_le (μ := μ)
    (X := fun x ω ↦ e (W x ω) i) (hem i) fun N ↦ by
      obtain ⟨K, hK⟩ := hc.isLipschitzCoeff N
      obtain ⟨L, α, hα, hL⟩ := hc.holder N
      set p : ℝ := max 2 ((Fintype.card ι + 1) / α)
      have hαp : (Fintype.card ι : ℝ) + 1 ≤ α * p := by
        rw [mul_comm]
        exact (div_le_iff₀ (NNReal.coe_pos.2 hα)).1 (le_max_right _ _)
      obtain ⟨M, hM⟩ := hW.exists_lintegral_runningSup_sub_apply_rpow_le hX hX0 hBc hK hL
        (le_max_left 2 _ : 2 ≤ p) (le_trans (by simp) hαp) (Pi.single i 1)
      refine ⟨p, α * p, M, zero_lt_two.trans_le (le_max_left _ _), ?_, hM⟩
      rw [Module.finrank_fintype_fun_eq_card]
      exact (lt_add_one _).trans_le hαp
  choose Z hZm hZW hZc using h1
  have hZ0 : ∀ᵐ ω ∂μ, ∀ n i, Z i (TopologicalSpace.denseSeq (ι → ℝ) n) ω 0 = Pi.single i 1 :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun i ↦ (hZW i _).mono fun ω hω ↦ by
      rw [hω]
      simp [e, hW.start]
  obtain ⟨S, hS, hSc, hSZ⟩ := exists_nullsAlg_of_ae hZ0
  have hSm : MeasurableSet S := nullsAlg_le _ hS
  refine ⟨fun x ω ↦ if ω ∈ S then columnPath fun i ↦ Z i x ω else .const _ (.id ℝ (ι → ℝ)),
    hW.congr_ae h0 (fun x ↦ ae_of_all _ fun _ ↦ rfl) (fun x ↦ .ite hSm
      (continuous_columnPath.measurable.comp (measurable_pi_iff.2 fun i ↦ hZm i x))
      measurable_const) (fun x ↦ ?_) fun x ω ↦ ?_, fun ω ↦ ?_⟩
  · filter_upwards [mem_ae_iff.2 hSc, ae_all_iff.2 fun i ↦ hZW i x] with ω hω hx
    simp only [ite_eq_left hω, hx]
    exact (columnPath_apply_single _).symm
  · by_cases hω : ω ∈ S
    · simp only [ite_eq_left hω]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h2 (i : ι) : Z i x ω 0 = Pi.single i 1 :=
        (TopologicalSpace.denseRange_denseSeq (ι → ℝ)).induction_on x
          (isClosed_eq ((continuous_eval_const 0).comp (hZc i ω)) continuous_const)
          fun n ↦ hSZ ω hω n i
      simp only [columnPath_apply, h2, ContinuousLinearMap.id_apply]
      exact (pi_eq_sum_univ' v).symm
    · simp only [ite_eq_right hω, ContinuousMap.const_apply]
  · by_cases hω : ω ∈ S
    · simp only [ite_eq_left hω]
      exact continuous_columnPath.comp (continuous_pi fun i ↦ hZc i ω)
    · simp only [ite_eq_right hω]
      exact continuous_const

/-- **The solution of a stochastic differential equation is continuously differentiable in the
start.** Let the coefficients be Lipschitz, differentiable in the state with Hölder continuous
derivatives, and bounded at the origin, all on each `[0, T]`, and let the filtration contain the
null sets at time zero. Then there are a flow of solutions `X` and its linearised flow `Y` such
that, for every `ω`, the map `x ↦ X x ω t` has the derivative `Y x ω t` at every point `x` and for
every time `t`, and `x ↦ Y x ω` is continuous for the uniform convergence on bounded intervals. -/
theorem IsHolderDifferentiableCoeff.exists_isSDEFlow_hasFDerivAt
    (hc : IsHolderDifferentiableCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ X Y, IsSDEFlow hB b σ X ∧ IsTangentFlow hB b σ X Y ∧ (∀ ω, Continuous fun x ↦ Y x ω) ∧
      ∀ ω x t, HasFDerivAt (fun y ↦ X y ω t) (Y x ω t) x := by
  classical
  have hd := hc.toIsDifferentiableCoeff
  obtain ⟨X, hXs, hX0, hXc⟩ := hc.isLipschitzCoeff.exists_continuous_solutions h0 hB hBc
  have hX0' (x : ι → ℝ) : ∀ᵐ ω ∂μ, X x ω 0 = x := ae_of_all _ (hX0 x)
  obtain ⟨Y, hY, hYc⟩ := hc.exists_continuous_isTangentFlow h0 hBc hXs hX0'
  have h1 := HasLpFDerivAt.ae_forall_hasFDerivAt (μ := μ)
    (hY.hasLpFDerivAt hXs hX0' hd hBc one_pos) (fun x t ↦ ?_) hXc
    (fun x t v ↦ ((hY.isTangentProcess x v t).adapted t).mono (ℱ.le t)) hYc fun t v ↦ ?_
  · obtain ⟨S, hS, hSc, hSd⟩ := exists_nullsAlg_of_ae h1
    have hSm : MeasurableSet S := nullsAlg_le _ hS
    have hXX' (x : ι → ℝ) : ∀ᵐ ω ∂μ, X x ω = if ω ∈ S then X x ω else .const _ x := by
      filter_upwards [mem_ae_iff.2 hSc] with ω hω using (ite_eq_left hω).symm
    refine ⟨fun x ω ↦ if ω ∈ S then X x ω else .const _ x,
      fun x ω ↦ if ω ∈ S then Y x ω else .const _ (.id ℝ (ι → ℝ)),
      ⟨fun x ↦ (hXs x).congr_ae hBc h0 hc.isLipschitzCoeff.isPathIntegrableCoeff
        (.ite hSm (hXs x).measurable measurable_const) ((hXX' x).mono fun _ h ↦ h.symm),
        fun x ω ↦ ?_, fun ω ↦ ?_⟩,
      hY.congr_ae h0 hXX' (fun x ↦ .ite hSm (hY.measurable x) measurable_const) (fun x ↦ ?_)
        fun x ω ↦ ?_, fun ω ↦ ?_, fun ω x t ↦ ?_⟩
    · by_cases hω : ω ∈ S
      · simp only [ite_eq_left hω, hX0]
      · simp only [ite_eq_right hω, ContinuousMap.const_apply]
    · by_cases hω : ω ∈ S
      · simp only [ite_eq_left hω, hXc ω]
      · simp only [ite_eq_right hω]
        exact ContinuousMap.continuous_const'
    · filter_upwards [mem_ae_iff.2 hSc] with ω hω using (ite_eq_left hω).symm
    · by_cases hω : ω ∈ S
      · simp only [ite_eq_left hω, hY.start]
      · simp only [ite_eq_right hω, ContinuousMap.const_apply]
    · by_cases hω : ω ∈ S
      · simp only [ite_eq_left hω, hYc ω]
      · simp only [ite_eq_right hω]
        exact continuous_const
    · by_cases hω : ω ∈ S
      · simp only [ite_eq_left hω]
        exact hSd ω hω x t
      · simp only [ite_eq_right hω, ContinuousMap.const_apply]
        exact hasFDerivAt_id x
  · obtain ⟨M, hM⟩ := hc.isLipschitzCoeff.exists_forall_lintegral_runningSup_rpow_le hB hBc
      one_pos t ‖x‖₊
    refine ⟨((hXs x t).adapted t).mono (ℱ.le t) |>.aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.2 (lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
        ((hM x le_rfl _ (hXs x) (hX0' x)).trans_lt ENNReal.coe_lt_top))⟩
    rw [ENNReal.rpow_one]
    exact enorm_le_runningSup (fun t ↦ X x ω t) le_rfl
  · obtain ⟨M, hM⟩ := hY.exists_lintegral_runningSup_rpow_le hBc hc.isLipschitzCoeff one_pos t
    refine ⟨M * ‖v‖₊, fun x ↦ ?_⟩
    calc ∫⁻ ω, ‖Y x ω t v‖ₑ ∂μ ≤ ∫⁻ ω, runningSup (fun t ↦ Y x ω t) t ^ (1 : ℝ) * ‖v‖ₑ ∂μ :=
          lintegral_mono fun ω ↦ by
            rw [ENNReal.rpow_one]
            exact (ContinuousLinearMap.le_opENorm _ _).trans
              (mul_le_mul_left (enorm_le_runningSup (fun t ↦ Y x ω t) le_rfl) _)
      _ = (∫⁻ ω, runningSup (fun t ↦ Y x ω t) t ^ (1 : ℝ) ∂μ) * ‖v‖ₑ :=
          lintegral_mul_const' _ _ (by finiteness)
      _ ≤ _ := by
          rw [ENNReal.coe_mul]
          exact mul_le_mul_left (hM x) _

end FilteredIto

end MathFinLib
