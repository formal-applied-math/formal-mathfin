/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.SDE.FlowDerivative

/-!
# The second derivative of the solution of a stochastic differential equation in its start

Let `X x` be the solution of `dX = b(t, X) dt + σ(t, X) dB` from the point `x`, for a finite
Brownian family with continuous paths, and let `Y x` be its derivative in `x`, a field of linear
maps (`MathFinLib.Probability.Brownian.SDE.FlowDerivative`). If one differentiates the equation
twice, the second derivative `Z x` in the directions `h` and `k` solves

`dZ = (b'(t, X) Z + b''(t, X) (Y h) (Y k)) dt + (σ'(t, X) Z + σ''(t, X) (Y h) (Y k)) dB`, `Z 0 = 0`.

This file proves that the equation has a solution on `[0, ∞)`, that `Z` has moments of every order,
bounded uniformly in the point `x`, and that `Z` is the derivative of `Y` in the start **in every
`Lᵖ`**, uniformly on bounded intervals. Together with the results on `Y`: for jointly measurable
coefficients that are bounded at the state zero and have bounded continuous derivatives of the
orders one and two, all on each `[0, T]`, there are solutions that are continuously differentiable
in the start on every path, and twice differentiable in every `Lᵖ`. The filtration has to contain
the null sets at time zero. As before every solution starts at time zero, and the composition
property of a flow in two times is not stated.

## The proof

The error `Y (x + h) k - Y x k - Z x h k` solves the linearised equation with the inhomogeneity
`(b'(X (x + h)) - b'(X x)) (Y (x + h) k) - b''(X x) (Y x h) (Y x k)`, and the same for `σ`. By
Taylor's formula for `b'`, by the derivative of `X` and by the continuity of `Y` it is `o(‖h‖)` in
every `Lᵖ`. The products of random variables in it are the reason to work with all exponents at once
(`MathFinLib.Probability.Analysis.EveryLp`). The second derivatives of the coefficients have to be
bounded, but they need not be continuous.

## Main definitions

* `IsTwiceDifferentiableCoeff`: Lipschitz coefficients that are twice differentiable in the state,
  with Lipschitz first derivatives.
* `IsSecondTangentProcess`, `IsSecondTangentFlow`: the twice linearised equation along given
  processes, and the field of its solutions along a flow, with values in the bilinear maps.

## Main results

* `isTwiceDifferentiableCoeff_of_contDiff`: coefficients with bounded continuous derivatives of the
  orders one and two are of the kind above.
* `IsSecondTangentFlow.lintegral_runningSup_apply_rpow_le`: the moments of `Z`, of every order
  `p ≥ 2`.
* `IsSecondTangentFlow.hasLpFDerivAt`: `Z` is the derivative of `Y` in every `Lᵖ`.
* `IsSecondTangentFlow.ae_forall_apply_comm`: `Z` is symmetric in its two directions.
* `IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow`: there are
  solutions that are continuously differentiable in the start on every path, and their derivative is
  differentiable in the start in every `Lᵖ`.

## References

* [H. Kunita, *Stochastic differential equations and stochastic flows of
  diffeomorphisms*][Kunita1984]
* [P. E. Protter, *Stochastic Integration and Differential Equations*][Protter2005], §V.7

## Tags

stochastic differential equation, stochastic flow, second variation process, derivative with respect
to the initial condition, differentiability in the mean, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace FilteredIto

open MathFinLib.ItoLocalMartingale (nullsAlg nullsAlg_le exists_nullsAlg_of_ae)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable

variable {ι J Ω : Type*} [Fintype J] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {T K L : ℝ≥0} {p : ℝ}

/-! ### The equation for the second derivative -/

variable [Fintype ι] {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}

/-- Lipschitz coefficients that are **twice differentiable in the state**, with a derivative that is
Lipschitz on each `[0, T]`, uniformly in time. The second derivative is then bounded there; it need
not be continuous. -/
structure IsTwiceDifferentiableCoeff (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) : Prop extends IsDifferentiableCoeff b σ where
  differentiable_fderiv_drift : ∀ t, Differentiable ℝ (fderiv ℝ (b t))
  differentiable_fderiv_diffusion : ∀ t, Differentiable ℝ (fderiv ℝ (σ t))
  lipschitzWith_fderiv : ∀ T, ∃ L : ℝ≥0, ∀ t ≤ T,
    LipschitzWith L (fderiv ℝ (b t)) ∧ LipschitzWith L (fderiv ℝ (σ t))

theorem IsTwiceDifferentiableCoeff.isHolderDifferentiableCoeff
    (hc : IsTwiceDifferentiableCoeff b σ) : IsHolderDifferentiableCoeff b σ where
  __ := hc.toIsDifferentiableCoeff
  holder T := (hc.lipschitzWith_fderiv T).imp fun _ hL ↦ ⟨1, one_pos, fun t ht ↦
    ⟨holderWith_one.2 (hL t ht).1, holderWith_one.2 (hL t ht).2⟩⟩

/-- **Coefficients with bounded continuous derivatives of the orders one and two.** Jointly
measurable coefficients that are twice continuously differentiable in the state, bounded at the
state zero and with bounded derivatives of the orders one and two, all on each `[0, T]`, are of the
kind `IsTwiceDifferentiableCoeff`. -/
theorem isTwiceDifferentiableCoeff_of_contDiff (hb : Measurable (Function.uncurry b))
    (hσ : Measurable (Function.uncurry σ)) (hb2 : ∀ t, ContDiff ℝ 2 (b t))
    (hσ2 : ∀ t, ContDiff ℝ 2 (σ t)) (h0 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ‖b t 0‖ ≤ K ∧ ‖σ t 0‖ ≤ K)
    (h1 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖fderiv ℝ (b t) x‖ ≤ K ∧ ‖fderiv ℝ (σ t) x‖ ≤ K)
    (h2 : ∀ T, ∃ K : ℝ, ∀ t ≤ T, ∀ x,
      ‖fderiv ℝ (fderiv ℝ (b t)) x‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ (σ t)) x‖ ≤ K) :
    IsTwiceDifferentiableCoeff b σ := by
  have hb2' (t : ℝ≥0) : Differentiable ℝ (fderiv ℝ (b t)) :=
    ((hb2 t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hσ2' (t : ℝ≥0) : Differentiable ℝ (fderiv ℝ (σ t)) :=
    ((hσ2 t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hb1 (t : ℝ≥0) := (hb2 t).differentiable two_ne_zero
  have hσ1 (t : ℝ≥0) := (hσ2 t).differentiable two_ne_zero
  refine ⟨⟨fun T ↦ ?_, hb1, hσ1⟩, hb2', hσ2', fun T ↦ ?_⟩
  · obtain ⟨K₀, hK₀⟩ := h0 T
    obtain ⟨K₁, hK₁⟩ := h1 T
    exact ⟨max K₀.toNNReal K₁.toNNReal, hb, hσ,
      fun t ht ↦ (lipschitzWith_of_nnNorm_fderiv_le (hb1 t) fun x ↦
        NNReal.le_toNNReal_of_coe_le (hK₁ t ht x).1).weaken (le_max_right _ _),
      fun t ht ↦ (lipschitzWith_of_nnNorm_fderiv_le (hσ1 t) fun x ↦
        NNReal.le_toNNReal_of_coe_le (hK₁ t ht x).2).weaken (le_max_right _ _),
      fun t ht ↦ NNReal.coe_le_coe.2 ((NNReal.le_toNNReal_of_coe_le (x := ‖b t 0‖₊)
        (hK₀ t ht).1).trans (le_max_left _ _)),
      fun t ht ↦ NNReal.coe_le_coe.2 ((NNReal.le_toNNReal_of_coe_le (x := ‖σ t 0‖₊)
        (hK₀ t ht).2).trans (le_max_left _ _))⟩
  · obtain ⟨K₂, hK₂⟩ := h2 T
    exact ⟨K₂.toNNReal, fun t ht ↦ ⟨lipschitzWith_of_nnNorm_fderiv_le (hb2' t) fun x ↦
      NNReal.le_toNNReal_of_coe_le (hK₂ t ht x).1, lipschitzWith_of_nnNorm_fderiv_le (hσ2' t)
        fun x ↦ NNReal.le_toNNReal_of_coe_le (hK₂ t ht x).2⟩⟩

/-- **The twice linearised equation.** `Z` is a solution on `[0, T]` of

`dZ = (b'(t, X) Z + b''(t, X) Y₁ Y₂) dt + (σ'(t, X) Z + σ''(t, X) Y₁ Y₂) dB`

along the process `X` and the directions `Y₁` and `Y₂`. If `X` is the solution from the point `x`
and `Y₁`, `Y₂` are its derivatives in `x` in two directions, then `Z` is the candidate for its
second derivative in these directions. -/
structure IsSecondTangentProcess (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (T : ℝ≥0) (X Y₁ Y₂ Z : ℝ≥0 → Ω → ι → ℝ) : Prop where
  adapted : StronglyAdapted ℱ Z
  continuous : ∀ ω, Continuous fun t ↦ Z t ω
  differential : ∀ i, HasItoDifferential hB T (fun t ω ↦ Z t ω i)
    (fun s ω ↦ (fderiv ℝ (b s) (X s ω) (Z s ω)
      + fderiv ℝ (fderiv ℝ (b s)) (X s ω) (Y₁ s ω) (Y₂ s ω)) i)
    fun j s ω ↦ (fderiv ℝ (σ s) (X s ω) (Z s ω)
      + fderiv ℝ (fderiv ℝ (σ s)) (X s ω) (Y₁ s ω) (Y₂ s ω)) i j

variable {hB : IsBrownianFamily B ℱ μ} {X X' Y₁ Y₂ Z Z' : ℝ≥0 → Ω → ι → ℝ}

omit [Fintype J] [Fintype ι] [IsProbabilityMeasure μ] in
private theorem predictableMemLp_fderiv_fderiv [Fintype ι] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {f : ℝ≥0 → (ι → ℝ) → W} (hf : Measurable (Function.uncurry f))
    (hd : ∀ t, Differentiable ℝ (f t)) (hd2 : ∀ t, Differentiable ℝ (fderiv ℝ (f t)))
    (hL : ∀ t ≤ T, LipschitzWith L (fderiv ℝ (f t))) {q : ℝ≥0∞} (hX : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hY₁ : StronglyAdapted ℱ Y₁)
    (hY₁c : ∀ ω, Continuous fun t ↦ Y₁ t ω) (hY₂ : StronglyAdapted ℱ Y₂)
    (hY₂c : ∀ ω, Continuous fun t ↦ Y₂ t ω) (e : W →L[ℝ] ℝ) :
    PredictableMemLp ℱ μ T q fun s ω ↦
      e (fderiv ℝ (fderiv ℝ (f s)) (X s ω) (Y₁ s ω) (Y₂ s ω)) := by
  have hm := measurable_fderiv_uncurry (measurable_fderiv_uncurry hf hd) hd2
  refine .of_norm_le (isStronglyPredictable_comp
    (f := fun s (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) ↦ e (fderiv ℝ (fderiv ℝ (f s)) z.1 z.2.1 z.2.2))
    ?_ (fun t ↦ (hX t).prodMk ((hY₁ t).prodMk (hY₂ t)))
    fun ω ↦ (hXc ω).prodMk ((hY₁c ω).prodMk (hY₂c ω)))
    (g := fun ω s ↦ ‖e‖ * (L * ‖Y₁ s ω‖ * ‖Y₂ s ω‖)) (fun ω ↦ ?_) fun ω s hs ↦ ?_
  · refine e.measurable.comp <| isBoundedBilinearMap_apply.continuous.measurable.comp
      ((isBoundedBilinearMap_apply.continuous.measurable.comp
        ((hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · exact (continuous_const.mul ((continuous_const.mul (hY₁c ω).norm).mul
      (hY₂c ω).norm)).continuousOn
  · refine (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_apply_le_of_lipschitzWith (hL s hs) _ _) (norm_nonneg _))

omit [Fintype ι] in
/-- A process that agrees almost surely on `[0, T]` with a solution of the twice linearised equation
is a solution. -/
theorem IsSecondTangentProcess.congr (h : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z)
    (hZ' : StronglyAdapted ℱ Z') (hZ'c : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hZ : ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω = Z' t ω) : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z' := by
  refine ⟨hZ', hZ'c, fun i ↦ (h.differential i).congr
    (hZ.mono fun ω hω t ht ↦ by simp only [hω t ht]) ?_ fun j ↦ ?_⟩ <;>
  · filter_upwards [hZ] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [hω s hs.2]

omit [Fintype ι] in
theorem IsSecondTangentProcess.mono_horizon (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {S : ℝ≥0}
    (h : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z) (hST : S ≤ T) :
    IsSecondTangentProcess hB b σ S X Y₁ Y₂ Z :=
  ⟨h.adapted, h.continuous, fun i ↦ (h.differential i).mono_horizon hBc hST⟩

omit [Fintype ι] in
/-- The difference of two solutions of the twice linearised equation solves the linearised
equation. -/
theorem IsSecondTangentProcess.sub (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z)
    (h' : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z') :
    IsTangentProcess hB b σ T X fun t ω ↦ Z t ω - Z' t ω := by
  refine ⟨fun t ↦ (h.adapted t).sub (h'.adapted t),
    fun ω ↦ (h.continuous ω).sub (h'.continuous ω), fun i ↦
    ((h.differential i).sub (h'.differential i) hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_⟩ <;>
  · simp only [map_sub, Pi.add_apply, Pi.sub_apply]
    ring

/-- **Uniqueness for the twice linearised equation**: two solutions with the same start agree almost
surely on `[0, T]`. -/
theorem IsSecondTangentProcess.ae_forall_eq (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z)
    (h' : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z') (h0 : Z 0 =ᵐ[μ] Z' 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω = Z' t ω := by
  obtain ⟨K, hK⟩ := hc T
  have h1 := (h.sub hBc h').lintegral_runningSup_rpow_le hBc le_rfl hK.lipschitz_drift
    hK.lipschitz_diffusion
  have h2 : ∫⁻ ω, ‖Z 0 ω - Z' 0 ω‖ₑ ^ (2 : ℝ) ∂μ = 0 := by
    rw [lintegral_congr_ae (g := fun _ ↦ 0) (h0.mono fun ω h ↦ by simp [h]), lintegral_zero]
  rw [h2, mul_zero] at h1
  refine ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero
    (fun s ↦ ((h.adapted s).mono (ℱ.le s)).aestronglyMeasurable)
    (fun s ↦ ((h'.adapted s).mono (ℱ.le s)).aestronglyMeasurable) h.continuous h'.continuous ?_
  simpa using h1

/-- **The moments of a solution of the twice linearised equation**: for `p ≥ 2`,
`E sup_{t ≤ T} ‖Z t‖^p` is at most a constant times `E ‖Z 0‖^p + E ∫₀ᵀ (L ‖Y₁‖ ‖Y₂‖)^p ds`, where
`L` is a Lipschitz constant of the derivatives of the coefficients. -/
theorem IsSecondTangentProcess.lintegral_runningSup_rpow_le
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 2 ≤ p) (hK : LipschitzCoeff b σ T K)
    (hL : ∀ t ≤ T, LipschitzWith L (fderiv ℝ (b t)) ∧ LipschitzWith L (fderiv ℝ (σ t)))
    (h : IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z) :
    ∫⁻ ω, runningSup (fun s ↦ Z s ω) T ^ p ∂μ ≤ lpConst ι J T K p * (∫⁻ ω, ‖Z 0 ω‖ₑ ^ p ∂μ
      + ∫⁻ ω, ∫⁻ s in Ioc 0 T, (L * (‖Y₁ s ω‖ₑ * ‖Y₂ s ω‖ₑ)) ^ p ∂timeMeasure ∂μ) :=
  lintegral_runningSup_rpow_le_of_linear hBc hp h.adapted h.continuous h.differential
    (fun s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_drift s hs))
    (fun s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_diffusion s hs))
    (ae_of_all _ fun _ s hs ↦ enorm_fderiv_apply_apply_le_of_lipschitzWith (hL s hs).1 _ _ _)
    (ae_of_all _ fun _ s hs ↦ enorm_fderiv_apply_apply_le_of_lipschitzWith (hL s hs).2 _ _ _)

omit [Fintype ι] in
/-- Linear combinations in both directions. -/
theorem IsSecondTangentProcess.sum_smul (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {κ κ' : Type*} [Fintype κ] [Fintype κ'] {Y₁ : κ → ℝ≥0 → Ω → ι → ℝ} {Y₂ : κ' → ℝ≥0 → Ω → ι → ℝ}
    {Z : κ → κ' → ℝ≥0 → Ω → ι → ℝ}
    (h : ∀ k k', IsSecondTangentProcess hB b σ T X (Y₁ k) (Y₂ k') (Z k k')) (c : κ → ℝ)
    (d : κ' → ℝ) :
    IsSecondTangentProcess hB b σ T X (fun t ω ↦ ∑ k, c k • Y₁ k t ω)
      (fun t ω ↦ ∑ k, d k • Y₂ k t ω) fun t ω ↦ ∑ k, c k • ∑ k', d k' • Z k k' t ω where
  adapted t := Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    (Finset.stronglyMeasurable_fun_sum _ fun k' _ ↦
      ((h k k').adapted t).const_smul (d k')).const_smul (c k)
  continuous ω := continuous_finsetSum _ fun k _ ↦
    (continuous_finsetSum _ fun k' _ ↦ ((h k k').continuous ω).const_smul (d k')).const_smul (c k)
  differential i := by
    have hswap (c : κ → ℝ) (d : κ' → ℝ) (e : κ → κ' → ℝ) :
        ∑ k, c k * ∑ k', d k' * e k k' = ∑ k', d k' * ∑ k, c k * e k k' := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    refine (HasItoDifferential.sum hBc Finset.univ fun k _ ↦ (HasItoDifferential.sum hBc
      Finset.univ fun k' _ ↦ ((h k k').differential i).const_mul hBc (d k')).const_mul hBc
        (c k)).congr (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hswap c d]
    · simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hswap c d]

/-- **Existence for the twice linearised equation** on `[0, T]`, from zero, along continuous adapted
processes of which the two directions have a maximum with a fourth moment. -/
theorem IsTwiceDifferentiableCoeff.exists_isSecondTangentProcess
    (hc : IsTwiceDifferentiableCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0) (hX : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hY₁ : StronglyAdapted ℱ Y₁)
    (hY₁c : ∀ ω, Continuous fun t ↦ Y₁ t ω) (hY₂ : StronglyAdapted ℱ Y₂)
    (hY₂c : ∀ ω, Continuous fun t ↦ Y₂ t ω)
    (h₁ : ∫⁻ ω, runningSup (fun t ↦ Y₁ t ω) T ^ (4 : ℝ) ∂μ ≠ ∞)
    (h₂ : ∫⁻ ω, runningSup (fun t ↦ Y₂ t ω) T ^ (4 : ℝ) ∂μ ≠ ∞) :
    ∃ Z, IsSecondTangentProcess hB b σ T X Y₁ Y₂ Z ∧ Z 0 =ᵐ[μ] 0 := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  obtain ⟨L, hL⟩ := hc.lipschitzWith_fderiv T
  have hb (i : ι) : PredictableMemLp ℱ μ T 1 fun s ω ↦
      fderiv ℝ (fderiv ℝ (b s)) (X s ω) (Y₁ s ω) (Y₂ s ω) i :=
    predictableMemLp_fderiv_fderiv hc.measurable_drift hc.differentiable_drift
      hc.differentiable_fderiv_drift (fun t ht ↦ (hL t ht).1) hX hXc hY₁ hY₁c hY₂ hY₂c (.proj i)
  have hσ (i : ι) (j : J) : PredictableMemLp ℱ μ T 2 fun s ω ↦
      fderiv ℝ (fderiv ℝ (σ s)) (X s ω) (Y₁ s ω) (Y₂ s ω) i j :=
    predictableMemLp_fderiv_fderiv hc.measurable_diffusion hc.differentiable_diffusion
      hc.differentiable_fderiv_diffusion (fun t ht ↦ (hL t ht).2) hX hXc hY₁ hY₁c hY₂ hY₂c
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j).comp (.proj i))
  have hle {t : ℝ≥0} (ht : t ∈ Ioc 0 T) (ω : Ω) : ‖Y₁ t ω‖ₑ * ‖Y₂ t ω‖ₑ
      ≤ runningSup (fun t ↦ Y₁ t ω) T * runningSup (fun t ↦ Y₂ t ω) T :=
    mul_le_mul' (enorm_le_runningSup (fun t ↦ Y₁ t ω) ht.2)
      (enorm_le_runningSup (fun t ↦ Y₂ t ω) ht.2)
  obtain ⟨Z, hZ, hZc, hZ0, hZd⟩ := exists_hasItoDifferential_of_lipschitzWith (T := T) (K := K)
    (β := fun s ω z ↦ fderiv ℝ (b s) (X s ω) z
      + fderiv ℝ (fderiv ℝ (b s)) (X s ω) (Y₁ s ω) (Y₂ s ω))
    (γ := fun s ω z ↦ fderiv ℝ (σ s) (X s ω) z
      + fderiv ℝ (fderiv ℝ (σ s)) (X s ω) (Y₁ s ω) (Y₂ s ω))
    (z := fun _ ↦ 0) (G := fun _ ω ↦ L * (runningSup (fun t ↦ Y₁ t ω) T
      * runningSup (fun t ↦ Y₂ t ω) T)) h0 hB hBc
    (fun s hs ω ↦ by
      simpa using ((fderiv ℝ (b s) (X s ω)).lipschitzWith.weaken
        (norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_drift s hs))).add (LipschitzWith.const
          (fderiv ℝ (fderiv ℝ (b s)) (X s ω) (Y₁ s ω) (Y₂ s ω))))
    (fun s hs ω ↦ by
      simpa using ((fderiv ℝ (σ s) (X s ω)).lipschitzWith.weaken
        (norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_diffusion s hs))).add (LipschitzWith.const
          (fderiv ℝ (fderiv ℝ (σ s)) (X s ω) (Y₁ s ω) (Y₂ s ω))))
    (fun Z hZ hZc i ↦ ((hc.predictableMemLp_fderiv T hX hXc hZ hZc).1 i).add (hb i))
    (fun Z hZ hZc i j ↦ ((hc.predictableMemLp_fderiv T hX hXc hZ hZc).2 i j).add (hσ i j))
    measurable_const
    (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦ by
      rw [map_zero, zero_add]
      exact (enorm_fderiv_apply_apply_le_of_lipschitzWith (hL s hs.2).1 _ _ _).trans
        (mul_le_mul_right (hle hs ω) _))
    (ae_of_all _ fun ω ↦ (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun s hs ↦ by
      rw [map_zero, zero_add]
      exact (enorm_fderiv_apply_apply_le_of_lipschitzWith (hL s hs.2).2 _ _ _).trans
        (mul_le_mul_right (hle hs ω) _))
    (by
      have hm {Y : ℝ≥0 → Ω → ι → ℝ} (hY : StronglyAdapted ℱ Y)
          (hYc : ∀ ω, Continuous fun t ↦ Y t ω) : AEMeasurable (fun ω ↦
            runningSup (fun t ↦ Y t ω) T) μ :=
        (measurable_runningSup (fun s ↦ (hY s).mono (ℱ.le s)) hYc measurable_const
          measurable_id).aemeasurable
      simp only [lintegral_const, ENNReal.mul_rpow_of_nonneg (L : ℝ≥0∞) _ zero_le_two,
        Measure.restrict_apply_univ, timeMeasure_Ioc]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by finiteness)]
      have h3 := lintegral_mul_rpow_le (hm hY₁ hY₁c) (hm hY₂ hY₂c) zero_le_two
      rw [show (2 : ℝ) * 2 = 4 by norm_num] at h3
      have h4 := ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h₁)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h₂)) h3
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) h4) ENNReal.ofReal_ne_top)
  exact ⟨Z, ⟨hZ, hZc, hZd⟩, hZ0⟩

/-- **The solution of the twice linearised equation as a random path**, on `[0, ∞)` and from
zero. -/
theorem IsTwiceDifferentiableCoeff.exists_path_isSecondTangentProcess
    (hc : IsTwiceDifferentiableCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hY₁ : StronglyAdapted ℱ Y₁)
    (hY₁c : ∀ ω, Continuous fun t ↦ Y₁ t ω) (hY₂ : StronglyAdapted ℱ Y₂)
    (hY₂c : ∀ ω, Continuous fun t ↦ Y₂ t ω)
    (h₁ : ∀ T, ∫⁻ ω, runningSup (fun t ↦ Y₁ t ω) T ^ (4 : ℝ) ∂μ ≠ ∞)
    (h₂ : ∀ T, ∫⁻ ω, runningSup (fun t ↦ Y₂ t ω) T ^ (4 : ℝ) ∂μ ≠ ∞) :
    ∃ Z : Ω → C(ℝ≥0, ι → ℝ), (∀ ω, Z ω 0 = 0) ∧
      ∀ T, IsSecondTangentProcess hB b σ T X Y₁ Y₂ fun t ω ↦ Z ω t := by
  choose Z hZ hZ0 using fun n : ℕ ↦
    hc.exists_isSecondTangentProcess h0 hB hBc n hX hXc hY₁ hY₁c hY₂ hY₂c (h₁ n) (h₂ n)
  obtain ⟨W, hW, hWZ⟩ := exists_path_of_forall_nat h0 (fun n ↦ (hZ n).adapted)
    (fun n ↦ (hZ n).continuous) fun m n hmn ↦ (hZ m).ae_forall_eq hc.isLipschitzCoeff hBc
      ((hZ n).mono_horizon hBc (Nat.cast_le.2 hmn)) ((hZ0 m).trans (hZ0 n).symm)
  refine ⟨fun ω ↦ ⟨fun t ↦ W ω t - W ω 0, (W ω).continuous.sub continuous_const⟩,
    fun ω ↦ sub_self _, fun T ↦ ?_⟩
  refine ((hZ ⌈T⌉₊).mono_horizon hBc (Nat.le_ceil T)).congr
    (fun t ↦ (hW t).sub ((hW 0).mono (ℱ.mono zero_le)))
    (fun ω ↦ (W ω).continuous.sub continuous_const) ?_
  filter_upwards [hWZ, hZ0 ⌈T⌉₊] with ω h1 h2 t ht
  change _ = W ω t - W ω 0
  rw [h1 _ t (ht.trans (Nat.le_ceil T)), h1 ⌈T⌉₊ 0 zero_le, h2, Pi.zero_apply, sub_zero]

/-! ### The flow of second derivatives -/

variable {X : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ)} {Y : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ))}
  {Z : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ))}

/-- The linearised flow in one direction has moments of every order `p > 0`. -/
theorem IsTangentFlow.lintegral_runningSup_apply_ne_top (hY : IsTangentFlow hB b σ X Y)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hc : IsLipschitzCoeff b σ) (hp : 0 < p) (T : ℝ≥0)
    (x v : ι → ℝ) : ∫⁻ ω, runningSup (fun t ↦ Y x ω t v) T ^ p ∂μ ≠ ∞ := by
  obtain ⟨K, hK⟩ := hc T
  have hp2 : 0 ≤ max 2 p := zero_le_two.trans (le_max_left 2 p)
  refine ne_top_of_le_ne_top (by finiteness) ((lintegral_rpow_le_one_add μ _ hp.le
    (le_max_right 2 p)).trans (add_le_add_right
      (hY.lintegral_runningSup_apply_rpow_le hBc hK (le_max_left 2 p) x v) _))

/-- **The twice linearised flow.** `Z x ω t` is a bilinear map. For the directions `h` and `k` the
process `Z x · t h k` solves the twice linearised equation along `X x`, `Y x · h` and `Y x · k` on
every horizon, from zero. -/
structure IsSecondTangentFlow (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → (ι → ℝ) → ι → ℝ)
    (σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ) (X : (ι → ℝ) → Ω → C(ℝ≥0, ι → ℝ))
    (Y : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ)))
    (Z : (ι → ℝ) → Ω → C(ℝ≥0, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ))) : Prop where
  start : ∀ x ω, Z x ω 0 = 0
  isSecondTangentProcess : ∀ x h k T, IsSecondTangentProcess hB b σ T (fun t ω ↦ X x ω t)
    (fun t ω ↦ Y x ω t h) (fun t ω ↦ Y x ω t k) fun t ω ↦ Z x ω t h k

/-- **The twice linearised flow exists** along every field `X x` of solutions and its linearised
flow, for coefficients that are twice differentiable in the state with Lipschitz first derivatives,
if the filtration contains the null sets at time zero. -/
theorem IsTwiceDifferentiableCoeff.exists_isSecondTangentFlow
    (hc : IsTwiceDifferentiableCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : ∀ x, SolvesSDE hB b σ (X x))
    (hY : IsTangentFlow hB b σ X Y) : ∃ Z, IsSecondTangentFlow hB b σ X Y Z := by
  classical
  have h4 (x v : ι → ℝ) (T : ℝ≥0) : ∫⁻ ω, runningSup (fun t ↦ Y x ω t v) T ^ (4 : ℝ) ∂μ ≠ ∞ :=
    hY.lintegral_runningSup_apply_ne_top hBc hc.isLipschitzCoeff (by norm_num) T x v
  choose W hW0 hW using fun (x : ι → ℝ) (i j : ι) ↦ hc.exists_path_isSecondTangentProcess h0 hB hBc
    (hX x 0).adapted (hX x 0).continuous (hY.isTangentProcess x (Pi.single i 1) 0).adapted
    (hY.isTangentProcess x (Pi.single i 1) 0).continuous
    (hY.isTangentProcess x (Pi.single j 1) 0).adapted
    (hY.isTangentProcess x (Pi.single j 1) 0).continuous (h4 x _) (h4 x _)
  refine ⟨fun x ω ↦ columnPath fun i ↦ columnPath fun j ↦ W x i j ω, fun x ω ↦ ?_,
    fun x h k T ↦ ?_⟩
  · ext h k : 2
    simp [columnPath_apply, hW0]
  · have h1 := IsSecondTangentProcess.sum_smul hBc (fun i j ↦ hW x i j T) h k
    have h2 (v : ι → ℝ) (ω : Ω) (t : ℝ≥0) : ∑ i, v i • Y x ω t (Pi.single i 1) = Y x ω t v := by
      conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
      simp only [map_smul]
    simpa only [h2, columnPath_apply, sum_apply, smul_apply] using h1

/-- **The second derivative in the start is symmetric**: almost surely `Z x t h k = Z x t k h` at
all times. Both sides solve the twice linearised equation along `(Y x h, Y x k)` from zero, because
the second derivatives of the coefficients are symmetric. -/
theorem IsSecondTangentFlow.ae_forall_apply_comm (hZ : IsSecondTangentFlow hB b σ X Y Z)
    (hc : IsTwiceDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (x h k : ι → ℝ) : ∀ᵐ ω ∂μ, ∀ t, Z x ω t h k = Z x ω t k h := by
  have hT (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), Z x ω t h k = Z x ω t k h := by
    have h2 := hZ.isSecondTangentProcess x k h n
    have h3 : IsSecondTangentProcess hB b σ n (fun t ω ↦ X x ω t) (fun t ω ↦ Y x ω t h)
        (fun t ω ↦ Y x ω t k) fun t ω ↦ Z x ω t k h := by
      refine ⟨h2.adapted, h2.continuous, fun i ↦ (h2.differential i).congr
        (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
        fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_⟩
      · simp only
        rw [second_derivative_symmetric (fun y ↦ (hc.differentiable_drift s y).hasFDerivAt)
          (hc.differentiable_fderiv_drift s _).hasFDerivAt]
      · simp only
        rw [second_derivative_symmetric (fun y ↦ (hc.differentiable_diffusion s y).hasFDerivAt)
          (hc.differentiable_fderiv_diffusion s _).hasFDerivAt]
    exact (hZ.isSecondTangentProcess x h k n).ae_forall_eq hc.isLipschitzCoeff hBc h3
      (ae_of_all _ fun ω ↦ by simp [hZ.start])
  filter_upwards [ae_all_iff.2 hT] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact hω n t hn

/-- The constant in `IsSecondTangentFlow.lintegral_runningSup_apply_rpow_le`. -/
def lpConstTwo (ι J : Type*) [Fintype ι] [Fintype J] (T K L : ℝ≥0) (p : ℝ) : ℝ≥0 :=
  lpConst ι J T K p * (T * L ^ p * lpConst ι J T K (2 * p))

/-- **The moments of the twice linearised flow**: for `p ≥ 2`,
`E sup_{t ≤ T} ‖Z x t h k‖^p ≤ C ‖h‖^p ‖k‖^p`, with a constant that depends only on the dimensions,
on `T` and `p`, and on the Lipschitz constants `K` of the coefficients and `L` of their
derivatives. -/
theorem IsSecondTangentFlow.lintegral_runningSup_apply_rpow_le
    (hZ : IsSecondTangentFlow hB b σ X Y Z) (hY : IsTangentFlow hB b σ X Y)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hK : LipschitzCoeff b σ T K)
    (hL : ∀ t ≤ T, LipschitzWith L (fderiv ℝ (b t)) ∧ LipschitzWith L (fderiv ℝ (σ t)))
    (hp : 2 ≤ p) (x h k : ι → ℝ) :
    ∫⁻ ω, runningSup (fun t ↦ Z x ω t h k) T ^ p ∂μ
      ≤ lpConstTwo ι J T K L p * (‖h‖ₑ ^ p * ‖k‖ₑ ^ p) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  let S (v : ι → ℝ) (ω : Ω) : ℝ≥0∞ := runningSup (fun t ↦ Y x ω t v) T
  have hS (v : ι → ℝ) : Measurable (S v) :=
    measurable_runningSup (X := fun t ω ↦ Y x ω t v)
      (fun s ↦ ((hY.isTangentProcess x v 0).adapted s).mono (ℱ.le s))
      (hY.isTangentProcess x v 0).continuous measurable_const measurable_id
  have h1 := (hZ.isSecondTangentProcess x h k T).lintegral_runningSup_rpow_le hBc hp hK hL
  have h2 (v : ι → ℝ) : (∫⁻ ω, S v ω ^ (2 * p) ∂μ) ^ (2⁻¹ : ℝ)
      ≤ (lpConst ι J T K (2 * p) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖v‖ₑ ^ p := by
    refine (ENNReal.rpow_le_rpow (hY.lintegral_runningSup_apply_rpow_le hBc hK (p := 2 * p)
      (by linarith) x v) (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    congr 2
    ring
  have h3 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, (L * (‖Y x ω s h‖ₑ * ‖Y x ω s k‖ₑ)) ^ p ∂timeMeasure ∂μ
      ≤ T * L ^ p * ∫⁻ ω, (S h ω * S k ω) ^ p ∂μ := by
    have hSS : Measurable fun ω ↦ (S h ω * S k ω) ^ p := ((hS h).mul (hS k)).pow_const p
    rw [← lintegral_const_mul _ hSS]
    refine lintegral_mono fun ω ↦ ?_
    calc ∫⁻ s in Ioc 0 T, (L * (‖Y x ω s h‖ₑ * ‖Y x ω s k‖ₑ)) ^ p ∂timeMeasure
        ≤ ∫⁻ _ in Ioc 0 T, (L * (S h ω * S k ω)) ^ p ∂timeMeasure :=
          setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.rpow_le_rpow (mul_le_mul_right
            (mul_le_mul' (enorm_le_runningSup (fun t ↦ Y x ω t h) hs.2)
              (enorm_le_runningSup (fun t ↦ Y x ω t k) hs.2)) _) hp0.le
      _ = _ := by
          rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.ofReal_coe_nnreal, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          ring
  have h4 := lintegral_mul_rpow_le (ν := μ) (hS h).aemeasurable (hS k).aemeasurable hp0.le
  have h5 : ((lpConst ι J T K (2 * p) : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (lpConst ι J T K (2 * p)) ^ (2⁻¹ : ℝ)
      = lpConst ι J T K (2 * p) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [hZ.start, zero_apply, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
    zero_add] at h1
  calc _ ≤ lpConst ι J T K p * (T * L ^ p * (((lpConst ι J T K (2 * p) : ℝ≥0∞) ^ (2⁻¹ : ℝ)
        * ‖h‖ₑ ^ p) * ((lpConst ι J T K (2 * p) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖k‖ₑ ^ p))) :=
        h1.trans (mul_le_mul_right (h3.trans (mul_le_mul_right (h4.trans
          (mul_le_mul' (h2 h) (h2 k))) _)) _)
    _ = lpConst ι J T K p * (T * L ^ p * (((lpConst ι J T K (2 * p) : ℝ≥0∞) ^ (2⁻¹ : ℝ)
        * (lpConst ι J T K (2 * p)) ^ (2⁻¹ : ℝ)) * (‖h‖ₑ ^ p * ‖k‖ₑ ^ p))) := by ring
    _ = _ := by
        rw [h5, lpConstTwo]
        push_cast [ENNReal.coe_rpow_of_nonneg _ hp0.le]
        ring

/-- **The linearised flow is continuous in the point, in every `Lᵖ`**, for coefficients with
Lipschitz derivatives. As functions of the outcome and of the time, for a finite measure `η` on
`[0, T]`, the processes `Y (x + h) k` tend to `Y x k` in every `Lᵖ` as `h` tends to zero. -/
theorem IsTangentFlow.tendstoInEveryLp_apply (hY : IsTangentFlow hB b σ X Y)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hc : IsTwiceDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {η : Measure ℝ≥0} [IsFiniteMeasure η] (hη : ∀ᵐ s ∂η, s ≤ T) (x k : ι → ℝ) :
    TendstoInEveryLp (μ.prod η) (fun h z ↦ Y (x + h) z.1 z.2 k) (𝓝 0) fun z ↦ Y x z.1 z.2 k := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  obtain ⟨L, hL⟩ := hc.lipschitzWith_fderiv T
  have hYm (x : ι → ℝ) (s : ℝ≥0) : StronglyMeasurable fun ω ↦ Y x ω s k :=
    ((hY.isTangentProcess x k 0).adapted s).mono (ℱ.le s)
  have hYc (x : ι → ℝ) (ω : Ω) : Continuous fun s ↦ Y x ω s k :=
    (hY.isTangentProcess x k 0).continuous ω
  refine .of_runningSup (D := fun h s ω ↦ Y (x + h) ω s k) (D₀ := fun s ω ↦ Y x ω s k)
    (isLpNull_and_isLpBounded_div_of_le (fun h ↦ (measurable_runningSup
      (fun s ↦ (hYm (x + h) s).sub (hYm x s)) (fun ω ↦ (hYc (x + h) ω).sub (hYc x ω))
        measurable_const measurable_id).aemeasurable) fun p hp ↦ ?_).1
    (fun h ↦ hYm (x + h)) (fun h ↦ hYc (x + h)) (hYm x) (hYc x)
    (fun p hp ↦ hY.lintegral_runningSup_apply_ne_top hBc hc.isLipschitzCoeff hp T x k) hη
  obtain ⟨M, hM⟩ := hY.exists_lintegral_runningSup_sub_apply_rpow_le hX hX0 hBc hK (α := 1)
    (fun t ht ↦ ⟨holderWith_one.2 (hL t ht).1, holderWith_one.2 (hL t ht).2⟩) hp
    (by simpa using one_le_two.trans hp) k
  exact ⟨M, fun h ↦ by simpa using hM (x + h) x⟩

/-- The error of the second derivative in one direction `k` of the linearised flow, divided by the
increment, is null in every `Lᵖ`. -/
theorem IsSecondTangentFlow.isLpNull_runningSup_apply (hZ : IsSecondTangentFlow hB b σ X Y Z)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hY : IsTangentFlow hB b σ X Y)
    (hc : IsTwiceDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0)
    (x k : ι → ℝ) : IsLpNull μ (𝓝 0) fun h ω ↦
      runningSup (fun t ↦ Y (x + h) ω t k - Y x ω t k - Z x ω t h k) T / ‖h‖ₑ := by
  obtain ⟨K, hK⟩ := hc.isLipschitzCoeff T
  obtain ⟨L, hL⟩ := hc.lipschitzWith_fderiv T
  have hT : ∀ᵐ s ∂timeMeasureT T, s ≤ T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
  have hT' : ∀ᵐ z ∂μ.prod (timeMeasureT T), z.2 ≤ T :=
    Measure.quasiMeasurePreserving_snd.ae hT
  obtain ⟨hXt, hXb⟩ := tendstoInEveryLp_and_isLpBounded_div_of_solvesSDE hX hX0 hBc
    hc.isLipschitzCoeff hT x
  obtain ⟨hXd, hYb⟩ := hY.isLpNull_and_isLpBounded_div hX hX0 hc.toIsDifferentiableCoeff hBc hT x
  have hYt := hY.tendstoInEveryLp_apply hX hX0 hc hBc hT x k
  have hv (h : ι → ℝ) : AEStronglyMeasurable (fun z : Ω × ℝ≥0 ↦ Y x z.1 z.2 h)
      (μ.prod (timeMeasureT T)) :=
    ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (hY.isTangentProcess x h 0).continuous fun s ↦ ((hY.isTangentProcess x h 0).adapted s).mono
        (ℱ.le s)).comp_measurable measurable_swap).aestronglyMeasurable
  have hg : IsLpNull (μ.prod (timeMeasureT T)) (𝓝 0) fun h z ↦
      ‖(fderiv ℝ (b z.2) (X (x + h) z.1 z.2) - fderiv ℝ (b z.2) (X x z.1 z.2)) (Y (x + h) z.1 z.2 k)
        - fderiv ℝ (fderiv ℝ (b z.2)) (X x z.1 z.2) (Y x z.1 z.2 h) (Y x z.1 z.2 k)‖ₑ / ‖h‖ₑ :=
    .sub_apply_sub_fderiv_apply (K := L) (φ := fun z : Ω × ℝ≥0 ↦ fderiv ℝ (b z.2))
      ((measurable_fderiv_uncurry hc.measurable_drift hc.differentiable_drift).comp
        (measurable_snd.prodMap measurable_id)) (fun z ↦ hc.differentiable_fderiv_drift z.2)
      (hT'.mono fun z hz ↦ (hL z.2 hz).1) hXt hXb hv hYb hXd hYt
  have hg' : IsLpNull (μ.prod (timeMeasureT T)) (𝓝 0) fun h z ↦
      ‖(fderiv ℝ (σ z.2) (X (x + h) z.1 z.2) - fderiv ℝ (σ z.2) (X x z.1 z.2)) (Y (x + h) z.1 z.2 k)
        - fderiv ℝ (fderiv ℝ (σ z.2)) (X x z.1 z.2) (Y x z.1 z.2 h) (Y x z.1 z.2 k)‖ₑ / ‖h‖ₑ :=
    .sub_apply_sub_fderiv_apply (K := L) (φ := fun z : Ω × ℝ≥0 ↦ fderiv ℝ (σ z.2))
      ((measurable_fderiv_uncurry hc.measurable_diffusion hc.differentiable_diffusion).comp
        (measurable_snd.prodMap measurable_id)) (fun z ↦ hc.differentiable_fderiv_diffusion z.2)
      (hT'.mono fun z hz ↦ (hL z.2 hz).2) hXt hXb hv hYb hXd hYt
  have hDa (h : ι → ℝ) := ((hY.isTangentProcess (x + h) k T).adapted.sub
    (hY.isTangentProcess x k T).adapted).sub (hZ.isSecondTangentProcess x h k T).adapted
  have hDc (h : ι → ℝ) (ω : Ω) : Continuous
      fun s ↦ Y (x + h) ω s k - Y x ω s k - Z x ω s h k :=
    (((hY.isTangentProcess (x + h) k T).continuous ω).sub
      ((hY.isTangentProcess x k T).continuous ω)).sub
        ((hZ.isSecondTangentProcess x h k T).continuous ω)
  refine isLpNull_runningSup_of_linear (hB := hB) (K := K) hBc
    (D := fun h s ω ↦ Y (x + h) ω s k - Y x ω s k - Z x ω s h k)
    (A := fun h s ω ↦ fderiv ℝ (b s) (X x ω s)) (C := fun h s ω ↦ fderiv ℝ (σ s) (X x ω s))
    (g := fun h s ω ↦ (fderiv ℝ (b s) (X (x + h) ω s) - fderiv ℝ (b s) (X x ω s))
      (Y (x + h) ω s k) - fderiv ℝ (fderiv ℝ (b s)) (X x ω s) (Y x ω s h) (Y x ω s k))
    (c := fun h s ω ↦ (fderiv ℝ (σ s) (X (x + h) ω s) - fderiv ℝ (σ s) (X x ω s))
      (Y (x + h) ω s k) - fderiv ℝ (fderiv ℝ (σ s)) (X x ω s) (Y x ω s h) (Y x ω s k))
    hDa hDc (fun h ↦ ae_of_all _ fun ω ↦ by simp [hY.start, hZ.start]) (fun h i ↦ ?_)
    (fun _ s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_drift s hs))
    (fun _ s hs _ ↦ norm_fderiv_le_of_lipschitz ℝ (hK.lipschitz_diffusion s hs)) hg hg'
  refine ((((hY.isTangentProcess (x + h) k T).differential i).sub
    ((hY.isTangentProcess x k T).differential i) hBc).sub
      ((hZ.isSecondTangentProcess x h k T).differential i) hBc).congr
    (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_ <;>
  · simp only [map_sub, sub_apply, Pi.add_apply, Pi.sub_apply]
    ring

/-- The linear map `Z x · t h` of a twice linearised flow is a measurable function of the
outcome. -/
theorem IsSecondTangentFlow.measurable_apply (hZ : IsSecondTangentFlow hB b σ X Y Z) (x h : ι → ℝ)
    (t : ℝ≥0) : Measurable fun ω ↦ Z x ω t h := by
  classical
  let W (i : ι) (ω : Ω) : C(ℝ≥0, ι → ℝ) := ⟨fun t ↦ Z x ω t h (Pi.single i 1),
    ((Z x ω).continuous.clm_apply continuous_const).clm_apply continuous_const⟩
  have hW : Measurable fun ω ↦ columnPath fun i ↦ W i ω :=
    continuous_columnPath.measurable.comp (measurable_pi_iff.2 fun i ↦
      ContinuousMap.measurable_iff_eval.2 fun t ↦
        (((hZ.isSecondTangentProcess x h (Pi.single i 1) t).adapted t).mono (ℱ.le t)).measurable)
  have h1 (ω : Ω) : columnPath (fun i ↦ W i ω) t = Z x ω t h :=
    DFunLike.congr_fun (columnPath_apply_single
      ⟨fun t ↦ Z x ω t h, (Z x ω).continuous.clm_apply continuous_const⟩) t
  simpa only [Function.comp_def, h1] using (ContinuousMap.measurable_eval t).comp hW

/-- **The flow of second derivatives.** For coefficients that are twice differentiable in the state
with Lipschitz first derivatives, the linearised flow `Y` along solutions `X x` is differentiable
in the start in every `Lᵖ`, uniformly on bounded intervals, and its derivative is the twice
linearised flow. -/
theorem IsSecondTangentFlow.hasLpFDerivAt (hZ : IsSecondTangentFlow hB b σ X Y Z)
    (hX : ∀ x, SolvesSDE hB b σ (X x)) (hX0 : ∀ x, ∀ᵐ ω ∂μ, X x ω 0 = x)
    (hY : IsTangentFlow hB b σ X Y)
    (hc : IsTwiceDifferentiableCoeff b σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hp : 0 < p)
    (T : ℝ≥0) (x : ι → ℝ) : HasLpFDerivAt μ p T Y (Z x) x := by
  classical
  have hm (h : ι → ℝ) : AEMeasurable (fun ω ↦
      runningSup (fun t ↦ Y (x + h) ω t - Y x ω t - Z x ω t h) T) μ :=
    (measurable_runningSup (X := fun t ω ↦ Y (x + h) ω t - Y x ω t - Z x ω t h)
      (fun s ↦ ((((ContinuousMap.measurable_eval s).comp (hY.measurable _)).sub
        ((ContinuousMap.measurable_eval s).comp (hY.measurable _))).sub
          (hZ.measurable_apply x h s)).stronglyMeasurable)
      (fun ω ↦ ((Y (x + h) ω).continuous.sub (Y x ω).continuous).sub
        ((Z x ω).continuous.clm_apply continuous_const))
      measurable_const measurable_id).aemeasurable
  have h1 (h : ι → ℝ) (ω : Ω) : runningSup (fun t ↦ Y (x + h) ω t - Y x ω t - Z x ω t h) T
      ≤ ∑ i, runningSup (fun t ↦ Y (x + h) ω t (Pi.single i 1) - Y x ω t (Pi.single i 1)
        - Z x ω t h (Pi.single i 1)) T := by
    refine runningSup_le fun t ht ↦ (enorm_le_sum_enorm_apply_single _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [sub_apply, sub_apply]
    exact enorm_le_runningSup (fun t ↦ Y (x + h) ω t (Pi.single i 1) - Y x ω t (Pi.single i 1)
      - Z x ω t h (Pi.single i 1)) ht
  have h2 := IsLpNull.sum Finset.univ fun i _ ↦
    hZ.isLpNull_runningSup_apply hX hX0 hY hc hBc T x (Pi.single i 1)
  refine (forall_hasLpFDerivAt_iff hm).2 (h2.mono (fun h ↦ (hm h).div_const _)
    (Eventually.of_forall fun h ↦ ae_of_all _ fun ω ↦ ?_)) p hp
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_le_mul_left (h1 h ω) _

/-- **The solution is continuously differentiable in its start, and twice differentiable in every
`Lᵖ`.** Let the coefficients be jointly measurable, bounded at the origin, and twice differentiable
in the state with bounded and Lipschitz first derivatives, all on each `[0, T]`. Let the Brownian
family have continuous paths, and let the filtration contain the null sets at time zero. Then there
are a flow of solutions `X`, its linearised flow `Y` and its twice linearised flow `Z` such that

* for every `ω` the map `x ↦ X x ω t` has the derivative `Y x ω t` at every point `x` and time `t`,
  and `x ↦ Y x ω` is continuous, for the uniform convergence on bounded intervals;
* in every `Lᵖ`, uniformly on bounded intervals, `X` is differentiable in the start with the
  derivative `Y`, and `Y` is differentiable in the start with the derivative `Z`.

The second derivative is not a derivative on paths, and `Z` is not shown to be symmetric or
continuous in the point. -/
theorem IsTwiceDifferentiableCoeff.exists_isSDEFlow_isTangentFlow_isSecondTangentFlow
    (hc : IsTwiceDifferentiableCoeff b σ) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ X Y Z, IsSDEFlow hB b σ X ∧ IsTangentFlow hB b σ X Y ∧ IsSecondTangentFlow hB b σ X Y Z ∧
      (∀ ω, Continuous fun x ↦ Y x ω) ∧
      (∀ ω x t, HasFDerivAt (fun y ↦ X y ω t) (Y x ω t) x) ∧
      ∀ p : ℝ, 0 < p → ∀ T x, HasLpFDerivAt μ p T X (Y x) x ∧ HasLpFDerivAt μ p T Y (Z x) x := by
  obtain ⟨X, Y, hX, hY, hYc, hXY⟩ :=
    hc.isHolderDifferentiableCoeff.exists_isSDEFlow_hasFDerivAt h0 hB hBc
  obtain ⟨Z, hZ⟩ := hc.exists_isSecondTangentFlow h0 hBc hX.solves hY
  have hX0 (x : ι → ℝ) : ∀ᵐ ω ∂μ, X x ω 0 = x := ae_of_all _ (hX.start x)
  exact ⟨X, Y, Z, hX, hY, hZ, hYc, hXY, fun p hp T x ↦
    ⟨hY.hasLpFDerivAt hX.solves hX0 hc.toIsDifferentiableCoeff hBc hp T x,
      hZ.hasLpFDerivAt hX.solves hX0 hY hc hBc hp T x⟩⟩

end FilteredIto

end MathFinLib
