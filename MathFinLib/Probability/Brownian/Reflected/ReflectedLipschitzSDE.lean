/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.ReflectedProcess
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution

/-!
# Lipschitz stochastic differential equations reflected at zero

The equation `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ + dL`, `X₀ = y ≥ 0`, with `X ≥ 0` and `L` the
nondecreasing process that keeps `X` nonnegative and grows only when `X` is at zero. The noise is a
Brownian family on any filtration. A solution is a pair of continuous adapted processes `(X, L)`.

The unreflected path `U = X - L` determines both processes, by the solution of the Skorokhod problem
(`IsRegulatorOn.eq_runMax`): `L` is the running maximum of `-U`, and `X` is the reflection of `U`.
So the equation is one for `U` alone, whose coefficients see the past of `U`, and the theory of the
equation without reflection applies. A Picard step is taken from the reflection of the last iterate.
Since the reflection is `2`-Lipschitz for the running maximum, the step has the estimate that the
iteration needs (`exists_fixedPoint_of_lintegral_runningSup_sub_sq_le`), and the a priori bound
gives uniqueness (`lintegral_runningSup_sq_le_of_affine`).

## Main definitions

* `IsReflectedSDESolution hB b σ T y X L`: `(X, L)` solves the reflected equation on `[0, T]`.

## Main results

* `IsReflectedSDESolution.ae_forall_nonneg`: the solution is nonnegative.
* `IsReflectedSDESolution.lintegral_runningSup_sq_ne_top`: from a square-integrable start,
  `E sup_{t ≤ T} X_t² < ∞` for every solution.
* `IsReflectedSDESolution.ae_forall_eq`: two solutions agree on `[0, T]`, together with their
  regulators, almost surely. The filtration is any, and no moment is assumed.
* `exists_isReflectedSDESolution`: existence for a square-integrable start, on a filtration that
  contains the null sets.

## References

* [Skorokhod, *Diffusion processes in a bounded region*][Skorokhod1961]
* [Lions, Sznitman, *SDEs with reflecting boundary conditions*][LionsSznitman1984]

## Tags

reflected SDE, Skorokhod problem, strong solution, pathwise uniqueness, second moment, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.ReflectedSDE

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto MathFinLib.ReflectedProcess
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ → ℝ}
  {σ : ℝ≥0 → ℝ → J → ℝ} {T K : ℝ≥0} {y : Ω → ℝ} {X X' L L' : ℝ≥0 → Ω → ℝ}

/-- **A solution of the equation `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ + dL`, `X₀ = y`, reflected at
zero, on `[0, T]`**: a pair of adapted processes with continuous paths such that, almost surely, the
integral equation holds at all times of `[0, T]` and `L` is the regulator of `X - L`. -/
structure IsReflectedSDESolution (hB : IsBrownianFamily B ℱ μ) (b : ℝ≥0 → ℝ → ℝ)
    (σ : ℝ≥0 → ℝ → J → ℝ) (T : ℝ≥0) (y : Ω → ℝ) (X L : ℝ≥0 → Ω → ℝ) : Prop where
  /-- `X` is adapted to `ℱ`. -/
  adapted : StronglyAdapted ℱ X
  /-- Every path of `X` is continuous. -/
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  /-- `L` is adapted to `ℱ`. -/
  regulator_adapted : StronglyAdapted ℱ L
  /-- Every path of `L` is continuous. -/
  regulator_continuous : ∀ ω, Continuous fun t ↦ L t ω
  /-- The drift is integrable in time on every path. -/
  drift : ∀ ω, IntegrableOn (fun s ↦ b s (X s ω)) (Ioc 0 T) timeMeasure
  /-- The diffusion coefficients are integrands of the local Itô integral. -/
  diffusion : ∀ j, PathwiseSquareIntegrable ℱ T fun s ω ↦ σ s (X s ω) j
  /-- The integral equation, on one event of full measure for all times. -/
  equation : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = y ω + ∫ s in Ioc 0 t, b s (X s ω) ∂timeMeasure
    + ∑ j, localItoMod (hB.filtered j) (diffusion j) t ω + L t ω
  /-- `L` is the regulator of the unreflected path `X - L`: it starts at zero, is nondecreasing,
  keeps `X` nonnegative and is constant while `X` is positive. -/
  regulator : ∀ᵐ ω ∂μ, IsRegulatorOn T (fun t ↦ X t ω - L t ω) fun t ↦ L t ω

omit [IsProbabilityMeasure μ] mΩ in
/-- The reflections of two paths with one coordinate are at most twice as far apart as the paths
have been. -/
private lemma enorm_reflection_sub_le {z z' : ℝ≥0 → Unit → ℝ} (hz : Continuous z)
    (hz' : Continuous z') (t : ℝ≥0) :
    ‖(fun _ : Unit ↦ z t () + runMax (fun s ↦ z s ()) t)
        - fun _ : Unit ↦ z' t () + runMax (fun s ↦ z' s ()) t‖ₑ
      ≤ 2 * runningSup (fun s ↦ z s - z' s) t := by
  rw [← eDist_eq_eNorm_sub]
  refine edist_pi_le_iff.2 fun _ ↦ ?_
  rw [eDist_eq_eNorm_sub]
  refine (reflectedProc_enorm_le (y := fun s ↦ z s ()) (y' := fun s ↦ z' s ()) (T := t)
    ((continuous_apply ()).comp hz).continuousOn ((continuous_apply ()).comp hz').continuousOn
    le_rfl).trans (mul_le_mul_right (iSup₂_le fun s hs ↦ ?_) _)
  exact (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (z s - z' s) ())).trans
    (enorm_le_runningSup (fun s ↦ z s - z' s) hs)

/-- The reflection of a path with one coordinate is at most twice as large as the path has
been. -/
private lemma enorm_reflection_le {z : ℝ≥0 → Unit → ℝ} (hz : Continuous z) (t : ℝ≥0) :
    ‖fun _ : Unit ↦ z t () + runMax (fun s ↦ z s ()) t‖ₑ ≤ 2 * runningSup z t := by
  have h1 : ‖(fun _ : Unit ↦ z t () + runMax (fun s ↦ z s ()) t)
        - fun _ : Unit ↦ (0 : ℝ) + runMax (fun _ ↦ 0) t‖ₑ ≤ 2 * runningSup (fun s ↦ z s - 0) t :=
    enorm_reflection_sub_le (z' := fun _ ↦ 0) hz continuous_const t
  rw [show (fun _ : Unit ↦ (0 : ℝ) + runMax (fun _ ↦ 0) t) = 0 by funext _; simp, sub_zero] at h1
  simpa only [sub_zero] using h1

namespace IsReflectedSDESolution

variable {hB : IsBrownianFamily B ℱ μ}

/-- The unreflected path is the result of a Picard step from `X`. -/
theorem isPicardStep (h : IsReflectedSDESolution hB b σ T y X L) :
    IsPicardStep hB (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T
      (fun ω _ ↦ y ω) (fun t ω _ ↦ X t ω) fun t ω _ ↦ X t ω - L t ω :=
  ⟨fun _ ↦ h.diffusion, h.equation.mono fun _ h1 t ht _ ↦ sub_eq_iff_eq_add.2 (h1 t ht)⟩

/-- **The solution is nonnegative**, almost surely at all times of `[0, T]`. -/
theorem ae_forall_nonneg (h : IsReflectedSDESolution hB b σ T y X L) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ X t ω :=
  h.regulator.mono fun ω h1 t ht ↦ by simpa only [sub_add_cancel] using h1.nonneg t ht

/-- **The regulator is the running maximum of the unreflected path.** -/
theorem ae_regulator_eq (h : IsReflectedSDESolution hB b σ T y X L) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, L t ω = runMax (fun s ↦ X s ω - L s ω) t :=
  h.regulator.mono fun ω h1 ↦
    h1.eq_runMax ((h.continuous ω).sub (h.regulator_continuous ω)).continuousOn

/-- **Pathwise uniqueness for the reflected equation**: two solutions from one start agree on
`[0, T]`, together with their regulators, almost surely. Nothing is assumed of the filtration, and
no moment of the solutions. -/
theorem ae_forall_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : LipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T
      K) (h : IsReflectedSDESolution hB b σ T y X L)
    (h' : IsReflectedSDESolution hB b σ T y X' L') :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X' t ω ∧ L t ω = L' t ω := by
  let U (t : ℝ≥0) (ω : Ω) (_ : Unit) : ℝ := X t ω - L t ω
  let U' (t : ℝ≥0) (ω : Ω) (_ : Unit) : ℝ := X' t ω - L' t ω
  have hU : StronglyAdapted ℱ U := fun t ↦ Measurable.stronglyMeasurable <|
    @Measurable.of_eval _ _ _ (_) _ _ fun _ ↦ ((h.adapted t).sub (h.regulator_adapted t)).measurable
  have hU' : StronglyAdapted ℱ U' := fun t ↦ Measurable.stronglyMeasurable <|
    @Measurable.of_eval _ _ _ (_) _ _ fun _ ↦
      ((h'.adapted t).sub (h'.regulator_adapted t)).measurable
  have hUc (ω : Ω) : Continuous fun t ↦ U t ω :=
    continuous_pi fun _ ↦ (h.continuous ω).sub (h.regulator_continuous ω)
  have hUc' (ω : Ω) : Continuous fun t ↦ U' t ω :=
    continuous_pi fun _ ↦ (h'.continuous ω).sub (h'.regulator_continuous ω)
  -- each solution is the reflection of its unreflected path
  have hbound : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖(fun _ : Unit ↦ X s ω) - fun _ : Unit ↦ X' s ω‖ₑ
      ≤ 2 * runningSup (fun r ↦ U r ω - U' r ω) s := by
    filter_upwards [h.ae_regulator_eq, h'.ae_regulator_eq] with ω h1 h2 s hs
    have h3 : ‖(fun _ : Unit ↦ X s ω - L s ω + runMax (fun r ↦ X r ω - L r ω) s)
          - fun _ : Unit ↦ X' s ω - L' s ω + runMax (fun r ↦ X' r ω - L' r ω) s‖ₑ
        ≤ 2 * runningSup (fun r ↦ U r ω - U' r ω) s :=
      enorm_reflection_sub_le (hUc ω) (hUc' ω) s
    rw [← h1 s hs, ← h2 s hs] at h3
    simpa only [sub_add_cancel] using h3
  have hmul (ω : Ω) (s : ℝ≥0) : (K : ℝ≥0∞) * (2 * runningSup (fun r ↦ U r ω - U' r ω) s)
      = ((K * 2 : ℝ≥0) : ℝ≥0∞) * (runningSup (fun r ↦ U r ω - U' r ω) s + (0 : ℝ≥0)) := by
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_zero, add_zero, mul_assoc]
  obtain ⟨hγ, heq⟩ := h.isPicardStep.exists_sub_eq hBc hc.pathIntegrableCoeff
    hc.pathIntegrableCoeff (fun ω ↦ continuous_pi fun _ ↦ h.continuous ω)
    (fun ω ↦ continuous_pi fun _ ↦ h'.continuous ω) h'.isPicardStep
  have key := lintegral_runningSup_sq_le_of_affine (T := T) (K := K * 2) (g := 0) hB hBc
    (D := fun t ω ↦ U t ω - U' t ω) (d := 0)
    (β := fun s ω ↦ (fun _ : Unit ↦ b s (X s ω)) - fun _ : Unit ↦ b s (X' s ω))
    (γ := fun s ω ↦ (fun _ : Unit ↦ σ s (X s ω)) - fun _ : Unit ↦ σ s (X' s ω))
    (fun t ↦ (hU t).sub (hU' t)) (fun ω ↦ (hUc ω).sub (hUc' ω)) hγ heq
    (hbound.mono fun ω h1 s hs ↦ ((enorm_sub_le_of_lipschitzWith (hc.lipschitz_drift s hs)
      (fun _ ↦ X s ω) fun _ ↦ X' s ω).trans (mul_le_mul_right (h1 s hs) _)).trans_eq (hmul ω s))
    (hbound.mono fun ω h1 s hs ↦ ((enorm_sub_le_of_lipschitzWith (hc.lipschitz_diffusion s hs)
      (fun _ ↦ X s ω) fun _ ↦ X' s ω).trans (mul_le_mul_right (h1 s hs) _)).trans_eq (hmul ω s))
  have hUU' := ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero
    (fun s ↦ ((hU s).mono (ℱ.le s)).aestronglyMeasurable)
    (fun s ↦ ((hU' s).mono (ℱ.le s)).aestronglyMeasurable) hUc hUc'
    (nonpos_iff_eq_zero.1 (key.trans_eq (by simp)))
  filter_upwards [hUU', h.regulator, h'.regulator] with ω h1 h2 h3 t ht
  have h4 (s : ℝ≥0) (hs : s ≤ T) : X' s ω - L' s ω = X s ω - L s ω :=
    (congrFun (h1 s hs) ()).symm
  have hc : ContinuousOn (fun t ↦ X t ω - L t ω) (Icc 0 T) :=
    ((h.continuous ω).sub (h.regulator_continuous ω)).continuousOn
  have h5 : L t ω = L' t ω :=
    (h2.eq_runMax hc t ht).trans ((h3.congr_left h4).eq_runMax hc t ht).symm
  exact ⟨by linarith [h4 t ht], h5⟩

/-- **The maximum of a solution has a second moment** when the start has:
`E sup_{t ≤ T} X_t² < ∞`, for every solution of the equation with Lipschitz coefficients. The
filtration is any. -/
theorem lintegral_runningSup_sq_ne_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hc : LipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T
      K) (h : IsReflectedSDESolution hB b σ T y X L) (hy : MemLp y 2 μ) :
    ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞ := by
  let U (t : ℝ≥0) (ω : Ω) (_ : Unit) : ℝ := X t ω - L t ω
  have hU : StronglyAdapted ℱ U := fun t ↦ Measurable.stronglyMeasurable <|
    @Measurable.of_eval _ _ _ (_) _ _ fun _ ↦ ((h.adapted t).sub (h.regulator_adapted t)).measurable
  have hUc (ω : Ω) : Continuous fun t ↦ U t ω :=
    continuous_pi fun _ ↦ (h.continuous ω).sub (h.regulator_continuous ω)
  have hbound : ∀ᵐ ω ∂μ, ∀ s ≤ T,
      ‖fun _ : Unit ↦ X s ω‖ₑ ≤ 2 * runningSup (fun r ↦ U r ω) s := by
    filter_upwards [h.ae_regulator_eq] with ω h1 s hs
    have h3 : ‖fun _ : Unit ↦ X s ω - L s ω + runMax (fun r ↦ X r ω - L r ω) s‖ₑ
        ≤ 2 * runningSup (fun r ↦ U r ω) s := enorm_reflection_le (hUc ω) s
    rw [← h1 s hs] at h3
    simpa only [sub_add_cancel] using h3
  have hgrow : ∀ᵐ ω ∂μ, ∀ s ≤ T, (K : ℝ≥0∞) * (‖fun _ : Unit ↦ X s ω‖ₑ + 1)
      ≤ ((K * 2 : ℝ≥0) : ℝ≥0∞) * (runningSup (fun r ↦ U r ω) s + (1 : ℝ≥0)) := by
    refine hbound.mono fun ω h1 s hs ↦ ?_
    calc (K : ℝ≥0∞) * (‖fun _ : Unit ↦ X s ω‖ₑ + 1)
        ≤ K * (2 * runningSup (fun r ↦ U r ω) s + 2 * 1) :=
          mul_le_mul_right (add_le_add (h1 s hs) (by norm_num)) _
      _ = ((K * 2 : ℝ≥0) : ℝ≥0∞) * (runningSup (fun r ↦ U r ω) s + (1 : ℝ≥0)) := by
          push_cast
          ring
  obtain ⟨hγ, heq⟩ := h.isPicardStep
  have key := lintegral_runningSup_sq_le_of_affine (T := T) (K := K * 2) (g := 1) hB hBc
    (D := U) (d := fun ω (_ : Unit) ↦ y ω) (β := fun s ω (_ : Unit) ↦ b s (X s ω))
    (γ := fun s ω (_ : Unit) ↦ σ s (X s ω)) hU hUc hγ heq
    (hgrow.mono fun ω h1 s hs ↦ (hc.enorm_drift_le hs fun _ : Unit ↦ X s ω).trans (h1 s hs))
    (hgrow.mono fun ω h1 s hs ↦ (hc.enorm_diffusion_le hs fun _ : Unit ↦ X s ω).trans (h1 s hs))
  have hy2 : ∫⁻ ω, ‖fun _ : Unit ↦ y ω‖ₑ ^ 2 ∂μ ≠ ∞ := by
    simpa only [enorm_unit] using (memLp_two_iff_lintegral hy.aestronglyMeasurable).1 hy
  have hUfin : ∫⁻ ω, runningSup (fun s ↦ U s ω) T ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hy2, by finiteness⟩) ENNReal.ofReal_ne_top) key
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 4) ENNReal.ofNat_ne_top hUfin) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono_ae (hbound.mono fun ω h1 ↦ ?_)
  have h2 : runningSup (fun s ↦ X s ω) T ≤ 2 * runningSup (fun r ↦ U r ω) T :=
    runningSup_le fun s hs ↦ (enorm_unit fun _ : Unit ↦ X s ω).symm.trans_le
      ((h1 s hs).trans (mul_le_mul_right (runningSup_mono _ hs) _))
  refine (pow_le_pow_left₀ zero_le h2 2).trans_eq ?_
  rw [mul_pow]
  norm_num

end IsReflectedSDESolution

/-- **Existence for the reflected equation.** Let the coefficients be Lipschitz on `[0, T]` and let
the filtration contain the null sets at time zero. From every square-integrable start `y ≥ 0` that
is known at time zero there is a solution. -/
theorem exists_isReflectedSDESolution
    (hc : LipschitzCoeff (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) (fun t x _ ↦ σ t (x ())) T
      K) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : Measurable[ℱ 0] y) (hy2 : MemLp y 2 μ)
    (hy0 : ∀ᵐ ω ∂μ, 0 ≤ y ω) : ∃ X L, IsReflectedSDESolution hB b σ T y X L := by
  have hcp := hc.pathIntegrableCoeff
  let v (ω : Ω) (_ : Unit) : ℝ := y ω
  have hv : Measurable[ℱ 0] v := @Measurable.of_eval _ _ _ (ℱ 0) _ _ fun _ ↦ hy
  -- the reflection of a process
  let Γ (Z : ℝ≥0 → Ω → Unit → ℝ) (t : ℝ≥0) (ω : Ω) (_ : Unit) : ℝ :=
    Z t ω () + runMax (fun s ↦ Z s ω ()) t
  have heval {Z : ℝ≥0 → Ω → Unit → ℝ} (hZ : StronglyAdapted ℱ Z) :
      StronglyAdapted ℱ fun t ω ↦ Z t ω () := fun t ↦
    ((measurable_pi_apply ()).comp (hZ t).measurable).stronglyMeasurable
  have hΓ {Z : ℝ≥0 → Ω → Unit → ℝ} (hZ : StronglyAdapted ℱ Z) : StronglyAdapted ℱ (Γ Z) := fun t ↦
    Measurable.stronglyMeasurable <| @Measurable.of_eval _ _ _ (_) _ _ fun _ ↦
      (stronglyAdapted_reflectedProc (heval hZ) t).measurable
  have hΓc {Z : ℝ≥0 → Ω → Unit → ℝ} (hZ : ∀ ω, Continuous fun t ↦ Z t ω) (ω : Ω) :
      Continuous fun t ↦ Γ Z t ω :=
    continuous_pi fun _ ↦ continuous_reflectedProc ((continuous_apply ()).comp (hZ ω))
  -- the step from the reflection of the argument
  have hlip {Z Y Z' Y' : ℝ≥0 → Ω → Unit → ℝ} (hZ : StronglyAdapted ℱ Z)
      (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hY : StronglyAdapted ℱ Y)
      (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
      (h : IsPicardStep hB (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ())) (fun t x _ ↦ σ t (x ()))
        T v (Γ Z) Z')
      (h' : IsPicardStep hB (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
        (fun t x _ ↦ σ t (x ())) T v (Γ Y) Y') (t : ℝ≥0) (ht : t ≤ T) :
      ∫⁻ ω, runningSup (fun s ↦ Z' s ω - Y' s ω) t ^ 2 ∂μ
        ≤ ((stepConst Unit J T K * 4 : ℝ≥0) : ℝ≥0∞) * ∫⁻ r in Ioc 0 t,
          ∫⁻ ω, runningSup (fun s ↦ Z s ω - Y s ω) r ^ 2 ∂μ ∂timeMeasure := by
    refine (h.lintegral_sub_sq_le hBc hc (hΓ hZ) (hΓc hZc) (hΓ hY) (hΓc hYc) h' ht).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun r ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun ω ↦ (pow_le_pow_left₀ zero_le
      (enorm_reflection_sub_le (hZc ω) (hYc ω) r) 2).trans_eq ?_
    rw [mul_pow]
    norm_num
  have hstart (s : ℝ≥0) (ω : Ω) : ‖Γ (fun _ ↦ v) s ω‖ₑ ≤ 2 * ‖v ω‖ₑ := by
    have h1 : ‖fun _ : Unit ↦ y ω + runMax (fun _ ↦ y ω) s‖ₑ ≤ 2 * runningSup (fun _ ↦ v ω) s :=
      enorm_reflection_le (z := fun _ ↦ v ω) continuous_const s
    exact h1.trans (mul_le_mul_right (runningSup_le fun _ _ ↦ le_rfl) _)
  have hv2 : ∫⁻ ω, ‖v ω‖ₑ ^ 2 ∂μ ≠ ∞ := by
    simpa only [v, enorm_unit] using (memLp_two_iff_lintegral hy2.aestronglyMeasurable).1 hy2
  have hfin : stepConst Unit J T K * ∫⁻ ω, ∫⁻ s in Ioc 0 T, (‖Γ (fun _ ↦ v) s ω‖ₑ + 1) ^ 2
      ∂timeMeasure ∂μ ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦
      setLIntegral_mono' measurableSet_Ioc fun s _ ↦ (pow_le_pow_left₀ zero_le
        (add_le_add (hstart s ω) le_rfl) 2).trans (sq_add_two_le _ 1)))
    simp only [setLIntegral_const, timeMeasure_Ioc, add_mul, mul_pow]
    rw [lintegral_add_right _ measurable_const, lintegral_mul_const' _ _ (by finiteness),
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ (by finiteness),
      lintegral_const, measure_univ]
    finiteness
  obtain ⟨U, U', hU, hUc, ⟨hσ, heq⟩, hUU'⟩ := exists_fixedPoint_of_lintegral_runningSup_sub_sq_le
    (T := T) (μ := μ) (c := stepConst Unit J T K * 4)
    (R := fun Z ↦ IsPicardStep hB (fun t (x : Unit → ℝ) (_ : Unit) ↦ b t (x ()))
      (fun t x _ ↦ σ t (x ())) T v (Γ Z)) h0
    (fun _ hZ hZc ↦ exists_isPicardStep h0 hB hBc hcp hv (hΓ hZ) (hΓc hZc))
    (fun _ _ _ _ hZ hZc hY hYc h h' ↦ hlip hZ hZc hY hYc h h')
    (Z₀ := fun _ ↦ v) (fun t ↦ (hv.mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable)
    (fun _ ↦ continuous_const) fun _ h ↦ ne_top_of_le_ne_top hfin
      (h.lintegral_sub_start_sq_le hBc hc (hΓc fun _ ↦ continuous_const))
  -- the reflection of the fixed point, and its regulator
  have hU1 (ω : Ω) : Continuous fun t ↦ U t ω () := (continuous_apply ()).comp (hUc ω)
  have hstart' : U' 0 =ᵐ[μ] v := ae_eq_start_of_equation
    (β := fun s ω (_ : Unit) ↦ b s (Γ U s ω ())) (γ := fun s ω (_ : Unit) ↦ σ s (Γ U s ω ()))
    hB hBc hσ heq
  exact ⟨fun t ω ↦ U t ω () + runMax (fun s ↦ U s ω ()) t, fun t ω ↦ runMax (fun s ↦ U s ω ()) t,
    { adapted := stronglyAdapted_reflectedProc (heval hU)
      continuous := fun ω ↦ continuous_reflectedProc (hU1 ω)
      regulator_adapted := stronglyAdapted_runMax (heval hU)
      regulator_continuous := fun ω ↦ continuous_runMax (hU1 ω)
      drift := fun ω ↦ hcp.drift (hΓc hUc ω) ()
      diffusion := hσ ()
      equation := by
        filter_upwards [heq, hUU'] with ω h1 h2 t ht
        exact congrArg (· + runMax (fun s ↦ U s ω ()) t)
          ((congrFun (h2 t ht) ()).trans (h1 t ht ()))
      regulator := by
        filter_upwards [hUU', hstart', hy0] with ω h1 h2 h3
        have h4 : U 0 ω () = y ω := (congrFun (h1 0 zero_le) ()).trans (congrFun h2 ())
        exact (isRegulatorOn_runMax (hU1 ω).continuousOn (h3.trans_eq h4.symm)).congr_left
          fun t _ ↦ (add_sub_cancel_right _ _).symm }⟩

end MathFinLib.ReflectedSDE
