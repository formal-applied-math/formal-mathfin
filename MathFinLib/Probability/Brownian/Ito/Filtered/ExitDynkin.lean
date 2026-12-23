/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoJet
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoUntilExit
public import MathFinLib.Probability.Brownian.SDE.WeakSolution
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Dynkin's inequality up to the exit from an open set

Let `X` be a continuous adapted process in `ℝ^ι` that solves `dX = A(X) dt + S(X) dB` as long as it
stays in an open set `U`; what it does afterwards is arbitrary. The coefficients are continuous,
with no growth or Lipschitz condition. A function `g` that is `C²` on `U` satisfies Dynkin's
inequality in both directions, by the sign of its drift, the `generator` at `g`. The Brownian
motions have continuous paths.

* If the drift is nonnegative on a compact `K ⊆ U` that contains the starting point, and `V ⊆ K` is
  open, then `g(X_0) ≤ E g(X_τ)` for the exit time `τ` of `V`, capped at the horizon. If moreover
  `g ≤ 0` on `K \ V`, the right side is at most `C · P(X ∈ V on [0, T])` for every bound `C` of `g`
  on `V` at time `T`. So a function that is a subsolution up to the exit from `V` is a lower bound
  for a probability.
* If `g` is nonnegative and its drift nonpositive on all of `U`, and the starting point is in `U`,
  then the mean of `g(X_T)` over the paths that stay in `U` is at most `g(X_0)`. No integrability is
  assumed: the inequality holds up to the exit from each compact, and Fatou's lemma removes the
  compact.

## Main definitions

* `IsSolutionIn`: the process solves the equation while it is in `U`.

## Main results

* `ito_at_stop`: Itô's formula at a bounded stopping time, with a remainder of mean zero.
* `measurable_exit`: the value at the exit from an open set is measurable.
* `IsSolutionIn.le_mul_measureReal`: the lower bound from a subsolution.
* `IsSolutionIn.lintegral_le`: the upper bound from a nonnegative supersolution.
* `SolvesSDE.isSolutionIn`: a solution on `[0, ∞)` is a solution up to the exit from any set.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Dynkin formula, exit time, subsolution, supersolution, local supermartingale, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonCovariation
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- A local Itô integral, stopped while its integrand is bounded by `C`, has mean zero. -/
theorem integral_localItoMod_stop {W σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : PathwiseSquareIntegrable ℱ T σ)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T) {C : ℝ}
    (hC : ∀ ω s, 0 < s → s ≤ τ ω → |σ s ω| ≤ C) :
    Integrable (fun ω ↦ localItoMod hW hσ (τ ω) ω) μ ∧ ∫ ω, localItoMod hW hσ (τ ω) ω ∂μ = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (C ^ 2 * T)
  have hle (ω : Ω) : τ ω ≤ energyStop T σ n ω := by
    refine le_energyStop_of_lt hσ n (hτT ω) (lt_of_le_of_lt ?_ (lt_add_one _))
    refine le_trans ?_ hn
    have hsub : Set.Iic (τ ω) ∩ Set.Ioc 0 T = Set.Ioc 0 (τ ω) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans (hτT ω)⟩⟩
    rw [energy, timeMeasureT, Measure.restrict_restrict measurableSet_Iic, hsub]
    have hfin : timeMeasure (Set.Ioc 0 (τ ω)) < ∞ := by
      rw [timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top
    have h := norm_setIntegral_le_of_norm_le_const (μ := timeMeasure) (f := fun s ↦ σ s ω ^ 2)
      (C := C ^ 2) hfin fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC ω s hs.1 hs.2) 2
    refine (le_abs_self _).trans (h.trans ?_)
    rw [measureReal_def, timeMeasure_Ioc, ENNReal.toReal_ofReal (by simp)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
    simpa using hτT ω
  have hM := martingale_stoppedLocalItoMod_of_le_energyStop hW hWc hσ n hτ hle
  have hT : stoppedProcess (localItoMod hW hσ) (fun ω ↦ (τ ω : WithTop ℝ≥0)) T
      = fun ω ↦ localItoMod hW hσ (τ ω) ω := by
    funext ω
    rw [stoppedProcess, ← WithTop.coe_min, MathFinLib.coe_untopA, min_eq_right (hτT ω)]
  have h0 : stoppedProcess (localItoMod hW hσ) (fun ω ↦ (τ ω : WithTop ℝ≥0)) 0
      = localItoMod hW hσ 0 := by
    funext ω
    rw [stoppedProcess, ← WithTop.coe_min, MathFinLib.coe_untopA, min_eq_left zero_le]
  refine ⟨hT ▸ hM.integrable T, ?_⟩
  have h1 := hM.setIntegral_eq (zero_le (a := T)) (MeasurableSet.univ (α := Ω))
  rw [setIntegral_univ, setIntegral_univ, hT, h0,
    integral_congr_ae (localItoMod_zero_ae hW hWc hσ)] at h1
  simpa using h1.symm

/-- **Itô's formula at a bounded stopping time** before which the noise matrix is bounded, from a
start that is known at time zero: the stochastic term is integrable with mean zero. -/
theorem ito_at_stop (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {y : ι → Ω → ℝ} (hy : ∀ i, Measurable[ℱ 0] (y i))
    {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T) {C : ℝ}
    (hC : ∀ i j ω s, 0 < s → s ≤ τ ω → |b i j s ω| ≤ C) :
    let Y := localState (T := T) hB y a
      (fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j))
    ∃ M : Ω → ℝ, Integrable M μ ∧ ∫ ω, M ω ∂μ = 0 ∧ ∀ᵐ ω ∂μ,
      f (fun i ↦ Y i (τ ω) ω) = f (fun i ↦ y i ω) + ∫ s in Set.Ioc 0 (τ ω),
        generator (fun i ↦ a i s ω) (fun i k ↦ ∑ m, b i m s ω * b k m s ω) f (fun i ↦ Y i s ω)
          ∂timeMeasure
        + M ω := by
  intro Y
  obtain ⟨hW, hIto⟩ := ito_formula_localState (T := T) hB hBc hy ha haCont hb hbCont hf
  have hM (i : ι) (j : J) := integral_localItoMod_stop (hB.filtered j) (hBc j) (hW i j) hτ hτT
    (C := C₁ * C) fun ω s h0 hs ↦ by
      rw [abs_mul]
      exact mul_le_mul (hf.abs_pd_le i _) (hC i j ω s h0 hs) (abs_nonneg _) hf.nonneg₁
  refine ⟨fun ω ↦ ∑ i, ∑ j, localItoMod (hB.filtered j) (hW i j) (τ ω) ω,
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hM i j).1, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hM i j).1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hM i j).1]
    exact Finset.sum_eq_zero fun j _ ↦ (hM i j).2
  · filter_upwards [hIto] with ω h
    exact h (τ ω) (hτT ω)

/-- The process `X` starts at `y` and solves `dX = A(X) dt + S(X) dB` on `[0, T]` as long as it is
in the set `U`. The equation holds almost surely, at all times up to and including the exit from
`U`; what `X` does afterwards is not restricted. The coefficients do not depend on time. -/
structure IsSolutionIn (hB : IsBrownianFamily B ℱ μ) {A : (ι → ℝ) → ι → ℝ} {S : (ι → ℝ) → ι → J → ℝ}
    (hA : ∀ i, Continuous fun x ↦ A x i) (hS : ∀ i j, Continuous fun x ↦ S x i j)
    (U : Set (ι → ℝ)) (T : ℝ≥0) (y : ι → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) : Prop where
  adapted : ∀ t, StronglyMeasurable[ℱ t] (X t)
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  initial : ∀ ω, X 0 ω = y
  equation : ∀ᵐ ω ∂μ, ∀ t ≤ T, (∀ s < t, X s ω ∈ U) → ∀ i,
    X t ω i = localState (T := T) hB (fun i _ ↦ y i) (fun i t ω ↦ A (X t ω) i)
      (b := fun i j t ω ↦ S (X t ω) i j) (fun i j ↦ PathwiseSquareIntegrable.ofContinuous
        (fun t ↦ (hS i j).comp_stronglyMeasurable (adapted t))
        (fun ω ↦ (hS i j).comp (continuous ω))) i t ω

omit [Fintype ι] [DecidableEq ι] in
/-- A solution of `dX = A(X) dt + S(X) dB` on `[0, ∞)` that starts at `y` is a solution up to the
exit from any set. So the comparison theorems of this file hold for it. For Lipschitz coefficients
`IsLipschitzCoeff.exists_solvesSDE_forall_start` gives such a solution. -/
theorem _root_.MathFinLib.FilteredIto.SolvesSDE.isSolutionIn {hB : IsBrownianFamily B ℱ μ}
    {A : (ι → ℝ) → ι → ℝ} {S : (ι → ℝ) → ι → J → ℝ} {X : Ω → C(ℝ≥0, ι → ℝ)}
    (h : SolvesSDE hB (fun _ ↦ A) (fun _ ↦ S) X) (hA : ∀ i, Continuous fun x ↦ A x i)
    (hS : ∀ i j, Continuous fun x ↦ S x i j) (U : Set (ι → ℝ)) (T : ℝ≥0) {y : ι → ℝ}
    (hy : ∀ ω, X ω 0 = y) : IsSolutionIn hB hA hS U T y fun t ω ↦ X ω t where
  adapted := (h T).adapted
  continuous ω := (X ω).continuous
  initial := hy
  equation := by
    filter_upwards [(h T).equation] with ω hω t ht _ i
    simpa only [localState, AdaptedDrift.driftPath, hy ω] using hω t ht i

/-- The value of a continuous adapted process at its exit from an open set, capped at `T`, is
measurable. -/
theorem measurable_exit {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E} {V : Set E}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hV : IsOpen V) : Measurable fun ω ↦ X (exitCap T X V ω) ω := by
  have hτ : Measurable (exitCap T X V) := measurable_of_Iic fun r ↦
    ℱ.le r _ (isStop_exitCap hV hX hXc r)
  have hj : Measurable (Function.uncurry X) := measurable_uncurry_of_continuous_of_measurable
    hXc fun t ↦ ((hX t).mono (ℱ.le t)).measurable
  exact hj.comp (hτ.prodMk measurable_id)

namespace IsSolutionIn

variable {hB : IsBrownianFamily B ℱ μ} {A : (ι → ℝ) → ι → ℝ} {S : (ι → ℝ) → ι → J → ℝ}
  {hA : ∀ i, Continuous fun x ↦ A x i} {hS : ∀ i j, Continuous fun x ↦ S x i j}
  {U V K : Set (ι → ℝ)} {y : ι → ℝ} {X : ℝ≥0 → Ω → ι → ℝ} {g : (ι → ℝ) → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem integrable_exit [Finite ι] (hX : IsSolutionIn hB hA hS U T y X) (hV : IsOpen V)
    (hK : IsCompact K) (hVK : V ⊆ K) (hy : y ∈ K) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun ω ↦ f (X (exitCap T X V ω) ω)) μ := by
  cases nonempty_fintype ι
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp
    (measurable_exit hX.adapted hX.continuous hV)).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC _ (mem_of_le_exitCap (hX.continuous ω) hK.isClosed hVK
      ((hX.initial ω).symm ▸ hy) le_rfl))

/-- **Dynkin's inequality.** Let the Brownian motions have continuous paths, let `g` be `C²` on the
open `U`, and let the compact `K ⊆ U` contain the starting point. If the drift of `g` is nonnegative
on `K`, then `g(X_0) ≤ E g(X_τ)` for the exit time `τ` from an open `V ⊆ K`, capped at `T`. The
drift is needed only on a set `D` that no path leaves before `T`. -/
theorem le_integral_exit (hX : IsSolutionIn hB hA hS U T y X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K)
    (hVK : V ⊆ K) (hKU : K ⊆ U) (hy : y ∈ K) {D : Set (ι → ℝ)} (hD : ∀ ω, ∀ t ≤ T, X t ω ∈ D)
    (hg : ∀ x ∈ U, ContDiffAt ℝ 2 g x) (hd : ∀ x ∈ K, x ∈ D →
      0 ≤ generator (A x) (fun i k ↦ ∑ m, S x i m * S x k m) g x) :
    Integrable (fun ω ↦ g (X (exitCap T X V ω) ω)) μ ∧
      g y ≤ ∫ ω, g (X (exitCap T X V ω) ω) ∂μ := by
  obtain ⟨f, C₁, C₂, hf, hfg⟩ := exists_itoTest_eventuallyEq hU hK hKU hg
  set τ := exitCap T X V
  have hmem (ω : Ω) {s : ℝ≥0} (hs : s ≤ τ ω) : X s ω ∈ K :=
    mem_of_le_exitCap (hX.continuous ω) hK.isClosed hVK ((hX.initial ω).symm ▸ hy) hs
  have hbound (i : ι) (j : J) : ∃ C, ∀ x ∈ K, ‖S x i j‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hS i j).continuousOn
  choose C hC using hbound
  have hC0 (i : ι) (j : J) : 0 ≤ C i j := (norm_nonneg _).trans (hC i j y hy)
  obtain ⟨M, hMi, hM0, hM⟩ := ito_at_stop (T := T) hB hBc (y := fun i _ ↦ y i)
    (fun _ ↦ measurable_const) (a := fun i t ω ↦ A (X t ω) i)
    (b := fun i j t ω ↦ S (X t ω) i j)
    (fun i t ↦ (hA i).comp_stronglyMeasurable (hX.adapted t))
    (fun i ω ↦ (hA i).comp (hX.continuous ω))
    (fun i j t ↦ (hS i j).comp_stronglyMeasurable (hX.adapted t))
    (fun i j ω ↦ (hS i j).comp (hX.continuous ω)) hf
    (isStop_exitCap hV hX.adapted hX.continuous) (exitCap_le X V) (C := ∑ i, ∑ j, C i j)
    fun i j ω s _ hs ↦ (hC i j _ (hmem ω hs)).trans <|
      (Finset.single_le_sum (fun j _ ↦ hC0 i j) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun i ↦ ∑ j, C i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC0 i j) (Finset.mem_univ i)
  have hfi := hX.integrable_exit hV hK hVK hy hf.contDiff.continuous
  have heq (ω : Ω) : f (X (τ ω) ω) = g (X (τ ω) ω) := (hfg _ (hmem ω le_rfl)).eq_of_nhds
  have hle : ∀ᵐ ω ∂μ, g y + M ω ≤ f (X (τ ω) ω) := by
    filter_upwards [hM, hX.equation] with ω h1 h2
    have h3 {s : ℝ≥0} (hs : s ≤ τ ω) := funext <| h2 s (hs.trans (exitCap_le X V ω))
      fun r hr ↦ hKU (hVK (mem_of_lt_exitCap (hr.trans_le hs)))
    have h4 := (congrArg f (h3 le_rfl)).trans h1
    rw [h4, ← (hfg y hy).eq_of_nhds]
    have h5 : 0 ≤ ∫ s in Set.Ioc 0 (τ ω), generator (fun i ↦ A (X s ω) i)
        (fun i k ↦ ∑ m, S (X s ω) i m * S (X s ω) k m) f
        (fun i ↦ localState (T := T) hB (fun i _ ↦ y i) (fun i t ω ↦ A (X t ω) i)
          (b := fun i j t ω ↦ S (X t ω) i j)
          (fun i j ↦ PathwiseSquareIntegrable.ofContinuous
            (fun t ↦ (hS i j).comp_stronglyMeasurable (hX.adapted t))
            (fun ω ↦ (hS i j).comp (hX.continuous ω))) i s ω) ∂timeMeasure := by
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      rw [← h3 hs.2]
      exact (hd _ (hmem ω hs.2) (hD ω s (hs.2.trans (exitCap_le X V ω)))).trans_eq
        (generator_congr _ _ (hfg _ (hmem ω hs.2))).symm
    linarith
  refine ⟨hfi.congr (ae_of_all _ heq), ?_⟩
  calc g y = ∫ ω, (g y + M ω) ∂μ := by
        rw [integral_add (integrable_const _) hMi, hM0]; simp
    _ ≤ ∫ ω, f (X (τ ω) ω) ∂μ := integral_mono_ae ((integrable_const _).add hMi) hfi hle
    _ = ∫ ω, g (X (τ ω) ω) ∂μ := integral_congr_ae (ae_of_all _ heq)

/-- **A subsolution bounds a probability from below.** Let the Brownian motions have continuous
paths, let `g` be `C²` on the open `U`, and let the compact `K ⊆ U` contain the starting point. Let
the drift of `g` be nonnegative on `K`, let `g ≤ 0` on `K` outside the open `V ⊆ K`, and let `g ≤ C`
at time `T` on the paths that are in `V`. Then `g(X_0) ≤ C P(X ∈ V on [0, T])`. Both conditions on
`K` are needed only on a set `D` that no path leaves before `T`. -/
theorem le_mul_measureReal (hX : IsSolutionIn hB hA hS U T y X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K)
    (hVK : V ⊆ K) (hKU : K ⊆ U) (hy : y ∈ K) {D : Set (ι → ℝ)} (hD : ∀ ω, ∀ t ≤ T, X t ω ∈ D)
    (hg : ∀ x ∈ U, ContDiffAt ℝ 2 g x) (hd : ∀ x ∈ K, x ∈ D →
      0 ≤ generator (A x) (fun i k ↦ ∑ m, S x i m * S x k m) g x)
    (h0 : ∀ x ∈ K, x ∈ D → x ∉ V → g x ≤ 0)
    {C : ℝ} (hC : ∀ ω, X T ω ∈ V → g (X T ω) ≤ C) :
    g y ≤ C * μ.real {ω | ∀ s ≤ T, X s ω ∈ V} := by
  obtain ⟨hi, hle⟩ := hX.le_integral_exit hBc hU hV hK hVK hKU hy hD hg hd
  have hmeas : MeasurableSet {ω | ∀ s ≤ T, X s ω ∈ V} := ℱ.le T _
    (MathFinLib.measurableSet_forall_mem_of_isOpen (fun t ↦ (hX.adapted t).measurable)
      hX.continuous hV T)
  refine hle.trans ?_
  have hb (ω : Ω) : g (X (exitCap T X V ω) ω)
      ≤ {ω | ∀ s ≤ T, X s ω ∈ V}.indicator (fun _ ↦ C) ω := by
    rcases exitCap_cases (T := T) hV (hX.continuous ω) with ⟨h1, h2⟩ | h1
    · rw [h1, Set.indicator_of_mem (show ω ∈ {ω | ∀ s ≤ T, X s ω ∈ V} from h2)]
      exact hC ω (h2 T le_rfl)
    · rw [Set.indicator_of_notMem fun h2 : ∀ s ≤ T, X s ω ∈ V ↦ h1 (h2 _ (exitCap_le X V ω))]
      exact h0 _ (mem_of_le_exitCap (hX.continuous ω) hK.isClosed hVK
        ((hX.initial ω).symm ▸ hy) le_rfl) (hD ω _ (exitCap_le X V ω)) h1
  refine (integral_mono hi ((integrable_const C).indicator hmeas) hb).trans_eq ?_
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_comm]

/-- **A nonnegative supersolution bounds an expectation from above.** Let the Brownian motions have
continuous paths and let the open set `U` contain the starting point. If `g` is `C²` and nonnegative
on `U` and its drift is nonpositive there, then `E[g(X_T); X ∈ U on [0, T]] ≤ g(X_0)`. -/
theorem lintegral_le (hX : IsSolutionIn hB hA hS U T y X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hU : IsOpen U) (hy : y ∈ U)
    (hg : ∀ x ∈ U, ContDiffAt ℝ 2 g x) (hg0 : ∀ x ∈ U, 0 ≤ g x)
    (hd : ∀ x ∈ U, generator (A x) (fun i k ↦ ∑ m, S x i m * S x k m) g x ≤ 0) :
    ∫⁻ ω in {ω | ∀ s ≤ T, X s ω ∈ U}, ENNReal.ofReal (g (X T ω)) ∂μ ≤ ENNReal.ofReal (g y) := by
  -- an exhaustion of `U` by open sets with compact closure
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E : CompactExhaustion U := default
  let V : ℕ → Set (ι → ℝ) := fun n ↦ Subtype.val '' interior (E n)
  let K : ℕ → Set (ι → ℝ) := fun n ↦ Subtype.val '' (E n : Set U)
  have hV (n : ℕ) : IsOpen (V n) := hU.isOpenMap_subtype_val _ isOpen_interior
  have hK (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hVK (n : ℕ) : V n ⊆ K n := Set.image_mono interior_subset
  have hKU (n : ℕ) : K n ⊆ U := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have hKV (n : ℕ) : K n ⊆ V (n + 1) := Set.image_mono (E.subset_interior_succ n)
  have hKm {m n : ℕ} (hmn : m ≤ n) : K m ⊆ K n := Set.image_mono (E.subset hmn)
  obtain ⟨n₀, hn₀⟩ : ∃ n, y ∈ K n := by
    obtain ⟨n, hn⟩ := E.exists_mem ⟨y, hy⟩
    exact ⟨n, _, hn, rfl⟩
  let G : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (g (X (exitCap T X (V n) ω) ω))
  have hG (n : ℕ) (hn : n₀ ≤ n) : AEMeasurable (G n) μ ∧ ∫⁻ ω, G n ω ∂μ ≤ ENNReal.ofReal (g y) := by
    have hyK := hKm hn hn₀
    obtain ⟨hi, hle⟩ := hX.le_integral_exit (g := fun z ↦ -g z) hBc hU (hV n) (hK n) (hVK n)
      (hKU n) hyK (D := Set.univ) (fun _ _ _ ↦ trivial) (fun x hx ↦ (hg x hx).neg) fun x hx _ ↦ by
        rw [generator_neg]; exact neg_nonneg.2 (hd x (hKU n hx))
    rw [integral_neg, neg_le_neg_iff] at hle
    have hi' : Integrable (fun ω ↦ g (X (exitCap T X (V n) ω) ω)) μ := by simpa using hi.neg
    refine ⟨hi'.aestronglyMeasurable.aemeasurable.ennreal_ofReal, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun ω ↦ hg0 _ (hKU n
      (mem_of_le_exitCap (hX.continuous ω) (hK n).isClosed (hVK n)
        ((hX.initial ω).symm ▸ hyK) le_rfl)))]
    exact ENNReal.ofReal_le_ofReal hle
  -- a path that stays in `U` stays in one of the compacts
  have hev (ω : Ω) (hω : ∀ s ≤ T, X s ω ∈ U) :
      ∀ᶠ n in atTop, G (n + n₀) ω = ENNReal.ofReal (g (X T ω)) := by
    let p : Set.Icc (0 : ℝ≥0) T → U := fun s ↦ ⟨X s ω, hω s s.2.2⟩
    have hp : Continuous p :=
      ((hX.continuous ω).comp continuous_subtype_val).subtype_mk _
    obtain ⟨N, hN⟩ := E.exists_superset_of_isCompact (isCompact_range hp)
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hin : ∀ s ≤ T, X s ω ∈ V (n + n₀) := fun s hs ↦ by
      have h1 : X s ω ∈ K N := ⟨p ⟨s, zero_le, hs⟩, hN ⟨_, rfl⟩, rfl⟩
      have h2 : n + n₀ = (n + n₀ - 1) + 1 := by omega
      rw [h2]
      exact hKV _ (hKm (by omega) h1)
    have hT : exitCap T X (V (n + n₀)) ω = T := by
      rcases exitCap_cases (T := T) (hV (n + n₀)) (hX.continuous ω) with h | h
      · exact h.1
      · exact absurd (hin _ (exitCap_le X _ ω)) h
    simp only [G, hT]
  calc ∫⁻ ω in {ω | ∀ s ≤ T, X s ω ∈ U}, ENNReal.ofReal (g (X T ω)) ∂μ
      ≤ ∫⁻ ω in {ω | ∀ s ≤ T, X s ω ∈ U}, liminf (fun n ↦ G (n + n₀) ω) atTop ∂μ := by
        refine setLIntegral_mono_ae' ?_ (ae_of_all _ fun ω hω ↦ ?_)
        · exact ℱ.le T _ (MathFinLib.measurableSet_forall_mem_of_isOpen
            (fun t ↦ (hX.adapted t).measurable) hX.continuous hU T)
        · exact (Tendsto.liminf_eq (tendsto_const_nhds.congr'
            ((hev ω hω).mono fun n hn ↦ hn.symm))).ge
    _ ≤ ∫⁻ ω, liminf (fun n ↦ G (n + n₀) ω) atTop ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ liminf (fun n ↦ ∫⁻ ω, G (n + n₀) ω ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hG _ (Nat.le_add_left _ _)).1
    _ ≤ ENNReal.ofReal (g y) := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hG _ (Nat.le_add_left _ _)).2

end IsSolutionIn
end MathFinLib.FilteredIto.CommonIto
