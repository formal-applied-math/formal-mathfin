/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonClock

/-!
# Itô's formula with locally square-integrable continuous diffusion coefficients

On a given Brownian filtration, construct the state from a time-zero measurable initial
variable, the drift path of a continuous adapted rate and predictable localized integrals
against a finite Brownian family. The coefficients may have arbitrarily large pathwise bounds.
The Itô formula for a bounded-derivative test holds simultaneously throughout the finite
horizon. The proof uses the square-integrable family formula for deterministically clipped
coefficients. Before each clipping level is reached, the states, time integrals and local
stochastic integrals coincide by stopping-time locality.

## Main definitions

* `localState`: the finite-dimensional state driven by the predictable localized Brownian integrals.

## Main results

* `localState_contProcess`
* `ito_formula_localState`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

Itô formula, localisation, Brownian family, predictable integrands, MSC 60H05, MSC 60G44
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.CommonClock
  MathFinLib.FilteredIto.CommonCovariation MathFinLib.FilteredIto.CommonRiemann
  MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonContinuous
open MathFinLib.AdaptedDrift (driftPath stronglyAdapted_driftPath_of_continuous)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {ι J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}

/-- An Itô state constructed using local Brownian integration of pathwise finite-energy
coefficients. -/
def localState (hB : IsBrownianFamily B ℱ μ) (y : ι → Ω → ℝ) (a : ι → ℝ≥0 → Ω → ℝ)
    (hb : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j)) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  y i ω + driftPath (a i) t ω + ∑ j, localItoMod (hB.filtered j) (hb i j) t ω

/-- The locally integrated state is adapted and predictable, with a.s. continuous paths. -/
theorem localState_contProcess (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j)) (i : ι) :
    ContProcess ℱ μ T (localState hB y a hb i) := by
  have hyP : IsStronglyPredictable ℱ (fun _ ↦ y i) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun t ↦ (hy i).stronglyMeasurable.mono (ℱ.mono (zero_le (a := t))))
      (fun _ _ ↦ continuousWithinAt_const)
  have haC (ω : Ω) : Continuous fun t ↦ driftPath (a i) t ω := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact (continuousOn_primitive (T := t + 1) (haCont i ω).continuousOn).continuousAt
      (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨zero_le, hs.le⟩)
  have haP : IsStronglyPredictable ℱ (driftPath (a i)) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (stronglyAdapted_driftPath_of_continuous (ha i) (haCont i))
      (fun ω _ ↦ (haC ω).continuousWithinAt)
  have hSum : IsStronglyPredictable ℱ
      (fun t ω ↦ ∑ j, localItoMod (hB.filtered j) (hb i j) t ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hb i j)
  refine contProcess_of_predictable ((hyP.add haP).add hSum) ?_
  filter_upwards [ae_all_iff.mpr fun j ↦
    localItoMod_continuousOn (hB.filtered j) (hBc j) (hb i j)] with ω hω
  exact (continuousOn_const.add (haC ω).continuousOn).add
    (continuousOn_finsetSum _ fun j _ ↦ hω j)

section Formula
variable [Fintype ι] [DecidableEq ι]

private def coeffAmplitude (b : ι → J → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, |b i j t ω|

private def coeffStop (T : ℝ≥0) (b : ι → J → ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (min (T : WithTop ℝ≥0) (hittingAfter (coeffAmplitude b) (Set.Ici (n : ℝ)) 0 ω)).untopA

private theorem coe_coeffStop (n : ℕ) (ω : Ω) :
    (coeffStop T b n ω : WithTop ℝ≥0) =
      min (T : WithTop ℝ≥0) (hittingAfter (coeffAmplitude b) (Set.Ici (n : ℝ)) 0 ω) :=
  MathFinLib.coe_untopA_min _ _

private theorem coeffAmplitude_cont (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω) (ω : Ω) :
    Continuous fun t ↦ coeffAmplitude b t ω :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_abs.comp (hbCont i j ω)

private theorem isStop_coeffStop (hb : ∀ i j, StronglyAdapted ℱ (b i j))
    (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω) (n : ℕ) : IsStop ℱ (coeffStop T b n) := by
  have hAdapt : Adapted ℱ (coeffAmplitude b) := fun t ↦
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      continuous_abs.measurable.comp (hb i j t).measurable
  have hh := MathFinLib.isStoppingTime_hittingAfter_of_isClosed hAdapt (coeffAmplitude_cont hbCont)
    (isClosed_Ici (a := (n : ℝ)))
  intro t
  convert ((isStoppingTime_const ℱ T).min hh) t using 1
  ext ω
  change coeffStop T b n ω ≤ t ↔
    min (T : WithTop ℝ≥0) (hittingAfter (coeffAmplitude b) (Set.Ici (n : ℝ)) 0 ω) ≤ t
  rw [← coe_coeffStop, WithTop.coe_le_coe]

private theorem coeff_le_of_le_coeffStop (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    (n : ℕ) {ω : Ω} {t : ℝ≥0} (ht₀ : 0 < t) (ht : t ≤ coeffStop T b n ω) (i : ι) (j : J) :
    |b i j t ω| ≤ n := by
  have hle : (t : WithTop ℝ≥0) ≤ hittingAfter (coeffAmplitude b) (Set.Ici (n : ℝ)) 0 ω := by
    have h := WithTop.coe_le_coe.mpr ht
    rw [coe_coeffStop, le_min_iff] at h
    exact h.2
  have hn : coeffAmplitude b t ω ≤ n := by
    by_contra! hgt
    have h0 : coeffAmplitude b 0 ω < n := by
      by_contra! hge
      have hh := hittingAfter_le_of_mem (show (0 : ℝ≥0) ≤ 0 from le_rfl)
        (show coeffAmplitude b 0 ω ∈ Set.Ici (n : ℝ) from hge)
      exact ht₀.not_ge (WithTop.coe_le_coe.mp (hle.trans hh))
    obtain ⟨s, hs, heq⟩ := intermediate_value_Icc zero_le
      (coeffAmplitude_cont hbCont ω).continuousOn (show (n : ℝ) ∈
        Set.Icc (coeffAmplitude b 0 ω) (coeffAmplitude b t ω) from ⟨h0.le, hgt.le⟩)
    have hslt : s < t := lt_of_le_of_ne hs.2 fun he ↦ by
      change coeffAmplitude b s ω = (n : ℝ) at heq
      rw [he] at heq
      exact (not_lt_of_ge heq.le) hgt
    have hh := hittingAfter_le_of_mem hs.1 (show coeffAmplitude b s ω ∈ Set.Ici (n : ℝ) from heq.ge)
    exact hslt.not_ge (WithTop.coe_le_coe.mp (hle.trans hh))
  refine (Finset.single_le_sum (f := fun k ↦ |b i k t ω|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact (Finset.single_le_sum (f := fun l ↦ ∑ k, |b l k t ω|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hn

private theorem exists_coeffStop_eq (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω) (ω : Ω) :
    ∃ n, coeffStop T b n ω = T := by
  have hCont : ContinuousOn (fun t ↦ coeffAmplitude b t ω) (Set.Icc 0 T) :=
    (coeffAmplitude_cont hbCont ω).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine WithTop.coe_injective ?_
  rw [coe_coeffStop, min_eq_left]
  by_contra! hHit
  obtain ⟨s, hs, hsB⟩ := (MathFinLib.hittingAfter_le_iff_of_isClosed isClosed_Ici
    (coeffAmplitude_cont hbCont ω) 0 T).mp hHit.le
  have hc : coeffAmplitude b s ω ≤ C :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hC _ hs))
  exact (not_le.mpr hn) (hsB.trans hc)

/-- Itô's formula for a finite-dimensional state with a random start and continuous adapted
coefficients. Predictable energy localization integrates the diffusion. A single almost-sure
event gives the formula at all times on `[0,T]`. -/
theorem ito_formula_localState (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    ∃ hW : ∀ i j, PathwiseSquareIntegrable ℱ T
        (fun s ω ↦ pd f i (fun k ↦ Y k s ω) * b i j s ω),
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f (fun i ↦ Y i t ω) = f (fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
            * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
        + ∑ i, ∑ j, localItoMod (hB.filtered j) (hW i j) t ω := by
  classical
  let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
    fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
  let Y := localState hB y a hL
  let τ := coeffStop T b
  let bN := fun (n : ℕ) i j t ω ↦ clampAt n (b i j t ω)
  have hN (n : ℕ) (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T (bN n i j) :=
    PathwiseSquareIntegrable.ofContinuous
      (fun t ↦ (continuous_clampAt _).comp_stronglyMeasurable (hb i j t))
      (fun ω ↦ (continuous_clampAt _).comp (hbCont i j ω))
  have hGood (i : ι) (j : J) : ContProcess ℱ μ T (b i j) :=
    contProcess_of_predictable (hL i j).predictable
      (ae_of_all _ fun ω ↦ (hbCont i j ω).continuousOn)
  let φ := fun (n : ℕ) i j ↦ truncKernel T (hGood i j) n
  let YN := fun (n : ℕ) i t ω ↦ y i ω + driftPath (a i) t ω + itoFamilyMod hB T (φ n i) t ω
  have hYN (n : ℕ) : ItoProcFrom hB T (YN n) y a (bN n) (φ n) :=
    ItoProcFrom.ofCoefficients hBc hy ha haCont (fun i j ↦ ((hGood i j).trunc n).toCont)
      (fun i j ↦ coeFn_truncKernel T (hGood i j) n)
  have hC (i : ι) : ContProcess ℱ μ T (Y i) := localState_contProcess hB hBc hy ha haCont hL i
  have hW (i : ι) (j : J) := (hL i j).bdd_mul (goodProcess_pd hC hf i).pred.stronglyMeasurable
    (goodProcess_pd hC hf i).bdd
  refine ⟨hW, ?_⟩
  have hStop (n : ℕ) : IsStop ℱ (τ n) := isStop_coeffStop hb hbCont n
  have hClip (n : ℕ) (i : ι) (j : J) {t : ℝ≥0} {ω : Ω} (ht0 : 0 < t) (ht : t ≤ τ n ω) :
      b i j t ω = bN n i j t ω :=
    (clampAt_eq (coeff_le_of_le_coeffStop hbCont n ht0 ht i j)).symm
  have hEqual (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ τ n ω → ∀ i, Y i t ω = YN n i t ω := by
    have hL' (i : ι) (j : J) := localItoMod_eq_until (hB.filtered j) (hBc j)
      (hL i j) (hN n i j) (hStop n) (ae_of_all _ fun _ _ ht hτ ↦ hClip n i j ht.1 hτ)
    have hN' (i : ι) (j : J) := localItoMod_eq_continuousMod (hB.filtered j) (hBc j)
      (hN n i j) (φ n i j) (coeFn_truncKernel T (hGood i j) n)
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hL' i),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hN' i)] with ω h₁ h₂ t ht hτ i
    exact congrArg (fun z ↦ y i ω + driftPath (a i) t ω + z)
      (Finset.sum_congr rfl fun j _ ↦ (h₁ i j t ht hτ).trans (h₂ i j t ht))
  let wN := fun n i s ω ↦ pd f i (fun k ↦ YN n k s ω)
  have hwN (n : ℕ) (i : ι) := goodProcess_pd (hYN n).proc hf i
  let φN := fun n i j ↦ mulKernel T (hwN n i).pred (hwN n i).bdd (φ n i j)
  have hWN (n : ℕ) (i : ι) (j : J) := (hN n i j).bdd_mul
    (hwN n i).pred.stronglyMeasurable (hwN n i).bdd
  have hK (n : ℕ) (i : ι) (j : J) : ⇑(φN n i j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry (fun s ω ↦ wN n i s ω * bN n i j s ω) := by
    filter_upwards [coeFn_mulKernel T (hwN n i).pred (hwN n i).bdd (φ n i j),
      coeFn_truncKernel (μ := μ) T (hGood i j) n] with p h₁ h₂
    rw [h₁, h₂]
  have hInt (n : ℕ) (i : ι) (j : J) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ τ n ω →
      localItoMod (hB.filtered j) (hW i j) t ω =
        itoContinuousMod T (hB.filtered j).measurable_eval (φN n i j) t ω := by
    have hEq : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 T, s ≤ τ n ω →
        pd f i (fun k ↦ Y k s ω) * b i j s ω = wN n i s ω * bN n i j s ω := by
      filter_upwards [hEqual n] with ω h s hs hτ
      rw [show (fun k ↦ Y k s ω) = fun k ↦ YN n k s ω from funext (h s hs.2 hτ),
        hClip n i j hs.1 hτ]
    filter_upwards [localItoMod_eq_until (hB.filtered j) (hBc j) (hW i j) (hWN n i j)
      (hStop n) hEq,
      localItoMod_eq_continuousMod (hB.filtered j) (hBc j) (hWN n i j) (φN n i j) (hK n i j)]
      with ω h₁ h₂ t ht hτ
    exact (h₁ t ht hτ).trans (h₂ t ht)
  filter_upwards [ae_all_iff.mpr hEqual, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
    ae_all_iff.mpr (hInt n i), ae_all_iff.mpr fun n ↦ ito_formula_all_from hB hBc (hYN n) hf]
    with ω h₁ h₂ h₃ t ht
  obtain ⟨n, hn⟩ := exists_coeffStop_eq hbCont (T := T) ω
  have hτ : t ≤ τ n ω := by
    change t ≤ coeffStop T b n ω
    rwa [hn]
  rw [show (fun i ↦ Y i t ω) = fun i ↦ YN n i t ω from funext (h₁ n t ht hτ), h₃ n t ht]
  refine congrArg₂ (· + ·) (congrArg (f (fun i ↦ y i ω) + ·) ?_) ?_
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun l ↦ YN n l s ω) = fun l ↦ Y l s ω from
      (funext (h₁ n s (hs.2.trans ht) (hs.2.trans hτ))).symm]
    simp only [fun i j ↦ (hClip n i j hs.1 (hs.2.trans hτ)).symm]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (h₂ n i j t ht hτ).symm

end Formula
end MathFinLib.FilteredIto.CommonIto
