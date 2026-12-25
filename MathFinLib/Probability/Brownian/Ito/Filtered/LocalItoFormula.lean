/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.ClockKernel
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoFormulaUnbounded

/-!
# Itô's formula with locally square-integrable continuous diffusion coefficients

On a given Brownian filtration, construct the state from a time-zero measurable initial
variable, the drift path of a continuous adapted rate and predictable localized integrals
against a finite Brownian family. The coefficients may have arbitrarily large pathwise bounds.
The Itô formula for a bounded-derivative test holds simultaneously throughout the finite
horizon. The proof uses the square-integrable family formula for deterministically clipped
coefficients. Before each clipping level is reached, the states, time integrals and local
stochastic integrals coincide by stopping-time locality. For an arbitrary spatial `C²`
test, the stochastic term is the eventually constant limit of the integrals of smooth
cutoffs, on each almost surely bounded state path on the horizon.

When the initial σ-algebra contains the null sets, `ito_formula_localState_gradient` names that
limit as the sum of the local integrals of the true gradient, and `ito_formula_localState_c12`
adds time dependence.  The statements here need no such hypothesis.

## Main definitions

* `localState`: the finite-dimensional state driven by the predictable localized Brownian integrals.

## Main results

* `localState_contProcess`
* `ito_formula_localState`, `ito_formula_localState_contDiff`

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
  have haC (ω : Ω) : Continuous fun t ↦ driftPath (a i) t ω :=
    continuous_timeMeasure_primitive (haCont i ω)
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
variable [Fintype ι]

variable [DecidableEq ι]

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
  -- stopping times up to which all the coefficients are at most `n`
  obtain ⟨τ, hStop, -, hτb, hτT⟩ := exists_isStop_norm_le (ℱ := ℱ) (X := fun t ω i j ↦ b i j t ω)
    (fun t ↦ by
      let : MeasurableSpace Ω := ℱ t
      exact (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (hb i j t).measurable).stronglyMeasurable)
    (fun ω ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ hbCont i j ω) T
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
  have hYN (n : ℕ) : ItoProc hB T (YN n) y a (bN n) (φ n) :=
    ItoProc.ofCoefficients hBc hy ha haCont (fun i j ↦ ((hGood i j).trunc n).toCont)
      (fun i j ↦ coeFn_truncKernel T (hGood i j) n)
  have hC (i : ι) : ContProcess ℱ μ T (Y i) := localState_contProcess hB hBc hy ha haCont hL i
  have hW (i : ι) (j : J) : PathwiseSquareIntegrable ℱ T
      (fun s ω ↦ pd f i (fun k ↦ Y k s ω) * b i j s ω) :=
    (hL i j).bdd_mul (w := fun s ω ↦ pd f i (fun k ↦ Y k s ω))
      (goodProcess_pd hC hf i).pred.stronglyMeasurable (goodProcess_pd hC hf i).bdd
  refine ⟨hW, ?_⟩
  have hClip (n : ℕ) (i : ι) (j : J) {t : ℝ≥0} {ω : Ω} (ht0 : 0 < t) (ht : t ≤ τ n ω) :
      b i j t ω = bN n i j t ω :=
    (clampAt_eq ((norm_le_pi_norm (fun j ↦ b i j t ω) j).trans
      ((norm_le_pi_norm (fun i j ↦ b i j t ω) i).trans (hτb n ω t ht0 ht)))).symm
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
  have hWN (n : ℕ) (i : ι) (j : J) := (hN n i j).bdd_mul (w := wN n i)
    (hwN n i).pred.stronglyMeasurable (hwN n i).bdd
  have hK (n : ℕ) (i : ι) (j : J) : ⇑(φN n i j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry (fun s ω ↦ wN n i s ω * bN n i j s ω) := by
    filter_upwards [coeFn_mulKernel T (hwN n i).pred (hwN n i).bdd (φ n i j),
      coeFn_truncKernel (μ := μ) T (hGood i j) n] with p h₁ h₂
    rw [h₁, h₂]
    rfl
  have hInt (n : ℕ) (i : ι) (j : J) : ∀ᵐ ω ∂μ, ∀ t ≤ T, t ≤ τ n ω →
      localItoMod (hB.filtered j) (hW i j) t ω =
        itoContinuousMod T (B j) (φN n i j) t ω := by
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
    ae_all_iff.mpr (hInt n i), ae_all_iff.mpr fun n ↦ ito_formula_all hB hBc (hYN n) hf]
    with ω h₁ h₂ h₃ t ht
  obtain ⟨n, hn⟩ := (hτT ω).exists
  have hτ : t ≤ τ n ω := ht.trans_eq hn.symm
  rw [show (fun i ↦ Y i t ω) = fun i ↦ YN n i t ω from funext (h₁ n t ht hτ), h₃ n t ht]
  refine congrArg₂ (· + ·) (congrArg (f (fun i ↦ y i ω) + ·) ?_) ?_
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun l ↦ YN n l s ω) = fun l ↦ Y l s ω from
      (funext (h₁ n s (hs.2.trans ht) (hs.2.trans hτ))).symm]
    simp only [fun i j ↦ (hClip n i j hs.1 (hs.2.trans hτ)).symm]
    rfl
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (h₂ n i j t ht hτ).symm

/-- Itô's formula for an arbitrary spatial `C²` function of the locally integrated state.
The stochastic term is a predictable limit of cutoff-gradient integrals. Almost surely
it is continuous and the cutoff integrals eventually agree with it throughout `[0,T]`. -/
theorem ito_formula_localState_contDiff (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    ∃ hW : ∀ (n : ℕ) i j, PathwiseSquareIntegrable ℱ T
        (fun s ω ↦ pd (itoCutoff f n) i (fun k ↦ Y k s ω) * b i j s ω),
      let G := fun n t ω ↦ ∑ i, ∑ j, localItoMod (hB.filtered j) (hW n i j) t ω
      let M := fun t ω ↦ limUnder atTop (fun n ↦ G n t ω)
      IsStronglyPredictable ℱ M ∧ ∀ᵐ ω ∂μ,
        ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T) ∧
        (∃ N, ∀ n ≥ N, ∀ t ≤ T, G n t ω = M t ω) ∧
        ∀ t ≤ T, f (fun i ↦ Y i t ω) = f (fun i ↦ y i ω)
          + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
            + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
              * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
          + M t ω := by
  classical
  let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
    fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
  let Y := localState hB y a hL
  choose C₁ C₂ hTest using fun n ↦ itoTest_itoCutoff hf n
  choose hW hIto using fun n ↦
    ito_formula_localState (T := T) hB hBc hy ha haCont hb hbCont (hTest n)
  let G := fun n t ω ↦ ∑ i, ∑ j, localItoMod (hB.filtered j) (hW n i j) t ω
  let M := fun t ω ↦ limUnder atTop (fun n ↦ G n t ω)
  refine ⟨hW, ?_, ?_⟩
  · change IsStronglyPredictable ℱ M
    rw [IsStronglyPredictable]
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          localItoMod_isStronglyPredictable (hB.filtered j) (hBc j) (hW n i j)
  have hG (n : ℕ) : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ G n t ω) (Set.Icc 0 T) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      localItoMod_continuousOn (hB.filtered j) (hBc j) (hW n i j)] with ω hω
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ hω i j
  filter_upwards [ae_all_iff.mpr hIto, ae_all_iff.mpr hG, ae_all_iff.mpr fun i ↦
    (localState_contProcess hB hBc hy ha haCont hL i).cont] with ω hω hCont hYCont
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_pi.mpr hYCont : ContinuousOn (fun t i ↦ Y i t ω) (Set.Icc 0 T))
  obtain ⟨N, hN⟩ := exists_nat_ge (max C ‖fun i ↦ y i ω‖)
  have hEq (n : ℕ) (hn : N ≤ n) (t : ℝ≥0) (ht : t ≤ T) :
      f (fun i ↦ Y i t ω) = f (fun i ↦ y i ω)
        + ∫ s in Set.Ioc 0 t, (∑ i, pd f i (fun l ↦ Y l s ω) * a i s ω
          + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l s ω)
            * ∑ m, b i m s ω * b k m s ω) ∂timeMeasure
        + G n t ω := by
    have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hyEq := itoCutoff_eventuallyEq f n ((le_max_right C _).trans (hN.trans hnR))
    have hNear (s : ℝ≥0) (hs : s ≤ T) : itoCutoff f n =ᶠ[𝓝 (fun i ↦ Y i s ω)] f :=
      itoCutoff_eventuallyEq f n ((hC s ⟨zero_le, hs⟩).trans
        ((le_max_left C _).trans (hN.trans hnR)))
    have h := hω n t ht
    rw [(hNear t ht).eq_of_nhds, hyEq.eq_of_nhds] at h
    refine h.trans (congrArg (· + G n t ω) (congrArg (f (fun i ↦ y i ω) + ·) ?_))
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hev := hNear s (hs.2.trans ht)
    dsimp only [Y] at hev ⊢
    simp only [pd, pd2, hev.fderiv.fderiv_eq (𝕜 := ℝ), hev.fderiv_eq]
  have hStable (n : ℕ) (hn : N ≤ n) (t : ℝ≥0) (ht : t ≤ T) : G n t ω = G N t ω :=
    add_left_cancel ((hEq n hn t ht).symm.trans (hEq N le_rfl t ht))
  have hLim (t : ℝ≥0) (ht : t ≤ T) : M t ω = G N t ω := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ (hStable n hn t ht).symm⟩
  refine ⟨(hCont N).congr (fun t ht ↦ hLim t ht.2),
    ⟨N, fun n hn t ht ↦ (hStable n hn t ht).trans (hLim t ht).symm⟩, fun t ht ↦ ?_⟩
  exact (hEq N le_rfl t ht).trans (congrArg (_ + ·) (hLim t ht).symm)

end Formula
end MathFinLib.FilteredIto.CommonIto
