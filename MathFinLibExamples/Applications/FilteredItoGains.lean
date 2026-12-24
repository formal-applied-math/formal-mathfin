/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Brownian gains when the filtration is enlarged

The inputs are a filtered Brownian driver and predictable square-integrable exposures. The
full-horizon tracking error of two exposures is their predictable `L²` distance, even when the
gains are recorded with more information. A portfolio against several independent Brownian
drivers on one filtration has additive squared tracking error across the drivers.

When new time-zero information is independent of the original filtration, a strategy that still
uses the original information has the same finite-horizon gain-barrier event. The Brownian
family and the independence assumption are supplied by the model. The conclusion compares the
same exposures under two filtrations.

Two further applications use the Itô formula. A function with vanishing Itô drift has the same
expected value at the rational-grid exit time as at a possibly random start, provided its initial
value is integrable and the coefficients have the predictable `L²` kernels of `ItoProc`.
A bounded solution of the backward heat equation evaluated along Brownian motion yields
a true martingale in its natural filtration after subtracting the time-zero value.
-/

@[expose] public section

namespace MathFinLibExamples.FilteredItoGains

open MeasureTheory ProbabilityTheory Filter
open MathFinLib MathFinLib.FilteredIto
open CommonNoise CommonIntegral CommonLift CommonPredictable CommonContinuous CommonIto
  CommonOptional CommonCovariation
open MathFinLib.ItoIntegralL2 (timeMeasure natFiltration stronglyAdapted_natFiltration)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ ℱ' : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The mean squared spread of two gains on the larger filtration is the original strategy
tracking error. -/
theorem trackingError_enlarged (hW : IsFilteredPreBrownian W ℱ μ)
    (hW' : IsFilteredPreBrownian W ℱ' μ) (hle : ∀ t, ℱ t ≤ ℱ' t)
    (f g : Lp ℝ 2 ((timeMeasure.prod μ).trim ℱ.predictable_le_prod)) :
    let I := fun φ ↦ itoIntegralL2 hW' (lpLiftOfMeasureLI hle timeMeasure φ)
    (∫ ω, (I f ω - I g ω) ^ 2 ∂μ) = ‖f - g‖ ^ 2 := by
  let I := itoIntegralL2 hW
  have hsub : I (f - g) = I f - I g := map_sub I f g
  dsimp only
  rw [integralL2_commutes hle hW hW' f, integralL2_commutes hle hW hW' g]
  calc
    _ = ∫ ω, (I (f - g) ω) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (I f) (I g)] with ω hω
      rw [hsub, hω, Pi.sub_apply]
    _ = ‖f - g‖ ^ 2 := by rw [← lp_two_norm_sq, itoIntegralL2_norm]

/-- A portfolio with driver exposures `f` and a hedge with exposures `g` have additive
mean squared tracking error across the drivers. -/
theorem portfolioTrackingError {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    let gains := fun v : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) ↦
      ∑ j, itoIntegralCLMT (hB.filtered j) T (v j)
    ‖gains f - gains g‖ ^ 2 = ∑ j, ‖f j - g j‖ ^ 2 := by
  dsimp only
  rw [← Finset.sum_sub_distrib]
  simpa only [Pi.sub_apply, map_sub] using hB.norm_sum_itoIntegralCLMT_sq T (f - g)

/-- Independent time-zero information does not alter a gain-barrier event for a strategy from
the original filtration. The strategy and the traded Brownian driver are the same in both. -/
theorem gainBarrier_initialInformation {J : Type*} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (m₀ : Set.Iic mΩ)
    (hIndep : Indep (m₀ : MeasurableSpace Ω) (⨆ t, ℱ t) μ) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0) (barrier : ℝ)
    (f : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    let hB' := hB.sup_const m₀.property hIndep
    let hle : ∀ t, ℱ t ≤ (ℱ ⊔ Filtration.const ℝ≥0 m₀ m₀.property) t := fun _ ↦ le_sup_left
    ∀ᵐ ω ∂μ,
      (∃ t ≤ T, barrier ≤ itoContinuousMod T (hB'.filtered j).measurable_eval
        (lpLift hle T f) t ω) ↔
      ∃ t ≤ T, barrier ≤ itoContinuousMod T (hB.filtered j).measurable_eval f t ω := by
  dsimp only
  filter_upwards [continuousMod_commutes (fun _ ↦ le_sup_left) (hB.filtered j)
    ((hB.sup_const m₀.property hIndep).filtered j) hBc T f] with ω hω
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, hω t ht ▸ h⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hω t ht).symm ▸ h⟩⟩

/-- A payoff with zero Itô drift has the same expectation at the rational-grid exit time
as at the random initial state. The initial payoff needs to be integrable. -/
theorem expectedPayoff_atExit {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {T : ℝ≥0}
    {Y : ι → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ}
    {b : ι → J → ℝ≥0 → Ω → ℝ} {φ : ι → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hY : ItoProc hB T Y y a b φ) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (n : ℕ)
    (hInit : Integrable (fun ω ↦ f (fun i ↦ y i ω)) μ)
    (hDrift : ∀ t ≤ T, ∀ ω, (∑ i, pd f i (fun l ↦ Y l t ω) * a i t ω)
      + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l t ω)
        * ∑ j, b i j t ω * b k j t ω = 0) :
    let payoff := fun ω ↦ f (fun i ↦ Y i (ratExitTime T (fun t ω ↦ ∑ k, |Y k t ω|) n ω) ω)
    Integrable payoff μ ∧ (∫ ω, payoff ω ∂μ) = ∫ ω, f (fun i ↦ y i ω) ∂μ := by
  classical
  obtain ⟨M, hM, hMean, hIto⟩ := ito_formula_localised hB hBc hY hf n
  let τ := ratExitTime T (fun t ω ↦ ∑ k, |Y k t ω|) n
  have hEq : (fun ω ↦ f (fun i ↦ Y i (τ ω) ω)) =ᵐ[μ]
      fun ω ↦ f (fun i ↦ y i ω) + M ω := by
    filter_upwards [hIto] with ω hω
    refine hω.trans ?_
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) (fun s hs ↦
      hDrift s (hs.2.trans (ratExitTime_le T _ n ω)) ω), integral_zero, add_zero]
  refine ⟨(hInit.add hM).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_add hInit hM, hMean, add_zero]

/-- A gain portfolio started with integrable time-zero capital retains that expected capital
at the rational-grid exit time. The state uses the supplied diffusion coefficients. -/
theorem expectedCapital_atExit {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (T : ℝ≥0)
    {y : Ω → ℝ} (hy : Measurable[ℱ 0] y) (hyInt : Integrable y μ)
    {b : J → ℝ≥0 → Ω → ℝ} (hb : ∀ j, ContProcess ℱ μ T (b j))
    {φ : J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hφ : ∀ j, ⇑(φ j) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p ↦ b j p.1 p.2) (n : ℕ) :
    let X := fun t ω ↦ y ω + itoFamilyMod hB T φ t ω
    let stopped := fun ω ↦ X (ratExitTime T (fun t ω ↦ |X t ω|) n ω) ω
    Integrable stopped μ ∧ (∫ ω, stopped ω ∂μ) = ∫ ω, y ω ∂μ := by
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hY := ItoProc.ofCoefficients (hB := hB) (T := T) hBc (y := fun _ : Unit ↦ y)
    (fun _ ↦ hy) (a := fun _ _ _ ↦ 0)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ continuous_const)
    (fun _ j ↦ hb j) (fun _ j ↦ hφ j)
  have hp : ∀ i k x, pd2 (⇑p) i k x = 0 := by
    intro i k x
    have hp' : fderiv ℝ (⇑p) = Function.const (Unit → ℝ) p := funext fun _ ↦ p.fderiv
    rw [pd2, hp', fderiv_const]
    rfl
  have h := expectedPayoff_atExit hB hBc hY (p.contDiff : ContDiff ℝ 2 p) n hyInt
    (fun t _ ω ↦ by simp [hp])
  simpa only [p, ContinuousLinearMap.proj_apply, AdaptedDrift.driftPath, integral_zero,
    add_zero, Fintype.sum_unique] using h

/-- A bounded backward heat solution along Brownian paths has a true martingale as its change
from the time-zero payoff, in the original Brownian filtration. -/
theorem martingale_boundedHeatPayoff (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω)
    {f f_t f_x f_xx : ℝ → ℝ → ℝ}
    (hf_t : ∀ t x, HasDerivAt (fun s ↦ f s x) (f_t t x) t)
    (hf_x : ∀ t x, HasDerivAt (fun u ↦ f t u) (f_x t x) x)
    (hf_xx : ∀ t x, HasDerivAt (fun u ↦ f_x t u) (f_xx t x) x)
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hft : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hfx : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hfxx : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2)
    (hHeat : ∀ t x, f_t t x + (1 / 2) * f_xx t x = 0)
    {C : ℝ} (hC : ∀ t x, ‖f t x‖ ≤ C) :
    Martingale (fun (t : ℝ≥0) ω ↦ f (t : ℝ) (W t ω) - f 0 (W 0 ω))
      (natFiltration hWmeas) μ := by
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (t : ℝ) (W t ω) - f 0 (W 0 ω)
  have hHc (ω : Ω) : Continuous fun t ↦ H t ω :=
    (hf.comp (NNReal.continuous_coe.prodMk (hWcont ω))).sub continuous_const
  have hHad : StronglyAdapted (natFiltration hWmeas) H := fun t ↦
    ((hf.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
      (stronglyAdapted_natFiltration hWmeas t)).sub
      ((hf.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
        ((stronglyAdapted_natFiltration hWmeas 0).mono ((natFiltration hWmeas).mono zero_le)))
  have hle (t : ℝ≥0) : natFiltration hWmeas t ≤ nullAugmentation (natFiltration hWmeas) μ t :=
    le_sup_left
  have hB := (IsBrownianFamily.singleton
    (hW.isFilteredPreBrownian_natFiltration hWmeas)).nullAugmentation (μ := μ)
  have hBc : ∀ (_ : Unit) ω, Continuous fun t ↦ W t ω := fun _ ↦ hWcont
  -- on each horizon `[0, n]` the payoff has no drift, so its change is a local martingale
  have hLoc : IsLocalMartingale H (nullAugmentation (natFiltration hWmeas) μ) μ := by
    refine isLocalMartingale_of_forall_min (fun t ↦ (hHad t).mono (hle t)) hHc
      (fun ω ↦ by simp [H]) fun n ↦ ?_
    have hWd : HasItoDifferential hB n W (fun _ _ ↦ 0) fun _ _ _ ↦ 1 :=
      (HasItoDifferential.drift_add_brownian hB hBc n 0 fun _ ↦ 1).congr
        (ae_of_all _ fun ω t _ ↦ by simp) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
        fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
    have h : HasItoDifferential hB n (fun t ω ↦ f t (W t ω)) (fun _ _ ↦ 0)
        fun _ s ω ↦ f_x s (W s ω) :=
      (HasItoDifferential.comp_time_of_isOpen hBc le_sup_right (fun _ : Unit ↦ hWd) isOpen_univ
        (HasC12On.of_scalar (U := Set.univ) (fun p _ ↦ hf_t _ _) (fun p _ ↦ hf_x _ _)
          (fun p _ ↦ hf_xx _ _) hf.continuousOn hft.continuousOn hfx.continuousOn
          hfxx.continuousOn) (ae_of_all _ fun _ _ _ ↦ Set.mem_univ _)).congr
        (ae_of_all _ fun _ _ _ ↦ rfl)
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simpa [itoDriftND] using hHeat _ _)
        fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp
    obtain ⟨N, hN, -, -, -, -, he⟩ := h.exists_isLocalMartingale le_sup_right hBc
    refine isLocalMartingale_congr_ae hN
      (fun t ↦ (hHad _).mono (((natFiltration hWmeas).mono (min_le_left _ _)).trans (hle t)))
      (fun ω ↦ ((hHc ω).comp (continuous_id.min continuous_const)).isCadlag)
      (he.mono fun ω h t ↦ ?_)
    simp only [H]
    rw [h t]
    simp [AdaptedDrift.driftPath]
  exact martingale_smaller_filtration hle
    (bounded_localMartingale_is_martingale hLoc (fun t ↦ (hHad t).mono (hle t)) (C := C + C)
      fun t ω ↦ (norm_sub_le _ _).trans (add_le_add (hC _ _) (hC _ _))) hHad

end MathFinLibExamples.FilteredItoGains
