/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Expected payoff under an energy budget

A finite-dimensional state is driven by a finite Brownian family, from a time-zero measurable
random state. Its drift and diffusion rates are continuous and adapted. The payoff test has
bounded first and second derivatives and uniformly continuous Hessian. If its Itô drift
vanishes and the stopping time respects each exposure's energy budget, the stopped payoff is
integrable and has the same expected value as its integrable initial value.

The inputs are the model's Brownian family, adapted rates, initial state, payoff and stopping
rule. The energy scales refer to the actual payoff-weighted diffusion rates. The result applies
on the finite horizon and allows unbounded coefficients. For any spatial `C²` payoff with
vanishing Itô drift, the change in payoff is the sum of Brownian integrals of its cutoff
gradient exposures. On almost every path, all sufficiently large spatial cutoffs give
the same sum throughout the horizon. A trading interpretation would require a market
in which those exposures can be realized by a self-financing portfolio.
-/

@[expose] public section

namespace MathFinLib.Examples.LocalItoEnergy

open MeasureTheory ProbabilityTheory Filter
open MathFinLib (coe_untopA untopA_min_zero)
open MathFinLib.FilteredIto
open CommonNoise CommonIto LocalIto CommonStopping
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {y : ι → Ω → ℝ}
  {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}

/-- A payoff with vanishing drift has unchanged expected value when stopped before each
stochastic exposure exceeds its energy budget. -/
theorem expectedPayoff_beforeEnergyStop (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    (hInit : Integrable (fun ω ↦ f (fun l ↦ y l ω)) μ)
    (τ : Ω → ℝ≥0) (hτ : IsStop ℱ τ) (hτT : ∀ ω, τ ω ≤ T) (n : ℕ) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ i j ω, τ ω ≤ energyStop T (fun t v ↦ pd f i (fun l ↦ Y l t v) * b i j t v) n ω) →
    (∀ t ≤ T, ∀ ω, (∑ i, pd f i (fun l ↦ Y l t ω) * a i t ω)
      + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l t ω)
        * ∑ j, b i j t ω * b k j t ω = 0) →
    let payoff := fun ω ↦ f (fun l ↦ Y l (τ ω) ω)
    Integrable payoff μ ∧ (∫ ω, payoff ω ∂μ) = ∫ ω, f (fun l ↦ y l ω) ∂μ := by
  classical
  intro hL Y hStop hZero payoff
  obtain ⟨hW, hIto⟩ := ito_formula_localState (T := T) hB hBc hy ha haCont hb hbCont hf
  let I := fun i j ω ↦ localItoMod (hB.filtered j) (hW i j) (τ ω) ω
  let M := fun i j ↦ stoppedProcess (localItoMod (hB.filtered j) (hW i j))
    (fun ω ↦ (τ ω : WithTop ℝ≥0))
  have hMart (i : ι) (j : J) : Martingale (M i j) ℱ μ :=
    martingale_stoppedLocalItoMod_of_le_energyStop (hB.filtered j) (hBc j) (hW i j) n hτ
      (hStop i j)
  have hAt (i : ι) (j : J) : M i j T = I i j := by
    funext ω
    simp only [M, I, stoppedProcess, ← WithTop.coe_min, coe_untopA, min_eq_right (hτT ω)]
  have hInt (i : ι) (j : J) : Integrable (I i j) μ := by
    rw [← hAt i j]
    exact (hMart i j).integrable T
  have hMean (i : ι) (j : J) : ∫ ω, I i j ω ∂μ = 0 := by
    have hZero : M i j 0 =ᵐ[μ] 0 := by
      filter_upwards [localItoMod_zero_ae (hB.filtered j) (hBc j) (hW i j)] with ω hω
      simpa only [M, stoppedProcess, untopA_min_zero] using hω
    rw [← hAt i j, ← integral_condExp (ℱ.le 0),
      integral_congr_ae (((hMart i j).condExp_ae_eq (zero_le (a := T))).trans hZero)]
    simp only [Pi.zero_apply, integral_zero]
  have hPay : payoff =ᵐ[μ] fun ω ↦ f (fun l ↦ y l ω) + ∑ i, ∑ j, I i j ω := by
    filter_upwards [hIto] with ω hω
    change f (fun l ↦ Y l (τ ω) ω) = _
    rw [hω (τ ω) (hτT ω), setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0)
      (fun s hs ↦ hZero s (hs.2.trans (hτT ω)) ω), integral_zero, add_zero]
  have hSum : Integrable (fun ω ↦ ∑ i, ∑ j, I i j ω) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j
  have hSumMean : ∫ ω, (∑ i, ∑ j, I i j ω) ∂μ = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ hInt i j)]
    exact Finset.sum_eq_zero fun j _ ↦ hMean i j
  refine ⟨(hInit.add hSum).congr hPay.symm, ?_⟩
  rw [integral_congr_ae hPay, integral_add hInit hSum, hSumMean, add_zero]

/-- When a spatial `C²` payoff has vanishing Itô drift, its change since inception is
the sum of the Brownian integrals of its cutoff gradient exposures. Almost every path
admits a cutoff radius above which the sums agree at all times up to the horizon. -/
theorem payoffChange_eq_cutoffIntegrals (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ t ≤ T, (∑ i, pd f i (fun l ↦ Y l t ω) * a i t ω)
      + (1 / 2) * ∑ i, ∑ k, pd2 f i k (fun l ↦ Y l t ω)
        * ∑ j, b i j t ω * b k j t ω = 0) →
    ∃ hW : ∀ (n : ℕ) i j, PathwiseSquareIntegrable ℱ T
        (fun s ω ↦ pd (itoCutoff f n) i (fun k ↦ Y k s ω) * b i j s ω),
      ∀ᵐ ω ∂μ, ∃ N, ∀ n ≥ N, ∀ t ≤ T,
        f (fun i ↦ Y i t ω) - f (fun i ↦ y i ω) =
          ∑ i, ∑ j, localItoMod (hB.filtered j) (hW n i j) t ω := by
  intro hL Y hZero
  obtain ⟨hW, _, hIto⟩ :=
    ito_formula_localState_contDiff (T := T) hB hBc hy ha haCont hb hbCont hf
  refine ⟨hW, ?_⟩
  filter_upwards [hZero, hIto] with ω hz hω
  obtain ⟨N, hN⟩ := hω.2.1
  refine ⟨N, fun n hn t ht ↦ sub_eq_iff_eq_add.mpr ?_⟩
  have h := hω.2.2 t ht
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0)
    (fun s hs ↦ hz s (hs.2.trans ht)), integral_zero, add_zero, ← hN n hn t ht, add_comm] at h
  exact h

end MathFinLib.Examples.LocalItoEnergy
