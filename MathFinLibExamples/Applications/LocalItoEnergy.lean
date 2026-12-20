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
vanishes and trading stops within each payoff exposure's energy budget, the stopped payoff is
integrable and has the same expected value as its integrable initial value.

The inputs are the model's Brownian family, adapted rates, initial state, payoff and stopping
rule. The energy scales refer to the actual payoff-weighted diffusion rates. The result applies
on the finite horizon and allows unbounded coefficients.
-/

@[expose] public section

namespace MathFinLibExamples.LocalItoEnergy

open MeasureTheory ProbabilityTheory Filter
open MathFinLib.FilteredIto
open CommonNoise CommonIntegral CommonProcessGeneral CommonIto LocalIto CommonStopping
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
  let I := fun i j ↦ itoIntegralCLMT (hB.filtered j) T (stopKernel T hτ (energyKernel (hW i j) n))
  have hAt (i : ι) (j : J) : (fun ω ↦ localItoMod (hB.filtered j) (hW i j) (τ ω) ω) =ᵐ[μ]
      ⇑(I i j) := by
    filter_upwards [localItoMod_eq_energyMod (hB.filtered j) (hBc j) (hW i j),
      itoIntegralCLMT_stopKernel (hB.filtered j) T (hB.filtered j).measurable_eval
        (hBc j) hτ (energyKernel (hW i j) n)] with ω h₁ h₂
    rw [h₁ n (τ ω) (hτT ω) (hStop i j ω)]
    simpa only [I, min_eq_right (hτT ω)] using h₂.symm
  have hInt (i : ι) (j : J) : Integrable (⇑(I i j)) μ :=
    (Lp.memLp (I i j)).integrable one_le_two
  have hMean (i : ι) (j : J) : ∫ ω, I i j ω ∂μ = 0 :=
    integral_itoIntegralCLMT (hB.filtered j) T (hB.filtered j).measurable_eval _
  have hPay : payoff =ᵐ[μ] fun ω ↦ f (fun l ↦ y l ω) + ∑ i, ∑ j, I i j ω := by
    filter_upwards [hIto, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hAt i)] with ω h₁ h₂
    change f (fun l ↦ Y l (τ ω) ω) = _
    rw [h₁ (τ ω) (hτT ω), setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0)
      (fun s hs ↦ hZero s (hs.2.trans (hτT ω)) ω), integral_zero, add_zero,
      Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ h₂ i j))]
  have hSum : Integrable (fun ω ↦ ∑ i, ∑ j, I i j ω) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j
  refine ⟨(hInit.add hSum).congr hPay.symm, ?_⟩
  rw [integral_congr_ae hPay, integral_add hInit hSum, add_right_eq_self,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hInt i j)]
  exact Finset.sum_eq_zero fun j _ ↦ hMean i j

end MathFinLibExamples.LocalItoEnergy
