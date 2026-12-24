/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralLocality
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessIsometry
public import MathFinLib.Probability.Brownian.Girsanov.SimpleDoleansExponential

/-!
# The Doléans exponential of a deterministic step integrand

The Wiener exponentials `∏ₖ exp(hₖ(B_{sₖ₊₁} − B_{sₖ}) − ½hₖ²(sₖ₊₁ − sₖ))` are the test family
for the martingale representation theorem. This file defines them, identifies each with the
simple Doléans exponential with constant multipliers, and shows that the exponential of a
constant integrand, minus one, is an Itô integral. That each step exponential is a sum of Itô
integrals, for finitely many drivers, is
`exists_sum_itoIntegral_eq_prod_stepDoleans_sub_one`.

## Main definitions

* `stepDoleansExp`: the Doléans exponential `∏ₖ exp(hₖ(B_{sₖ₊₁} − B_{sₖ}) − ½hₖ²(sₖ₊₁ − sₖ))`
  of a deterministic step integrand, over the first `N` cells.

## Main results

* `constDoleans_sub_one_mem_range`: for a Brownian motion of any filtration, the Doléans
  exponential of a constant integrand, minus one, is an Itô integral over `[0,T]`.
* `stepDoleansExp_eq_simpleDoleansExp`: the step exponential is the simple one with constant
  multipliers.

## Tags

Doléans exponential, martingale representation, Itô integral, Wiener exponential, step integrand,
telescoping, MSC 60H05, MSC 60G44
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonLocality (restrictAfterCLM coeFn_restrictAfterCLM)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter ItoIntegralCLM ItoIntegralL2
open ItoIntegralProcessGeneral
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### The Doléans exponential of a constant integrand -/

open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.FilteredIto.LocalIto in
/-- **The Doléans exponential of a constant integrand is an Itô integral.** Let `B` be a Brownian
motion of a filtration `ℱ` with continuous paths. Then
`exp(σB_T − σ²T/2) − 1 = ∫₀ᵀ σ·exp(σB_s − σ²s/2) dB_s`, the integral of a predictable integrand
in `L²` over `[0,T]`. -/
theorem constDoleans_sub_one_mem_range {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (σ : ℝ) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (fun ω ↦ Real.exp (σ * B T ω - σ ^ 2 * (T : ℝ) / 2) - 1)
        =ᵐ[μ] ⇑(FilteredIto.CommonIntegral.itoIntegralCLMT hB T φ) := by
  set g : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ * Real.exp (σ * B s ω - σ ^ 2 * (s : ℝ) / 2) with hgdef
  have hgc (ω : Ω) : Continuous fun s ↦ g s ω := by
    have := hBc ω
    simp only [hgdef]
    fun_prop
  have hg : PathwiseSquareIntegrable ℱ T g := by
    refine .ofContinuous (fun s ↦ ?_) hgc
    exact (show Continuous fun x : ℝ ↦ σ * Real.exp (σ * x - σ ^ 2 * (s : ℝ) / 2) by
      fun_prop).comp_stronglyMeasurable (hB.stronglyAdapted s)
  have h2 : MemLp (Function.uncurry g) 2 (trimMeasureT (μ := μ) T ℱ) := by
    refine memLp_trimMeasureT_of_abs_le_exp hB.toIsPreBrownianReal hg.predictable
      (C := |σ|) (c := |σ|) fun s _ ω ↦ ?_
    rw [hgdef, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    have h1 := le_abs_self (σ * B s ω)
    rw [abs_mul] at h1
    have h2 : 0 ≤ σ ^ 2 * (s : ℝ) / 2 := by positivity
    linarith
  have hf_t (t x : ℝ) : HasDerivAt (fun s ↦ Real.exp (σ * x - σ ^ 2 * s / 2))
      (-(σ ^ 2 / 2) * Real.exp (σ * x - σ ^ 2 * t / 2)) t := by
    have h := ((((hasDerivAt_id t).const_mul (σ ^ 2)).div_const 2).const_sub (σ * x)).exp
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hf_x (c t x : ℝ) : HasDerivAt (fun u ↦ c * Real.exp (σ * u - σ ^ 2 * t / 2))
      (c * σ * Real.exp (σ * x - σ ^ 2 * t / 2)) x := by
    have h := ((((hasDerivAt_id x).const_mul σ).sub_const (σ ^ 2 * t / 2)).exp).const_mul c
    exact h.congr_deriv (by simp only [id_eq]; ring)
  refine ⟨h2.toLp _, ?_⟩
  have hito := ito_formula_brownian_localItoMod (T := T) hB hBc
    (f := fun t x ↦ Real.exp (σ * x - σ ^ 2 * t / 2))
    (f_t := fun t x ↦ -(σ ^ 2 / 2) * Real.exp (σ * x - σ ^ 2 * t / 2))
    (f_x := fun t x ↦ σ * Real.exp (σ * x - σ ^ 2 * t / 2))
    (f_xx := fun t x ↦ σ * σ * Real.exp (σ * x - σ ^ 2 * t / 2))
    hf_t (fun t x ↦ by simpa using hf_x 1 t x) (fun t x ↦ hf_x σ t x)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hg (ae_of_all _ fun _ _ _ ↦ rfl)
  filter_upwards [hito, localItoMod_ae_eq_itoProcessCLM hB hBc hg h2,
    hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h3 h0
  have hdrift : ∫ s in Set.Ioc 0 T, (-(σ ^ 2 / 2) * Real.exp (σ * B s ω - σ ^ 2 * (s : ℝ) / 2)
      + 1 / 2 * (σ * σ * Real.exp (σ * B s ω - σ ^ 2 * (s : ℝ) / 2))) ∂timeMeasure = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun s ↦ by simp only [Pi.zero_apply]; ring)
  rw [h1 T le_rfl, hdrift, h3, FilteredIto.CommonProcessGeneral.itoProcessCLM_terminal_eq, h0]
  simp

/-! ### The step Doléans exponential -/

/-- The Doléans exponential of a deterministic step integrand
`h = Σ hₖ·1_{(sₖ, sₖ₊₁]}` over a monotone partition, evaluated at the horizon. It is the simple
Doléans exponential `simpleDoleansExp` with constant multipliers, read at `s N`
(`stepDoleansExp_eq_simpleDoleansExp`). -/
noncomputable def stepDoleansExp (B : ℝ≥0 → Ω → ℝ) (s : ℕ → ℝ≥0) (h : ℕ → ℝ)
    (N : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range N,
    Real.exp (h k * (B (s (k + 1)) ω - B (s k) ω)
      - h k ^ 2 * ((s (k + 1) : ℝ) - (s k : ℝ)) / 2)

omit mΩ in
/-- **The step exponential is the simple one with constant multipliers.** Over a monotone
partition, `stepDoleansExp B s h N` is the simple Doléans exponential
`simpleDoleansExp s (fun k _ ↦ h k) N` evaluated at the last partition point `s N`: each
cell factor `cellExp (s k) (s (k+1)) h_k` has stopped moving by then
(`cellExp_of_ge_right`), and so has the running product (`simpleDoleansExp_frozen`). -/
theorem stepDoleansExp_eq_simpleDoleansExp {s : ℕ → ℝ≥0} (hs : Monotone s) (h : ℕ → ℝ)
    (N : ℕ) (ω : Ω) :
    stepDoleansExp B s h N ω = simpleDoleansExp (X := B) s (fun k _ ↦ h k) N (s N) ω := by
  induction N with
  | zero => simp [stepDoleansExp, simpleDoleansExp]
  | succ n ih =>
    have hsn : s n ≤ s (n + 1) := hs n.le_succ
    calc stepDoleansExp B s h (n + 1) ω
        = stepDoleansExp B s h n ω * Real.exp (h n * (B (s (n + 1)) ω - B (s n) ω)
            - h n ^ 2 * ((s (n + 1) : ℝ) - (s n : ℝ)) / 2) := Finset.prod_range_succ _ _
      _ = simpleDoleansExp (X := B) s (fun k _ ↦ h k) n (s (n + 1)) ω
            * cellExp (X := B) (s n) (s (n + 1)) (fun _ ↦ h n) (s (n + 1)) ω := by
        rw [ih, simpleDoleansExp_frozen s hs _ n _ ω hsn, cellExp_of_ge_right hsn le_rfl]

end MathFinLib
