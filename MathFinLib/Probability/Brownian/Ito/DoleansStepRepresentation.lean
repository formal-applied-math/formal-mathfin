/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM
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

* `constDoleans_sub_one_mem_range`: the constant-integrand Doléans exponential, minus one, is an
  Itô integral over `[0,T]`.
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
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

include hB

/-! ### The Doléans exponential of a constant integrand -/

/-- **Constant-`σ` Doléans exponential as an Itô integral.** `discountedGBM_eq_itoIntegral`
at `S₀ = 1`, with `B 0 =ᵐ 0`: `exp(σB_T − σ²T/2) − 1 = ∫₀ᵀ σ·exp(σB_s − σ²s/2) dB_s`. -/
theorem constDoleans_sub_one_mem_range (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (σ : ℝ) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (fun ω ↦ Real.exp (σ * B T ω - σ ^ 2 * (T : ℝ) / 2) - 1)
        =ᵐ[μ] ⇑(itoIntegralCLM hB T hBmeas φ) := by
  obtain ⟨gfx, -, hgfx⟩ := discountedGBM_eq_itoIntegral hB hBmeas hBcont T 1 σ
  refine ⟨gfx, ?_⟩
  filter_upwards [hgfx, ItoIntegralBrownian.eval_zero_ae hB hBmeas] with ω hω h0
  rw [← hω, h0]
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul, mul_one]
  ring_nf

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

omit mΩ hB in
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
