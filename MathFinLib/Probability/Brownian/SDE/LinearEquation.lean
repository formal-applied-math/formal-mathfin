/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.ScalarSolution

/-!
# The linear equation and geometric Brownian motion

The equation `dX = X (a dt + ∑ⱼ σⱼ dBʲ)`, whose coefficients `a` and `σⱼ` are processes, has the
solution

`X_t = X_0 exp(∫₀ᵗ (a - ½ ∑ⱼ σⱼ²) ds + ∑ⱼ ∫₀ᵗ σⱼ dBʲ)`

and no other one. The exponent enters as a process `L` with that differential, so no integral has to
be named. Existence is Itô's formula for the exponential. For uniqueness, `X e^{-L}` has no drift
and no noise, so it does not move; this asks nothing of the size of `X` or of the coefficients.

With constant coefficients the solution is geometric Brownian motion, the price of a stock in the
Black–Scholes model.

## Main results

* `HasItoDifferential.exp`: the differential of `e^L`.
* `HasItoDifferential.ae_forall_eq_zero`: a process without drift and noise does not move.
* `HasItoDifferential.mul_exp`: `ξ e^L` solves the linear equation.
* `HasItoDifferential.ae_forall_eq_mul_exp`: every solution is `X_0 e^{L - L_0}`.
* `isScalarSDESolution_geometric`: geometric Brownian motion solves `dX = m X dt + ∑ⱼ vⱼ X dBʲ`.
* `IsScalarSDESolution.ae_forall_eq_geometric`: it is the only solution.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Section 5.6
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Example 5.1.1

## Tags

linear stochastic differential equation, stochastic exponential, geometric Brownian motion,
strong solution, pathwise uniqueness, MSC 60H10
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open scoped NNReal

namespace MathFinLib

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {T : ℝ≥0}

/-! ### Processes as coefficients -/

namespace HasItoDifferential

variable {X L ℓ a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}

/-- **The differential of an exponential.** If `dL = ℓ dt + ∑ⱼ σⱼ dBʲ`, then
`d(e^L) = (ℓ + ½ ∑ⱼ σⱼ²) e^L dt + ∑ⱼ σⱼ e^L dBʲ`. -/
theorem exp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hL : HasItoDifferential hB T L ℓ σ) :
    HasItoDifferential hB T (fun t ω ↦ Real.exp (L t ω))
      (fun s ω ↦ (ℓ s ω + 1 / 2 * ∑ j, σ j s ω ^ 2) * Real.exp (L s ω))
      fun j s ω ↦ σ j s ω * Real.exp (L s ω) := by
  refine (hL.comp_scalar hBc h0 isOpen_univ Real.contDiff_exp.contDiffOn
    (ae_of_all _ fun _ _ _ ↦ mem_univ _)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_) fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [Real.deriv_exp, ← sq]
    ring
  · simp only [Real.deriv_exp]
    ring

/-- **A process without drift and noise does not move**: if `dX = 0` on `[0, T]`, then `X_t = X_0`
for all `t ≤ T`, almost surely. -/
theorem ae_forall_eq_zero (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : HasItoDifferential hB T X (fun _ _ ↦ 0) fun _ _ _ ↦ 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω := by
  obtain ⟨x, a', σ', hσ', -, -, -, hae, hσe, he⟩ := h
  filter_upwards [he, hae, ae_all_iff.2 fun j ↦ localItoMod_linearCombination (hB.filtered j)
    (hBc j) (hσ' j) (hσ' j) (hσ' j) 0 0 ((hσe j).mono fun ω h1 ↦ h1.mono fun s hs ↦ by
      simpa using hs)] with ω h1 h2 h3
  have h4 (t : ℝ≥0) (ht : t ≤ T) : X t ω = x ω := by
    have h5 (j : J) : localItoMod (hB.filtered j) (hσ' j) t ω = 0 := by rw [h3 j t ht]; ring
    have h6 : driftPath a' t ω = 0 := by
      rw [driftPath_congr_ae (v := fun _ _ ↦ 0) h2 ht]
      simp [driftPath]
    simp [h1 t ht, h5, h6]
  exact fun t ht ↦ (h4 t ht).trans (h4 0 zero_le).symm

/-- **The solution of the linear equation.** Let `ξ` be known at time zero and
`dL = (a - ½ ∑ⱼ σⱼ²) dt + ∑ⱼ σⱼ dBʲ`. Then `X = ξ e^L` satisfies
`dX = a X dt + ∑ⱼ σⱼ X dBʲ`. -/
theorem mul_exp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ)
    (hL : HasItoDifferential hB T L (fun s ω ↦ a s ω - 1 / 2 * ∑ j, σ j s ω ^ 2) σ) :
    HasItoDifferential hB T (fun t ω ↦ ξ ω * Real.exp (L t ω))
      (fun s ω ↦ a s ω * (ξ ω * Real.exp (L s ω)))
      fun j s ω ↦ σ j s ω * (ξ ω * Real.exp (L s ω)) := by
  have h1 : HasItoDifferential hB T (fun _ ω ↦ ξ ω) (fun _ _ ↦ 0) fun _ _ _ ↦ 0 :=
    of_driftPath hB hBc hξ (.const 0) (ae_of_all _ fun _ _ _ ↦ by simp [driftPath])
  refine (h1.mul hBc h0 (hL.exp hBc h0)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_) fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [zero_mul, Finset.sum_const_zero]
    ring
  · simp only
    ring

/-- **The linear equation has one solution.** If `dX = a X dt + ∑ⱼ σⱼ X dBʲ` and
`dL = (a - ½ ∑ⱼ σⱼ²) dt + ∑ⱼ σⱼ dBʲ`, then `X_t = X_0 e^{L_t - L_0}` for all `t ≤ T`, almost
surely. -/
theorem ae_forall_eq_mul_exp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hX : HasItoDifferential hB T X (fun s ω ↦ a s ω * X s ω) fun j s ω ↦ σ j s ω * X s ω)
    (hL : HasItoDifferential hB T L (fun s ω ↦ a s ω - 1 / 2 * ∑ j, σ j s ω ^ 2) σ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = X 0 ω * Real.exp (L t ω - L 0 ω) := by
  -- `X e^{-L}` has neither drift nor noise
  have h1 := hX.mul hBc h0 (((const hB hBc T 0).sub hL hBc).exp hBc h0)
  have h2 : HasItoDifferential hB T (fun t ω ↦ X t ω * Real.exp (0 - L t ω)) (fun _ _ ↦ 0)
      fun _ _ _ ↦ 0 := by
    refine h1.congr (ae_of_all _ fun _ _ _ ↦ rfl) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
    · have h3 : ∑ j, σ j s ω * X s ω * ((0 - σ j s ω) * Real.exp (0 - L s ω))
          = -(X s ω * Real.exp (0 - L s ω)) * ∑ j, σ j s ω ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h4 : ∑ j, (0 - σ j s ω) ^ 2 = ∑ j, σ j s ω ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [h3, h4]
      ring
    · simp only
      ring
  filter_upwards [ae_forall_eq_zero hBc h2] with ω h t ht
  calc X t ω = X t ω * Real.exp (0 - L t ω) * Real.exp (L t ω) := by
        rw [mul_assoc, ← Real.exp_add, sub_add_cancel, Real.exp_zero, mul_one]
    _ = X 0 ω * Real.exp (L t ω - L 0 ω) := by
        rw [h t ht, mul_assoc, ← Real.exp_add]
        congr 2
        ring

end HasItoDifferential

/-! ### Constant coefficients: geometric Brownian motion -/

variable {ξ : Ω → ℝ} {m : ℝ} {v : J → ℝ}

/-- **Geometric Brownian motion solves its equation**: on a filtration that contains the null sets
at time zero, `X_t = ξ exp((m - ½ ∑ⱼ vⱼ²) t + ∑ⱼ vⱼ Bʲ_t)` solves `dX = m X dt + ∑ⱼ vⱼ X dBʲ` on every
`[0, T]`, from every start `ξ` that is known at time zero. -/
theorem isScalarSDESolution_geometric (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ) (hξ : Measurable[ℱ 0] ξ) (m : ℝ)
    (v : J → ℝ) (T : ℝ≥0) :
    IsScalarSDESolution hB (fun _ x ↦ m * x) (fun _ x j ↦ v j * x) T ξ fun t ω ↦
      ξ ω * Real.exp ((m - 1 / 2 * ∑ j, v j ^ 2) * t + ∑ j, v j * B j t ω) := by
  have hc : IsPathIntegrableCoeff (fun _ (x : Unit → ℝ) (_ : Unit) ↦ m * x ())
      fun _ x _ j ↦ v j * x () :=
    .of_continuous (b := fun x _ ↦ m * x ()) (σ := fun x _ j ↦ v j * x ()) (by fun_prop)
      (by fun_prop)
  refine (isScalarSDESolution_iff_hasItoDifferential hBc (hc T)).2 ⟨fun t ↦ ?_, fun ω ↦ ?_, ?_,
    (HasItoDifferential.brownian hB hBc T (m - 1 / 2 * ∑ j, v j ^ 2) v).mul_exp
      (a := fun _ _ ↦ m) hBc h0 hξ⟩
  · have hξt : Measurable[ℱ t] ξ := hξ.mono (ℱ.mono zero_le) le_rfl
    have hBt (j : J) : Measurable[ℱ t] (B j t) := ((hB.filtered j).stronglyAdapted t).measurable
    let : MeasurableSpace Ω := ℱ t
    exact (hξt.mul (measurable_const.add
      (Finset.measurable_fun_sum _ fun j _ ↦ (hBt j).const_mul (v j))).exp).stronglyMeasurable
  · have h1 (j : J) := hBc j ω
    fun_prop
  · filter_upwards [ae_all_iff.2 fun j ↦ (hB.law j).eval_zero_ae_eq_zero] with ω h1
    simp [h1]

/-- **Geometric Brownian motion is the only solution** of `dX = m X dt + ∑ⱼ vⱼ X dBʲ` from `ξ`:
almost surely, at all times of `[0, T]`. -/
theorem FilteredIto.IsScalarSDESolution.ae_forall_eq_geometric
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {X : ℝ≥0 → Ω → ℝ}
    (h : IsScalarSDESolution hB (fun _ x ↦ m * x) (fun _ x j ↦ v j * x) T ξ X) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = ξ ω * Real.exp ((m - 1 / 2 * ∑ j, v j ^ 2) * t + ∑ j, v j * B j t ω) := by
  filter_upwards [HasItoDifferential.ae_forall_eq_mul_exp (a := fun _ _ ↦ m)
    (σ := fun j _ _ ↦ v j) hBc h0 (h.hasItoDifferential hBc (by fun_prop))
    (HasItoDifferential.brownian hB hBc T (m - 1 / 2 * ∑ j, v j ^ 2) v), h.zero_ae hBc,
    ae_all_iff.2 fun j ↦ (hB.law j).eval_zero_ae_eq_zero] with ω h1 h2 h3 t ht
  rw [h1 t ht, h2]
  simp [h3]

end MathFinLib
