/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale

/-!
# The local martingale of Itô's formula for Brownian motion

For `f` of class `C^{1,2}` with no growth condition and a Brownian motion `B` of any filtration,
`f(t,B_t) - f(0,B_0) - ∫₀ᵗ (f_t + ½ f_xx)(s,B_s) ds` is a local martingale on all of `[0, ∞)`, for
the filtration with the null sets added.  It comes from the chain rule for Itô differentials on each
horizon `[0, n]` (`HasItoDifferential.comp_time_of_isOpen`) and from the fact that a local
martingale on every horizon is a local martingale (`isLocalMartingale_of_forall_min`).

## Main results

* `IsFilteredPreBrownian.isLocalMartingale_ito`: the compensated process is a local martingale.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

Itô formula, local martingale, space-time function, Brownian motion, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {f f_t f_x f_xx : ℝ → ℝ → ℝ}

/-- **Itô's formula as a local martingale.** Let `B` be a Brownian motion of a filtration `ℱ` with
every path continuous, and `f` with continuous `f_t`, `f_x`, `f_xx`, with no growth condition. Then
`f(t,B_t) - f(0,B_0) - ∫₀ᵗ (f_t + ½ f_xx)(s,B_s) ds` is a local martingale for `ℱ` with the null
sets added. -/
theorem IsFilteredPreBrownian.isLocalMartingale_ito (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hf_t : ∀ t x, HasDerivAt (fun s ↦ f s x) (f_t t x) t)
    (hf_x : ∀ t x, HasDerivAt (fun u ↦ f t u) (f_x t x) x)
    (hf_xx : ∀ t x, HasDerivAt (fun u ↦ f_x t u) (f_xx t x) x)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2) :
    IsLocalMartingale (fun (t : ℝ≥0) ω ↦ f t (B t ω) - f 0 (B 0 ω)
        - ∫ s in Set.Ioc 0 t, (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)) ∂timeMeasure)
      (nullAugmentation ℱ μ) μ := by
  let hW := (IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)
  have hWc : ∀ (_ : Unit) ω, Continuous fun t ↦ B t ω := fun _ ↦ hBc
  let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)
  have hBa : StronglyAdapted (nullAugmentation ℱ μ) B := (hW.filtered ()).stronglyAdapted
  have hsm {v : ℝ → ℝ → ℝ} (hv : Continuous fun p : ℝ × ℝ ↦ v p.1 p.2) (s t : ℝ≥0) (hst : s ≤ t) :
      StronglyMeasurable[nullAugmentation ℱ μ t] fun ω ↦ v s (B s ω) :=
    hv.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk
      ((hBa s).mono ((nullAugmentation ℱ μ).mono hst)))
  have hpath {v : ℝ → ℝ → ℝ} (hv : Continuous fun p : ℝ × ℝ ↦ v p.1 p.2) (ω : Ω) :
      Continuous fun s : ℝ≥0 ↦ v s (B s ω) :=
    hv.comp (NNReal.continuous_coe.prodMk (hBc ω))
  have hgc (ω : Ω) : Continuous fun s ↦ g s ω :=
    (hpath hf_tc ω).add (continuous_const.mul (hpath hf_xxc ω))
  have hgp : IsStronglyPredictable (nullAugmentation ℱ μ) g :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun s ↦ (hsm hf_tc s s le_rfl).add (stronglyMeasurable_const.mul (hsm hf_xxc s s le_rfl)))
      fun ω _ ↦ (hgc ω).continuousWithinAt
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ f t (B t ω) - f 0 (B 0 ω) - driftPath g t ω
  have hMa : StronglyAdapted (nullAugmentation ℱ μ) M := fun t ↦
    ((hsm hfc t t le_rfl).sub (hsm hfc 0 t zero_le)).sub
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive hgp.isStronglyProgressive t)
  have hMc (ω : Ω) : Continuous fun t ↦ M t ω :=
    ((hpath hfc ω).sub continuous_const).sub (continuous_timeMeasure_primitive (hgc ω))
  refine isLocalMartingale_of_forall_min hMa hMc (fun ω ↦ by simp [M, driftPath]) fun n ↦ ?_
  have hBd : HasItoDifferential hW n B (fun _ _ ↦ 0) fun _ _ _ ↦ 1 := .single_brownian hW hWc n
  have h := HasItoDifferential.comp_time_of_isOpen hWc le_sup_right (fun _ : Unit ↦ hBd)
    isOpen_univ
    (HasC12On.of_scalar (U := Set.univ) (fun p _ ↦ hf_t p.1 p.2) (fun p _ ↦ hf_x p.1 p.2)
      (fun p _ ↦ hf_xx p.1 p.2) hfc.continuousOn hf_tc.continuousOn hf_xc.continuousOn
      hf_xxc.continuousOn)
    (Filter.Eventually.of_forall fun _ _ _ ↦ Set.mem_univ _)
  have h' : HasItoDifferential hW n (fun t ω ↦ f t (B t ω)) g
      fun _ s ω ↦ ∑ _i : Unit, f_x s (B s ω) * 1 :=
    h.congr (Filter.Eventually.of_forall fun _ _ _ ↦ rfl)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        simp [itoDriftND, g])
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
  obtain ⟨N, hN, -, -, -, -, he⟩ := h'.exists_isLocalMartingale le_sup_right hWc
  refine isLocalMartingale_congr_ae hN
    (fun t ↦ (hMa _).mono ((nullAugmentation ℱ μ).mono (min_le_left _ _)))
    (fun ω ↦ ((hMc ω).comp (continuous_id.min continuous_const)).isCadlag)
    (he.mono fun ω h t ↦ ?_)
  simp only [M]
  rw [h t, NNReal.coe_zero]
  simp only [driftPath, g]
  ring

end MathFinLib
