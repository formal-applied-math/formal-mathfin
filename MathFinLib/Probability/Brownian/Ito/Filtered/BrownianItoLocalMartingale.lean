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
`f(t,B_t) - f(0,B_0) - ∫₀ᵗ (f_t + ½ f_xx)(s,B_s) ds` is a local martingale of that filtration, on
all of `[0, ∞)`.  The chain rule for Itô differentials (`HasItoDifferential.comp_time`) gives it on
each horizon `[0, n]` for the filtration with the null sets added, and a local martingale on every
horizon is a local martingale (`isLocalMartingale_of_forall_min`).  The process is adapted to the
filtration without the null sets and continuous, so it is a local martingale there too
(`isLocalMartingale_of_le_filtration`).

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
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {f f_t f_x f_xx : ℝ → ℝ → ℝ}

/-- **Itô's formula as a local martingale.** Let `B` be a Brownian motion of a filtration `ℱ` with
every path continuous, and `f` with continuous `f_t`, `f_x`, `f_xx`, with no growth condition. Then
`f(t,B_t) - f(0,B_0) - ∫₀ᵗ (f_t + ½ f_xx)(s,B_s) ds` is a local martingale for `ℱ`. -/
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
      ℱ μ := by
  let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ f_t s (B s ω) + 1 / 2 * f_xx s (B s ω)
  have hsm {v : ℝ → ℝ → ℝ} (hv : Continuous fun p : ℝ × ℝ ↦ v p.1 p.2) {s t : ℝ≥0} (hst : s ≤ t) :
      StronglyMeasurable[ℱ t] fun ω ↦ v s (B s ω) :=
    hv.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk
      ((hB.stronglyAdapted s).mono (ℱ.mono hst)))
  have hpath {v : ℝ → ℝ → ℝ} (hv : Continuous fun p : ℝ × ℝ ↦ v p.1 p.2) (ω : Ω) :
      Continuous fun s : ℝ≥0 ↦ v s (B s ω) :=
    hv.comp (NNReal.continuous_coe.prodMk (hBc ω))
  have hgc (ω : Ω) : Continuous fun s ↦ g s ω :=
    (hpath hf_tc ω).add (continuous_const.mul (hpath hf_xxc ω))
  have hgp : IsStronglyPredictable ℱ g :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun _ ↦ (hsm hf_tc le_rfl).add (stronglyMeasurable_const.mul (hsm hf_xxc le_rfl)))
      fun ω _ ↦ (hgc ω).continuousWithinAt
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ f t (B t ω) - f 0 (B 0 ω) - driftPath g t ω
  have hMa : StronglyAdapted ℱ M := fun t ↦
    ((hsm hfc le_rfl).sub (hsm hfc (zero_le (a := t)))).sub
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive hgp.isStronglyProgressive t)
  have hMc (ω : Ω) : Continuous fun t ↦ M t ω :=
    ((hpath hfc ω).sub continuous_const).sub (continuous_timeMeasure_primitive (hgc ω))
  have hM0 (ω : Ω) : M 0 ω = 0 := by simp [M, driftPath]
  have hle : ℱ ≤ nullAugmentation ℱ μ := fun _ ↦ le_sup_left
  refine isLocalMartingale_of_le_filtration (isLocalMartingale_of_forall_min
    (fun t ↦ (hMa t).mono (hle t)) hMc hM0 fun n ↦ ?_) hle hMa hMc hM0
  -- on `[0, n]` the noise of the differential of `f(t, B_t)` is a local martingale
  let hW := (IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)
  have hWc : ∀ (_ : Unit) ω, Continuous fun t ↦ B t ω := fun _ ↦ hBc
  have h : HasItoDifferential hW n (fun t ω ↦ f t (B t ω)) g fun _ s ω ↦ f_x s (B s ω) * 1 :=
    (HasItoDifferential.comp_time hWc le_sup_right (.single_brownian hW hWc n) hf_t hf_x hf_xx hfc
      hf_tc hf_xc hf_xxc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp [g])
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  obtain ⟨N, hN, -, -, -, -, he⟩ := h.exists_isLocalMartingale le_sup_right hWc
  refine isLocalMartingale_congr_ae hN
    (fun t ↦ (hMa _).mono ((ℱ.mono (min_le_left _ _)).trans (hle t)))
    (fun ω ↦ ((hMc ω).comp (continuous_id.min continuous_const)).isCadlag)
    (he.mono fun ω h t ↦ ?_)
  simp only [M]
  rw [h t, NNReal.coe_zero]
  simp only [driftPath, g]
  ring

end MathFinLib
