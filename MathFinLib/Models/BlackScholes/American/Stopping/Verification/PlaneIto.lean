/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Models.BlackScholes.American.Stopping.Verification.PlanePartial

/-!
# Ito's formula for globally C2 plane functions

Itô's formula for a function of time and a Brownian motion that is `C²` on the plane, on all of
`[0, ∞)` at once. The Brownian motion is one of any filtration, and the local martingale is one for
that filtration with the null sets added. It comes from the chain rule for Itô differentials on each
horizon `[0, n]` (`HasItoDifferential.comp_time_of_isOpen`) and from the fact that a local
martingale on every horizon is a local martingale (`isLocalMartingale_of_forall_min`).

## Main definitions

* `planeGenerator`: the operator
  `planePartial G (1,0) z + (1/2) * planePartial (planePartial G (0,1)) (0,1) z`, the time
  derivative plus half the second space derivative.

## Main results

* `planeGenerator_eq_partials`: for `G` of class `C²`, `planeGenerator G (t,w)` is `∂ₜ G` plus
  `1/2` times `∂ₓₓ G` at `(t,w)`.
* `planeGenerator_continuous`: for `G` of class `C²`, the generator is continuous.
* `plane_ito_localMartingale`: for a Brownian motion `W` of a filtration `ℱ` with continuous paths
  and `G` of class `C²`, there is a continuous local martingale `M` for `ℱ` with the null sets added
  such that for every `t`, `G (t, W t) - G (0, W 0)` equals `M t` plus the time integral of
  `planeGenerator G` along the path, almost surely.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.6

## Tags

Itô formula, C2 function, local martingale, space-time function, Brownian filtration, MSC 60G40,
MSC 60H05
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open MeasureTheory ProbabilityTheory
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open scoped NNReal

/-- The second-order operator
`planePartial G (1,0) z + (1/2)*planePartial (planePartial G (0,1)) (0,1) z`, i.e. the time
derivative plus half the second space derivative. -/
noncomputable def planeGenerator (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  planePartial G (1,0) z + (1/2)*planePartial (planePartial G (0,1)) (0,1) z

theorem planeGenerator_eq_partials {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (t w : ℝ) :
    planeGenerator G (t,w) = deriv (fun s => G (s,w)) t +
      (1/2)*deriv (deriv (fun y => G (t,y))) w := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hx : ContDiff ℝ 1 (planePartial G (0,1)) := planePartial_contDiff hG _
  have he : (fun y => planePartial G (0,1) (t,y)) = deriv (fun y => G (t,y)) := by
    funext y
    exact (planePartial_hasDeriv_space (hd (t,y))).deriv.symm
  unfold planeGenerator
  rw [← (planePartial_hasDeriv_time (hd (t,w))).deriv,
    ← (planePartial_hasDeriv_space (hx.differentiable (by norm_num) (t,w))).deriv,he]

theorem planeGenerator_continuous {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    Continuous (planeGenerator G) :=
  (planePartial_contDiff hG (1,0)).continuous.add
    (continuous_const.mul (planePartial_contDiff (planePartial_contDiff hG (0,1)) (0,1)).continuous)

/-- **Itô's formula for a `C²` function of time and Brownian motion.** Let `W` be a Brownian motion
of a filtration `ℱ` with every path continuous, and `G` of class `C²` on the plane, with no growth
condition. There is a local martingale `M` for `ℱ` with the null sets added, with every path
continuous, such that for every `t`, almost surely,
`G (t, W t) - G (0, W 0) = M t + ∫₀ᵗ (∂ₜG + ½ ∂ₓₓG) (s, W s) ds`. -/
theorem plane_ito_localMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownian W ℱ P) (hpaths : ∀ ω, Continuous (fun t => W t ω))
    {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => M t ω)) ∧
      IsLocalMartingale M (nullAugmentation ℱ P) P ∧
      ∀ t : ℝ≥0, (fun ω => G (t,W t ω)-G (0,W 0 ω)) =ᵐ[P]
        (fun ω => M t ω + ∫ s in Set.Ioc 0 t,
          planeGenerator G (s,W s ω) ∂MathFinLib.ItoIntegralL2.timeMeasure) := by
  let hB := (IsBrownianFamily.singleton hW).nullAugmentation (μ := P)
  have hBc : ∀ (_ : Unit) ω, Continuous fun t => W t ω := fun _ => hpaths
  let g : ℝ≥0 → Ω → ℝ := fun s ω => planeGenerator G (s, W s ω)
  have hWa : StronglyAdapted (nullAugmentation ℱ P) W := (hB.filtered ()).stronglyAdapted
  have hgc (ω : Ω) : Continuous fun s => g s ω :=
    (planeGenerator_continuous hG).comp (NNReal.continuous_coe.prodMk (hpaths ω))
  have hgp : IsStronglyPredictable (nullAugmentation ℱ P) g :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun s => (planeGenerator_continuous hG).comp_stronglyMeasurable
        (stronglyMeasurable_const.prodMk (hWa s)))
      fun ω _ => (hgc ω).continuousWithinAt
  let M : ℝ≥0 → Ω → ℝ := fun t ω => G (t, W t ω) - G (0, W 0 ω) - driftPath g t ω
  have hMa : StronglyAdapted (nullAugmentation ℱ P) M := fun t =>
    ((hG.continuous.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk (hWa t))).sub
      (hG.continuous.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk
        ((hWa 0).mono ((nullAugmentation ℱ P).mono zero_le))))).sub
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive
        hgp.isStronglyProgressive t)
  have hMc (ω : Ω) : Continuous fun t => M t ω :=
    ((hG.continuous.comp (NNReal.continuous_coe.prodMk (hpaths ω))).sub continuous_const).sub
      (continuous_timeMeasure_primitive (hgc ω))
  refine ⟨M, hMc, isLocalMartingale_of_forall_min hMa hMc (fun ω => by simp [M, driftPath])
      fun n => ?_,
    fun t => Filter.Eventually.of_forall fun ω => by simp only [M, g, driftPath]; ring⟩
  have hWd : HasItoDifferential hB n W (fun _ _ => 0) fun _ _ _ => 1 :=
    (HasItoDifferential.drift_add_brownian hB hBc n 0 fun _ => 1).congr
      (Filter.Eventually.of_forall fun ω t _ => by simp)
      (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl)
      fun _ => Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hx : ContDiff ℝ 1 (planePartial G (0,1)) := planePartial_contDiff hG _
  have h := HasItoDifferential.comp_time_of_isOpen hBc le_sup_right (fun _ : Unit => hWd)
    isOpen_univ
    (HasC12On.of_scalar (U := Set.univ) (f := fun t w => G (t,w))
      (f_t := fun t w => planePartial G (1,0) (t,w)) (f_x := fun t w => planePartial G (0,1) (t,w))
      (f_xx := fun t w => planePartial (planePartial G (0,1)) (0,1) (t,w))
      (fun _ _ => planePartial_hasDeriv_time (hd _)) (fun _ _ => planePartial_hasDeriv_space (hd _))
      (fun _ _ => planePartial_hasDeriv_space (hx.differentiable (by norm_num) _))
      hG.continuous.continuousOn (planePartial_contDiff hG (n := 1) _).continuous.continuousOn
      hx.continuous.continuousOn (planePartial_contDiff hx (n := 0) _).continuous.continuousOn)
    (Filter.Eventually.of_forall fun _ _ _ => Set.mem_univ _)
  have h' : HasItoDifferential hB n (fun t ω => G (t, W t ω)) g
      fun _ s ω => ∑ _i : Unit, planePartial G (0,1) (s, W s ω) * 1 :=
    h.congr (Filter.Eventually.of_forall fun _ _ _ => rfl)
      (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
        simp [itoDriftND, g, planeGenerator])
      fun _ => Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl
  obtain ⟨N, hN, -, -, -, -, he⟩ := h'.exists_isLocalMartingale le_sup_right hBc
  refine isLocalMartingale_congr_ae hN
    (fun t => (hMa _).mono ((nullAugmentation ℱ P).mono (min_le_left _ _)))
    (fun ω => ((hMc ω).comp (continuous_id.min continuous_const)).isCadlag)
    (he.mono fun ω h t => ?_)
  simp only [M]
  rw [h t, NNReal.coe_zero]
  ring

end MathFinLib.BlackScholes.AmericanPut.Stopping
