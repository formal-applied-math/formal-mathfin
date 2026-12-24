/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianItoLocalMartingale
public import MathFinLib.Models.BlackScholes.American.Stopping.Verification.PlanePartial

/-!
# Ito's formula for globally C2 plane functions

Itô's formula for a function of time and a Brownian motion that is `C²` on the plane, on all of
`[0, ∞)` at once: the case of `IsFilteredPreBrownian.isLocalMartingale_ito` in the plane's partial
derivatives.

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
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hx : ContDiff ℝ 1 (planePartial G (0,1)) := planePartial_contDiff hG _
  have hcont {H : ℝ × ℝ → ℝ} (hH : Continuous H) : Continuous fun p : ℝ × ℝ => H (p.1, p.2) := hH
  have hM := IsFilteredPreBrownian.isLocalMartingale_ito hW hpaths (f := fun t w => G (t,w))
    (f_t := fun t w => planePartial G (1,0) (t,w)) (f_x := fun t w => planePartial G (0,1) (t,w))
    (f_xx := fun t w => planePartial (planePartial G (0,1)) (0,1) (t,w))
    (fun _ _ => planePartial_hasDeriv_time (hd _)) (fun _ _ => planePartial_hasDeriv_space (hd _))
    (fun _ _ => planePartial_hasDeriv_space (hx.differentiable (by norm_num) _))
    (hcont hG.continuous) (hcont (planePartial_contDiff hG (n := 1) _).continuous)
    (hcont hx.continuous) (hcont (planePartial_contDiff hx (n := 0) _).continuous)
  refine ⟨_, fun ω => ?_, hM, fun t => Filter.Eventually.of_forall fun ω => ?_⟩
  · have hpath : Continuous fun s : ℝ≥0 => ((s : ℝ), W s ω) :=
      NNReal.continuous_coe.prodMk (hpaths ω)
    exact ((hG.continuous.comp hpath).sub continuous_const).sub
      (continuous_timeMeasure_primitive ((planeGenerator_continuous hG).comp hpath))
  · simp only [planeGenerator]
    ring

end MathFinLib.BlackScholes.AmericanPut.Stopping
