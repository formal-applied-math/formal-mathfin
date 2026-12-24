/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A mean-reverting variance equation beyond the short-horizon contraction

The GARCH diffusion `dv = κ(θ − v) dt + ξ v dW`, a continuous-time limit of GARCH(1,1), is a
standard model of a mean-reverting variance. Take `κ = 2`, long-run variance
`θ = 0.04`, `ξ = 0.5`, initial variance `0.09` and a horizon of one year. Does the equation have
exactly one solution over the whole year, and how fast does Picard iteration find it?

The drift is `2`-Lipschitz and the diffusion coefficient `1/2`-Lipschitz, so the one-step
contraction constant `T·L_b + √T·L_σ` equals `5/2` and the direct Banach argument does not apply.
The any-horizon theorem still gives exactly one fixed point, and thirty Picard iterations from
any starting process reduce the squared `L²` distance to it by a factor of at least `100`
(`solution_oneYear`).

## Scope

The parameters are illustrative. The solution is a fixed point in the predictable `L²` space on
`[0, 1]`; positivity of the variance and properties of its paths are not claimed. The Brownian
motion is given, with continuous paths, as the canonical one is (`solution_canonical`).

## What the library supplies

* `MathFinLib.SDEExistence.picardMap_exists_unique_fixedPoint_any_horizon`: existence and
  uniqueness on every horizon.
* `MathFinLib.SDEExistence.picardMap_iterate_norm_sq_le`: the factorial rate of the iterates.

## References

* [B. Øksendal, *Stochastic Differential Equations*][Oksendal2003], theorem 5.2.1

## Tags

GARCH diffusion, mean-reverting variance, stochastic differential equation, Picard iteration,
existence and uniqueness, MSC 60H10, MSC 91G30, JEL C58
-/

@[expose] public section

namespace MathFinLib.Examples.GarchDiffusion

open MeasureTheory ProbabilityTheory MathFinLib.SDEExistence
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal

/-- Reversion at speed `2` towards the variance `0.04`. -/
noncomputable def drift (v : ℝ) : ℝ := 2 * (0.04 - v)

/-- Volatility of variance proportional to the variance, with coefficient `1/2`. -/
noncomputable def diffusion (v : ℝ) : ℝ := v / 2

theorem lipschitz_drift : LipschitzWith 2 drift :=
  .of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, drift, drift,
      show 2 * (0.04 - x) - 2 * (0.04 - y) = -2 * (x - y) by ring, abs_mul]
    norm_num

theorem lipschitz_diffusion : LipschitzWith (1 / 2) diffusion :=
  .of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, diffusion, diffusion, ← sub_div, abs_div]
    norm_num [div_eq_inv_mul]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The constant initial variance `0.09`, as an element of the predictable `L²` space. -/
noncomputable def initial (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hBm : ∀ t, Measurable (B t)) :
    Lp ℝ 2 (trimMeasureT (μ := μ) 1 (natFiltration hBm)) :=
  (memLp_const 0.09).toLp _

/-- The Picard map of the sample equation over one year. -/
noncomputable def step (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) :=
  picardMap hB 1 hBm hBc lipschitz_drift lipschitz_diffusion (initial μ hBm)

/-- **One solution over the year, though one Picard step does not contract.** The short-horizon
constant is at least `1`, the Picard map has exactly one fixed point, and thirty iterations from
any starting process cut the squared distance to it at least a hundredfold. -/
theorem solution_oneYear (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) :
    1 ≤ ((1 : ℝ≥0) : ℝ) * ((2 : ℝ≥0) : ℝ)
        + Real.sqrt ((1 : ℝ≥0) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) ∧
      ∃ X, step hB hBm hBc X = X ∧ (∀ Y, step hB hBm hBc Y = Y → Y = X) ∧
        ∀ Y, ‖(step hB hBm hBc)^[30] Y - X‖ ^ 2 ≤ 1 / 100 * ‖Y - X‖ ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨X, hX, huniq⟩ := picardMap_exists_unique_fixedPoint_any_horizon hB 1 hBm hBc
    lipschitz_drift lipschitz_diffusion (initial μ hBm)
  refine ⟨X, hX, huniq, fun Y ↦ ?_⟩
  have h := picardMap_iterate_norm_sq_le hB 1 hBm hBc lipschitz_drift lipschitz_diffusion
    (initial μ hBm) Y X 30
  rw [Function.iterate_fixed hX 30] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  norm_num [picardRate, Nat.factorial]

/-- The canonical Brownian motion carries the solution, so the statement is not vacuous. -/
theorem solution_canonical :
    ∃! X, step isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian
      continuous_brownian X = X :=
  let ⟨_, X, hX, huniq, _⟩ := solution_oneYear
    isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian continuous_brownian
  ⟨X, hX, huniq⟩

end MathFinLib.Examples.GarchDiffusion
