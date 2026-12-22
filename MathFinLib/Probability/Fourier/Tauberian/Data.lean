/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.TwoSidedLaplace
public import MathFinLib.Probability.Fourier.WindowLimit
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# A square-root Tauberian theorem with a pointwise envelope

Definitions for a square-root Tauberian theorem. A signal `g` has an edge branch with germ `A`
when its Fourier transform near `0` is `A (√(2π i y))` with `A` analytic at `0`, and the
transform is `C²` away from `0`. The later modules subtract two explicit model tails
`t^(-3/2)` and `t^(-5/2)` on `[1, ∞)` to obtain a `C²` Fourier transform; band-limited smoothing
and a one-sided comparison then recover the leading coefficient pointwise.

## Main definitions

* `edgeFreq y`: the frequency `2π i y`.
* `twoSidedLaplace f z`: the two-sided Laplace transform `∫ exp (-z t) f t dt`.
* `edgeWeight t`: the envelope `(1 + max t 0)^(3/2)`.
* `edgeModel t`, `edgeModel₂ t`: the model tails `t^(-3/2)` and `t^(-5/2)` on `[1, ∞)`, zero
  elsewhere.
* `edgeSignal ρ f t`: the exponentially scaled ray `exp (ρ t) f t` for `t > 0`, zero elsewhere.
* `EdgeBranch g A`: the square-root germ condition on the Fourier transform of `g`.

## Main results

* `edgeWeight_pos`: the square-root edge weight is strictly positive.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

Tauberian theorem, square-root singularity, Fourier transform, Laplace transform, American put,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform
noncomputable section

/-- The frequency `2π i y`. -/
def edgeFreq (y : ℝ) : ℂ := 2 * Real.pi * (y:ℂ) * Complex.I

/-- The envelope `(1 + max t 0)^(3/2)`. -/
def edgeWeight (t : ℝ) : ℝ := rayWeight (3/2) t

/-- The weight of the square-root edge is strictly positive. -/
theorem edgeWeight_pos (t : ℝ) : 0 < edgeWeight t :=
  rayWeight_pos _ _

/-- The model tail `t^(-3/2)` on `[1, ∞)`, zero elsewhere. -/
def edgeModel (t : ℝ) : ℂ :=
  if 1 ≤ t then (((t * Real.sqrt t)⁻¹ : ℝ) : ℂ) else 0

/-- The model tail `t^(-5/2)` on `[1, ∞)`, zero elsewhere. -/
def edgeModel₂ (t : ℝ) : ℂ := edgeModel t / t

/-- The exponentially scaled ray `exp (ρ t) f t` for `t > 0`, zero for `t ≤ 0`. -/
def edgeSignal (ρ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  if 0 < t then ((Real.exp (ρ*t) * f t : ℝ) : ℂ) else 0

/-- `A` is analytic at `0`, the Fourier transform of `g` equals `A (√(2π i y))` for `y` near `0`,
and it is `C²` at every `y ≠ 0`. Only the germ at zero and smoothness elsewhere on the imaginary
axis matter. -/
def EdgeBranch (g : ℝ → ℂ) (A : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ A 0 ∧
  (∀ᶠ y : ℝ in 𝓝 0, 𝓕 g y = A (Complex.sqrt (edgeFreq y))) ∧
  ∀ y : ℝ, y ≠ 0 → ContDiffAt ℝ 2 (𝓕 g) y

end
end MathFinLib.BlackScholes.AmericanPut.Hyper
