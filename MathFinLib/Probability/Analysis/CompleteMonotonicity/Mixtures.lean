/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.RateTransform
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Complete monotonicity and positive mixtures

Finite positive exponential sums and their transforms serve as approximations to completely
monotone functions. A lower Pick extension agrees with the transform on the left half-plane.

## Main definitions

* `CompletelyMonotoneFrom`: all alternating derivatives are nonnegative on a closed tail.
* `mixSum`, `mixTransform`: a finite exponential sum and its rational transform.
* `MixtureBound`: nonnegative mixture weights with bounded total mass.
* `lowerDomain`, `HasLowerPick`: the lower half-plane and the sign of a holomorphic extension there.

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickData.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFinLib.CompleteMonotonicity

open MathFinLib.BlackScholes.AmericanPut.Hyper
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

/-- Smoothness and alternating derivative signs at each point of `[T, ∞)`, including
nonnegativity for the derivative of order zero. -/
def CompletelyMonotoneFrom (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t : ℝ, T ≤ t → ContDiffAt ℝ ∞ f t ∧
    ∀ j : ℕ, 0 ≤ (-1:ℝ)^j * iteratedDeriv j f t

/-- The finite exponential mixture with weights `A n j` and decay rates `j / n`,
for indices from `0` through `n²`. -/
def mixSum (A : ℕ → ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n^2+1), A n j * Real.exp (-((j:ℝ)/n) * t)

/-- The rational continuation of the rate transform of `mixSum A n`. -/
def mixTransform (A : ℕ → ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n^2+1), (A n j : ℂ) / (((j:ℝ)/n:ℝ) - z)

/-- Nonnegative mixture weights with total mass at most `C` for each `n`, where `C > 0`. -/
structure MixtureBound (A : ℕ → ℕ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  nonneg : ∀ n j : ℕ, 0 ≤ A n j
  bound : ∀ n : ℕ, ∑ j ∈ Finset.range (n^2+1), A n j ≤ C

/-- The open lower half-plane in the complex rate variable. -/
def lowerDomain : Set ℂ := {z | z.im < 0}

/-- The rate transform on the part of the lower half-plane with negative real part extends
holomorphically to the whole lower half-plane with nonpositive imaginary part. -/
def HasLowerPick (f : ℝ → ℝ) : Prop :=
  ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P lowerDomain ∧
    (∀ z ∈ lowerDomain, (P z).im ≤ 0) ∧
    ∀ z ∈ lowerDomain, z.re < 0 → P z = rateTransform 0 (fun t ↦ (f t : ℂ)) z

end

end MathFinLib.CompleteMonotonicity
