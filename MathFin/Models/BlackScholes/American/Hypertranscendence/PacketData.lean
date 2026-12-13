/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.WindowLimit
public import MathFin.Models.BlackScholes.American.Hypertranscendence.CauchyWindow
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Window

/-!
# Fourier data at the integer multiples of a decay rate

Definitions for the Fourier-packet argument. A rate density `w` on `ℝ` represents a function on a
tail as its Laplace transform. Testing `w` against smooth compactly supported functions near
`n ρ` and weighting by a power of the frequency defines its local Fourier coefficients.

## Main definitions

* `Test s χ`: `χ` is smooth, compactly supported, with support in `s`.
* `band ρ n`, `gap ρ n`: the intervals `(n ρ - ρ, n ρ + ρ)` and `(n ρ, n ρ + ρ)`.
* `wave w χ y`: the Fourier integral of `χ * w` at frequency `y`.
* `limit p u w χ a`: the weighted, phase-shifted `wave w χ y` tends to `a` as `y → ∞`.
* `rapid w χ`: `limit p 0 w χ 0` for all `p ≥ 0`.
* `order n`: `3 n / 2`.
* `Modes ρ A w a N`: the coefficients at `n ρ`, `1 ≤ n ≤ N`, are `A ^ n * coeff n a`, and tests
  in the gaps are rapidly decreasing.
* `conv`, `tilt`, `lap`, `freq`: convolution, exponential tilt, Laplace transform, and
  multiplication by `-x`.
* `Spectrum T ρ w`, `Rep T ρ f w`: a continuous density vanishing below `ρ` with integrable tilts
  beyond `T`, representing `f` on a tail.
* `convolutionPower w m`: the `m`-th convolution power, with `convolutionPower w 0 = 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, Fourier coefficients, convolution, spectral density, hypertranscendence,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

/-- A test supported in an open subset of the rate axis. -/
structure Test (s : Set ℝ) (χ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ s

/-- The open interval `(n ρ - ρ, n ρ + ρ)` around the `n`-th center. -/
def band (ρ : ℝ) (n : ℕ) : Set ℝ := Ioo ((n:ℝ)*ρ-ρ) (n*ρ+ρ)
/-- The open interval `(n ρ, n ρ + ρ)` between the `n`-th and `(n + 1)`-st centers. -/
def gap (ρ : ℝ) (n : ℕ) : Set ℝ := Ioo ((n:ℝ)*ρ) (n*ρ+ρ)

/-- The Fourier integral `∫ x, phase y x * χ x * w x` of `w` tested against `χ`. -/
def wave (w χ : ℝ → ℂ) (y : ℝ) := ∫ x, phase y x * χ x * w x

/-- As `y → ∞`, `rayWeight p y * phase (-y) u * wave w χ y` tends to `a`: the local Fourier
coefficient of `w` at `u` of order `p` is `a`. -/
def limit (p u : ℝ) (w χ : ℝ → ℂ) (a : ℂ) : Prop :=
  Tendsto (fun y => (rayWeight p y : ℂ) * phase (-y) u * wave w χ y) atTop (𝓝 a)

/-- `limit p 0 w χ 0` for every `p ≥ 0`: the tested transform decays faster than every power. -/
def rapid (w χ : ℝ → ℂ) : Prop := ∀ p : ℝ, 0 ≤ p → limit p 0 w χ 0

/-- The order `3 n / 2` of the `n`-th Fourier mode. -/
def order (n : ℕ) : ℝ := 3 * (n:ℝ) / 2

/-- Asymptotics up to the rate (N+1)ρ. The first positive center is ρ. -/
structure Modes (ρ : ℝ) (A : ℂ) (w : ℝ → ℂ) (a : PowerSeries ℂ) (N : ℕ) : Prop where
  peak : ∀ n : ℕ, 0 < n → n ≤ N → ∀ χ, Test (band ρ n) χ →
    limit (order n) (n*ρ) w χ (A^n * coeff n a * χ (n*ρ))
  away : ∀ n : ℕ, 0 < n → n ≤ N → ∀ χ, Test (gap ρ n) χ → rapid w χ

/-- The convolution `x ↦ ∫ s, w s * v (x - s)`. -/
def conv (w v : ℝ → ℂ) (x : ℝ) := ∫ s, w s * v (x-s)

/-- The exponential tilt `x ↦ exp (-t x) * w x`. -/
def tilt (t : ℝ) (w : ℝ → ℂ) (x : ℝ) := Complex.exp (-(t:ℂ)*x) * w x

/-- The Laplace transform `z ↦ ∫ x, exp (-z x) * w x` of a rate density. -/
def lap (w : ℝ → ℂ) (z : ℂ) := ∫ x : ℝ, Complex.exp (-z*x) * w x

/-- A continuous density with a lower cutoff and exponential integrability. -/
structure Spectrum (T ρ : ℝ) (w : ℝ → ℂ) : Prop where
  cont : Continuous w
  below : ∀ x < ρ, w x = 0
  int : ∀ t : ℝ, T < t → Integrable (tilt t w)

/-- The density need represent a function only on a tail. -/
structure Rep (T ρ : ℝ) (f w : ℝ → ℂ) : Prop extends Spectrum T ρ w where
  tail : ∀ᶠ t : ℝ in atTop, f t = lap w t

/-- Multiplication of a density by `-x`, the effect of time differentiation. -/
def freq (w : ℝ → ℂ) (x : ℝ) : ℂ := -(x:ℂ) * w x

/-- Product powers start at the first power, indexed by 1. -/
def convolutionPower (w : ℝ → ℂ) : ℕ → (ℝ → ℂ)
  | 0 => 0
  | 1 => w
  | m+2 => conv (convolutionPower w (m+1)) w

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
