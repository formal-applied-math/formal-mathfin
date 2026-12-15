/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.WindowsBuild
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Algebra

/-! # The Fourier windows for an exponentially integrable spectrum

For `0 < ρ` and `A ≠ 0`, the relation `Represents T ρ A` between functions and power series is
the relation of a `FourierWindows (-ρ)` structure. This combines the window construction of
`windows_of_closure` with closure of `Represents T ρ A` under products and derivatives.

## Main results

* `windows_exists`: some `W : FourierWindows (-ρ)` has `W.R = Represents T ρ A`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier window, Laplace representation, power series, MSC 44A10, MSC 12H05
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet

/-- For `0 < ρ` and `A ≠ 0`, some Fourier windows structure has relation `Represents T ρ A`. -/
theorem windows_exists (T : ℝ) {ρ : ℝ} {A : ℂ} (hρ : 0 < ρ) (hA : A ≠ 0) :
    ∃ W : FourierWindows (-(ρ:ℂ)), W.R = Represents T ρ A :=
  windows_of_closure T hρ hA (Represents.product hρ) Represents.jets

end MathFin.BlackScholes.AmericanPut.Hyper.Packet
