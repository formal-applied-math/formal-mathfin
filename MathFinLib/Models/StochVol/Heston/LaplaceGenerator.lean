/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Models.StochVol.HestonCharacteristic
public import MathFinLib.Models.StochVol.Heston.IntegratedTransform

/-!
# Laplace Generator

The actual backward generator equation for complex Laplace parameters in the strip.

## Main results

* `hasDerivAt_globalAffineTransform`
* `globalAffineTransform_generator_pde`

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Heston

theorem hasDerivAt_globalAffineTransform (p : Parameters) (u w : Complex)
    (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hu : inClosedLaplaceStrip u) (hw : w.re ≤ 0)
    (x v t : Real) (ht : 0 ≤ t) :
    HasDerivAt (fun s : Real => globalAffineTransform p u w x v s)
      (globalAffineTransform p u w x v t * (laplaceCarry p u + modelA p * globalLaplaceD p u w t +
        laplaceRhs p u (globalLaplaceD p u w t) * (v : Complex))) t := by
  have hC := hasDerivAt_globalLaplaceC p u w hξ hρ hu hw t ht
  have hD := (hasDerivAt_globalLaplaceD p u w hξ hρ hu hw t ht).mul_const (v : Complex)
  exact ((hC.add_const (u * (x : Complex))).add hD).cexp

theorem globalAffineTransform_generator_pde (p : Parameters) (u w : Complex)
    (hξ : 0 < p.xi) (hρ : |p.rho| ≤ 1) (hu : inClosedLaplaceStrip u) (hw : w.re ≤ 0)
    (x v t : Real) (ht : 0 ≤ t) :
    deriv (fun s : Real => globalAffineTransform p u w x v s) t =
      hestonGenerator (p.r - p.q) p.kappa p.theta p.xi p.rho
        (fun y z : Real => globalAffineTransform p u w y z t) x v := by
  rw [(hasDerivAt_globalAffineTransform p u w hξ hρ hu hw x v t ht).deriv]
  change _ = hestonGenerator (p.r - p.q) p.kappa p.theta p.xi p.rho
    (cexpAffine2 (globalLaplaceC p u w t) u (globalLaplaceD p u w t)) x v
  rw [hestonGenerator_cexpAffine2]
  simp only [globalAffineTransform, laplaceCarry, modelA, laplaceRhs, laplaceA, laplaceB,
    laplaceConstant, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

end MathFinLib.Heston
