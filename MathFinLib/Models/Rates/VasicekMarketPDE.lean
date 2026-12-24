/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.VasicekMarket
public import MathFinLib.Models.Rates.AffineTermStructurePDE

/-!
# The Vasicek market price solves the Vasicek pricing PDE

The Vasicek bond market (`Models/Rates/VasicekMarket.lean`) and the term-structure PDE
(`Models/Rates/AffineTermStructurePDE.lean`) share the loadings `vasicekBondA`, `vasicekBondB`:
the market prices a unit payment at `T` at `A(T) e^{-B(T) r₀}`. The function `vasicekBondPrice`
reads this market value at the supplied maturity and starting short rate. At positive maturities
the price agrees with the affine expression on a neighbourhood, so its maturity and rate
derivatives satisfy the same PDE.

## Main definitions

* `MathFinLib.Rates.vasicekBondPrice`: the market value of a unit payment at maturity.

## Main results

* `MathFinLib.Rates.vasicekMarket_price_solves_pde`: the reference measure prices the Vasicek
  market, the price of a unit payment at `T` is `vasicekBondFormula θ σ κ T r₀`, and that function
  solves the Vasicek PDE at `(T, r₀)`.
* `MathFinLib.Rates.vasicekBondPrice_solves_pde`: the PDE for the market value as a function of
  maturity and the starting short rate.

## References

* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  §3.2.3

## Tags

Vasicek model, bond price, term-structure PDE, pricing measure, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib MathFinLib.Contracts Filter Topology
open scoped NNReal
open ItoIntegralL2

namespace MathFinLib.Rates

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
  (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ)

/-- **The Vasicek market price solves the Vasicek pricing PDE.** The reference measure prices the
Vasicek market at the horizon `T`, the market price of a unit payment at `T` is
`vasicekBondFormula θ σ κ T r₀`, and `vasicekBondFormula` satisfies
`−∂_τ u + κ(θ − r)·∂_r u + ½σ²·∂²_r u − r·u = 0` at `(T, r₀)`. -/
theorem vasicekMarket_price_solves_pde (T : ℝ≥0) :
    (vasicekMarket hB hBm r₀ θ σ hκ T).IsPricingMeasure T μ ∧
      (vasicekMarket hB hBm r₀ θ σ hκ T).price μ (zeroCouponBond T)
        = vasicekBondFormula θ σ κ T r₀ ∧
      -deriv (fun t ↦ vasicekBondFormula θ σ κ t r₀) T
        + κ * (θ - r₀) * deriv (vasicekBondFormula θ σ κ T) r₀
        + σ ^ 2 / 2 * deriv (deriv (vasicekBondFormula θ σ κ T)) r₀
        - r₀ * vasicekBondFormula θ σ κ T r₀ = 0 :=
  ⟨isPricingMeasure_vasicekMarket hB hBm r₀ θ σ hκ T, price_pay_vasicekMarket hB hBm r₀ θ σ hκ T,
    vasicekBondFormula_solves_pde θ σ hκ.ne' T r₀⟩

/-- The Vasicek market value of a unit payment at `τ.toNNReal` when the short rate starts at `r`. -/
noncomputable def vasicekBondPrice (τ r : ℝ) : ℝ :=
  (vasicekMarket hB hBm r θ σ hκ τ.toNNReal).price μ (zeroCouponBond τ.toNNReal)

/-- At nonnegative maturities the unit payment's market value has the affine closed form. -/
theorem vasicekBondPrice_eq_formula {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) :
    vasicekBondPrice hB hBm θ σ hκ τ r = vasicekBondFormula θ σ κ τ r := by
  simpa only [vasicekBondPrice, Real.coe_toNNReal _ hτ] using
    price_pay_vasicekMarket hB hBm r θ σ hκ τ.toNNReal

/-- The market value solves the Vasicek PDE at every positive maturity and initial short rate. -/
theorem vasicekBondPrice_solves_pde {τ : ℝ} (hτ : 0 < τ) :
    let V := vasicekBondPrice hB hBm θ σ hκ;
    -deriv (fun t ↦ V t r₀) τ + κ * (θ - r₀) * deriv (V τ) r₀
      + σ ^ 2 / 2 * deriv (deriv (V τ)) r₀ - r₀ * V τ r₀ = 0 := by
  dsimp only
  have hTime : (fun t ↦ vasicekBondPrice hB hBm θ σ hκ t r₀) =ᶠ[𝓝 τ]
      (fun t ↦ vasicekBondFormula θ σ κ t r₀) :=
    (eventually_gt_nhds hτ).mono fun _ ht ↦ vasicekBondPrice_eq_formula hB hBm θ σ hκ ht.le r₀
  have hRate : vasicekBondPrice hB hBm θ σ hκ τ = vasicekBondFormula θ σ κ τ :=
    funext (vasicekBondPrice_eq_formula hB hBm θ σ hκ hτ.le)
  rw [hTime.deriv_eq, hRate]
  exact vasicekBondFormula_solves_pde θ σ hκ.ne' τ r₀

end MathFinLib.Rates
