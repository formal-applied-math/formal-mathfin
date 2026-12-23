/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Rates.CIRRiccati
public import MathFinLib.Models.Rates.ShortRateMarket
public import MathFinLib.Models.StochVol.Heston.CIRStrong
public import MathFinLib.Probability.Brownian.SDE.FeynmanKacRate

/-!
# The bond price of the Cox–Ingersoll–Ross short rate

For the strong solution `V` of `dV = κ(θ − V) dt + ξ √V dB`, `V₀ = v₀`, with `κ, θ, v₀ ≥ 0` and
`ξ ≠ 0`, the affine formula of `Models/Rates/CIRRiccati.lean` is the bond price:

`𝔼[exp(−∫₀ᵀ V_s ds)] = exp(A(T) − B(T) v₀)`   (`cirBondPrice_eq`),

and at a later time, for the information `𝓕_t` of the Brownian motion,

`𝔼[exp(−∫₀ᵀ V_s ds) | 𝓕_t] = exp(−∫₀ᵗ V_s ds) · exp(A(T − t) − B(T − t) V_t)`
(`cirBondPrice_condExp`).

## The boundary at zero

The Feller condition `ξ² ≤ 2κθ` is not assumed: `V` may reach `0`, and with `θ = 0` it stays there.
The proof is the Feynman–Kac formula with the rate `c(v) = v` on the state space `[0, ∞)`
(`CommonIto.condExp_discounted_eq_of_pde`). The bond function solves its equation at every `v ≥ 0`,
the boundary included, and it is a smooth function on the whole line, so Itô's formula holds for it
through every visit of `V` to `0`. The state space matters in two places: `(ξ√v)² = ξ² v` holds for
`v ≥ 0` only, and `exp(A − B v)` is bounded for `v ≥ 0` only.

## Where the hypotheses are used

`κ, θ, v₀ ≥ 0` give `V ≥ 0`; the conditional formula `condExp_exp_neg_driftPath_cir` needs nothing
else of them, so it holds for every nonnegative Itô process with these coefficients, on every
filtration for which `B` is a Brownian motion. `ξ ≠ 0` is needed for the formula: `A(T)` has `ξ²`
in the denominator. At `ξ = 0` the rate is deterministic, and with Mathlib's `x / 0 = 0` the
formula gives `1` for `v₀ = 0`, `κ, θ > 0`, where the bond is worth less than `1`
(`cirBondFormula_junk_at_zero_vol`).

## Main results

* `condExp_exp_neg_driftPath_cir`: the conditional formula for a nonnegative Itô process with the
  CIR coefficients.
* `cirBondPrice_condExp`, `cirBondPrice_eq`: the formula for the strong solution, given `𝓕_t` and at
  time `0`.
* `price_fixedFlows_cir`, `price_zeroCouponBond_cir`: the coupon bond and the zero-coupon bond as
  market prices in the market of the CIR short rate.
* `cirMarket_asset_ae_eq`: the closed form of the traded bond.

The rate has to solve its equation on every horizon for a market with bonds of all maturities;
`exists_cir_solution_all_horizons` gives such a process for all `κ, θ, v₀ ≥ 0`. The pricing measure
is the reference measure (`Market.isPricingMeasure_ofShortRate`).

## References

* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006]

## Tags

Cox–Ingersoll–Ross, CIR model, zero-coupon bond, affine term structure, square-root diffusion,
Feller condition, Feynman–Kac formula, MSC 91G30, MSC 60H30, MSC 60J60, JEL E43, JEL G12
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.AdaptedDrift MathFinLib.Contracts MathFinLib.FilteredIto MathFinLib.Heston
open MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.ItoIntegralL2 (natFiltration)
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### The conditional discount factor -/

/-- **The conditional discount factor of a CIR rate**, for every filtration `ℱ` for which `B` is a
Brownian motion: if `V` is an Itô process on `[0, T]` with drift `κ(θ − V)` and diffusion `ξ√V`,
started from an initial value known at time `0`, almost surely nonnegative, and `ξ ≠ 0`, then for
`t ≤ T`, `𝔼[exp(−∫₀ᵀ V) | ℱ_t] = exp(−∫₀ᵗ V) · exp(A(T − t) − B(T − t) V_t)` almost surely. No sign
of `κ` or `θ` and no Feller condition is asked for. -/
theorem condExp_exp_neg_driftPath_cir {ℱ : Filtration ℝ≥0 mΩ}
    {hP : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ} (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (p : Parameters) (hξ : p.xi ≠ 0) {x : Ω → ℝ} (hx : Measurable[ℱ 0] x)
    {φ : Unit → Unit → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hV : ItoProcFrom hP T (fun _ : Unit ↦ V) (fun _ ↦ x) (fun _ s ω ↦ cirDrift p (V s ω))
      (fun _ _ s ω ↦ cirDiffusion p (V s ω)) φ)
    (h0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω) {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath V T ω) | ℱ t] =ᵐ[μ] fun ω ↦ Real.exp (-driftPath V t ω)
      * cirBondFormula p.kappa p.theta p.xi (V t ω) (T - t : ℝ≥0) := by
  set A := cirBondA p.kappa p.theta p.xi with hAdef
  set L := cirBondB p.kappa p.xi with hLdef
  have hA (s : ℝ) : HasDerivAt A (-(p.kappa * p.theta) * L s) s :=
    (hasDerivAt_cirBond_riccati _ _ hξ s).2
  have hL (s : ℝ) : HasDerivAt L (1 - p.kappa * L s - p.xi ^ 2 / 2 * L s ^ 2) s :=
    (hasDerivAt_cirBond_riccati p.kappa p.theta hξ s).1
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s ↦ (hA s).continuousAt
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun s ↦ (hL s).continuousAt
  -- the bond function in calendar time
  let u : ℝ × ℝ → ℝ := fun z ↦ Real.exp (A (T - z.1) - L (T - z.1) * z.2)
  have huc : Continuous u := by fun_prop
  have hsub (z : ℝ × ℝ) : HasDerivAt (fun s : ℝ ↦ (T : ℝ) - s) (-1) z.1 :=
    (hasDerivAt_id z.1).const_sub _
  have hu_x (z : ℝ × ℝ) : HasDerivAt (fun y ↦ u (z.1, y)) (-L (T - z.1) * u z) z.2 :=
    (((hasDerivAt_id z.2).const_mul (L (T - z.1))).const_sub (A (T - z.1))).exp.congr_deriv
      (by simp only [id, u]; ring)
  -- the loading is nonnegative before the horizon, so the function is bounded on `[0, ∞)`
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hAc.continuousOn
  have h := condExp_discounted_eq_of_pde (S := Ici 0) (K := 0) (C := Real.exp C) (u := u)
    (u_t := fun z ↦ (p.kappa * p.theta * L (T - z.1)
      + (1 - p.kappa * L (T - z.1) - p.xi ^ 2 / 2 * L (T - z.1) ^ 2) * z.2) * u z)
    (u_x := fun z ↦ -L (T - z.1) * u z) (u_xx := fun z ↦ L (T - z.1) ^ 2 * u z)
    hBc (lipschitzWith_cirDrift p).continuous (continuous_cirDiffusion p) continuous_id hx hV h0
    (fun y hy ↦ neg_zero.trans_le hy)
    (fun z _ ↦ (((hA (T - z.1)).comp z.1 (hsub z)).sub
      (((hL (T - z.1)).comp z.1 (hsub z)).mul_const z.2)).exp.congr_deriv
        (by simp only [Function.comp, Pi.sub_apply, u]; ring))
    (fun z _ ↦ hu_x z)
    (fun z _ ↦ ((hu_x z).const_mul (-L (T - z.1))).congr_deriv (by ring))
    huc.continuousOn (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s y hs hy ↦ by
      have hs' : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 hs
      have h1 := hC (T - s) ⟨sub_nonneg.2 hs', sub_le_self _ s.coe_nonneg⟩
      have h2 : 0 ≤ L (T - s) * y :=
        mul_nonneg (cirBondB_nonneg _ _ (sub_nonneg.2 hs')) hy
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith [le_abs_self (A (T - s)), Real.norm_eq_abs (A (T - s))]))
    (fun s y _ hy ↦ by
      simp only [id]
      rw [cirDiffusion_sq p y hy, cirDrift]
      ring)
    ht
  have huT (y : ℝ) : u (T, y) = 1 := by simp [u, hAdef, hLdef, cirBondA_zero, cirBondB_zero]
  refine (condExp_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (h.trans (ae_of_all _ fun ω ↦ ?_))
  · simp only [huT, mul_one]
    rfl
  · simp only [u, cirBondFormula, NNReal.coe_sub ht]
    rfl

/-! ### The strong solution -/

section Solution

variable (hB : IsPreBrownianReal B μ) {hBm : ∀ t, Measurable (B t)}
  (hBc : ∀ ω, Continuous fun t ↦ B t ω) {p : Parameters} (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta)
  (hξ : p.xi ≠ 0) {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
include hB hBc hκ hθ hξ hv₀

/-- **The CIR bond price at time `t`.** Let `V` be the strong solution on `[0, T]` of
`dV = κ(θ − V) dt + ξ√V dB`, `V₀ = v₀`, with `κ, θ, v₀ ≥ 0` and `ξ ≠ 0`. Given the information
`𝓕_t` of the Brownian motion, the discount factor has conditional mean
`𝔼[exp(−∫₀ᵀ V) | 𝓕_t] = exp(−∫₀ᵗ V) · exp(A(T − t) − B(T − t) V_t)` almost surely, for `t ≤ T`:
the price at `t` of one unit paid at `T` is `cirBondFormula κ θ ξ V_t (T − t)`. The Feller condition
is not needed. The measure is read as the pricing measure. -/
theorem cirBondPrice_condExp {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBm))}
    (hV : IsLipschitzSDESolution T hBm (cirDrift p) (cirDiffusion p) v₀ V H) {t : ℝ≥0}
    (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath V T ω) | natFiltration hBm t] =ᵐ[μ] fun ω ↦
      Real.exp (-driftPath V t ω)
        * cirBondFormula p.kappa p.theta p.xi (V t ω) (T - t : ℝ≥0) :=
  condExp_exp_neg_driftPath_cir hBc p hξ measurable_const
    (hV.itoProcFrom hB hBc (lipschitzWith_cirDrift p).continuous (continuous_cirDiffusion p)
      (cir_solution_continuousOn hB T hBm hBc p hV))
    (cir_solution_nonneg hB T hBm hBc p hκ hθ hv₀ hV) ht

/-- **The CIR bond price**: for the strong solution `V` of `dV = κ(θ − V) dt + ξ√V dB`, `V₀ = v₀`,
with `κ, θ, v₀ ≥ 0` and `ξ ≠ 0`, `𝔼[exp(−∫₀ᵀ V_s ds)] = exp(A(T) − B(T) v₀)`. The Feller condition
is not needed. The measure is read as the pricing measure. -/
theorem cirBondPrice_eq {H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBm))}
    (hV : IsLipschitzSDESolution T hBm (cirDrift p) (cirDiffusion p) v₀ V H) :
    ∫ ω, Real.exp (-driftPath V T ω) ∂μ = cirBondFormula p.kappa p.theta p.xi v₀ T := by
  have h0 := (hV.itoProcFrom hB hBc (lipschitzWith_cirDrift p).continuous
    (continuous_cirDiffusion p) (cir_solution_continuousOn hB T hBm hBc p hV)).initial_ae
      (fun _ ↦ hBc) ()
  have h : μ[fun ω ↦ Real.exp (-driftPath V T ω) | natFiltration hBm 0]
      =ᵐ[μ] fun _ ↦ cirBondFormula p.kappa p.theta p.xi v₀ T := by
    filter_upwards [cirBondPrice_condExp hB hBc hκ hθ hξ hv₀ hV (zero_le : (0 : ℝ≥0) ≤ T), h0]
      with ω h1 h2
    rw [h1, driftPath_zero, neg_zero, Real.exp_zero, one_mul, h2, tsub_zero]
  rw [← integral_condExp ((natFiltration hBm).le 0), integral_congr_ae h, integral_const,
    probReal_univ, one_smul]

end Solution

/-! ### The market of the CIR short rate -/

section Market

variable {hBm : ∀ t, Measurable (B t)} {p : Parameters} {v₀ : ℝ} {ι : Type*} (τ : ι → ℝ≥0)

variable (hB : IsPreBrownianReal B μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
  (hκ : 0 ≤ p.kappa) (hθ : 0 ≤ p.theta) (hξ : p.xi ≠ 0) (hv₀ : 0 ≤ v₀)
  (hV : ∀ T : ℝ≥0, ∃ H : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBm)),
    IsLipschitzSDESolution T hBm (cirDrift p) (cirDiffusion p) v₀ V H)
include hB hBc hκ hθ hξ hv₀ hV

/-- **A coupon bond in the CIR model is a market price**: in the market of the CIR short rate, whose
numéraire is the bank account `exp ∫₀ᵗ V` and whose assets are zero-coupon bonds of maturities `τ`,
the schedule paying `cᵢ` at `tᵢ` is worth `∑ exp(A(tᵢ) − B(tᵢ) v₀) cᵢ`. `V` solves the equation on
every horizon (`exists_cir_solution_all_horizons`), and the reference measure is the pricing measure
(`Market.isPricingMeasure_ofShortRate`). -/
theorem price_fixedFlows_cir (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) :
    (Market.ofShortRate μ (natFiltration hBm) (driftPath V) τ).price μ (fixedFlows t c n)
      = ∑ i ∈ Finset.range n, cirBondFormula p.kappa p.theta p.xi v₀ (t i) * c i :=
  Market.price_fixedFlows_ofShortRate μ (natFiltration hBm) _ τ
    (fun s ↦ (stronglyAdapted_driftPath_of_isStronglyProgressive
      (hV s).choose_spec.predictable.isStronglyProgressive s).aestronglyMeasurable)
    (fun s ↦ (hV s).choose_spec.integrable_driftPath) (ae_of_all _ fun ω ↦ driftPath_zero V ω)
    t c n (P := fun s ↦ cirBondFormula p.kappa p.theta p.xi v₀ s)
    (fun i _ ↦ cirBondPrice_eq hB hBc hκ hθ hξ hv₀ (hV (t i)).choose_spec)
    fun _ _ ↦ (Real.exp_pos _).ne'

/-- **The market price of one unit paid at `T` is the CIR bond price** `exp(A(T) − B(T) v₀)`, in the
market of the CIR short rate and under its pricing measure. -/
theorem price_zeroCouponBond_cir (T : ℝ≥0) :
    (Market.ofShortRate μ (natFiltration hBm) (driftPath V) τ).price μ (zeroCouponBond T)
      = cirBondFormula p.kappa p.theta p.xi v₀ T := by
  rw [← cirBondPrice_eq hB hBc hκ hθ hξ hv₀ (hV T).choose_spec, Market.price_contract,
    Contract.value_pay]
  simp [Payoff.eval, Market.deflator, Market.ofShortRate, driftPath_zero,
    (hV 0).choose_spec.condExp_driftPath, (hV T).choose_spec.condExp_driftPath, Real.exp_neg]

/-- **The closed form of the traded bond**: in the market of the CIR short rate the bond of maturity
`τᵢ` is worth `exp(A(τᵢ − t) − B(τᵢ − t) V_t)` at `t ≤ τᵢ`, and afterwards its proceeds are held in
the bank account: with `s = t ∧ τᵢ`, almost surely the asset at `t` is
`exp(∫ₛᵗ V) · exp(A(τᵢ − s) − B(τᵢ − s) Vₛ)`. -/
theorem cirMarket_asset_ae_eq (i : ι) (t : ℝ≥0) :
    (Market.ofShortRate μ (natFiltration hBm) (driftPath V) τ).asset i t =ᵐ[μ] fun ω ↦
      Real.exp (driftPath V t ω - driftPath V (min t (τ i)) ω)
        * cirBondFormula p.kappa p.theta p.xi (V (min t (τ i)) ω) (τ i - min t (τ i) : ℝ≥0) := by
  filter_upwards [cirBondPrice_condExp hB hBc hκ hθ hξ hv₀ (hV (τ i)).choose_spec
    (min_le_right t (τ i))] with ω h
  change Real.exp (μ[driftPath V t | natFiltration hBm t] ω)
    * (μ[fun ω ↦ Real.exp (-driftPath V (τ i) ω) | natFiltration hBm (min t (τ i))]) ω = _
  rw [(hV t).choose_spec.condExp_driftPath, h, sub_eq_add_neg, Real.exp_add, mul_assoc]

end Market

end MathFinLib.Rates
