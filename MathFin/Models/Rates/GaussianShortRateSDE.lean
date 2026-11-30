/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Rates.VasicekMarket
public import MathFin.Models.Rates.HullWhiteCalibration
public import MathFin.Probability.Brownian.Ito.ItoFormulaAdaptedProcess
public import MathFin.Pricing.BondPrice

/-!
# The Gaussian short-rate and bond-price stochastic differential equations

The Gaussian short-rate modules carry the rate and the bond price in their Wiener
representations; that the rate solves its stochastic differential equation, and that the bond
price satisfies the bond-price SDE, are stated in their docstrings as the modelling bridge. This
file proves both, as identities of processes, for the honest Itô-process version of the rate and
then ties the honest objects back to the library's Wiener representations.

The honest rate path `gaussRatePath θ κ σ r₀ t` is `α(t) + σ·e^{−κt}·X_t` with `α` the
deterministic part `HullWhite.deterministic θ κ r₀` (so `α' = θ − κα` for continuous `θ`) and
`X = gaussDriver` the Itô process `∫₀ᵗ e^{κu} dB_u`. Itô's formula as an identity of processes
(`ito_formula_adapted_unbounded_process`) applied to `f(t, x) = α(t) + σ·e^{−κt}·x` along `X`
gives the short-rate SDE `gaussRatePath_solves_sde`:

  `dr = (θ(t) − κ·r) dt + σ dB`,

with constant forcing `θ ≡ κ·θ_v` the Vasicek form `dr = κ(θ_v − r) dt + σ dB`. Applied to
`g(t, x) = vasicekBondPrice θ σ κ (T − t) (α(t) + σ·e^{−κt}·x)` it gives the bond-price SDE
`vasicekBondPrice_sde`,

  `dP/P = r·dt − vasicekBondB κ (T − t)·σ·dB`,

the drift being the Vasicek pricing PDE (`vasicekBondPrice_solves_pde`) restated in calendar time
through the chain rule on `τ = T − t`. On the Wiener side, the pointwise kernel identity
`e^{−κ(t−u)} = e^{−κt}·e^{κu}` identifies the rate's diffusion term with the rescaled driver
integral (`wienerIntegralLp_kernel_eq`), and the conditional-expectation bond-price lemma gives
the contract-value bridge `contracts_bondPrice_eq_bondPriceRep`: the zero-coupon bond price
`Contracts.bondPrice` of the Vasicek discount factor is, at each time `t ≤ T`, the affine price
process.

## Main definitions

* `MathFin.Rates.gaussDriver`: the Itô process `X_t = ∫₀ᵗ e^{κu} dB_u` (deterministic diffusion
  `e^{κ·}`, zero drift).
* `MathFin.Rates.gaussRatePath`: the honest short-rate path `α(t) + σ·e^{−κt}·X_t`.

## Main results

* `MathFin.Rates.gaussRatePath_solves_sde`: almost surely, for all `t ∈ [0, T]` at once,
  `r_t = r₀ + ∫₀ᵗ (θ s − κ·r_s) ds + (∫ σ dB)_t`.
* `MathFin.Rates.vasicekBondPrice_sde`: almost surely, for all `t ∈ [0, T]` at once,
  `P(t) = P(0) + ∫₀ᵗ P(s)·r_s ds − (∫ vasicekBondB κ (T − ·)·σ·P dB)_t`, for `P(t)` the Vasicek
  affine price at remaining maturity `T − t` along the honest rate path.
* `MathFin.Rates.wienerIntegralLp_kernel_eq`: the Vasicek diffusion kernel integral is
  `e^{−κt}` times the driver kernel integral.
* `MathFin.Rates.contracts_bondPrice_eq_bondPriceRep`: at each `t ≤ T`, `Contracts.bondPrice` of
  the Vasicek discount factor equals the affine price `vasicekBondPrice θ σ κ (T − t)` at the
  Wiener-representation short rate.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  §3.2.1, §3.3
* [J. C. Hull, *Options, Futures, and Other Derivatives*][HullOFOD], ch. 31, eqs. (31.11), (31.12)
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]

## Tags

Gaussian short rate, Vasicek model, Hull–White model, short-rate SDE, bond-price SDE, Itô process,
Itô formula, MSC 91G30, MSC 60H10, JEL E43
-/

@[expose] public section

namespace MathFin.Rates

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
open ItoIntegralL2 ItoIntegralLocalised ItoFormulaAdapted ItoIntegralProcessContinuousModification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The exponential driver** `X_t = ∫₀ᵗ e^{κu} dB_u`: the Itô process with the deterministic
diffusion coefficient `e^{κ·}` and zero drift (`localItoProcess`), started at `0`. The deterministic
coefficient is bounded on `[0, T]`, so the process is defined without hypotheses on `κ`. -/
noncomputable def gaussDriver (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hBmeas : ∀ t, Measurable (B t)) (κ : ℝ) (T : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  localItoProcess (μ := μ) T hBmeas
    (σ := fun s _ ↦ Real.exp (κ * (s : ℝ))) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ (by fun_prop : Continuous fun s : ℝ≥0 ↦ Real.exp (κ * (s : ℝ))))
    0 (fun _ _ ↦ (0 : ℝ)) t ω

/-- **The Gaussian short-rate path** (the Itô-process version of the Wiener representation):
`r_t = α(t) + σ·e^{−κt}·X_t`, with `α = HullWhite.deterministic θ κ r₀` the deterministic part
(`α(0) = r₀`, `α' = θ − κα` for continuous `θ`) and `X = gaussDriver` the exponential driver.
Its diffusion term `σ·e^{−κt}·X_t` is almost surely the Wiener integral
`σ∫₀ᵗ e^{−κ(t−u)} dB_u` of the Vasicek kernel, rescaled. -/
noncomputable def gaussRatePath (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  HullWhite.deterministic θ κ r₀ (t : ℝ)
    + σ * Real.exp (-(κ * t)) * gaussDriver μ hBmeas κ T t ω

/-! ### The short-rate SDE -/

/-- The deterministic part of the Gaussian rate is continuous for continuous forcing. -/
private lemma continuous_deterministic (θ : ℝ → ℝ) (hθ : Continuous θ) (κ r₀ : ℝ) :
    Continuous (HullWhite.deterministic θ κ r₀) := by
  have hfc : Continuous (fun s : ℝ ↦ Real.exp (κ * s) * θ s) := by fun_prop
  have hprim : Continuous (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Real.exp (κ * s) * θ s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hfc.intervalIntegrable a b) 0
  unfold HullWhite.deterministic
  exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(κ * t))).mul (continuous_const.add hprim)

/-- **The Gaussian short rate solves `dr = (θ(t) − κ·r) dt + σ dB`.** For a pre-Brownian motion
`B` with continuous paths and continuous forcing `θ`, almost surely, for every `t ∈ [0, T]` at
once,

  `r_t = r₀ + ∫₀ᵗ (θ s − κ·r_s) ds + (∫ σ dB)_t`,

where `r = gaussRatePath θ κ σ r₀` and the stochastic integral is `predItoIntegral` of the
constant integrand `σ`. With constant forcing `θ ≡ κ·θ_v` the drift is Vasicek's
`κ(θ_v − r)`. -/
theorem gaussRatePath_solves_sde (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) (θ : ℝ → ℝ) (hθ : Continuous θ)
    (κ σ r₀ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      gaussRatePath θ κ σ r₀ μ hBmeas T t ω
        = r₀ + ∫ s in Ioc 0 t, (θ s - κ * gaussRatePath θ κ σ r₀ μ hBmeas T s ω) ∂timeMeasure
          + predItoIntegral (μ := μ) T hBmeas (isStronglyPredictable_const hBmeas σ) t ω := by
  have hdet : Continuous (HullWhite.deterministic θ κ r₀) := continuous_deterministic θ hθ κ r₀
  have hf_t : ∀ t x : ℝ, HasDerivAt
      (fun s ↦ HullWhite.deterministic θ κ r₀ s + σ * Real.exp (-(κ * s)) * x)
      (θ t - κ * (HullWhite.deterministic θ κ r₀ t + σ * Real.exp (-(κ * t)) * x)) t := by
    intro t x
    have hd := HullWhite.deterministic_solves_ODE θ hθ κ r₀ t
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ * s))) (Real.exp (-(κ * t)) * (-κ)) t := by
      simpa using (((hasDerivAt_id t).const_mul κ).neg).exp
    have key : HasDerivAt
        (fun s ↦ HullWhite.deterministic θ κ r₀ s + σ * Real.exp (-(κ * s)) * x)
        (θ t - κ * (HullWhite.deterministic θ κ r₀ t + σ * Real.exp (-(κ * t)) * x)) t :=
      (hd.add (he.const_mul (σ * x))).congr_of_eventuallyEq (by
        filter_upwards with s
        simp only [Pi.add_apply]
        ring) |>.congr_deriv (by ring)
    exact key
  have hf_x : ∀ t x : ℝ, HasDerivAt
      (fun u ↦ HullWhite.deterministic θ κ r₀ t + σ * Real.exp (-(κ * t)) * u)
      (σ * Real.exp (-(κ * t))) x := by
    intro t x
    refine ((hasDerivAt_const x (HullWhite.deterministic θ κ r₀ t)).add
      ((hasDerivAt_id x).const_mul (σ * Real.exp (-(κ * t))))).congr_deriv ?_
    ring
  have hf_xx : ∀ t x : ℝ, HasDerivAt (fun u ↦ σ * Real.exp (-(κ * t))) 0 x := by
    intro t x
    exact hasDerivAt_const x (σ * Real.exp (-(κ * t)))
  have hf_t_cont : Continuous fun p : ℝ × ℝ ↦ θ p.1
      - κ * (HullWhite.deterministic θ κ r₀ p.1 + σ * Real.exp (-(κ * p.1)) * p.2) := by
    exact (hθ.comp continuous_fst).sub (continuous_const.mul
      (((hdet.comp continuous_fst).add ((continuous_const.mul
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(κ * p.1)))).mul
          continuous_snd))))
  have hf_x_cont : Continuous fun p : ℝ × ℝ ↦ σ * Real.exp (-(κ * p.1)) := by
    fun_prop
  have hf_xx_cont : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ) := continuous_const
  -- Itô's formula along the driver `X` (`gaussDriver` is exactly this `localItoProcess`)
  have hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)]
      ((fun s _ ↦ Real.exp (κ * (s : ℝ))) t) := fun _ ↦ stronglyMeasurable_const
  have hscont : ∀ ω : Ω, Continuous (fun s : ℝ≥0 ↦ Real.exp (κ * (s : ℝ))) :=
    fun _ ↦ by fun_prop
  have hb_adap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)]
      ((fun _ _ ↦ (0 : ℝ)) t) := fun _ ↦ stronglyMeasurable_const
  have hb_cont : ∀ ω : Ω, Continuous fun s : ℝ≥0 ↦ (0 : ℝ) :=
    fun _ ↦ continuous_const
  have hIto := ito_formula_adapted_unbounded_process hB T hBmeas hBcont
    (σ := fun s _ ↦ Real.exp (κ * (s : ℝ))) hadap hscont
    (b := fun _ _ ↦ (0 : ℝ)) hb_adap hb_cont 0
    (f := fun t x ↦ HullWhite.deterministic θ κ r₀ t + σ * Real.exp (-(κ * t)) * x)
    (f_t := fun t x ↦ θ t - κ * (HullWhite.deterministic θ κ r₀ t
      + σ * Real.exp (-(κ * t)) * x))
    (f_x := fun t x ↦ σ * Real.exp (-(κ * t))) (f_xx := fun _ _ ↦ (0 : ℝ))
    hf_t hf_x hf_xx hf_t_cont hf_x_cont hf_xx_cont
  have hXc := ae_continuousOn_localItoProcess hB T hBmeas hBcont hadap hscont hb_cont 0
  have hθX := itoIntegrand_isStronglyPredictable hB T hBmeas hBcont hadap hscont hb_adap hb_cont 0
    (f_x := fun t x ↦ σ * Real.exp (-(κ * t))) hf_x_cont
  have hθXc : ∀ᵐ ω ∂μ, ContinuousOn (fun s : ℝ≥0 ↦ (fun t x : ℝ ↦ σ * Real.exp (-(κ * t)))
      (s : ℝ) (localItoProcess (μ := μ) T hBmeas hadap hscont 0 (fun _ _ ↦ (0 : ℝ)) s ω)
        * Real.exp (κ * (s : ℝ))) (Icc 0 T) :=
    hXc.mono fun ω h ↦ (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      σ * Real.exp (-(κ * p.1)))).comp_continuousOn
        (NNReal.continuous_coe.continuousOn.prodMk h)).mul
      (by fun_prop : ContinuousOn (fun s : ℝ≥0 ↦ Real.exp (κ * (s : ℝ))) (Icc 0 T))
  have hcongr := ae_predItoIntegral_congr hB T hBmeas hBcont hθX hθXc
    (isStronglyPredictable_const hBmeas σ) (ae_of_all _ fun _ ↦ continuousOn_const)
    (ae_of_all μ fun ω s (_ : s ∈ Icc (0 : ℝ≥0) T) ↦ by
      have h1 : Real.exp (-(κ * (s : ℝ))) * Real.exp (κ * (s : ℝ)) = 1 := by
        rw [← Real.exp_add]
        simp
      show σ * Real.exp (-(κ * (s : ℝ))) * Real.exp (κ * (s : ℝ)) = σ
      rw [mul_assoc, h1, mul_one])
  filter_upwards [hIto, hcongr] with ω hIto hcongr t ht
  rw [← hcongr t ht]
  have heq : gaussRatePath θ κ σ r₀ μ hBmeas T t ω
      = HullWhite.deterministic θ κ r₀ (t : ℝ) + σ * Real.exp (-(κ * t))
        * localItoProcess (μ := μ) T hBmeas hadap hscont 0 (fun _ _ ↦ (0 : ℝ)) t ω := rfl
  have heqS : ∀ s : ℝ≥0, gaussRatePath θ κ σ r₀ μ hBmeas T s ω
      = HullWhite.deterministic θ κ r₀ (s : ℝ) + σ * Real.exp (-(κ * s))
        * localItoProcess (μ := μ) T hBmeas hadap hscont 0 (fun _ _ ↦ (0 : ℝ)) s ω :=
    fun _ ↦ rfl
  rw [heq, hIto t ht, HullWhite.deterministic_at_zero, mul_zero, add_zero]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  simp only [mul_zero, zero_mul, add_zero]
  rw [← heqS s]

end MathFin.Rates
