/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Models.Rates.AffineTermStructurePDE
public import MathFin.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFin.Models.Rates.VasicekMarket
public import MathFin.Models.Rates.HullWhiteCalibration
public import MathFin.Probability.Brownian.Ito.ItoFormulaAdaptedProcess
public import MathFin.Models.Rates.VasicekBond

/-!
# The Gaussian short-rate and bond-price stochastic differential equations

The Gaussian short-rate modules carry the rate in its Wiener representation, and their
docstrings state that it solves its stochastic differential equation only as a modelling bridge
(`VasicekSDEGaussian.lean`, `HullWhiteCalibration.lean`). This file proves the short-rate SDE and
the bond-price SDE, as identities of processes, for the rate constructed from the Itô integral.
At each fixed time the Wiener representation agrees almost surely with this Itô rate.

The rate path `gaussRatePath θ κ σ r₀ t` is `α(t) + σ·e^{−κt}·X_t` with `α` the
deterministic part `HullWhite.deterministic θ κ r₀` (so `α' = θ − κα` for continuous `θ`) and
`X = gaussDriver` the Itô process `∫₀ᵗ e^{κu} dB_u`. Itô's formula as an identity of processes
(`ito_formula_adapted_unbounded_process`) applied to `f(t, x) = α(t) + σ·e^{−κt}·x` along `X`
gives the short-rate SDE `gaussRatePath_solves_sde`, for a continuous forcing `θ` and any `κ`, `σ`:

  `dr = (θ(t) − κ·r) dt + σ dB`,

with constant forcing `θ ≡ κ·θ_v` the Vasicek form `dr = κ(θ_v − r) dt + σ dB`. Applied to
`g(t, x) = vasicekBondFormula θ σ κ (T − t) (α(t) + σ·e^{−κt}·x)` it gives the bond-price SDE
`vasicekBondPrice_sde`,

  `dP/P = r·dt − vasicekBondB κ (T − t)·σ·dB`,

the drift being the Vasicek pricing PDE (`vasicekBondFormula_solves_pde`) restated in calendar time
through the chain rule on `τ = T − t`. The bond SDE holds at the constant forcing
`θ ≡ κ·θ_v`, the Vasicek case, and for `κ ≠ 0`.

On the Wiener side, the pointwise kernel identity `e^{−κ(t−u)} = e^{−κt}·e^{κu}` makes the
Vasicek kernel's Wiener integral `e^{−κt}` times the driver kernel's (`wienerIntegralLp_kernel_eq`,
for `0 ≤ κ`). For `0 < κ`, at each time the library's Vasicek and Hull–White short rates are
almost surely their deterministic part plus `σ·e^{−κt}` times the driver kernel's Wiener integral
(`vasicekShortRate_ae_eq_driver`, `shortRate_ae_eq_driver`): the decomposition of
`gaussRatePath`. For continuous Brownian paths the two stochastic integrals agree almost
surely at each fixed time: their deterministic kernels yield the same Riemann sums.
Consequently `contracts_bondPrice_eq_gaussRatePath` values the bond on the very Itô path
along which `vasicekBondPrice_sde` proves the process equation.

## Main definitions

* `MathFin.Rates.gaussDriver`: the Itô process `X_t = ∫₀ᵗ e^{κu} dB_u` (deterministic diffusion
  `e^{κ·}`, zero drift).
* `MathFin.Rates.gaussRatePath`: the short-rate path `α(t) + σ·e^{−κt}·X_t`.
* `MathFin.Rates.expKernelLp`: the driver kernel `u ↦ e^{κ·u}` on `(0, t]` as an `L²` element.

## Main results

* `MathFin.Rates.gaussRatePath_solves_sde`: for a continuous forcing `θ` and any `κ`, `σ`,
  almost surely, for all `t ∈ [0, T]` at once,
  `r_t = r₀ + ∫₀ᵗ (θ s − κ·r_s) ds + (∫ σ dB)_t`.
* `MathFin.Rates.vasicekBondPrice_sde`: almost surely, for all `t ∈ [0, T]` at once,
  `P(t) = P(0) + ∫₀ᵗ P(s)·r_s ds − (∫ vasicekBondB κ (T − ·)·σ·P dB)_t`, for `P(t)` the Vasicek
  affine form at remaining maturity `T − t` along `gaussRatePath` at constant forcing
  `θ ≡ κ·θ_v`, for `κ ≠ 0`.
* `MathFin.Rates.expKernel_memLp`: the driver kernel `u ↦ e^{κ·u}` is in `L²((0, t])`, bounded
  by `e^{|κ|t}`.
* `MathFin.Rates.isStronglyPredictable_bondIntegrand`: the bond-price SDE's diffusion integrand
  `−vasicekBondB κ (T − ·)·σ·P` is predictable.
* `MathFin.Rates.wienerIntegralLp_kernel_eq`: for `0 ≤ κ`, the Vasicek kernel's Wiener integral
  is `e^{−κt}` times the driver kernel's Wiener integral.
* `MathFin.Rates.vasicekShortRate_ae_eq_driver`, `MathFin.Rates.shortRate_ae_eq_driver`:
  for `0 < κ`, at each time `t` the library's Vasicek (respectively Hull–White) short rate is
  almost surely its deterministic part plus `σ·e^{−κt}` times the driver kernel's Wiener integral.
* `MathFin.Rates.contracts_bondPrice_eq`: for `0 < κ` and each `t ≤ T`, `Contracts.bondPrice` of
  the Vasicek discount factor equals the affine form `vasicekBondFormula θ σ κ (T − t)` at the
  Wiener-representation short rate.
* `gaussDriver_ae_eq_wienerIntegralLp` identifies the two integrals at each fixed time.
* `contracts_bondPrice_eq_gaussRatePath` gives the contract value along the Itô rate.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 31, §31.3, eq. (31.11)
  (the bond-price SDE of the Vasicek model; its differential form `dP/P = r·dt + ν·dW` is
  eq. (8.1) of the notes below)
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 8, eq. (8.1)
  (the bond-price process with drift `r`), and §8.3 (the short-rate diffusion)
* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977], §5, p. 185
  (the Ornstein–Uhlenbeck short rate)

## Tags

Gaussian short rate, Vasicek model, Hull–White model, short-rate SDE, bond-price SDE, Itô process,
Itô formula, MSC 91G30, MSC 60H10, JEL E43
-/

@[expose] public section

open MathFin.ItoIntegralL2 (natFiltration)
open MathFin.FilteredIto.CommonPredictable (ae_fst_mem_Ioc_trimMeasure_T)
namespace MathFin.Rates

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
open ItoIntegralL2 ItoIntegralLocalised ItoFormulaAdapted ItoIntegralProcessContinuousModification
  WienerIntegralL2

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

/-- **The Gaussian short-rate path in Itô-process form**:
`r_t = α(t) + σ·e^{−κt}·X_t`, with `α = HullWhite.deterministic θ κ r₀` the deterministic part
(`α(0) = r₀`, `α' = θ − κα` for continuous `θ`) and `X = gaussDriver` the exponential driver.
For `0 < κ`, the diffusion term of the library's Vasicek short rate is `σ·e^{−κt}` times the
Wiener integral of the same kernel `e^{κu}` (`wienerIntegralLp_kernel_eq`,
`vasicekShortRate_ae_eq_driver`); at each fixed time the Itô driver agrees almost surely with that
Wiener integral for continuous Brownian paths (`gaussDriver_ae_eq_wienerIntegralLp`). -/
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
      change σ * Real.exp (-(κ * (s : ℝ))) * Real.exp (κ * (s : ℝ)) = σ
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

/-! ### The bond-price SDE -/

/-- The bond-price SDE's diffusion integrand `−vasicekBondB κ (T − s)·σ·P(s)` is predictable: it
is a jointly continuous deterministic function of the time and of the driver. -/
lemma isStronglyPredictable_bondIntegrand (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (T : ℝ≥0) (r₀ θ σ : ℝ) (κ : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas) fun s ω ↦
      -(vasicekBondB κ ((T : ℝ) - (s : ℝ)) * σ * vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
        (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω)) := by
  have harg : Continuous fun p : ℝ × ℝ ↦ HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1
      + σ * Real.exp (-(κ * p.1)) * p.2 :=
    ((continuous_deterministic (fun _ ↦ κ * θ) continuous_const κ r₀).comp continuous_fst).add
      ((continuous_const.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.exp (-(κ * p.1)))).mul continuous_snd)
  have hAb : Continuous fun p : ℝ × ℝ ↦ vasicekBondA θ σ κ ((T : ℝ) - p.1) := by
    simp only [vasicekBondA, vasicekBondV, vasicekBondB]
    fun_prop
  have hBb : Continuous fun p : ℝ × ℝ ↦ vasicekBondB κ ((T : ℝ) - p.1) := by
    simp only [vasicekBondB]
    fun_prop
  have hAc : Continuous fun p : ℝ × ℝ ↦ vasicekBondFormula θ σ κ ((T : ℝ) - p.1)
      (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1 + σ * Real.exp (-(κ * p.1)) * p.2) := by
    simp only [vasicekBondFormula]
    exact hAb.mul (Real.continuous_exp.comp ((hBb.mul harg).neg))
  exact comp_time_localItoProcess_isStronglyPredictable hB T hBmeas hBcont
    (σ := fun s _ ↦ Real.exp (κ * (s : ℝ))) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ (by fun_prop : Continuous fun s : ℝ≥0 ↦ Real.exp (κ * (s : ℝ))))
    (b := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const) 0
    (g := fun s x : ℝ ↦ -(vasicekBondB κ ((T : ℝ) - s) * σ * vasicekBondFormula θ σ κ ((T : ℝ) - s)
      (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x)))
    (hg := (hBb.mul (continuous_const : Continuous fun _ : ℝ × ℝ ↦ σ) |>.mul hAc).neg)

/-- **The bond-price SDE `dP/P = r·dt − B(T−t)·σ·dB` for the Vasicek affine form.** For a
pre-Brownian motion `B` with continuous paths and `κ ≠ 0`, almost surely, for every `t ∈ [0, T]`
at once, the Vasicek affine form at remaining maturity `T − t` along the rate path
`gaussRatePath (fun _ ↦ κ·θ) κ σ r₀` at constant forcing,

  `P(t) = P(0) + ∫₀ᵗ P(s)·r_s ds − (∫ vasicekBondB κ (T − s)·σ·P dB)_t`,

where `P(0) = vasicekBondFormula θ σ κ T r₀` and the stochastic integral is `predItoIntegral` of
the predictable integrand `vasicekBondB κ (T − ·)·σ·P` (`isStronglyPredictable_bondIntegrand`).
The drift is the Vasicek pricing PDE (`vasicekBondFormula_solves_pde`) restated in calendar time
through the chain rule on the remaining maturity; the diffusion coefficient is
`∂_r P = −vasicekBondB κ (T − t)·P` times `σ`. -/
theorem vasicekBondPrice_sde (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (T : ℝ≥0) (r₀ θ σ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      vasicekBondFormula θ σ κ ((T : ℝ) - (t : ℝ))
          (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T t ω)
        = vasicekBondFormula θ σ κ (T : ℝ) r₀
          + ∫ s in Ioc 0 t,
              (vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
                  (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω)
                * gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω) ∂timeMeasure
          + predItoIntegral (μ := μ) T hBmeas
              (isStronglyPredictable_bondIntegrand hB hBmeas hBcont T r₀ θ σ κ) t ω := by
  have hdetv : Continuous (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀) :=
    continuous_deterministic (fun _ ↦ κ * θ) continuous_const κ r₀
  have hexpform : ∀ τ r : ℝ, vasicekBondFormula θ σ κ τ r
      = Real.exp (Real.log (vasicekBondA θ σ κ τ) - vasicekBondB κ τ * r) := by
    intro τ r
    rw [vasicekBondFormula, log_vasicekBondA, vasicekBondA, ← Real.exp_add]
    rfl
  have hrr : ∀ s x : ℝ, HasDerivAt
      (fun u : ℝ ↦ HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ u
        + σ * Real.exp (-(κ * u)) * x)
      (κ * θ - κ * (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s
        + σ * Real.exp (-(κ * s)) * x)) s := by
    intro s x
    have hd := HullWhite.deterministic_solves_ODE (fun _ ↦ κ * θ) continuous_const κ r₀ s
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-(κ * u))) (Real.exp (-(κ * s)) * (-κ)) s := by
      simpa using (((hasDerivAt_id s).const_mul κ).neg).exp
    have key : HasDerivAt
        (fun u : ℝ ↦ HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ u
          + σ * Real.exp (-(κ * u)) * x)
        (κ * θ - κ * (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s
          + σ * Real.exp (-(κ * s)) * x)) s :=
      (hd.add (he.const_mul (σ * x))).congr_of_eventuallyEq (by
        filter_upwards with u
        simp only [Pi.add_apply]
        ring) |>.congr_deriv (by ring)
    exact key
  have hτs : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (T : ℝ) - u) (-1) s := by
    intro s
    exact (hasDerivAt_id s).const_sub (T : ℝ)
  have hφ : ∀ s x : ℝ, HasDerivAt
      (fun u : ℝ ↦ Real.log (vasicekBondA θ σ κ ((T : ℝ) - u))
        - vasicekBondB κ ((T : ℝ) - u)
          * (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ u
            + σ * Real.exp (-(κ * u)) * x))
      (κ * θ * vasicekBondB κ ((T : ℝ) - s)
        - σ ^ 2 / 2 * vasicekBondB κ ((T : ℝ) - s) ^ 2
        + (1 - κ * vasicekBondB κ ((T : ℝ) - s))
          * (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s
            + σ * Real.exp (-(κ * s)) * x)
        - vasicekBondB κ ((T : ℝ) - s)
          * (κ * θ - κ * (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s
            + σ * Real.exp (-(κ * s)) * x))) s := by
    intro s x
    have hLA : HasDerivAt (fun t : ℝ ↦ Real.log (vasicekBondA θ σ κ t))
        (-(κ * θ) * vasicekBondB κ ((T : ℝ) - s)
          + σ ^ 2 / 2 * vasicekBondB κ ((T : ℝ) - s) ^ 2) ((T : ℝ) - s) :=
      hasDerivAt_log_vasicekBondA θ σ hκ ((T : ℝ) - s)
    have hB : HasDerivAt (vasicekBondB κ) (1 - κ * vasicekBondB κ ((T : ℝ) - s))
        ((T : ℝ) - s) := hasDerivAt_vasicekBondB hκ ((T : ℝ) - s)
    have hlogcomp : HasDerivAt (fun u : ℝ ↦ Real.log (vasicekBondA θ σ κ ((T : ℝ) - u)))
        (κ * θ * vasicekBondB κ ((T : ℝ) - s)
          - σ ^ 2 / 2 * vasicekBondB κ ((T : ℝ) - s) ^ 2) s := by
      exact (HasDerivAt.comp s hLA (hτs s)).congr_deriv (by ring)
    have hBcomp : HasDerivAt (fun u : ℝ ↦ vasicekBondB κ ((T : ℝ) - u))
        (-(1 - κ * vasicekBondB κ ((T : ℝ) - s))) s := by
      exact (HasDerivAt.comp s hB (hτs s)).congr_deriv (by ring)
    exact (hlogcomp.sub (hBcomp.mul (hrr s x))).congr_deriv (by ring)
  have hf_x : ∀ s x : ℝ, HasDerivAt
      (fun u : ℝ ↦ vasicekBondFormula θ σ κ ((T : ℝ) - s)
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * u))
      (-(vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s)))
        * vasicekBondFormula θ σ κ ((T : ℝ) - s)
          (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s
            + σ * Real.exp (-(κ * s)) * x)) x := by
    intro s x
    have hcomp : HasDerivAt
        (fun u : ℝ ↦ Real.log (vasicekBondA θ σ κ ((T : ℝ) - s))
          - vasicekBondB κ ((T : ℝ) - s)
            * (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s
              + σ * Real.exp (-(κ * s)) * u))
        (-(vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s)))) x := by
      refine (((hasDerivAt_const x (Real.log (vasicekBondA θ σ κ ((T : ℝ) - s)))).sub
        ((hasDerivAt_const x (vasicekBondB κ ((T : ℝ) - s))).mul
          ((hasDerivAt_const x (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s)).add
            ((hasDerivAt_id x).const_mul (σ * Real.exp (-(κ * s)))))))).congr_deriv (by ring)
    refine (hcomp.exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (hexpform _ _)) |>.congr_deriv (by
        rw [hexpform]
        ring)
  have hf_t : ∀ s x : ℝ, HasDerivAt
      (fun u : ℝ ↦ vasicekBondFormula θ σ κ ((T : ℝ) - u)
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ u + σ * Real.exp (-(κ * u)) * x))
      (vasicekBondFormula θ σ κ ((T : ℝ) - s)
          (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x)
        * ((HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x)
          - σ ^ 2 / 2 * vasicekBondB κ ((T : ℝ) - s) ^ 2)) s := by
    intro s x
    have h1 := (hφ s x).exp
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
      hexpform ((T : ℝ) - u) (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ u
        + σ * Real.exp (-(κ * u)) * x)) |>.congr_deriv ?_
    rw [hexpform]
    ring
  have hf_xx : ∀ s x : ℝ, HasDerivAt
      (fun u : ℝ ↦ -(vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s)))
        * vasicekBondFormula θ σ κ ((T : ℝ) - s)
          (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * u))
      ((vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s))) ^ 2
        * vasicekBondFormula θ σ κ ((T : ℝ) - s)
          (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x)) x := by
    intro s x
    exact (hf_x s x).const_mul
      (-(vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s)))) |>.congr_deriv (by ring)
  have hcontargs : Continuous fun p : ℝ × ℝ ↦ HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1
      + σ * Real.exp (-(κ * p.1)) * p.2 :=
    (hdetv.comp continuous_fst).add ((continuous_const.mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(κ * p.1)))).mul continuous_snd)
  have hcontB : Continuous fun p : ℝ × ℝ ↦ vasicekBondB κ ((T : ℝ) - p.1) := by
    simp only [vasicekBondB]
    fun_prop
  have hnegBse : Continuous fun p : ℝ × ℝ ↦
      -(vasicekBondB κ ((T : ℝ) - p.1) * σ * Real.exp (-(κ * p.1))) :=
    ((hcontB.mul (continuous_const : Continuous fun _ : ℝ × ℝ ↦ σ)).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(κ * p.1)))).neg
  have hBse2 : Continuous fun p : ℝ × ℝ ↦
      (vasicekBondB κ ((T : ℝ) - p.1) * σ * Real.exp (-(κ * p.1))) ^ 2 :=
    ((hcontB.mul (continuous_const : Continuous fun _ : ℝ × ℝ ↦ σ)).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(κ * p.1)))).pow 2
  have hcontprice : Continuous fun p : ℝ × ℝ ↦ vasicekBondFormula θ σ κ ((T : ℝ) - p.1)
      (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1 + σ * Real.exp (-(κ * p.1)) * p.2) := by
    have hcontA : Continuous fun p : ℝ × ℝ ↦ vasicekBondA θ σ κ ((T : ℝ) - p.1) := by
      simp only [vasicekBondA, vasicekBondV, vasicekBondB]
      fun_prop
    simp only [vasicekBondFormula]
    exact hcontA.mul (Real.continuous_exp.comp ((hcontB.mul hcontargs).neg))
  have hf_t_cont : Continuous fun p : ℝ × ℝ ↦
      vasicekBondFormula θ σ κ ((T : ℝ) - p.1)
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1 + σ * Real.exp (-(κ * p.1)) * p.2)
        * ((HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1 + σ * Real.exp (-(κ * p.1)) * p.2)
          - σ ^ 2 / 2 * vasicekBondB κ ((T : ℝ) - p.1) ^ 2) :=
    hcontprice.mul (hcontargs.sub ((continuous_const :
      Continuous fun _ : ℝ × ℝ ↦ σ ^ 2 / 2).mul (hcontB.pow 2)))
  have hf_x_cont : Continuous fun p : ℝ × ℝ ↦
      -(vasicekBondB κ ((T : ℝ) - p.1) * σ * Real.exp (-(κ * p.1)))
        * vasicekBondFormula θ σ κ ((T : ℝ) - p.1)
          (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1 + σ * Real.exp (-(κ * p.1)) * p.2) :=
    hnegBse.mul hcontprice
  have hf_xx_cont : Continuous fun p : ℝ × ℝ ↦
      (vasicekBondB κ ((T : ℝ) - p.1) * σ * Real.exp (-(κ * p.1))) ^ 2
        * vasicekBondFormula θ σ κ ((T : ℝ) - p.1)
          (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ p.1 + σ * Real.exp (-(κ * p.1)) * p.2) :=
    hBse2.mul hcontprice
  have hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)]
      ((fun s _ ↦ Real.exp (κ * (s : ℝ))) t) := fun _ ↦ stronglyMeasurable_const
  have hscont : ∀ ω : Ω, Continuous (fun s : ℝ≥0 ↦ Real.exp (κ * (s : ℝ))) :=
    fun _ ↦ by fun_prop
  have hb_adap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)]
      ((fun _ _ ↦ (0 : ℝ)) t) := fun _ ↦ stronglyMeasurable_const
  have hb_cont : ∀ ω : Ω, Continuous fun s : ℝ≥0 ↦ (0 : ℝ) := fun _ ↦ continuous_const
  have hIto := ito_formula_adapted_unbounded_process hB T hBmeas hBcont
    (σ := fun s _ ↦ Real.exp (κ * (s : ℝ))) hadap hscont
    (b := fun _ _ ↦ (0 : ℝ)) hb_adap hb_cont 0
    (f := fun s x : ℝ ↦ vasicekBondFormula θ σ κ ((T : ℝ) - s)
      (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x))
    (f_t := fun s x : ℝ ↦ vasicekBondFormula θ σ κ ((T : ℝ) - s)
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x)
      * ((HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x)
        - σ ^ 2 / 2 * vasicekBondB κ ((T : ℝ) - s) ^ 2))
    (f_x := fun s x : ℝ ↦ -(vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s)))
      * vasicekBondFormula θ σ κ ((T : ℝ) - s)
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x))
    (f_xx := fun s x : ℝ ↦ (vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s))) ^ 2
      * vasicekBondFormula θ σ κ ((T : ℝ) - s)
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x))
    hf_t hf_x hf_xx hf_t_cont hf_x_cont hf_xx_cont
  have hXc := ae_continuousOn_localItoProcess hB T hBmeas hBcont hadap hscont hb_cont 0
  have hθX := itoIntegrand_isStronglyPredictable hB T hBmeas hBcont hadap hscont hb_adap hb_cont 0
    (f_x := fun s x : ℝ ↦ -(vasicekBondB κ ((T : ℝ) - s) * σ * Real.exp (-(κ * s)))
      * vasicekBondFormula θ σ κ ((T : ℝ) - s)
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ s + σ * Real.exp (-(κ * s)) * x))
    hf_x_cont
  have hXcontP : ∀ᵐ ω ∂μ, ContinuousOn (fun s : ℝ≥0 ↦ vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
      (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω)) (Icc 0 T) := by
    filter_upwards [hXc] with ω h
    exact hcontprice.comp_continuousOn (NNReal.continuous_coe.continuousOn.prodMk h)
  have hθXc : ∀ᵐ ω ∂μ, ContinuousOn (fun s : ℝ≥0 ↦
      (fun t x : ℝ ↦ -(vasicekBondB κ ((T : ℝ) - t) * σ * Real.exp (-(κ * t)))
        * vasicekBondFormula θ σ κ ((T : ℝ) - t)
          (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ t + σ * Real.exp (-(κ * t)) * x))
        (s : ℝ) (localItoProcess (μ := μ) T hBmeas hadap hscont 0 (fun _ _ ↦ (0 : ℝ)) s ω)
      * Real.exp (κ * (s : ℝ))) (Icc 0 T) := by
    filter_upwards [hXc] with ω h
    exact ((hnegBse.comp_continuousOn
      (NNReal.continuous_coe.continuousOn.prodMk h)).mul (hcontprice.comp_continuousOn
        (NNReal.continuous_coe.continuousOn.prodMk h))).mul
      (by fun_prop : ContinuousOn (fun s : ℝ≥0 ↦ Real.exp (κ * (s : ℝ))) (Icc 0 T))
  have hcongr := ae_predItoIntegral_congr hB T hBmeas hBcont hθX hθXc
    (isStronglyPredictable_bondIntegrand hB hBmeas hBcont T r₀ θ σ κ)
    (hXcontP.mono fun ω h ↦ by
      have hBs : ContinuousOn (fun s : ℝ≥0 ↦
          vasicekBondB κ ((T : ℝ) - (s : ℝ)) * σ) (Icc 0 T) :=
        ((hcontB.comp (NNReal.continuous_coe.prodMk NNReal.continuous_coe)).mul
          (continuous_const : Continuous fun _ : ℝ≥0 ↦ σ)).continuousOn
      exact (hBs.mul h).neg)
    (ae_of_all μ fun ω s (_ : s ∈ Icc (0 : ℝ≥0) T) ↦ by
      have hexp1 : Real.exp (-(κ * (s : ℝ))) * Real.exp (κ * (s : ℝ)) = 1 := by
        rw [← Real.exp_add]
        simp
      change -(vasicekBondB κ ((T : ℝ) - (s : ℝ)) * σ * Real.exp (-(κ * (s : ℝ))))
          * vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
            (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω)
        * Real.exp (κ * (s : ℝ))
        = -(vasicekBondB κ ((T : ℝ) - (s : ℝ)) * σ
          * vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
            (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω))
      rw [show (-(vasicekBondB κ ((T : ℝ) - (s : ℝ)) * σ * Real.exp (-(κ * (s : ℝ))))
          * vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
            (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω))
        * Real.exp (κ * (s : ℝ))
        = -(vasicekBondB κ ((T : ℝ) - (s : ℝ)) * σ
          * (Real.exp (-(κ * (s : ℝ))) * Real.exp (κ * (s : ℝ)))
          * vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
            (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T s ω)) from by ring]
      rw [hexp1]
      ring)
  filter_upwards [hIto, hcongr] with ω hIto hcongr t ht
  rw [← hcongr t ht]
  have heq : ∀ u : ℝ≥0, vasicekBondFormula θ σ κ ((T : ℝ) - (u : ℝ))
      (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T u ω)
      = vasicekBondFormula θ σ κ ((T : ℝ) - (u : ℝ))
        (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ (u : ℝ) + σ * Real.exp (-(κ * u))
          * localItoProcess (μ := μ) T hBmeas hadap hscont 0 (fun _ _ ↦ (0 : ℝ)) u ω) :=
    fun _ ↦ rfl
  rw [heq t, hIto t ht, HullWhite.deterministic_at_zero, mul_zero, add_zero, sub_zero]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hexp1 : Real.exp (-(κ * (s : ℝ))) * Real.exp (κ * (s : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hee : Real.exp (-(κ * (s : ℝ))) ^ 2 = Real.exp (-(2 * κ * (s : ℝ))) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp (κ * (s : ℝ)) ^ 2 = Real.exp (2 * κ * (s : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq : (vasicekBondB κ ((T : ℝ) - (s : ℝ)) * σ * Real.exp (-(κ * (s : ℝ)))) ^ 2
      = vasicekBondB κ ((T : ℝ) - (s : ℝ)) ^ 2 * σ ^ 2
        * Real.exp (-(2 * κ * (s : ℝ))) := by
    rw [mul_pow, mul_pow, hee]
  have hx2 : Real.exp (-(2 * κ * (s : ℝ))) * Real.exp (2 * κ * (s : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  simp only [mul_zero, add_zero]
  rw [heq s]
  have heqS : ∀ u : ℝ≥0, gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBmeas T u ω
      = HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ (u : ℝ) + σ * Real.exp (-(κ * u))
        * localItoProcess (μ := μ) T hBmeas hadap hscont 0 (fun _ _ ↦ (0 : ℝ)) u ω := fun _ ↦ rfl
  rw [heqS s]
  set Pp : ℝ := vasicekBondFormula θ σ κ ((T : ℝ) - (s : ℝ))
    (HullWhite.deterministic (fun _ ↦ κ * θ) κ r₀ (s : ℝ) + σ * Real.exp (-(κ * (s : ℝ)))
      * localItoProcess (μ := μ) T hBmeas hadap hscont 0 (fun _ _ ↦ (0 : ℝ)) s ω) with hPp
  rw [he2, hsq]
  rw [show (vasicekBondB κ ((T : ℝ) - (s : ℝ)) ^ 2 * σ ^ 2
        * Real.exp (-(2 * κ * (s : ℝ))) * Pp * Real.exp (2 * κ * (s : ℝ)))
      = Pp * (vasicekBondB κ ((T : ℝ) - (s : ℝ)) ^ 2 * σ ^ 2)
        * (Real.exp (-(2 * κ * (s : ℝ))) * Real.exp (2 * κ * (s : ℝ))) from by ring]
  rw [hx2]
  ring

/-! ### The Wiener representation, in the driver form

The results of this section relate Wiener integrals to each other. None of them identifies a
Wiener integral with the localised Itô integral of `gaussDriver` pathwise. -/

/-- The driver kernel `u ↦ e^{κ·u}` is in `L²((0, t])`: it is continuous and bounded by
`e^{|κ|·t}` on the support. -/
theorem expKernel_memLp (κ : ℝ) (t : ℝ≥0) :
    MemLp (fun u : ℝ ↦ Real.exp (κ * u)) 2 (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) := by
  refine (memLp_top_of_bound (by fun_prop) (Real.exp (abs κ * (t : ℝ))) ?_).mono_exponent le_top
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ ?_)
  intro u hu
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  rcases le_or_gt 0 κ with h | h
  · rw [abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu.2) h
  · rw [abs_of_neg h]
    have h1 : κ * u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h.le (by exact_mod_cast hu.1.le)
    have h2 : 0 ≤ -κ * (t : ℝ) := mul_nonneg (neg_nonneg.mpr h.le) (by positivity)
    linarith

/-- The driver kernel `u ↦ e^{κ·u}` on `(0, t]`, as an `L²` element: the deterministic integrand
of the exponential driver `gaussDriver`. -/
noncomputable def expKernelLp (κ : ℝ) (t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
  (expKernel_memLp κ t).toLp _

omit [IsProbabilityMeasure μ] in
/-- **The kernel identity, on the Wiener side.** For `0 ≤ κ`, almost surely the Wiener integral of
the Vasicek kernel `e^{−κ(t−u)}` is `e^{−κt}` times the Wiener integral of the driver kernel
`e^{κu}`, both Wiener integrals (`wienerIntegralLp`): the pointwise identity
`e^{−κ(t−u)} = e^{−κt}·e^{κu}` and the homogeneity of the Wiener integral. -/
theorem wienerIntegralLp_kernel_eq (hB : IsPreBrownianReal B μ) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, wienerIntegralLp B hB t (vasicekKernelLp κ hκ t) ω
      = Real.exp (-(κ * (t : ℝ))) * wienerIntegralLp B hB t (expKernelLp κ t) ω := by
  have hLp : vasicekKernelLp κ hκ t = (Real.exp (-(κ * (t : ℝ)))) • expKernelLp κ t := by
    refine Lp.ext ?_
    simp only [vasicekKernelLp, expKernelLp]
    filter_upwards [(vasicekKernel_memLp κ hκ t).coeFn_toLp,
      (expKernel_memLp κ t).coeFn_toLp,
      Lp.coeFn_smul (Real.exp (-(κ * (t : ℝ)))) (MemLp.toLp (fun u : ℝ ↦ Real.exp (κ * u))
        (expKernel_memLp κ t))] with z hz1 hz2 hz3
    rw [hz3, Pi.smul_apply, smul_eq_mul, hz1, hz2, vasicekKernel]
    rw [show Real.exp (-(κ * ((t : ℝ) - z)))
        = Real.exp (-(κ * (t : ℝ))) * Real.exp (κ * z) from by
      rw [← Real.exp_add]
      congr 1
      ring]
  filter_upwards [wienerIntegralLp_smul_ae hB t (Real.exp (-(κ * (t : ℝ)))) (expKernelLp κ t)]
    with ω h1
  rw [hLp, h1]

/-- **The Vasicek short rate in driver form**: for `0 < κ`, at each time `t`, the library's
short rate (its `𝓕_t`-measurable representative) is almost surely `vasicekSDEMean r₀ θ κ t`
plus `σ·e^{−κt}` times the Wiener integral of the driver kernel `e^{κu}`. This is the
decomposition of `gaussRatePath (fun _ ↦ κ·θ) κ σ r₀` with a Wiener integral in place of the
Itô integral. -/
theorem vasicekShortRate_ae_eq_driver (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, vasicekShortRate hB hBm r₀ θ σ hκ t ω
      = vasicekSDEMean r₀ θ κ (t : ℝ)
        + σ * Real.exp (-(κ * (t : ℝ))) * wienerIntegralLp B hB t (expKernelLp κ t) ω := by
  filter_upwards [vasicekShortRate_ae_eq hB hBm r₀ θ σ hκ t,
    wienerIntegralLp_kernel_eq hB hκ.le t] with ω h1 h2
  rw [h1, vasicekDiffusionTerm, h2]
  ring

omit [IsProbabilityMeasure μ] in
/-- **The Hull–White short rate in driver form**: for `0 < κ`, at each time `t`,
`HullWhite.shortRate` is almost surely its deterministic part plus `σ·e^{−κt}` times the
Wiener integral of the driver kernel `e^{κu}`. This is the decomposition of
`gaussRatePath θ κ σ r₀` with a Wiener integral in place of the Itô integral. -/
theorem shortRate_ae_eq_driver (hB : IsPreBrownianReal B μ) (θ : ℝ → ℝ)
    (κ σ r₀ : ℝ) (hκ : 0 < κ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, HullWhite.shortRate hB θ κ σ r₀ hκ t ω
      = HullWhite.deterministic θ κ r₀ (t : ℝ)
        + σ * Real.exp (-(κ * (t : ℝ))) * wienerIntegralLp B hB t (expKernelLp κ t) ω := by
  filter_upwards [wienerIntegralLp_kernel_eq hB hκ.le t] with ω h2
  change HullWhite.deterministic θ κ r₀ (t : ℝ)
      + σ * (wienerIntegralLp B hB t (vasicekKernelLp κ hκ.le t) ω)
    = _
  rw [h2]
  ring

/-- **The contract-value bridge**: for `0 < κ` and each time `t ≤ T`, the zero-coupon bond
price `Contracts.bondPrice` of the Vasicek discount factor `exp(−∫₀ᵗ r)` is almost surely the
Vasicek affine form at the remaining maturity `T − t`, at the library's short rate. The affine
form is the object whose SDE `vasicekBondPrice_sde` is proved along `gaussRatePath` at constant
forcing. -/
theorem contracts_bondPrice_eq (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {t T : ℝ≥0} (htT : t ≤ T) :
    ∀ᵐ ω ∂μ, Contracts.bondPrice μ (natFiltration hBm)
        (fun s ω ↦ Real.exp (-vasicekIntegratedRate hB r₀ θ σ hκ s ω)) t T ω
      = vasicekBondFormula θ σ κ ((T - t : ℝ≥0) : ℝ)
        (vasicekShortRate hB hBm r₀ θ σ hκ t ω) := by
  filter_upwards [Contracts.bondPrice_vasicek hB hBm r₀ θ σ hκ htT,
    vasicekShortRate_ae_eq hB hBm r₀ θ σ hκ t] with ω hprice hrate
  rw [hrate]
  exact hprice

open ItoIntegralCLM ItoIntegralRiemannBridge WienerIntegralIto

/-- At each time up to the horizon, the continuous local Itô driver represents the Wiener
integral of the deterministic exponential kernel. -/
theorem gaussDriver_ae_eq_wienerIntegralLp (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω)
    {κ : ℝ} (hκ : 0 ≤ κ) {t T : ℝ≥0} (ht : t ≤ T) :
    gaussDriver μ hBm κ T t =ᵐ[μ] wienerIntegralLp B hB t (expKernelLp κ t) := by
  let g (s : ℝ≥0) (_ : Ω) := Real.exp (κ * min (s : ℝ) (t : ℝ))
  have hg (s) : StronglyMeasurable[(natFiltration hBm s : MeasurableSpace Ω)] (g s) :=
    stronglyMeasurable_const
  have hc (ω) : Continuous (fun s ↦ g s ω) := by dsimp [g]; fun_prop
  have hb (s ω) : |g s ω| ≤ Real.exp (κ * (t : ℝ)) := by
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ)
  have hemb : detEmbed (μ := μ) t hBm (expKernelLp κ t) =
      processToLp (μ := μ) t hBm hg hc hb := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration (mΩ := mΩ) hBm).predictable
    let m := measurePreserving_coe_timeMeasureHorizon t
    let f := measurePreserving_fst_trimMeasure (μ := μ) t hBm
    have h1 := (Lp.coeFn_compMeasurePreserving (p := 2) (expKernelLp κ t) m).trans
      (m.quasiMeasurePreserving.ae_eq_comp (expKernel_memLp κ t).coeFn_toLp)
    have h2 := Lp.coeFn_compMeasurePreserving (p := 2)
      ((Lp.compMeasurePreservingₗᵢ ℝ ((↑) : ℝ≥0 → ℝ) m) (expKernelLp κ t)) f
    refine Lp.ext ((h2.trans (f.quasiMeasurePreserving.ae_eq_comp h1)).trans ?_)
    filter_upwards [processToLp_coeFn (μ := μ) t hBm hg hc hb,
      ae_fst_mem_Ioc_trimMeasure_T (μ := μ) t (natFiltration hBm)] with z hz hzt
    rw [hz]
    exact congrArg (fun x ↦ Real.exp (κ * x))
      (min_eq_left (show (z.1 : ℝ) ≤ (t : ℝ) from hzt.2)).symm
  have hloc := tendstoInMeasure_riemannσ_localItoIntegral hB T hBm hBc
    (σ := fun s _ ↦ Real.exp (κ * (s : ℝ))) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ by fun_prop) ht
  have hsum (n) : riemannσ (B := B) g t n =
      riemannσ (B := B) (fun s _ ↦ Real.exp (κ * (s : ℝ))) t n := by
    funext ω
    exact riemannσ_congr (fun s hs ↦ by simp [g, min_eq_left (show (s : ℝ) ≤ t from hs.2)]) n
  have he := tendstoInMeasure_ae_unique hloc
    ((tendstoInMeasure_riemannσ hB hBm hg hc hb t).congr
      (fun n ↦ Filter.Eventually.of_forall (congrFun (hsum n))) Filter.EventuallyEq.rfl)
  rw [wienerIntegralLp_eq_itoIntegralCLM hB t hBm]
  filter_upwards [he] with ω hω
  simpa [gaussDriver, localItoProcess, AdaptedDrift.driftPath, hemb] using hω

/-- At each fixed time the Hull–White Wiener short rate has the Itô rate as a version. -/
theorem shortRate_ae_eq_gaussRatePath (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω)
    (θ : ℝ → ℝ) (κ σ r₀ : ℝ) (hκ : 0 < κ) {t T : ℝ≥0} (ht : t ≤ T) :
    HullWhite.shortRate hB θ κ σ r₀ hκ t =ᵐ[μ]
      gaussRatePath θ κ σ r₀ μ hBm T t := by
  filter_upwards [shortRate_ae_eq_driver hB θ κ σ r₀ hκ t,
    gaussDriver_ae_eq_wienerIntegralLp hB hBm hBc hκ.le ht] with ω hr hd
  rw [hr, gaussRatePath, hd]

/-- The zero-coupon contract is priced on the same Itô short-rate path that satisfies the
Vasicek rate and bond-price differential equations, almost surely at each fixed time. -/
theorem contracts_bondPrice_eq_gaussRatePath (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω)
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {t T : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, Contracts.bondPrice μ (natFiltration hBm)
        (fun s ω ↦ Real.exp (-vasicekIntegratedRate hB r₀ θ σ hκ s ω)) t T ω
      = vasicekBondFormula θ σ κ ((T - t : ℝ≥0) : ℝ)
        (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ μ hBm T t ω) := by
  filter_upwards [contracts_bondPrice_eq hB hBm r₀ θ σ hκ ht,
    vasicekShortRate_ae_eq_driver hB hBm r₀ θ σ hκ t,
    gaussDriver_ae_eq_wienerIntegralLp hB hBm hBc hκ.le ht] with ω hp hr hd
  rw [hp, hr, gaussRatePath, hd, HullWhite.deterministic_const _ _ _ _ hκ.ne',
    mul_div_cancel_left₀ _ hκ.ne', vasicekSDEMean_eq_deterministic]

end MathFin.Rates
