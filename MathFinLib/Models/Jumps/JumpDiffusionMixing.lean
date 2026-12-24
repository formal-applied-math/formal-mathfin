/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.CompoundPoissonMGF
public import MathFinLib.Models.BlackScholes.Forward
public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Models.BlackScholes.PutGreeks
public import MathFinLib.Models.ModelFree.PriceBounds
public import MathFinLib.Models.BlackScholes.SpotConvexity
public import MathFinLib.Probability.Analysis.AffineMinorant
public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Gaussian.NormalQuantile

/-!
# Jump-diffusions with an arbitrary jump law

Merton's jump-diffusion (`Models/Jumps/MertonJumpDiffusion.lean`) has Gaussian log-jumps, so that
with `n` jumps the terminal price is again a Black–Scholes terminal price. This file allows any
jump law. Under a probability measure `Q` the terminal price is

  `S_T = S₀ · exp((r − σ²/2)T − κ + σ√T·Z + ∑_{i<N} Jᵢ)`  (`jumpDiffusionTerminal`),

with `Z ∼ N(0, 1)`, a jump count `N ∼ Poisson(Λ)`, i.i.d. log-jumps `Jᵢ` of any law with
`𝔼[e^J] < ∞`, and a drift correction `κ`. The count is independent of the diffusion sample and
the jumps together, and the diffusion sample is independent of the jumps (`JumpDiffusionHyp`).

## Main definitions

* `jumpDiffusionTerminal`: the terminal price
  `S₀ · exp((r − σ²/2)T − κ + σ√T·z + ∑_{i<n} jᵢ)` at a diffusion sample `z`, a jump count `n` and
  log-jump sizes `j`, with drift correction `κ`.
* `JumpDiffusionHyp`: a standard normal diffusion sample `Z`, a jump count `N ∼ Poisson(Λ)` and
  i.i.d. log-jump sizes `Jᵢ`, with `Z`, `N` and the sizes mutually independent.

## Main results

* `jumpDiffusion_eq_integral_of_bs`, the **mixing formula**: if the log-price is a Gaussian
  diffusion part plus an independent jump part `Y`, and a payoff `f` on the terminal price has
  Black–Scholes price `g` at every spot `S > 0`, then
  `𝔼[e^{−rT} f(S₀e^{(r−σ²/2)T + σ√T·Z + Y})] = 𝔼[g(S₀e^Y)]`. With `Y` frozen at `y`, the terminal
  price is a Black–Scholes terminal price at the spot `S₀e^y`. The integrability of the payoff is
  a hypothesis, and `jumpDiffusion_integrable_of_bs` gives that of `g(S₀e^Y)`.
* `jumpDiffusion_call_eq_integral_bsCallFormula`, `jumpDiffusion_put_eq_integral_bsPutFormula`: its
instances for the
  call, `𝔼[e^{−rT}(S_T − K)⁺] = 𝔼[C_BS(S₀e^Y)]` for `𝔼[e^Y] < ∞`, and for the put, with `P_BS`,
  each priced by its own Gaussian formula and not by put–call parity.
* `jumpDiffusion_discounted_terminal`: the discounted terminal price has mean `S₀·𝔼[e^Y]`.
* `bsCallFormula_le_jumpDiffusion_call`, **jump risk is never free**: if `𝔼[e^Y] = 1`, the call is
worth
  at least the Black–Scholes call at the diffusion volatility, whatever the law of `Y`. The
  Black–Scholes price is convex in the spot, so it lies above its tangent at `S₀`, and the
  tangent averages to `C_BS(S₀)`. `jumpDiffusion_call_le` is the upper bound `S₀·𝔼[e^Y]`.
* `JumpDiffusionHyp.call_eq_integral_bsCallFormula`: for the compound-Poisson model the call is
  `𝔼[C_BS(S₀e^{−κ + ∑_{i<N} Jᵢ})]`. The hypotheses make `Z` independent of the count and the
  jump sizes together (`JumpDiffusionHyp.Z_indep_jumps`).
* `JumpDiffusionHyp.discounted_terminal`: `𝔼[e^{−rT}S_T] = S₀·e^{−κ + Λ(𝔼[e^J] − 1)}`, and
  `JumpDiffusionHyp.discounted_terminal_eq_iff`, **the compensator**: this is `S₀` exactly when
  `κ = Λ(𝔼[e^J] − 1)`.
* `JumpDiffusionHyp.bsCallFormula_le_call`: at the compensator the call dominates the Black–Scholes
call.
* `JumpDiffusionHyp.poisson_mixture_of_bs`, **Merton's formula for a general jump law** (Merton
  1976): integrating out the count, the price of a payoff `f` with Black–Scholes price `g` is a
  Poisson mixture of Black–Scholes prices averaged over the jump sizes,
  `∫ n, 𝔼[g(S₀e^{−κ + ∑_{i<n} Jᵢ})] ∂Poisson(Λ)`. `JumpDiffusionHyp.call_poisson_mixture` and
  `JumpDiffusionHyp.put_poisson_mixture` are its instances for the call, with `C_BS`, and the put,
  with `P_BS`.

Merton's model is this one with Gaussian jumps, `𝔼[e^J] = 1 + k`, and the compensator `κ = kΛ`.
`Models/Jumps/JumpDiffusionMerton.lean` derives Merton's call, put and discounted-terminal
formulas from this file's general ones and Gaussian smoothing
(`JumpDiffusionHyp.call_eq_mertonCallFormula`).

## Scope

Only the law of the price at maturity is modelled here. A price process
with independent jump-diffusion increments, its martingale property and its prices at
intermediate dates are in `Models/Jumps/JumpDiffusionProcess.lean` and
`Models/Jumps/JumpDiffusionOptionPrices.lean`; `exists_jumpDiffusionProcess`
(`Models/Jumps/JumpDiffusionLevy.lean`) constructs one for every jump rate.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump-diffusion, arbitrary jump law, Poisson mixture, conditioning on jump count, terminal price law,
MSC 91G20, MSC 60G51, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-! ### The mixing formula -/

/-- With the jump part frozen at `y`, the terminal price is the Black–Scholes terminal price at
the spot `S₀e^y`. -/
lemma mul_exp_add_eq_bsTerminal (S_0 r σ T z y : ℝ) :
    S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * z + y)
      = bsTerminal (S_0 * rexp y) r σ T z := by
  rw [Real.exp_add _ y, bsTerminal]
  ring

/-- The terminal price of a jump-diffusion with an independent jump part `Y` is integrable when
`𝔼[e^Y] < ∞`: it is a constant times `e^{σ√T·Z}·e^Y`, a product of independent integrable
factors. -/
lemma integrable_jumpDiffusion_terminal {S_0 r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) :
    Integrable (fun ω ↦ S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω)) Q := by
  have hind : IndepFun (fun ω ↦ rexp (σ * Real.sqrt T * Z ω)) (fun ω ↦ rexp (Y ω)) Q :=
    hYZ.symm.comp (φ := fun z ↦ rexp (σ * Real.sqrt T * z)) (ψ := rexp) (by fun_prop)
      measurable_exp
  have hfun : (fun ω ↦ S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω))
      = fun ω ↦ S_0 * rexp ((r - σ ^ 2 / 2) * T)
        * (rexp (σ * Real.sqrt T * Z ω) * rexp (Y ω)) := by
    funext ω
    rw [Real.exp_add _ (Y ω), Real.exp_add]
    ring
  rw [hfun]
  exact (hind.integrable_mul (hZ.integrable_fun_comp (integrable_exp_mul_gaussianReal _))
    hexp).const_mul _

/-- The discounted call payoff of a jump-diffusion with an independent jump part `Y` is
integrable when `𝔼[e^Y] < ∞`: it is the positive part of an integrable function. -/
lemma integrable_jumpDiffusion_call_payoff {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) :
    Integrable (fun ω ↦ rexp (-r * T)
      * max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω) - K) 0) Q :=
  have := hZ.isProbabilityMeasure
  ((integrable_jumpDiffusion_terminal (S_0 := S_0) (r := r) (σ := σ) (T := T) hZ hYZ
    hexp).sub' (integrable_const K)).pos_part.const_mul _

/-- `C_BS(S₀e^Y)` is integrable when `𝔼[e^Y] < ∞`: it lies between `0` and `S₀e^Y`. -/
lemma integrable_bsCallFormula_mul_exp {S_0 K r σ T : ℝ} {Y : Ω → ℝ} (hY : AEMeasurable Y Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    Integrable (fun ω ↦ bsCallFormula K r σ (S_0 * rexp (Y ω)) T) Q := by
  refine (hexp.const_mul S_0).mono'
    ((measurable_bsCallFormula_spot K r σ T).comp_aemeasurable
      (hY.exp.const_mul S_0)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hS : 0 < S_0 * rexp (Y ω) := mul_pos hS_0 (Real.exp_pos _)
  exact (Real.norm_of_nonneg (bsCallFormula_nonneg_of_pos (r := r) hS hK hσ hT)).trans_le
    (bsCallFormula_le_S K r σ _ T hS.le hK.le)

/-- The Black–Scholes put price is the discounted expected put payoff: `bs_put_formula`, stated for
`bsPutFormula`. -/
lemma integral_bsPut_payoff_eq_bsPutFormula [IsProbabilityMeasure Q] {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    ∫ ω, rexp (-r * T) * max (K - bsTerminal S_0 r σ T (Z ω)) 0 ∂Q = bsPutFormula K r σ S_0 T := by
  rw [bs_put_formula h, bsPutFormula, neg_mul]

/-- The Black–Scholes put price is measurable in the spot. -/
lemma measurable_bsPutFormula_spot (K r σ T : ℝ) : Measurable fun S ↦ bsPutFormula K r σ S T := by
  have : (fun S ↦ bsPutFormula K r σ S T) = fun S ↦ bsCallFormula K r σ S T - S + K * rexp (-(r *
    T)) :=
    funext fun S ↦ bsPutFormula_eq_bsCallFormula K r σ S T
  rw [this]
  exact ((measurable_bsCallFormula_spot K r σ T).sub measurable_id).add_const _

/-- The discounted put payoff of a jump-diffusion with an independent jump part `Y` is integrable
when `𝔼[e^Y] < ∞`: it is the positive part of an integrable function. -/
lemma integrable_jumpDiffusion_put_payoff {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) :
    Integrable (fun ω ↦ rexp (-r * T)
      * max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω)) 0) Q :=
  have := hZ.isProbabilityMeasure
  (((integrable_const K).sub' (integrable_jumpDiffusion_terminal (S_0 := S_0) (r := r) (σ := σ)
    (T := T) hZ hYZ hexp)).pos_part.const_mul _)

/-- The terminal price at a frozen jump part `y` and diffusion sample `z` is measurable in the
pair. -/
private lemma measurable_frozenTerminal (S_0 r σ T : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ bsTerminal (S_0 * rexp p.1) r σ T p.2 := by
  unfold bsTerminal
  fun_prop

/-- The payoff at a frozen jump part, `(y, z) ↦ e^{−rT} f(S₀e^y e^{(r−σ²/2)T + σ√T·z})`, is
integrable against the product of the laws of `Y` and `Z` when the payoff of the jump-diffusion is
integrable. -/
private lemma integrable_frozen_payoff {S_0 r σ T : ℝ} {Z Y : Ω → ℝ} {f : ℝ → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hf : Measurable f)
    (hint : Integrable (fun ω ↦ rexp (-r * T)
      * f (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω))) Q) :
    Integrable (fun p : ℝ × ℝ ↦ rexp (-r * T) * f (bsTerminal (S_0 * rexp p.1) r σ T p.2))
      ((Q.map Y).prod (Q.map Z)) := by
  have := hZ.isProbabilityMeasure
  simp_rw [mul_exp_add_eq_bsTerminal] at hint
  exact (integrable_comp_prodMk_iff_of_indepFun hYZ hY hZ.aemeasurable
    (measurable_const.mul (hf.comp (measurable_frozenTerminal S_0 r σ T))).aestronglyMeasurable).mp
    hint

/-- **The mixing formula for a payoff priced by Black–Scholes.** Let `f` be a payoff on the
terminal price whose Black–Scholes price is `g`, that is, for every spot `S > 0`,
`𝔼[e^{−rT} f(S e^{(r−σ²/2)T + σ√T·Z})] = g S`. If the log-price is a Gaussian diffusion part plus
an independent jump part `Y` and the payoff is integrable, the discounted expected payoff is the
Black–Scholes price averaged over the jump part:
`𝔼[e^{−rT} f(S₀e^{(r−σ²/2)T + σ√T·Z + Y})] = 𝔼[g(S₀e^Y)]`.
With `Y` frozen at `y` (`integral_comp_prodMk_of_indepFun`) the terminal price is a
Black–Scholes terminal price at the spot `S₀e^y`, which `hprice` prices. The call
(`jumpDiffusion_call_eq_integral_bsCallFormula`) and the put
(`jumpDiffusion_put_eq_integral_bsPutFormula`) are the
instances `f = (· − K)⁺`, `g = bsCallFormula K r σ · T` and `f = (K − ·)⁺`, `g = bsPutFormula K r σ
· T`. -/
theorem jumpDiffusion_eq_integral_of_bs {S_0 r σ T : ℝ} {Z Y : Ω → ℝ} {f g : ℝ → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hf : Measurable f) (hg : Measurable g) (hS_0 : 0 < S_0)
    (hint : Integrable (fun ω ↦ rexp (-r * T)
      * f (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω))) Q)
    (hprice : ∀ S, 0 < S → ∫ ω, rexp (-r * T) * f (bsTerminal S r σ T (Z ω)) ∂Q = g S) :
    ∫ ω, rexp (-r * T) * f (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω)) ∂Q
      = ∫ ω, g (S_0 * rexp (Y ω)) ∂Q := by
  have := hZ.isProbabilityMeasure
  have hprod := integrable_frozen_payoff hZ hY hYZ hf hint
  have hgy : Measurable fun y ↦ g (S_0 * rexp y) := hg.comp (by fun_prop)
  simp_rw [mul_exp_add_eq_bsTerminal]
  calc ∫ ω, rexp (-r * T) * f (bsTerminal (S_0 * rexp (Y ω)) r σ T (Z ω)) ∂Q
      = ∫ y, ∫ ω, rexp (-r * T) * f (bsTerminal (S_0 * rexp y) r σ T (Z ω)) ∂Q ∂(Q.map Y) :=
        integral_comp_prodMk_of_indepFun hYZ hY hZ.aemeasurable hprod
    _ = ∫ y, g (S_0 * rexp y) ∂(Q.map Y) := integral_congr_ae <| ae_of_all _ fun y ↦
        hprice _ (mul_pos hS_0 (Real.exp_pos y))
    _ = ∫ ω, g (S_0 * rexp (Y ω)) ∂Q := integral_map hY hgy.aestronglyMeasurable

/-- The price `g(S₀e^Y)` of a payoff priced by Black–Scholes is integrable when the payoff of the
jump-diffusion is (the hypotheses of `jumpDiffusion_eq_integral_of_bs`): `g(S₀e^y)` is the inner
integral of the payoff integrable against the product of the laws. -/
theorem jumpDiffusion_integrable_of_bs {S_0 r σ T : ℝ} {Z Y : Ω → ℝ} {f g : ℝ → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hf : Measurable f) (hg : Measurable g) (hS_0 : 0 < S_0)
    (hint : Integrable (fun ω ↦ rexp (-r * T)
      * f (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω))) Q)
    (hprice : ∀ S, 0 < S → ∫ ω, rexp (-r * T) * f (bsTerminal S r σ T (Z ω)) ∂Q = g S) :
    Integrable (fun ω ↦ g (S_0 * rexp (Y ω))) Q := by
  have := hZ.isProbabilityMeasure
  have hprod := integrable_frozen_payoff hZ hY hYZ hf hint
  have hF : Measurable fun p : ℝ × ℝ ↦
      rexp (-r * T) * f (bsTerminal (S_0 * rexp p.1) r σ T p.2) :=
    measurable_const.mul (hf.comp (measurable_frozenTerminal S_0 r σ T))
  have hFy (y : ℝ) : Measurable fun z ↦ rexp (-r * T) * f (bsTerminal (S_0 * rexp y) r σ T z) :=
    hF.comp measurable_prodMk_left
  have hgy : Measurable fun y ↦ g (S_0 * rexp y) := hg.comp (by fun_prop)
  have h1 : Integrable (fun y ↦ g (S_0 * rexp y)) (Q.map Y) :=
    hprod.integral_prod_left.congr <| ae_of_all _ fun y ↦
      (integral_map hZ.aemeasurable (hFy y).aestronglyMeasurable).trans
        (hprice _ (mul_pos hS_0 (Real.exp_pos y)))
  exact (integrable_map_measure hgy.aestronglyMeasurable hY).mp h1

/-- **The mixing formula for the call.** If the log-price is a Gaussian diffusion part plus an
independent jump part `Y` with `𝔼[e^Y] < ∞`, the discounted expected call payoff is the
Black–Scholes price averaged over the jump part:
`𝔼[e^{−rT}(S₀e^{(r−σ²/2)T + σ√T·Z + Y} − K)⁺] = 𝔼[C_BS(S₀e^Y)]`. The instance of
`jumpDiffusion_eq_integral_of_bs` with `bs_call_formula` (`integral_bsCall_payoff_eq_bsCallFormula`)
as the
price. -/
theorem jumpDiffusion_call_eq_integral_bsCallFormula {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    ∫ ω, rexp (-r * T)
        * max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω) - K) 0 ∂Q
      = ∫ ω, bsCallFormula K r σ (S_0 * rexp (Y ω)) T ∂Q :=
  have := hZ.isProbabilityMeasure
  jumpDiffusion_eq_integral_of_bs (f := fun s ↦ max (s - K) 0) (g := fun S ↦ bsCallFormula K r σ S
    T)
    hZ hY hYZ (by fun_prop) (measurable_bsCallFormula_spot K r σ T) hS_0
    (integrable_jumpDiffusion_call_payoff (S_0 := S_0) (K := K) (r := r) (σ := σ) (T := T)
      hZ hYZ hexp)
    fun _ hS ↦ integral_bsCall_payoff_eq_bsCallFormula ⟨⟨hS, hσ, hT, hZ⟩, hK⟩

/-- **The mixing formula for the put.** The discounted expected put payoff is the Black–Scholes put
price averaged over the jump part: `𝔼[e^{−rT}(K − S₀e^{(r−σ²/2)T + σ√T·Z + Y})⁺] = 𝔼[P_BS(S₀e^Y)]`.
The instance of `jumpDiffusion_eq_integral_of_bs` with `bs_put_formula`
(`integral_bsPut_payoff_eq_bsPutFormula`) as the price; no put–call parity. -/
theorem jumpDiffusion_put_eq_integral_bsPutFormula {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    ∫ ω, rexp (-r * T)
        * max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω)) 0 ∂Q
      = ∫ ω, bsPutFormula K r σ (S_0 * rexp (Y ω)) T ∂Q :=
  have := hZ.isProbabilityMeasure
  jumpDiffusion_eq_integral_of_bs (f := fun s ↦ max (K - s) 0) (g := fun S ↦ bsPutFormula K r σ S T)
    hZ hY hYZ (by fun_prop) (measurable_bsPutFormula_spot K r σ T) hS_0
    (integrable_jumpDiffusion_put_payoff (S_0 := S_0) (K := K) (r := r) (σ := σ) (T := T)
      hZ hYZ hexp)
    fun _ hS ↦ integral_bsPut_payoff_eq_bsPutFormula ⟨⟨hS, hσ, hT, hZ⟩, hK⟩

/-- The jump-diffusion call integrates the canonical vanilla value at the jump-adjusted spot. -/
theorem jumpDiffusion_call_eq_integral_bsCallPrice {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    ∫ ω, rexp (-r * T)
        * max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω) - K) 0 ∂Q
      = ∫ ω, bsCallPrice K r σ (S_0 * rexp (Y ω)) T ∂Q := by
  calc
    _ = ∫ ω, bsCallFormula K r σ (S_0 * rexp (Y ω)) T ∂Q :=
      jumpDiffusion_call_eq_integral_bsCallFormula hZ hY hYZ hexp hS_0 hK hσ hT
    _ = _ := integral_congr_ae (ae_of_all _ fun ω ↦
      (bsCallPrice_eq_formula (mul_pos hS_0 (Real.exp_pos _)) hK hσ hT).symm)

/-- The jump-diffusion put integrates the canonical vanilla value at the jump-adjusted spot. -/
theorem jumpDiffusion_put_eq_integral_bsPutPrice {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    ∫ ω, rexp (-r * T)
        * max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω)) 0 ∂Q
      = ∫ ω, bsPutPrice K r σ (S_0 * rexp (Y ω)) T ∂Q := by
  calc
    _ = ∫ ω, bsPutFormula K r σ (S_0 * rexp (Y ω)) T ∂Q :=
      jumpDiffusion_put_eq_integral_bsPutFormula hZ hY hYZ hexp hS_0 hK hσ hT
    _ = _ := integral_congr_ae (ae_of_all _ fun ω ↦
      (bsPutPrice_eq_formula (mul_pos hS_0 (Real.exp_pos _)) hK hσ hT).symm)

/-- **The discounted terminal price** of a jump-diffusion with an independent jump part `Y` has
mean `S₀ · 𝔼[e^Y]`: the discounted diffusion factor has mean `S₀`
(`integral_discounted_bsTerminal`) and is independent of the jump part. No integrability is
assumed: when `𝔼[e^Y] = ∞` both sides are the Bochner integral's `0`. -/
theorem jumpDiffusion_discounted_terminal {S_0 r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hT : 0 ≤ T) :
    ∫ ω, rexp (-r * T) * (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω)) ∂Q
      = S_0 * ∫ ω, rexp (Y ω) ∂Q := by
  have hmeas : Measurable fun z ↦ rexp (-r * T) * bsTerminal S_0 r σ T z := by
    unfold bsTerminal
    fun_prop
  have hind : IndepFun (fun ω ↦ rexp (-r * T) * bsTerminal S_0 r σ T (Z ω))
      (fun ω ↦ rexp (Y ω)) Q :=
    hYZ.symm.comp (φ := fun z ↦ rexp (-r * T) * bsTerminal S_0 r σ T z) (ψ := rexp) hmeas
      measurable_exp
  have hfun : (fun ω ↦ rexp (-r * T)
        * (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω)))
      = fun ω ↦ rexp (-r * T) * bsTerminal S_0 r σ T (Z ω) * rexp (Y ω) := by
    funext ω
    rw [Real.exp_add _ (Y ω), bsTerminal]
    ring
  rw [hfun, hind.integral_fun_mul_eq_mul_integral
    (hmeas.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
    (measurable_exp.comp_aemeasurable hY).aestronglyMeasurable,
    integral_discounted_bsTerminal hZ S_0 r σ hT]

/-- **Jump risk is never free.** If the jump part is compensated, `𝔼[e^Y] = 1`, the
jump-diffusion call is worth at least the Black–Scholes call at the diffusion volatility, whatever
the law of `Y`: `C_BS(S₀) ≤ 𝔼[C_BS(S₀e^Y)]`. The Black–Scholes price is convex in the spot, so it
lies above its tangent at `S₀` (`bsCallFormula_spot_tangent_le`), and `S₀e^Y` has mean `S₀`
(`le_integral_of_affine_le`). -/
theorem bsCallFormula_le_jumpDiffusion_call {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) (hmean : ∫ ω, rexp (Y ω) ∂Q = 1)
    (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    bsCallFormula K r σ S_0 T ≤ ∫ ω, rexp (-r * T)
        * max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω) - K) 0 ∂Q := by
  have := hZ.isProbabilityMeasure
  have hm : ∫ ω, S_0 * rexp (Y ω) ∂Q = S_0 := by rw [integral_const_mul, hmean, mul_one]
  rw [jumpDiffusion_call_eq_integral_bsCallFormula hZ hY hYZ hexp hS_0 hK hσ hT]
  exact le_integral_of_affine_le (f := fun s ↦ bsCallFormula K r σ s T) (c := Phi (bsd1 S_0 K r σ
    T))
    (hexp.const_mul S_0) hm (integrable_bsCallFormula_mul_exp hY hexp hS_0 hK hσ hT)
    (ae_of_all _ fun ω ↦ bsCallFormula_spot_tangent_le hK hσ hT hS_0 (mul_pos hS_0 (Real.exp_pos
      _)))

/-- **The upper bound.** The jump-diffusion call is worth at most `S₀·𝔼[e^Y]`, the discounted
mean of the terminal price, since `(S_T − K)⁺ ≤ S_T`. With `𝔼[e^Y] = 1` this is `C ≤ S₀`. -/
theorem jumpDiffusion_call_le {S_0 K r σ T : ℝ} {Z Y : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) (hY : AEMeasurable Y Q) (hYZ : IndepFun Y Z Q)
    (hexp : Integrable (fun ω ↦ rexp (Y ω)) Q) (hS_0 : 0 ≤ S_0) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    ∫ ω, rexp (-r * T)
        * max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * Z ω + Y ω) - K) 0 ∂Q
      ≤ S_0 * ∫ ω, rexp (Y ω) ∂Q := by
  rw [← jumpDiffusion_discounted_terminal (r := r) (σ := σ) hZ hY hYZ hT]
  refine integral_mono (integrable_jumpDiffusion_call_payoff hZ hYZ hexp)
    ((integrable_jumpDiffusion_terminal hZ hYZ hexp).const_mul _) fun ω ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (max_le (by linarith) (mul_nonneg hS_0 (Real.exp_pos _).le)) (Real.exp_pos _).le

/-! ### Compound-Poisson jumps -/

/-- The terminal price of a jump-diffusion at a diffusion sample `z`, a jump count `n` and log-jump
sizes `j`, with drift correction `κ`: `S₀ · exp((r − σ²/2)T − κ + σ√T·z + ∑_{i<n} jᵢ)`.
Merton's model takes `κ = kΛ`. -/
noncomputable def jumpDiffusionTerminal (S_0 r σ T κ z : ℝ) (n : ℕ) (j : ℕ → ℝ) : ℝ :=
  S_0 * rexp ((r - σ ^ 2 / 2) * T - κ + σ * Real.sqrt T * z + ∑ i ∈ Finset.range n, j i)

/-- The jump-diffusion terminal price with the jump part `−κ + ∑_{i<n} jᵢ` split off. -/
lemma jumpDiffusionTerminal_eq (S_0 r σ T κ z : ℝ) (n : ℕ) (j : ℕ → ℝ) :
    jumpDiffusionTerminal S_0 r σ T κ z n j
      = S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * z
        + (-κ + ∑ i ∈ Finset.range n, j i)) := by
  unfold jumpDiffusionTerminal
  congr 2
  ring

/-- The jump part `−κ + ∑_{i<n} jᵢ` is measurable as a function of the count and the jump
sizes. -/
lemma measurable_neg_add_sum_range (κ : ℝ) :
    Measurable fun p : ℕ × (ℕ → ℝ) ↦ -κ + ∑ i ∈ Finset.range p.1, p.2 i :=
  measurable_const.add measurable_sum_range_prod

/-- **A jump-diffusion with an arbitrary jump law**: a standard normal diffusion sample `Z`, a
jump count `N ∼ Poisson(Λ)` and i.i.d. log-jump sizes `Jᵢ`, with the count independent of the
diffusion sample and the sizes together, and the diffusion sample independent of the sizes.
The jump sizes are only a.e.-measurable, which `J_ident` already carries (`aemeasurable_J`).
Together the two independences say that `Z`, `N` and the jump sizes are mutually independent.
Merton's model is the case where the jumps are Gaussian (`JumpDiffusionMerton.lean`).
This is the model at one maturity. A Brownian motion, a Poisson process and jump sizes which drive
the price through time satisfy it at each maturity (`JumpDiffusionDrivers.jumpDiffusionHyp`). -/
structure JumpDiffusionHyp (Q : Measure Ω) (Λ : ℝ≥0) (Z : Ω → ℝ) (N : Ω → ℕ)
    (J : ℕ → Ω → ℝ) : Prop where
  Z_law : HasLaw Z (gaussianReal 0 1) Q
  N_law : HasLaw N (poissonMeasure Λ) Q
  J_indep : iIndepFun J Q
  J_ident : ∀ i, IdentDistrib (J i) (J 0) Q Q
  Z_indep_J : IndepFun Z (fun ω i ↦ J i ω) Q
  N_indep : IndepFun N (fun ω ↦ (Z ω, fun i ↦ J i ω)) Q

namespace JumpDiffusionHyp

variable {Λ : ℝ≥0} {Z : Ω → ℝ} {N : Ω → ℕ} {J : ℕ → Ω → ℝ}

/-- Each jump size is a.e.-measurable: it is identically distributed with `J 0`, and
`IdentDistrib` carries a.e.-measurability. -/
lemma aemeasurable_J (h : JumpDiffusionHyp Q Λ Z N J) (i : ℕ) : AEMeasurable (J i) Q :=
  (h.J_ident i).aemeasurable_fst

/-- The jump sizes are jointly a.e.-measurable. -/
lemma aemeasurable_jumps (h : JumpDiffusionHyp Q Λ Z N J) :
    AEMeasurable (fun ω i ↦ J i ω) Q :=
  .of_eval h.aemeasurable_J

/-- The jump count is independent of the jump sizes. -/
lemma N_indep_J (h : JumpDiffusionHyp Q Λ Z N J) : IndepFun N (fun ω i ↦ J i ω) Q :=
  h.N_indep.comp measurable_id measurable_snd

/-- The jump count and jump sizes of a jump-diffusion form a compound-Poisson random sum. -/
lemma isCompoundPoisson (h : JumpDiffusionHyp Q Λ Z N J) : IsCompoundPoisson Q Λ N J :=
  ⟨h.N_law, h.J_indep, h.J_ident, h.N_indep_J⟩

/-- The diffusion sample is independent of the jump count and the jump sizes together:
`indepFun_prodMk_of_indepFun_prodMk` re-associates the model's mutual independence. -/
lemma Z_indep_jumps (h : JumpDiffusionHyp Q Λ Z N J) :
    IndepFun Z (fun ω ↦ (N ω, fun i ↦ J i ω)) Q :=
  have := h.J_indep.isProbabilityMeasure
  indepFun_prodMk_of_indepFun_prodMk h.N_law.aemeasurable h.Z_law.aemeasurable
    h.aemeasurable_jumps h.N_indep h.Z_indep_J

/-- The jump part `−κ + ∑_{i<N} Jᵢ` is measurable. -/
lemma aemeasurable_jumpPart (h : JumpDiffusionHyp Q Λ Z N J) (κ : ℝ) :
    AEMeasurable (fun ω ↦ -κ + compoundSum N J ω) Q :=
  (measurable_neg_add_sum_range κ).comp_aemeasurable
    (h.N_law.aemeasurable.prodMk h.aemeasurable_jumps)

/-- The jump part `−κ + ∑_{i<N} Jᵢ` is independent of the diffusion sample. -/
lemma indepFun_jumpPart (h : JumpDiffusionHyp Q Λ Z N J) (κ : ℝ) :
    IndepFun (fun ω ↦ -κ + compoundSum N J ω) Z Q :=
  h.Z_indep_jumps.symm.comp (measurable_neg_add_sum_range κ) measurable_id

/-- **The exponential moment of the jump part**,
`𝔼[e^{−κ + ∑_{i<N} Jᵢ}] = e^{−κ + Λ(𝔼[e^J] − 1)}`: `e^{−κ}` times the compound-Poisson moment
generating function at `1`. -/
lemma integral_exp_jumpPart (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) (κ : ℝ) :
    ∫ ω, rexp (-κ + compoundSum N J ω) ∂Q
      = rexp (-κ + Λ * (∫ ω, rexp (J 0 ω) ∂Q - 1)) := by
  have h1 := compoundPoisson_mgf_of_indepFun Λ 1 J h.N_law h.J_indep h.J_ident
    h.N_indep_J (by simpa only [one_mul] using hJ)
  simp only [mgf, one_mul] at h1
  simp_rw [Real.exp_add]
  rw [integral_const_mul, h1]

/-- The exponential of the jump part is integrable: its integral is positive. -/
lemma integrable_exp_jumpPart (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) (κ : ℝ) :
    Integrable (fun ω ↦ rexp (-κ + compoundSum N J ω)) Q :=
  Integrable.of_integral_ne_zero <| by
    rw [h.integral_exp_jumpPart hJ κ]
    exact (Real.exp_pos _).ne'

/-- At the compensator `κ = Λ(𝔼[e^J] − 1)` the jump part has `𝔼[e^{−κ + ∑_{i<N} Jᵢ}] = 1`. -/
lemma integral_exp_compensatedJumpPart (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) :
    ∫ ω, rexp (-(Λ * (∫ x, rexp (J 0 x) ∂Q - 1)) + compoundSum N J ω) ∂Q = 1 := by
  rw [h.integral_exp_jumpPart hJ, neg_add_cancel, Real.exp_zero]

/-- The terminal price of the jump-diffusion is integrable when the jump size has an exponential
moment (`integrable_jumpDiffusion_terminal`). -/
lemma integrable_terminal (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) (S_0 r σ T κ : ℝ) :
    Integrable (fun ω ↦ jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω)) Q := by
  simp_rw [jumpDiffusionTerminal_eq]
  exact integrable_jumpDiffusion_terminal h.Z_law (h.indepFun_jumpPart κ)
    (h.integrable_exp_jumpPart hJ κ)

/-- **The mixing formula for the jump-diffusion.** The discounted expected call payoff is the
Black–Scholes price averaged over the jump part `−κ + ∑_{i<N} Jᵢ`. -/
theorem call_eq_integral_bsCallFormula (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (κ : ℝ) :
    ∫ ω, rexp (-r * T)
        * max (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q
      = ∫ ω, bsCallFormula K r σ (S_0 * rexp (-κ + compoundSum N J ω)) T ∂Q := by
  simp_rw [jumpDiffusionTerminal_eq]
  exact jumpDiffusion_call_eq_integral_bsCallFormula h.Z_law (h.aemeasurable_jumpPart κ)
    (h.indepFun_jumpPart κ) (h.integrable_exp_jumpPart hJ κ) hS_0 hK hσ hT

/-- **The discounted terminal price** has mean `S₀·e^{−κ + Λ(𝔼[e^J] − 1)}`: `S₀` times the
exponential moment of the jump part (`jumpDiffusion_discounted_terminal`,
`integral_exp_jumpPart`). -/
theorem discounted_terminal (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) (S_0 r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) (κ : ℝ) :
    ∫ ω, rexp (-r * T) * jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) ∂Q
      = S_0 * rexp (-κ + Λ * (∫ ω, rexp (J 0 ω) ∂Q - 1)) := by
  simp_rw [jumpDiffusionTerminal_eq, ← compoundSum_apply]
  rw [jumpDiffusion_discounted_terminal h.Z_law (h.aemeasurable_jumpPart κ)
    (h.indepFun_jumpPart κ) hT, h.integral_exp_jumpPart hJ κ]

/-- **The compensator.** The discounted terminal price has mean `S₀` exactly when the drift
correction is `κ = Λ(𝔼[e^J] − 1)`, the expected number of jumps times the mean relative jump
`𝔼[e^J − 1]`. -/
theorem discounted_terminal_eq_iff (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 : ℝ} (hS_0 : S_0 ≠ 0) (r σ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (κ : ℝ) :
    ∫ ω, rexp (-r * T) * jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) ∂Q = S_0
      ↔ κ = Λ * (∫ ω, rexp (J 0 ω) ∂Q - 1) := by
  rw [h.discounted_terminal hJ S_0 r σ hT κ, mul_eq_left₀ hS_0, Real.exp_eq_one_iff,
    neg_add_eq_zero]

/-- **Jump risk is never free, for any jump law.** With the compensator
`κ = Λ(𝔼[e^J] − 1)`, the jump-diffusion call is worth at least the Black–Scholes call at the
diffusion volatility (`bsCallFormula_le_jumpDiffusion_call`). -/
theorem bsCallFormula_le_call (h : JumpDiffusionHyp Q Λ Z N J) (hJ : Integrable (fun ω ↦ rexp (J 0
  ω)) Q)
    {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    bsCallFormula K r σ S_0 T ≤ ∫ ω, rexp (-r * T) * max (jumpDiffusionTerminal S_0 r σ T
        (Λ * (∫ x, rexp (J 0 x) ∂Q - 1)) (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q := by
  simp_rw [jumpDiffusionTerminal_eq]
  exact bsCallFormula_le_jumpDiffusion_call h.Z_law (h.aemeasurable_jumpPart _) (h.indepFun_jumpPart
    _)
    (h.integrable_exp_jumpPart hJ _) (h.integral_exp_compensatedJumpPart hJ) hS_0 hK hσ hT

/-- **The Poisson mixture for a payoff priced by Black–Scholes.** With `f` and `g` as in
`jumpDiffusion_eq_integral_of_bs`, the discounted expected payoff of the jump-diffusion is the
Poisson mixture, over the jump count `n`, of the Black–Scholes price averaged over the jump sizes:
`𝔼[e^{−rT} f(S_T)] = ∫ n, 𝔼[g(S₀e^{−κ + ∑_{i<n} Jᵢ})] ∂Poisson(Λ)`. This is the mixing formula
with the count integrated out: the count is independent of the jump sizes, and the averaged price
is integrable against the product of their laws (`jumpDiffusion_integrable_of_bs`). The call
(`call_poisson_mixture`) and the put (`put_poisson_mixture`) are its two instances. -/
theorem poisson_mixture_of_bs (h : JumpDiffusionHyp Q Λ Z N J) {S_0 r σ T : ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hS_0 : 0 < S_0) (κ : ℝ)
    (hint : Integrable (fun ω ↦ rexp (-r * T)
      * f (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω))) Q)
    (hprice : ∀ S, 0 < S → ∫ ω, rexp (-r * T) * f (bsTerminal S r σ T (Z ω)) ∂Q = g S) :
    ∫ ω, rexp (-r * T) * f (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω)) ∂Q
      = ∫ n, ∫ ω, g (S_0 * rexp (-κ + ∑ i ∈ Finset.range n, J i ω)) ∂Q
          ∂(poissonMeasure Λ) := by
  have := h.J_indep.isProbabilityMeasure
  have hJm := h.aemeasurable_jumps
  have hgm : Measurable fun p : ℕ × (ℕ → ℝ) ↦
      g (S_0 * rexp (-κ + ∑ i ∈ Finset.range p.1, p.2 i)) :=
    hg.comp ((measurable_neg_add_sum_range κ).exp.const_mul S_0)
  simp_rw [jumpDiffusionTerminal_eq] at hint ⊢
  have hgint := jumpDiffusion_integrable_of_bs h.Z_law (h.aemeasurable_jumpPart κ)
    (h.indepFun_jumpPart κ) hf hg hS_0 hint hprice
  calc _ = ∫ ω, g (S_0 * rexp (-κ + compoundSum N J ω)) ∂Q :=
        jumpDiffusion_eq_integral_of_bs h.Z_law (h.aemeasurable_jumpPart κ)
          (h.indepFun_jumpPart κ) hf hg hS_0 hint hprice
    _ = _ := by
      rw [← h.N_law.map_eq]
      exact integral_comp_prodMk_of_indepFun h.N_indep_J h.N_law.aemeasurable hJm <|
        (integrable_comp_prodMk_iff_of_indepFun h.N_indep_J h.N_law.aemeasurable hJm
          hgm.aestronglyMeasurable).mp hgint

/-- **Merton's formula for a general jump law** (Merton 1976). The discounted expected call payoff
of the jump-diffusion is the Poisson mixture, over the jump count `n`, of the Black–Scholes price
averaged over the jump sizes:
`𝔼[e^{−rT}(S_T − K)⁺] = ∫ n, 𝔼[C_BS(S₀e^{−κ + ∑_{i<n} Jᵢ})] ∂Poisson(Λ)`. The instance of
`poisson_mixture_of_bs` with the call. -/
theorem call_poisson_mixture (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (κ : ℝ) :
    ∫ ω, rexp (-r * T)
        * max (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q
      = ∫ n, ∫ ω, bsCallFormula K r σ (S_0 * rexp (-κ + ∑ i ∈ Finset.range n, J i ω)) T ∂Q
          ∂(poissonMeasure Λ) := by
  have := h.Z_law.isProbabilityMeasure
  refine h.poisson_mixture_of_bs (f := fun s ↦ max (s - K) 0) (g := fun S ↦ bsCallFormula K r σ S T)
    (by fun_prop) (measurable_bsCallFormula_spot K r σ T) hS_0 κ ?_
    fun _ hS ↦ integral_bsCall_payoff_eq_bsCallFormula ⟨⟨hS, hσ, hT, h.Z_law⟩, hK⟩
  simp_rw [jumpDiffusionTerminal_eq]
  exact integrable_jumpDiffusion_call_payoff h.Z_law (h.indepFun_jumpPart κ)
    (h.integrable_exp_jumpPart hJ κ)

/-- **The mixing formula for the jump-diffusion put.** The discounted expected put payoff is the
Black–Scholes put price averaged over the jump part `−κ + ∑_{i<N} Jᵢ`. -/
theorem put_eq_integral_bsPutFormula (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (κ : ℝ) :
    ∫ ω, rexp (-r * T)
        * max (K - jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω)) 0 ∂Q
      = ∫ ω, bsPutFormula K r σ (S_0 * rexp (-κ + compoundSum N J ω)) T ∂Q := by
  simp_rw [jumpDiffusionTerminal_eq]
  exact jumpDiffusion_put_eq_integral_bsPutFormula h.Z_law (h.aemeasurable_jumpPart κ)
    (h.indepFun_jumpPart κ) (h.integrable_exp_jumpPart hJ κ) hS_0 hK hσ hT

/-- **Merton's formula for a general jump law, for the put.** The discounted expected put payoff is
the Poisson mixture, over the jump count `n`, of the Black–Scholes put price averaged over the jump
sizes: `𝔼[e^{−rT}(K − S_T)⁺] = ∫ n, 𝔼[P_BS(S₀e^{−κ + ∑_{i<n} Jᵢ})] ∂Poisson(Λ)`. The instance of
`poisson_mixture_of_bs` with the put, priced by `bs_put_formula`, not through put–call
parity. -/
theorem put_poisson_mixture (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (κ : ℝ) :
    ∫ ω, rexp (-r * T)
        * max (K - jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω)) 0 ∂Q
      = ∫ n, ∫ ω, bsPutFormula K r σ (S_0 * rexp (-κ + ∑ i ∈ Finset.range n, J i ω)) T ∂Q
          ∂(poissonMeasure Λ) := by
  have := h.Z_law.isProbabilityMeasure
  refine h.poisson_mixture_of_bs (f := fun s ↦ max (K - s) 0) (g := fun S ↦ bsPutFormula K r σ S T)
    (by fun_prop) (measurable_bsPutFormula_spot K r σ T) hS_0 κ ?_
    fun _ hS ↦ integral_bsPut_payoff_eq_bsPutFormula ⟨⟨hS, hσ, hT, h.Z_law⟩, hK⟩
  simp_rw [jumpDiffusionTerminal_eq]
  exact integrable_jumpDiffusion_put_payoff h.Z_law (h.indepFun_jumpPart κ)
    (h.integrable_exp_jumpPart hJ κ)

/-- The two call-price mixtures over the compound jump and the Poisson count.
Each conditional vanilla option uses the canonical Black–Scholes value. -/
theorem call_price_mixtures (h : JumpDiffusionHyp Q Λ Z N J)
    (hJ : Integrable (fun ω ↦ rexp (J 0 ω)) Q) {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (κ : ℝ) :
    (∫ ω, rexp (-r * T)
        * max (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q
      = ∫ ω, bsCallPrice K r σ (S_0 * rexp (-κ + compoundSum N J ω)) T ∂Q) ∧
    (∫ ω, rexp (-r * T)
        * max (jumpDiffusionTerminal S_0 r σ T κ (Z ω) (N ω) (fun i ↦ J i ω) - K) 0 ∂Q
      = ∫ n, ∫ ω, bsCallPrice K r σ (S_0 * rexp (-κ + ∑ i ∈ Finset.range n, J i ω)) T ∂Q
          ∂(poissonMeasure Λ)) := by
  have he (y : ℝ) : bsCallPrice K r σ (S_0 * rexp y) T = bsCallFormula K r σ (S_0 * rexp y) T :=
    bsCallPrice_eq_formula (mul_pos hS_0 (Real.exp_pos _)) hK hσ hT
  constructor
  · simpa only [he] using h.call_eq_integral_bsCallFormula hJ hS_0 hK hσ hT κ
  · simpa only [he] using h.call_poisson_mixture hJ hS_0 hK hσ hT κ

end JumpDiffusionHyp

end MathFinLib
