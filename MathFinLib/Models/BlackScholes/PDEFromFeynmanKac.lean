/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

-- `import Mathlib` comes transitively through `Models.BlackScholes.PDE` /
-- `Probability.Gaussian.FeynmanKacHeatEquation`.
public import MathFinLib.Probability.Gaussian.FeynmanKacHeatEquation
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Models.BlackScholes.Price

/-!
# The Black–Scholes PDE, derived from Feynman–Kac

`Models/BlackScholes/PDE.lean` proves `bs_pde_holds` *backward*: it has the closed form
`bsCallFormula` and checks, by differentiating it, that it satisfies
`∂_t V + ½σ²S²∂_SS V + rS∂_S V − rV = 0`. `Models/BlackScholes/PDEFromIto.lean` records
the *algebraic* shape of the no-arbitrage relation but is explicit that the
continuous-time martingale step is deferred — its `… = 0` is a `ring` identity,
not a derivation.

This file closes that gap from the **probabilistic** side. The Black–Scholes
value is a Gaussian convolution of the payoff — a Feynman–Kac representation —
and it satisfies the PDE *because* the heat kernel does. The deep machinery of
`Probability/Gaussian/FeynmanKacHeatEquation.lean` — previously an orphan, consumed by no
pricing result — is now load-bearing for pricing.

## The program (four steps)

1. **Kernel-side heat equation** *(in `Probability/Gaussian/FeynmanKacHeatEquation.lean`)*:
   for `g` locally integrable with sub-Gaussian growth and `τ > 0`,
   `u(τ, x) := feynmanU g τ x` is smooth and `∂_τ u = ½ ∂_xx u`. The derivatives
   fall on the smooth, fast-decaying *kernel* (`∂_τ K = ½ ∂_yy K`, already
   proved), so `g` needs no regularity — the call payoff's kink and exponential
   growth are irrelevant.
2. **Feynman–Kac representation of the price** *(`bsCallFormula_eq_feynmanU`, below)*:
   `bsCallFormula K r σ S τ = feynmanU (fun ξ ↦ e^{−rτ}·(e^ξ − K)⁺) (σ²τ) (log S + (r − σ²/2)τ)`.
   This is the milestone that wires `feynmanU` into the pricing layer.
3. **Log-price + discount change of variables** `S = eˣ`, `t = T − τ`: transport
   step 1's heat equation through the substitution onto the Black–Scholes
   operator.
4. **`bsCallFormula` solves the BS PDE, via Feynman–Kac**: assemble 1–3 — an independent,
   conceptually grounded derivation of `bs_pde_holds`.

Step 1 is proved in `Probability/Gaussian/FeynmanKacHeatEquation`. This file establishes steps 2–4.
Step 2 is
`bsCallFormula_eq_feynmanU` with the discounted-heat-flow bridge
`bsCallFormula_eq_discount_feynmanU` (the result that
makes `feynmanU` load-bearing for pricing). Step 3 is the three Greeks via Feynman–Kac, each in
derivatives of the heat flow: `hasDerivAt_bsCallFormula_S_fk` (Delta — the first space derivative
carried
through `log S`), `hasDerivAt_bsCallFormula_tau_fk` (Theta — the product rule on the discount
`e^{−rτ'}`
times the discounted heat flow, with *both* kernel arguments `σ²τ'` and `log S + (r−σ²/2)τ'`
moving with `τ'`), and `hasDerivAt_bsCallFormula_SS_fk` (Gamma). The Theta consumes
`hasDerivAt_feynmanU_comp_deriv` and through it `hasDerivAt_feynmanU_comp` and the heat kernel's
joint Fréchet differentiability `hasFDerivAt_heatKernel`; the curve domination bounds the two
kernel-derivative terms separately (`curve_sq_ratio_le` / `curve_abs_ratio_le` +
`heatKernel_loc_le`), avoiding the single-mega-constant blow-up that defeated the brute force.

Step 4 is the capstone `bsCallFormula_satisfies_bs_pde_via_feynmanKac`: the PDE assembly
`−V_τ + ½σ²S²V_SS + rSV_S − rV = e^{−rτ}σ²(½U_xx − U_t) = 0` via
`deriv_feynmanU_t_eq_half_deriv_deriv` (the heat equation on `deriv` values) and the operator
cancellation `−(r−σ²/2) − ½σ² + r = 0`, on top of the in-place Greeks above. Those three
derivatives are derivatives of the heat flow; the theorem also identifies them with the
closed-form Greeks of `Models/BlackScholes/PDE.lean` (`hasDerivAt_bsCallFormula_tau`,
`hasDerivAt_bsCallFormula_S`,
`hasDerivAt_deriv_bsCallFormula_S`),
by uniqueness of the derivative. The benchmark `sc-bs-pde-feynman-kac` re-exports it.

## Main results

* `bsCallFormula_eq_feynmanU`: for `S, K, σ, τ > 0`, the Black–Scholes call value is the Feynman–Kac
heat flow
  `feynmanU` of the payoff `e^{−rτ}(e^ξ − K)⁺` at time `σ²τ` and point
  `log S + (r − σ²/2)τ`.
* `bsCallFormula_eq_discount_feynmanU`: the same value written as `e^{−rτ}` times the heat flow of
  `(e^ξ − K)⁺`.
* `bsCallFormula_satisfies_bs_pde_via_feynmanKac`: the derivatives `V_τ`, `V_S`, `V_SS` of the call
value
  exist and satisfy `−V_τ + ½σ²S²·V_SS + rS·V_S − rV = 0`, derived through the heat equation.

## Tags

Feynman–Kac, Black–Scholes PDE, probabilistic representation, heat equation, diffusion generator,
MSC 91G20, MSC 60H30, MSC 35K10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace MathFinLib

open FeynmanKacHeatEquation

/-- **Step 2 — Feynman–Kac representation of the Black–Scholes call value.** -/
theorem bsCallFormula_eq_feynmanU {K r σ S τ : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    bsCallFormula K r σ S τ =
      FeynmanKacHeatEquation.feynmanU
        (fun ξ ↦ Real.exp (-(r * τ)) * max (Real.exp ξ - K) 0)
        (σ ^ 2 * τ)
        (Real.log S + (r - σ ^ 2 / 2) * τ) := by
  have hvar : (0:ℝ) < σ ^ 2 * τ := by positivity
  set g : ℝ → ℝ := fun ξ ↦ Real.exp (-(r * τ)) * max (Real.exp ξ - K) 0 with hg
  have hg_cont : Continuous g := by
    rw [hg]
    exact continuous_const.mul
      ((Real.continuous_exp.sub continuous_const).max continuous_const)
  have hmap : Measure.map (fun ω ↦ σ * Real.sqrt τ * ω) (gaussianReal 0 1)
      = gaussianReal 0 (σ ^ 2 * τ).toNNReal := by
    rw [gaussianReal_map_const_mul (σ * Real.sqrt τ), mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_mk, Real.coe_toNNReal _ hvar.le, mul_pow, Real.sq_sqrt hτ.le]
  rw [FeynmanKacHeatEquation.feynmanU_eq_integral_of_map
        (B := fun _ ω ↦ σ * Real.sqrt τ * ω) (μ := gaussianReal 0 1)
        (measurable_const.mul measurable_id).aemeasurable hmap hg_cont hvar
        (Real.log S + (r - σ ^ 2 / 2) * τ)]
  have hpoint : ∀ ω : ℝ,
      g (Real.log S + (r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * ω)
        = Real.exp (-r * τ) * max (bsTerminal S r σ τ ω - K) 0 := by
    intro ω
    have hexp : Real.exp (Real.log S + (r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * ω)
        = bsTerminal S r σ τ ω := by
      simp only [bsTerminal]
      rw [show Real.log S + (r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * ω
            = Real.log S + ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * ω) from by ring,
          Real.exp_add, Real.exp_log hS]
    simp only [hg, hexp, neg_mul]
  simp_rw [hpoint]
  have hcf := bs_call_formula (Q := gaussianReal 0 1) (Z := (id : ℝ → ℝ))
    (S_0 := S) (K := K) (r := r) (σ := σ) (T := τ) ⟨⟨hS, hσ, hτ, HasLaw.id⟩, hK⟩
  simp only [id_eq] at hcf
  rw [hcf, bsCallFormula, neg_mul]

/-- For `0 < K`, `|max (exp z - K) 0| ≤ exp z`. -/
lemma abs_max_exp_sub_zero_le_exp {K : ℝ} (hK : 0 < K) (z : ℝ) :
    |max (Real.exp z - K) 0| ≤ Real.exp z := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (Real.exp_nonneg z)

/-- **Step 3 (bridge) — the Black–Scholes value is a discounted heat flow.** -/
theorem bsCallFormula_eq_discount_feynmanU {K r σ S τ : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    bsCallFormula K r σ S τ = Real.exp (-(r * τ))
      * feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) (σ ^ 2 * τ)
          (Real.log S + (r - σ ^ 2 / 2) * τ) := by
  rw [bsCallFormula_eq_feynmanU hS hK hσ hτ]
  simp only [feynmanU]
  rw [← integral_const_mul]
  congr 1
  ext z
  ring

/-- **Step 3 (Delta) — the `S`-derivative of `bsCallFormula`, via Feynman–Kac.** The call value is
the
discounted heat flow at `log S + (r − σ²/2)τ` (`bsCallFormula_eq_discount_feynmanU`), so its delta
is the
discount times the first space derivative of the flow, carried through `log S`:
`e^{−rτ}·U_x·S⁻¹`. -/
private lemma hasDerivAt_bsCallFormula_S_fk {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    HasDerivAt (fun S' ↦ bsCallFormula K r σ S' τ)
      (Real.exp (-(r * τ))
        * (deriv (feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) (σ ^ 2 * τ))
            (Real.log S + (r - σ ^ 2 / 2) * τ) * S⁻¹)) S := by
  have ht₀ : (0 : ℝ) < σ ^ 2 * τ := by positivity
  have hchain :=
    (hasDerivAt_feynmanU_x ht₀
        (by fun_prop : Continuous (fun ξ : ℝ ↦ max (Real.exp ξ - K) 0))
        (abs_max_exp_sub_zero_le_exp hK)
        (Real.log S + (r - σ ^ 2 / 2) * τ)).differentiableAt.hasDerivAt.comp S
      ((Real.hasDerivAt_log hS.ne').add_const ((r - σ ^ 2 / 2) * τ))
  refine (hchain.const_mul (Real.exp (-(r * τ)))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hS] with S' hS'
  exact bsCallFormula_eq_discount_feynmanU hS' hK hσ hτ

/-- **Step 3 (Theta) — the `τ`-derivative of `bsCallFormula`, via Feynman–Kac.** The price's
time-decay,
derived from the heat flow's chain rule along a line (`hasDerivAt_feynmanU_comp_deriv`): product
rule on the discount `e^{−rτ'}` and the discounted heat flow, both of whose kernel arguments
`σ²τ'` and `log S + (r−σ²/2)τ'` move with `τ'`, with the bridge `bsCallFormula_eq_discount_feynmanU`
for the
`τ' > 0` domain. The flow's time and space derivatives enter with weights `σ²` and `r − σ²/2`.
This is the consumer that makes the heat kernel's *joint* differentiability
`hasFDerivAt_heatKernel` load-bearing for the Black–Scholes time-derivative. -/
private lemma hasDerivAt_bsCallFormula_tau_fk {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S : ℝ} (hS : 0 < S) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ' ↦ bsCallFormula K r σ S τ')
      (-r * Real.exp (-(r * τ))
          * feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) (σ ^ 2 * τ)
              (Real.log S + (r - σ ^ 2 / 2) * τ)
        + Real.exp (-(r * τ))
          * (σ ^ 2 * deriv (fun u ↦ feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) u
                  (Real.log S + (r - σ ^ 2 / 2) * τ)) (σ ^ 2 * τ)
            + (r - σ ^ 2 / 2) * deriv (feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) (σ ^ 2 * τ))
                (Real.log S + (r - σ ^ 2 / 2) * τ))) τ := by
  have hσ2 : (0 : ℝ) < σ ^ 2 := by positivity
  have hexp : HasDerivAt (fun τ' ↦ Real.exp (-(r * τ'))) (-r * Real.exp (-(r * τ))) τ := by
    have h1 : HasDerivAt (fun τ' : ℝ ↦ -(r * τ')) (-r) τ := by
      have h := (hasDerivAt_id τ).const_mul (-r)
      simp only [neg_mul, mul_one] at h
      exact h
    have h2 := h1.exp
    convert h2 using 1
    ring
  have hfk := hasDerivAt_feynmanU_comp_deriv (h := fun ξ ↦ max (Real.exp ξ - K) 0)
    (by fun_prop : Continuous (fun ξ : ℝ ↦ max (Real.exp ξ - K) 0))
    (abs_max_exp_sub_zero_le_exp hK) (α := σ ^ 2)
    (β := r - σ ^ 2 / 2)
    (x₀ := Real.log S) hσ2 hτ
  refine (hexp.mul hfk).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hτ] with τ' hτ'
  exact bsCallFormula_eq_discount_feynmanU hS hK hσ hτ'

/-- **Step 3 (Gamma) — the second `S`-derivative of `bsCallFormula`, via Feynman–Kac.**
Differentiating the
Delta `e^{−rτ}·U_x·S⁻¹` (from `hasDerivAt_bsCallFormula_S_fk`) in `S`: the first space derivative
`U_x`
moves through `log S` (chain rule on the differentiable `deriv (feynmanU _ _)`, giving
`U_xx·S⁻¹`) and the `S⁻¹` factor contributes `−U_x·S⁻²`, so `∂_SS V = e^{−rτ}·(U_xx − U_x)/S²`. -/
private lemma hasDerivAt_bsCallFormula_SS_fk {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {S : ℝ} (hS : 0 < S) :
    HasDerivAt (fun S' ↦ Real.exp (-(r * τ))
        * (deriv (feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) (σ ^ 2 * τ))
            (Real.log S' + (r - σ ^ 2 / 2) * τ) * S'⁻¹))
      (Real.exp (-(r * τ))
        * ((deriv (deriv (feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) (σ ^ 2 * τ)))
              (Real.log S + (r - σ ^ 2 / 2) * τ)
            - deriv (feynmanU (fun ξ ↦ max (Real.exp ξ - K) 0) (σ ^ 2 * τ))
              (Real.log S + (r - σ ^ 2 / 2) * τ)) / S ^ 2)) S := by
  have ht₀ : (0 : ℝ) < σ ^ 2 * τ := by positivity
  have hg := (differentiableAt_deriv_feynmanU ht₀
      (by fun_prop : Continuous (fun ξ : ℝ ↦ max (Real.exp ξ - K) 0))
      (abs_max_exp_sub_zero_le_exp hK)
      (Real.log S + (r - σ ^ 2 / 2) * τ)).hasDerivAt.comp S
    ((Real.hasDerivAt_log hS.ne').add_const ((r - σ ^ 2 / 2) * τ))
  refine ((hg.mul (hasDerivAt_inv hS.ne')).const_mul (Real.exp (-(r * τ)))).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **Step 4 — the Black–Scholes PDE, derived from Feynman–Kac.** The call value's actual
derivatives satisfy `−∂_τ V + ½σ²S²·∂_SS V + rS·∂_S V − rV = 0`. The three derivatives are the
Feynman–Kac Greeks (`hasDerivAt_bsCallFormula_{S,SS,tau}_fk`), each written through the derivatives
of the
heat flow `U = feynmanU (ξ ↦ (e^ξ − K)⁺)`; the operator vanishes *because the heat flow solves
the heat equation*: the `U_x` drift terms cancel algebraically and `∂_t U = ½ ∂_xx U` is
`deriv_feynmanU_t_eq_half_deriv_deriv`. This is the independent, probabilistically-grounded
re-derivation of `bs_pde_holds` — closing the two-tower gap by making `feynmanU` load-bearing for
the PDE. (The hard differentiability work — uniform domination, differentiation under the integral
— already lives in `hasDerivAt_feynmanU_comp` and the heat equation; the operator vanishing is
then exact algebra.) The three derivatives, being derivatives of `bsCallFormula`, are the
closed-form
theta, delta and gamma of `PDE.lean`; the last three conjuncts say so (`HasDerivAt.unique`), so the
Feynman–Kac Greeks and the closed-form ones are the same numbers. -/
theorem bsCallFormula_satisfies_bs_pde_via_feynmanKac {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    ∃ Vτ VS VSS : ℝ,
      HasDerivAt (fun τ' ↦ bsCallFormula K r σ S τ') Vτ τ ∧
      HasDerivAt (fun S' ↦ bsCallFormula K r σ S' τ) VS S ∧
      HasDerivAt (fun S' ↦ deriv (fun S'' ↦ bsCallFormula K r σ S'' τ) S') VSS S ∧
      -Vτ + (1 / 2) * σ ^ 2 * S ^ 2 * VSS + r * S * VS - r * bsCallFormula K r σ S τ = 0 ∧
      Vτ = σ * S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) / (2 * Real.sqrt τ)
        + r * K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ) ∧
      VS = Phi (bsd1 S K r σ τ) ∧
      VSS = gaussianPDFReal 0 1 (bsd1 S K r σ τ) / (S * σ * Real.sqrt τ) := by
  have hVτ := hasDerivAt_bsCallFormula_tau_fk (r := r) hK hσ hS hτ
  have hVS := hasDerivAt_bsCallFormula_S_fk (r := r) hK hσ hτ hS
  have hVSS := hasDerivAt_deriv_of_eventually
    ((eventually_gt_nhds hS).mono fun _ hS' ↦ hasDerivAt_bsCallFormula_S_fk (r := r) hK hσ hτ hS')
    (hasDerivAt_bsCallFormula_SS_fk (r := r) hK hσ hτ hS)
  refine ⟨_, _, _, hVτ, hVS, hVSS, ?_, hVτ.unique (hasDerivAt_bsCallFormula_tau hK hσ hS hτ),
    hVS.unique (hasDerivAt_bsCallFormula_S hK hσ hS hτ),
    hVSS.unique (hasDerivAt_deriv_bsCallFormula_S hK hσ hS hτ)⟩
  have ht₀ : (0 : ℝ) < σ ^ 2 * τ := by positivity
  have hSne : S ≠ 0 := hS.ne'
  rw [bsCallFormula_eq_discount_feynmanU hS hK hσ hτ,
    deriv_feynmanU_t_eq_half_deriv_deriv ht₀
      (by fun_prop : Continuous (fun ξ : ℝ ↦ max (Real.exp ξ - K) 0))
      (abs_max_exp_sub_zero_le_exp hK) (Real.log S + (r - σ ^ 2 / 2) * τ)]
  field_simp
  ring

/-- The Feynman–Kac derivation gives the Black–Scholes PDE and its theta, delta and gamma
for the canonical European call price on the positive-parameter domain. -/
theorem bsCallPrice_satisfies_bs_pde_via_feynmanKac {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S τ : ℝ} (hS : 0 < S) (hτ : 0 < τ) :
    ∃ Vτ VS VSS : ℝ,
      HasDerivAt (fun τ' ↦ bsCallPrice K r σ S τ') Vτ τ ∧
      HasDerivAt (fun S' ↦ bsCallPrice K r σ S' τ) VS S ∧
      HasDerivAt (fun S' ↦ deriv (fun S'' ↦ bsCallPrice K r σ S'' τ) S') VSS S ∧
      -Vτ + (1 / 2) * σ ^ 2 * S ^ 2 * VSS + r * S * VS - r * bsCallPrice K r σ S τ = 0 ∧
      Vτ = σ * S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) / (2 * Real.sqrt τ)
        + r * K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ) ∧
      VS = Phi (bsd1 S K r σ τ) ∧
      VSS = gaussianPDFReal 0 1 (bsd1 S K r σ τ) / (S * σ * Real.sqrt τ) := by
  obtain ⟨Vτ, VS, VSS, ht, hs, hss, hpde, htheta, hdelta, hgamma⟩ :=
    bsCallFormula_satisfies_bs_pde_via_feynmanKac (r := r) hK hσ hS hτ
  have heq : (fun s ↦ bsCallPrice K r σ s τ) =ᶠ[𝓝 S] fun s ↦ bsCallFormula K r σ s τ :=
    (eventually_gt_nhds hS).mono fun _ hs' ↦ bsCallPrice_eq_formula hs' hK hσ hτ
  exact ⟨Vτ, VS, VSS,
    ht.congr_of_eventuallyEq ((eventually_gt_nhds hτ).mono fun _ ht' ↦
      bsCallPrice_eq_formula hS hK hσ ht'),
    hs.congr_of_eventuallyEq heq, hss.congr_of_eventuallyEq heq.deriv,
    by rwa [bsCallPrice_eq_formula hS hK hσ hτ], htheta, hdelta, hgamma⟩

end MathFinLib
