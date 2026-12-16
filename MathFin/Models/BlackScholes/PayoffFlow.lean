/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFin.Models.BlackScholes.StrikeConvexity
public import MathFin.Models.BlackScholes.Put
public import MathFin.Probability.Laws.ConvexOrder
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Monotonicity and convexity of the Black–Scholes price from the payoff

The Black–Scholes price of a European claim is the discounted expectation of its payoff
composed with the terminal flow `S ↦ bsTerminal S r σ τ z = S · e^{(r − σ²/2)τ + σ√τ z}`,
integrated against the standard normal law. The flow is increasing and linear in the spot, so
the price inherits the shape of the payoff, with no formula for the price in sight:

* a monotone payoff gives a price monotone in the spot (`monotone_integral_bsTerminal`), an
  antitone payoff an antitone price (`antitone_integral_bsTerminal`);
* a convex payoff gives a price convex in the spot (`convexOn_integral_bsTerminal`).

The transfer lemma `priceShape_of_payoffShape` carries all of these at once: a property of the
payoff that the terminal flow, the integration and the discount each preserve is a property of
the price. The monotone, antitone and convex shapes are its instances, and the call and put
shape theorems below apply it directly.

The call `x ↦ (x − K)⁺` is monotone and convex, the put `x ↦ (K − x)⁺` antitone and convex, and
the price is the integral of the payoff (`bsCallFormula_eq_exp_mul_integral`,
`bsPutFormula_eq_exp_mul_integral`),
so the call is non-decreasing and convex in the spot and the put non-increasing and convex.
In the strike the call payoff is non-increasing (`antitone_call_payoff`), so the call price is
non-increasing in `K` and the put non-decreasing. Convexity in the strike is
`convexOn_bsCallFormula_K` (`StrikeConvexity.lean`). `GreekSigns.lean` reads the signs of delta, the
strike derivatives and (through convexity) gamma off these, as `deriv` of the price.

Rho, which moves the flow *and* the discount, is also read off the payoff:
`hasDerivAt_bsCallFormula_r_pathwise` differentiates the discounted payoff `r ↦ e^{−rτ} (S_T − K)⁺`
under the integral, giving rho as `τ K e^{−rτ}` times the exercise probability `γ{S_T > K}`.
The monotonicity in the rate stays with the formulas (`GreekSigns.lean`).

## Main results

* `priceShape_of_payoffShape`: the transfer lemma — a payoff property preserved by the flow,
  the integration and the discount is a price property.
* `monotone_integral_bsTerminal`, `antitone_integral_bsTerminal`,
  `convexOn_integral_bsTerminal`: a monotone, antitone or convex payoff has a price of the same
  shape in the spot.
* `hasDerivAt_bsCallFormula_r_pathwise`: the call's rho as the pathwise derivative of the payoff
  under the flow, `τ K e^{−rτ} γ{S_T > K}`.
* `bsCallFormula_eq_exp_mul_integral`, `bsPutFormula_eq_exp_mul_integral`: the call and put prices
  as `e^{−rτ}`
  times the integral of the payoff against the standard normal law.
* `monotoneOn_bsCallFormula_S`, `convexOn_bsCallFormula_S`, `antitoneOn_bsCallFormula_K`: the call
price is non-decreasing
  and convex in the spot and non-increasing in the strike.
* `antitoneOn_bsPutFormula_S`, `convexOn_bsPutFormula_S`, `monotoneOn_bsPutFormula_K`: the put price
is non-increasing and
  convex in the spot and non-decreasing in the strike.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], Ch. 11
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]

## Tags

Black–Scholes, price monotonicity, price convexity, convex payoff, terminal flow, Greek signs,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set

variable {f : ℝ → ℝ} {r σ τ : ℝ}

/-! ## The terminal flow and a general payoff -/

/-- The terminal price is non-decreasing in the spot: `S ↦ S · e^{…}` with a positive factor. -/
lemma monotone_bsTerminal_spot (r σ τ z : ℝ) : Monotone fun S ↦ bsTerminal S r σ τ z :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The terminal flow in the spot as an affine map: `S ↦ bsTerminal S r σ τ z`, the scaling of
the spot by the positive factor `e^{(r − σ²/2)τ + σ√τ z}`. -/
private noncomputable def bsTerminalAffine (r σ τ z : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  (Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) •
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap

private lemma bsTerminalAffine_apply (r σ τ z S : ℝ) :
    bsTerminalAffine r σ τ z S = bsTerminal S r σ τ z := by
  simp [bsTerminalAffine, bsTerminal, mul_comm]

/-- The terminal price is affine, hence convex, in the spot: a payoff convex in the terminal
price is convex in the spot, by Mathlib's `ConvexOn.comp_affineMap`. -/
lemma convexOn_comp_bsTerminal (hf : ConvexOn ℝ univ f) (r σ τ z : ℝ) :
    ConvexOn ℝ univ fun S ↦ f (bsTerminal S r σ τ z) := by
  have h := hf.comp_affineMap (bsTerminalAffine r σ τ z)
  rw [Set.preimage_univ] at h
  have heq : (f ∘ ⇑(bsTerminalAffine r σ τ z)) = fun S ↦ f (bsTerminal S r σ τ z) := by
    funext S
    simp only [Function.comp_apply, bsTerminalAffine_apply]
  rw [heq] at h
  exact h

/-- **The transfer lemma — a payoff property is a price property.** Three operations turn a
payoff `g` into its price: composition with the terminal flow (monotone in the spot),
integration against the standard normal law, and scaling by a positive factor, the price's
discount `e^{−rτ}`. A property `P` of maps `ℝ → ℝ` that each operation preserves transfers
from the payoff to the scaled integral. The monotone, antitone and convex shapes of the
theorems below are its instances. -/
theorem priceShape_of_payoffShape {P : (ℝ → ℝ) → Prop} {g : ℝ → ℝ} {r σ τ c : ℝ} (hc : 0 < c)
    (hflow : ∀ ⦃h : ℝ → ℝ⦄, P h → ∀ z, P fun S ↦ h (bsTerminal S r σ τ z))
    (hint : ∀ ⦃h : ℝ → ℝ⦄, (∀ S, Integrable (fun z ↦ h (bsTerminal S r σ τ z))
        (gaussianReal 0 1)) →
      (∀ z, P fun S ↦ h (bsTerminal S r σ τ z)) →
      P fun S ↦ ∫ z, h (bsTerminal S r σ τ z) ∂gaussianReal 0 1)
    (hsmul : ∀ ⦃h : ℝ → ℝ⦄, P h → ∀ c : ℝ, 0 < c → P fun S ↦ c * h S)
    (hg : P g)
    (hintg : ∀ S, Integrable (fun z ↦ g (bsTerminal S r σ τ z)) (gaussianReal 0 1)) :
    P fun S ↦ c * ∫ z, g (bsTerminal S r σ τ z) ∂gaussianReal 0 1 :=
  hsmul (hint hintg fun z ↦ hflow hg z) c hc

/-- **A monotone payoff has a price monotone in the spot**: `S ↦ ∫ f(S_T(S, z)) dγ(z)` is
non-decreasing when `f` is, since the terminal flow is non-decreasing in the spot — the
`Monotone` instance of the transfer lemma `priceShape_of_payoffShape`. -/
theorem monotone_integral_bsTerminal (hf : Monotone f)
    (hint : ∀ S, Integrable (fun z ↦ f (bsTerminal S r σ τ z)) (gaussianReal 0 1)) :
    Monotone fun S ↦ ∫ z, f (bsTerminal S r σ τ z) ∂gaussianReal 0 1 := by
  have h := priceShape_of_payoffShape (P := Monotone) (g := f) (c := 1) one_pos
    (fun _ hg z ↦ hg.comp (monotone_bsTerminal_spot r σ τ z))
    (fun _ hintg hz S₁ S₂ hS ↦ integral_mono (hintg S₁) (hintg S₂) fun z ↦ hz z hS)
    (fun _ hg c hc S₁ S₂ hS ↦ mul_le_mul_of_nonneg_left (hg hS) hc.le) hf hint
  simpa using h

/-- **An antitone payoff has a price antitone in the spot**, the twin of
`monotone_integral_bsTerminal` — the `Antitone` instance of the transfer lemma
`priceShape_of_payoffShape`. -/
theorem antitone_integral_bsTerminal (hf : Antitone f)
    (hint : ∀ S, Integrable (fun z ↦ f (bsTerminal S r σ τ z)) (gaussianReal 0 1)) :
    Antitone fun S ↦ ∫ z, f (bsTerminal S r σ τ z) ∂gaussianReal 0 1 := by
  have h := priceShape_of_payoffShape (P := Antitone) (g := f) (c := 1) one_pos
    (fun _ hg z ↦ Antitone.comp_monotone hg (monotone_bsTerminal_spot r σ τ z))
    (fun _ hintg hz S₁ S₂ hS ↦ integral_mono (hintg S₂) (hintg S₁) fun z ↦ hz z hS)
    (fun _ hg c hc S₁ S₂ hS ↦ mul_le_mul_of_nonneg_left (hg hS) hc.le) hf hint
  simpa using h

/-- **A convex payoff has a price convex in the spot**: integration against the standard normal
law preserves the convexity of `S ↦ f(S_T(S, z))`, which is `f` composed with an affine map
(`convexOn_comp_bsTerminal`, Mathlib's `ConvexOn.comp_affineMap`); this is the `ConvexOn`
instance of the transfer lemma `priceShape_of_payoffShape`. -/
theorem convexOn_integral_bsTerminal (hf : ConvexOn ℝ univ f)
    (hint : ∀ S, Integrable (fun z ↦ f (bsTerminal S r σ τ z)) (gaussianReal 0 1)) :
    ConvexOn ℝ univ fun S ↦ ∫ z, f (bsTerminal S r σ τ z) ∂gaussianReal 0 1 := by
  have h := priceShape_of_payoffShape (P := ConvexOn ℝ univ) (g := f) (c := 1) one_pos
    (fun _ hg z ↦ convexOn_comp_bsTerminal hg r σ τ z)
    (fun _ hintg hz ↦ integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ hz)
      fun S _ ↦ hintg S)
    (fun _ hg c hc ↦ by simpa [smul_eq_mul] using hg.smul hc.le) hf hint
  simpa using h

/-! ## The call and put as integrals of their payoffs -/

/-- The call payoff on the terminal price is integrable against the standard normal law. -/
lemma integrable_call_bsTerminal (K S r σ τ : ℝ) :
    Integrable (fun z ↦ max (bsTerminal S r σ τ z - K) 0) (gaussianReal 0 1) :=
  ((integrable_bsTerminal_gaussianReal S r σ τ).sub' (integrable_const K)).pos_part

/-- The put payoff on the terminal price is integrable against the standard normal law. -/
lemma integrable_put_bsTerminal (K S r σ τ : ℝ) :
    Integrable (fun z ↦ max (K - bsTerminal S r σ τ z) 0) (gaussianReal 0 1) :=
  ((integrable_const K).sub' (integrable_bsTerminal_gaussianReal S r σ τ)).pos_part

/-- **The call price is `e^{−rτ}` times the expected payoff**: `bsCallFormula` is the discounted
integral
of `(S_T − K)⁺` against the standard normal law, `integral_bsCall_payoff_eq_bsCallFormula` with the
discount taken out of the integral. -/
lemma bsCallFormula_eq_exp_mul_integral {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    bsCallFormula K r σ S τ
      = Real.exp (-(r * τ)) * ∫ z, max (bsTerminal S r σ τ z - K) 0 ∂gaussianReal 0 1 := by
  have h := integral_bsCall_payoff_eq_bsCallFormula (Q := gaussianReal 0 1) (Z := id)
    (S_0 := S) (K := K) (r := r) (σ := σ) (T := τ) ⟨⟨hS, hσ, hτ, HasLaw.id⟩, hK⟩
  rw [integral_const_mul] at h
  simpa only [id_eq, neg_mul] using h.symm

/-- **The put price is `e^{−rτ}` times the expected payoff**: `bsPutFormula` is the discounted
integral
of `(K − S_T)⁺` against the standard normal law (`bs_put_formula`). -/
lemma bsPutFormula_eq_exp_mul_integral {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    bsPutFormula K r σ S τ
      = Real.exp (-(r * τ)) * ∫ z, max (K - bsTerminal S r σ τ z) 0 ∂gaussianReal 0 1 := by
  have h := bs_put_formula (Q := gaussianReal 0 1) (Z := id)
    (S_0 := S) (K := K) (r := r) (σ := σ) (T := τ) ⟨⟨hS, hσ, hτ, HasLaw.id⟩, hK⟩
  rw [integral_const_mul] at h
  rw [bsPutFormula]
  simpa only [id_eq, neg_mul] using h.symm

/-! ## The call -/

/-- **The call price is non-decreasing in the spot** on `(0, ∞)`: the call payoff is monotone,
and the transfer lemma `priceShape_of_payoffShape` carries that to the discounted integral.
The sign of delta is `bsCallFormula_delta_nonneg`. -/
theorem monotoneOn_bsCallFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun s ↦ bsCallFormula K r σ s τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simpa only [bsCallFormula_eq_exp_mul_integral (mem_Ioi.1 ha) hK hσ hτ,
    bsCallFormula_eq_exp_mul_integral (mem_Ioi.1 hb) hK hσ hτ] using
    priceShape_of_payoffShape (P := Monotone) (g := fun x ↦ max (x - K) 0)
      (c := Real.exp (-(r * τ))) (Real.exp_pos _)
      (fun _ hg z ↦ hg.comp (monotone_bsTerminal_spot r σ τ z))
      (fun _ hintg hz S₁ S₂ hS ↦ integral_mono (hintg S₁) (hintg S₂) fun z ↦ hz z hS)
      (fun _ hg c hc S₁ S₂ hS ↦ mul_le_mul_of_nonneg_left (hg hS) hc.le)
      (fun _ _ h ↦ max_le_max (sub_le_sub_right h K) le_rfl)
      (fun S ↦ integrable_call_bsTerminal K S r σ τ) hab

/-- **The call price is convex in the spot** on `(0, ∞)`: the call payoff is convex
(`convexOn_call_payoff_spot`), and the transfer lemma `priceShape_of_payoffShape` carries that
to the discounted integral. The strict form, `strictConvexOn_bsCallFormula_S`, is the positivity
of gamma, which the payoff does not see. -/
theorem convexOn_bsCallFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ bsCallFormula K r σ s τ) := by
  have h := priceShape_of_payoffShape (P := ConvexOn ℝ univ) (g := fun x ↦ max (x - K) 0)
    (c := Real.exp (-(r * τ))) (Real.exp_pos _)
    (fun _ hg z ↦ convexOn_comp_bsTerminal hg r σ τ z)
    (fun _ hintg hz ↦ integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ hz)
      fun S _ ↦ hintg S)
    (fun _ hg c hc ↦ by simpa [smul_eq_mul] using hg.smul hc.le)
    (convexOn_call_payoff_spot K) (fun S ↦ integrable_call_bsTerminal K S r σ τ)
  exact (h.subset (subset_univ _) (convex_Ioi 0)).congr fun s hs ↦
    (bsCallFormula_eq_exp_mul_integral (mem_Ioi.1 hs) hK hσ hτ).symm

/-- **The call price is non-increasing in the strike** on `(0, ∞)`: the call payoff is
non-increasing in the strike (`antitone_call_payoff`). The sign of the strike derivative is
`bsCallFormula_partial_K_nonpos`. -/
theorem antitoneOn_bsCallFormula_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun k ↦ bsCallFormula k r σ S τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simp only [bsCallFormula_eq_exp_mul_integral hS (mem_Ioi.1 ha) hσ hτ,
    bsCallFormula_eq_exp_mul_integral hS (mem_Ioi.1 hb) hσ hτ]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_call_bsTerminal b S r σ τ) (integrable_call_bsTerminal a S r σ τ)
      fun z ↦ antitone_call_payoff _ hab) (Real.exp_pos _).le

/-! ## The put -/

/-- **The put price is non-increasing in the spot** on `(0, ∞)`: the put payoff is antitone,
and the transfer lemma `priceShape_of_payoffShape` carries that to the discounted integral.
The sign of put delta is `bsPutFormula_delta_nonpos`. -/
theorem antitoneOn_bsPutFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun s ↦ bsPutFormula K r σ s τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simpa only [bsPutFormula_eq_exp_mul_integral (mem_Ioi.1 ha) hK hσ hτ,
    bsPutFormula_eq_exp_mul_integral (mem_Ioi.1 hb) hK hσ hτ] using
    priceShape_of_payoffShape (P := Antitone) (g := fun x ↦ max (K - x) 0)
      (c := Real.exp (-(r * τ))) (Real.exp_pos _)
      (fun _ hg z ↦ Antitone.comp_monotone hg (monotone_bsTerminal_spot r σ τ z))
      (fun _ hintg hz S₁ S₂ hS ↦ integral_mono (hintg S₂) (hintg S₁) fun z ↦ hz z hS)
      (fun _ hg c hc S₁ S₂ hS ↦ mul_le_mul_of_nonneg_left (hg hS) hc.le)
      (fun _ _ h ↦ max_le_max (sub_le_sub_left h K) le_rfl)
      (fun S ↦ integrable_put_bsTerminal K S r σ τ) hab

/-- **The put price is convex in the spot** on `(0, ∞)`: the put payoff is convex
(`convexOn_call_payoff`, read in the spot), and the transfer lemma
`priceShape_of_payoffShape` carries that to the discounted integral. -/
theorem convexOn_bsPutFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ bsPutFormula K r σ s τ) := by
  have h := priceShape_of_payoffShape (P := ConvexOn ℝ univ) (g := fun x ↦ max (K - x) 0)
    (c := Real.exp (-(r * τ))) (Real.exp_pos _)
    (fun _ hg z ↦ convexOn_comp_bsTerminal hg r σ τ z)
    (fun _ hintg hz ↦ integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ hz)
      fun S _ ↦ hintg S)
    (fun _ hg c hc ↦ by simpa [smul_eq_mul] using hg.smul hc.le)
    (convexOn_call_payoff K) (fun S ↦ integrable_put_bsTerminal K S r σ τ)
  exact (h.subset (subset_univ _) (convex_Ioi 0)).congr fun s hs ↦
    (bsPutFormula_eq_exp_mul_integral (mem_Ioi.1 hs) hK hσ hτ).symm

/-- **The put price is non-decreasing in the strike** on `(0, ∞)`: the put payoff is
non-decreasing in the strike. The sign of the strike derivative is `bsPutFormula_partial_K_nonneg`.
-/
theorem monotoneOn_bsPutFormula_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun k ↦ bsPutFormula k r σ S τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simp only [bsPutFormula_eq_exp_mul_integral hS (mem_Ioi.1 ha) hσ hτ,
    bsPutFormula_eq_exp_mul_integral hS (mem_Ioi.1 hb) hσ hτ]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_put_bsTerminal a S r σ τ) (integrable_put_bsTerminal b S r σ τ)
      fun z ↦ max_le_max (sub_le_sub_right hab _) le_rfl) (Real.exp_pos _).le

/-! ## Rho as the pathwise derivative of the payoff -/

/-- The terminal price is a differentiable function of the rate:
`d/dr [S · e^{(r − σ²/2)τ + σ√τ z}] = τ · S_T(r)`. -/
private lemma hasDerivAt_bsTerminal_r (S r σ τ z : ℝ) :
    HasDerivAt (fun r' ↦ bsTerminal S r' σ τ z) (τ * bsTerminal S r σ τ z) r := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ (r' - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) τ r := by
    have h := ((hasDerivAt_id r).sub_const (σ ^ 2 / 2)).mul_const τ
    simpa using h.add_const (σ * Real.sqrt τ * z)
  have h2 := h1.exp.const_mul S
  have hv : S * (Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) * τ)
      = τ * (S * Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z)) := by ring
  rw [hv] at h2
  simpa [bsTerminal] using h2

/-- The discounted call payoff on the terminal flow is a differentiable function of the rate
away from the exercise boundary, with derivative `τ K e^{−rτ}` on the exercise region and `0`
off it: the asset leg `e^{−rτ} S_T` is rate-independent, so the discount falls on the strike
leg alone. -/
private lemma hasDerivAt_payoff_bsTerminal_r {S K r σ τ z : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hτ : 0 < τ) (hne : bsTerminal S r σ τ z ≠ K) :
    HasDerivAt
      (fun r' ↦ Real.exp (-(r' * τ)) * max (bsTerminal S r' σ τ z - K) 0)
      (Real.exp (-(r * τ)) * τ * K *
        (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z) r := by
  have hE : HasDerivAt (fun r' : ℝ ↦ Real.exp (-(r' * τ)))
      (Real.exp (-(r * τ)) * -τ) r := by
    have h := ((hasDerivAt_id r).mul_const τ).neg
    simpa using h.exp
  by_cases hgt : bsTerminal S r σ τ z > K
  · have hu := hasDerivAt_bsTerminal_r S r σ τ z
    have hnear : ∀ᶠ r' in nhds r, K < bsTerminal S r' σ τ z :=
      hu.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)
    have heq : (fun r' ↦ Real.exp (-(r' * τ)) * max (bsTerminal S r' σ τ z - K) 0)
        =ᶠ[nhds r] (fun r' ↦ Real.exp (-(r' * τ)) * (bsTerminal S r' σ τ z - K)) :=
      hnear.mono fun r' h ↦ by
        change Real.exp (-(r' * τ)) * max (bsTerminal S r' σ τ z - K) 0 =
          Real.exp (-(r' * τ)) * (bsTerminal S r' σ τ z - K)
        rw [max_eq_left (by linarith)]
    have hd : HasDerivAt
        (fun r' ↦ Real.exp (-(r' * τ)) * (bsTerminal S r' σ τ z - K))
        (Real.exp (-(r * τ)) * τ * K *
          (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z) r := by
      have hz' := (bsTerminal_gt_K_iff hS hK hσ hτ z).mp hgt
      rw [indicator_of_mem (Set.mem_Ioi.2 hz'), mul_one]
      convert hE.mul (hu.sub_const K) using 1
      ring
    exact hd.congr_of_eventuallyEq heq
  · have hlt : bsTerminal S r σ τ z < K := by
      rcases lt_or_eq_of_le (le_of_not_gt hgt) with h | h
      · exact h
      · exact absurd h hne
    have hnear : ∀ᶠ r' in nhds r, bsTerminal S r' σ τ z < K :=
      (hasDerivAt_bsTerminal_r S r σ τ z).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
    have heq : (fun r' ↦ Real.exp (-(r' * τ)) * max (bsTerminal S r' σ τ z - K) 0)
        =ᶠ[nhds r] (fun _ ↦ (0:ℝ)) :=
      hnear.mono fun r' h ↦ by
        change Real.exp (-(r' * τ)) * max (bsTerminal S r' σ τ z - K) 0 = (0:ℝ)
        rw [max_eq_right (by linarith), mul_zero]
    have hz' : ¬(-bsd2 S K r σ τ < z) := fun hc ↦
      hgt ((bsTerminal_gt_K_iff hS hK hσ hτ z).mpr (Set.mem_Ioi.2 hc))
    rw [indicator_of_notMem
      (show ¬z ∈ Set.Ioi (-bsd2 S K r σ τ) from fun hc ↦ hz' (Set.mem_Ioi.2 hc)), mul_zero]
    exact (hasDerivAt_const (c := (0:ℝ)) (x := r)).congr_of_eventuallyEq heq

/-- The exercise boundary in the rate direction is a single sample point:
`S_T(z) = K` forces `z = −d₂`. -/
private lemma eq_of_bsTerminal_eq {S K r σ τ z : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) (h : bsTerminal S r σ τ z = K) : z = -bsd2 S K r σ τ := by
  have h_KS_pos : 0 < K / S := div_pos hK hS
  have h2 : Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) * S = K := by
    rw [← h]; simp only [bsTerminal]; ring
  have h1 : Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z) = K / S := by
    rwa [← eq_div_iff hS.ne'] at h2
  have hX : (r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z = Real.log (K / S) := by
    have hL := congrArg Real.log h1
    rwa [Real.log_exp] at hL
  have hz : σ * Real.sqrt τ * z = Real.log (K / S) - (r - σ ^ 2 / 2) * τ := by linarith
  have hw_sq : σ * Real.sqrt τ * (σ * Real.sqrt τ) = σ ^ 2 * τ := by
    linear_combination σ ^ 2 * Real.sq_sqrt hτ.le
  simp only [bsd1, bsd2]
  rw [neg_sub]
  have hz2 : σ * Real.sqrt τ * z
      = -(Real.log (S / K) + (r + σ ^ 2 / 2) * τ) + σ ^ 2 * τ := by
    have hlog : Real.log (S / K) = -(Real.log (K / S)) := by
      rw [Real.log_div hS.ne' hK.ne', Real.log_div hK.ne' hS.ne']; ring
    have hsplit : (r + σ ^ 2 / 2) * τ = (r - σ ^ 2 / 2) * τ + σ ^ 2 * τ := by ring
    rw [hlog, hsplit]
    linarith
  have hz3 : z = -(Real.log (S / K) + (r + σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ)
      + σ * Real.sqrt τ := by
    have hw_ne : σ * Real.sqrt τ ≠ 0 := (mul_pos hσ (Real.sqrt_pos.mpr hτ)).ne'
    have h4 : σ * Real.sqrt τ * z
        = σ * Real.sqrt τ * (-(Real.log (S / K) + (r + σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ)
          + σ * Real.sqrt τ) := by
      rw [mul_add,
        show σ * Real.sqrt τ * (-(Real.log (S / K) + (r + σ ^ 2 / 2) * τ)
            / (σ * Real.sqrt τ))
          = -(Real.log (S / K) + (r + σ ^ 2 / 2) * τ) from by
            rw [mul_comm]; field_simp, hw_sq]
      exact hz2
    exact mul_left_cancel₀ hw_ne h4
  rw [hz3]; ring

/-- The kink of the discounted payoff sits on one sample point, which the standard normal law
does not charge. -/
private lemma gaussianReal_set_eq_bsTerminal_K {S K r σ τ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hτ : 0 < τ) :
    (gaussianReal 0 1) {z | bsTerminal S r σ τ z = K} = 0 := by
  have hsub : {z : ℝ | bsTerminal S r σ τ z = K} ⊆ {-bsd2 S K r σ τ} := fun z hz ↦ by
    rw [eq_of_bsTerminal_eq hS hK hσ hτ hz]; rfl
  have hac := ProbabilityTheory.gaussianReal_absolutelyContinuous (μ := 0) (v := 1) (by simp)
  have hvs : (volume ({-bsd2 S K r σ τ} : Set ℝ)) = 0 := Real.volume_singleton
  exact measure_mono_null hsub (hac hvs)

/-- The discounted payoff is Lipschitz in the rate on the ball of radius `δ` around `r`,
uniformly in the sample `z`: the asset leg moves at most like the terminal price (mean value
on the interval), the discount at most like `e^{−(r−δ)τ}`, and the positive part is
1-Lipschitz. -/
private lemma abs_payoff_r_le (S K r σ τ δ z x : ℝ) (hS : 0 < S) (hτ : 0 < τ) (hK : 0 < K)
    (hδ : 0 < δ) (hx : x ∈ Metric.ball r δ) :
    |Real.exp (-(x * τ)) * max (bsTerminal S x σ τ z - K) 0 -
        Real.exp (-(r * τ)) * max (bsTerminal S r σ τ z - K) 0| ≤
      (2 * τ * Real.exp (-((r - δ) * τ)) * bsTerminal S (r + δ) σ τ z) * |x - r| := by
  have hball : dist x r < δ := Metric.mem_ball.mp hx
  have hxr : |x - r| < δ := by rwa [Real.dist_eq] at hball
  have hxa : r - δ ≤ x := by linarith [abs_lt.mp hxr]
  have hxb : x ≤ r + δ := by linarith [abs_lt.mp hxr]
  have hu_lip : |bsTerminal S x σ τ z - bsTerminal S r σ τ z|
      ≤ τ * bsTerminal S (r + δ) σ τ z * |x - r| := by
    have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r' ↦ bsTerminal S r' σ τ z) (f' := fun r' ↦ τ * bsTerminal S r' σ τ z)
      (s := Set.Icc (r - δ) (r + δ)) (C := τ * bsTerminal S (r + δ) σ τ z)
      (fun y hy ↦ (hasDerivAt_bsTerminal_r S y σ τ z).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [Real.norm_eq_abs]
        have h3 : 0 ≤ τ * bsTerminal S y σ τ z := by
          refine mul_nonneg hτ.le ?_
          simp only [bsTerminal]; positivity
        rw [abs_of_nonneg h3]
        have hexp : (y - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z
            ≤ (r + δ - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z :=
          add_le_add
            (mul_le_mul_of_nonneg_right (sub_le_sub_right (Set.mem_Icc.mp hy).2
              (σ ^ 2 / 2)) hτ.le) le_rfl
        simp only [bsTerminal]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hS.le) hτ.le)
      (convex_Icc _ _) (show r ∈ Set.Icc (r - δ) (r + δ) from
        Set.mem_Icc.2 ⟨by linarith [hδ.le], by linarith [hδ.le]⟩)
      (show x ∈ Set.Icc (r - δ) (r + δ) from Set.mem_Icc.2 ⟨hxa, hxb⟩)
    rw [Real.norm_eq_abs] at hMVT
    exact hMVT
  have hE_lip : |Real.exp (-(x * τ)) - Real.exp (-(r * τ))|
      ≤ τ * Real.exp (-((r - δ) * τ)) * |x - r| := by
    have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r' ↦ Real.exp (-(r' * τ))) (f' := fun r' ↦ Real.exp (-(r' * τ)) * -τ)
      (s := Set.Icc (r - δ) (r + δ)) (C := τ * Real.exp (-((r - δ) * τ)))
      (fun y hy ↦ by
        have h := ((hasDerivAt_id y).mul_const τ).neg
        simpa using (h.exp).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |Real.exp (-(y * τ)) * -τ| = τ * Real.exp (-(y * τ)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos hτ]
          ring
        have h2 : Real.exp (-(y * τ)) ≤ Real.exp (-((r - δ) * τ)) :=
          Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_right (Set.mem_Icc.mp hy).1 hτ.le))
        rw [h1]
        exact mul_le_mul_of_nonneg_left h2 hτ.le)
      (convex_Icc _ _) (show r ∈ Set.Icc (r - δ) (r + δ) from
        Set.mem_Icc.2 ⟨by linarith [hδ.le], by linarith [hδ.le]⟩)
      (show x ∈ Set.Icc (r - δ) (r + δ) from Set.mem_Icc.2 ⟨hxa, hxb⟩)
    rw [Real.norm_eq_abs] at hMVT
    exact hMVT
  have hpp : |max (bsTerminal S x σ τ z - K) 0 - max (bsTerminal S r σ τ z - K) 0|
      ≤ |bsTerminal S x σ τ z - bsTerminal S r σ τ z| := by
    have hgen (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
      rcases le_total 0 a with ha | ha
      · rcases le_total 0 b with hb | hb
        · rw [max_eq_left ha, max_eq_left hb]
        · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
            abs_of_nonneg (by linarith)]
          linarith
      · rcases le_total 0 b with hb | hb
        · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_of_nonpos (by linarith),
            neg_neg, abs_of_nonpos (by linarith)]
          linarith
        · rw [max_eq_right ha, max_eq_right hb, sub_zero, abs_zero]
          exact abs_nonneg _
    exact le_trans (hgen (bsTerminal S x σ τ z - K) (bsTerminal S r σ τ z - K))
      (by rw [sub_sub_sub_cancel_right])
  have hpr_nonneg : 0 ≤ max (bsTerminal S r σ τ z - K) 0 := by positivity
  have hx_abs : Real.exp (-(x * τ)) ≤ Real.exp (-((r - δ) * τ)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hxa hτ.le))
  have hsplit : Real.exp (-(x * τ)) * max (bsTerminal S x σ τ z - K) 0 -
      Real.exp (-(r * τ)) * max (bsTerminal S r σ τ z - K) 0 =
      Real.exp (-(x * τ)) * (max (bsTerminal S x σ τ z - K) 0 -
        max (bsTerminal S r σ τ z - K) 0) +
      (Real.exp (-(x * τ)) - Real.exp (-(r * τ))) * max (bsTerminal S r σ τ z - K) 0 := by
    ring
  have hsplit_abs : |Real.exp (-(x * τ)) * max (bsTerminal S x σ τ z - K) 0 -
      Real.exp (-(r * τ)) * max (bsTerminal S r σ τ z - K) 0| ≤
      |Real.exp (-(x * τ)) * (max (bsTerminal S x σ τ z - K) 0 -
          max (bsTerminal S r σ τ z - K) 0)| +
      |(Real.exp (-(x * τ)) - Real.exp (-(r * τ))) * max (bsTerminal S r σ τ z - K) 0| := by
    rw [hsplit]
    exact abs_add_le _ _
  have term1 : Real.exp (-(x * τ)) * |max (bsTerminal S x σ τ z - K) 0 -
      max (bsTerminal S r σ τ z - K) 0| ≤
      Real.exp (-((r - δ) * τ)) * (τ * bsTerminal S (r + δ) σ τ z * |x - r|) :=
    le_trans (mul_le_mul_of_nonneg_left (le_trans hpp hu_lip) (le_of_lt (Real.exp_pos _)))
      (mul_le_mul_of_nonneg_right hx_abs
        (show 0 ≤ τ * bsTerminal S (r + δ) σ τ z * |x - r| from by
          simp only [bsTerminal]; positivity))
  have hpr_le : max (bsTerminal S r σ τ z - K) 0 ≤ bsTerminal S (r + δ) σ τ z := by
    have h0 : 0 ≤ bsTerminal S r σ τ z := by simp only [bsTerminal]; positivity
    have h1 : max (bsTerminal S r σ τ z - K) 0 ≤ bsTerminal S r σ τ z :=
      max_le (sub_le_self _ hK.le) h0
    have h2 : bsTerminal S r σ τ z ≤ bsTerminal S (r + δ) σ τ z := by
      simp only [bsTerminal]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (add_le_add
          (mul_le_mul_of_nonneg_right
            (sub_le_sub_right (le_add_of_nonneg_right hδ.le) (σ ^ 2 / 2)) hτ.le) le_rfl)) hS.le
    exact le_trans h1 h2
  have term2 : |Real.exp (-(x * τ)) - Real.exp (-(r * τ))| *
      max (bsTerminal S r σ τ z - K) 0 ≤
      τ * Real.exp (-((r - δ) * τ)) * |x - r| * bsTerminal S (r + δ) σ τ z :=
    le_trans (mul_le_mul_of_nonneg_right hE_lip hpr_nonneg) (by
      rw [mul_comm (τ * Real.exp (-((r - δ) * τ)) * |x - r|)
        (max (bsTerminal S r σ τ z - K) 0),
        mul_comm (τ * Real.exp (-((r - δ) * τ)) * |x - r|)
          (bsTerminal S (r + δ) σ τ z)]
      exact mul_le_mul_of_nonneg_right hpr_le (by positivity))
  refine le_trans hsplit_abs ?_
  rw [abs_mul, abs_mul,
    show |Real.exp (-(x * τ))| = Real.exp (-(x * τ)) from abs_of_pos (Real.exp_pos _),
    abs_of_nonneg hpr_nonneg]
  have hsum : Real.exp (-((r - δ) * τ)) * (τ * bsTerminal S (r + δ) σ τ z * |x - r|) +
      τ * Real.exp (-((r - δ) * τ)) * |x - r| * bsTerminal S (r + δ) σ τ z
      = (2 * τ * Real.exp (-((r - δ) * τ)) * bsTerminal S (r + δ) σ τ z) * |x - r| := by
    ring
  exact le_trans (add_le_add term1 term2) (le_of_eq hsum)


/-- **Rho as the pathwise derivative of the payoff under the flow**: differentiating the
discounted payoff `r ↦ e^{−rτ} (S_T − K)⁺` under the integral gives rho as `τ K e^{−rτ}` times
the integral of the exercise indicator, the discounted exercise probability. The payoff's kink
sits on the null set `{S_T = K}`, so differentiation under the integral applies
(`hasFDerivAt_integral_of_dominated_loc_of_lip'` with a uniform-in-`z` Lipschitz bound,
`abs_payoff_r_le`). By `integral_indicator_one` and `gaussianReal_Ioi_toReal` the value is the
closed form `K τ e^{−rτ} Φ(d₂)` of `hasDerivAt_bsCallFormula_r`. -/
theorem hasDerivAt_bsCallFormula_r_pathwise {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    HasDerivAt (fun r' ↦ bsCallFormula K r' σ S τ)
      (Real.exp (-(r * τ)) * τ * K *
        ∫ z, (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z ∂gaussianReal 0 1) r := by
  have hrepr : (fun r' ↦ bsCallFormula K r' σ S τ) = fun r' ↦ Real.exp (-(r' * τ)) *
      ∫ z, max (bsTerminal S r' σ τ z - K) 0 ∂gaussianReal 0 1 :=
    funext fun r' ↦ bsCallFormula_eq_exp_mul_integral hS hK hσ hτ
  set F : ℝ → ℝ → ℝ := fun x z ↦
    Real.exp (-(x * τ)) * max (bsTerminal S x σ τ z - K) 0 with hF
  set F' : ℝ → ℝ →L[ℝ] ℝ := fun z ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (Real.exp (-(r * τ)) * τ * K *
      (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z) with hF'
  have hae : ∀ᵐ z ∂(gaussianReal 0 1), bsTerminal S r σ τ z ≠ K := by
    rw [MeasureTheory.ae_iff]
    have hset : {a : ℝ | ¬bsTerminal S r σ τ a ≠ K} = {z | bsTerminal S r σ τ z = K} := by
      ext a; simp
    rw [hset]
    exact gaussianReal_set_eq_bsTerminal_K hS hK hσ hτ
  have hd : ∀ᵐ z ∂(gaussianReal 0 1), HasFDerivAt (F · z) (F' z) r :=
    hae.mono fun z hz ↦ (hasDerivAt_payoff_bsTerminal_r hS hK hσ hτ hz).hasFDerivAt
  have hmeas : ∀ x ∈ Metric.ball r 1, AEStronglyMeasurable (F x) (gaussianReal 0 1) :=
    fun x _ ↦ (integrable_call_bsTerminal K S x σ τ).const_mul _ |>.aestronglyMeasurable
  have hFint : Integrable (F r) (gaussianReal 0 1) :=
    (integrable_call_bsTerminal K S r σ τ).const_mul _
  have hind : Measurable fun z ↦ (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z :=
    Measurable.indicator measurable_const measurableSet_Ioi
  have hcmeas : Measurable fun z ↦ Real.exp (-(r * τ)) * τ * K *
      (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z :=
    Measurable.const_mul hind (Real.exp (-(r * τ)) * τ * K)
  have hF'meas : AEStronglyMeasurable F' (gaussianReal 0 1) :=
    (ContinuousLinearMap.toSpanSingletonCLE.continuous.measurable.comp hcmeas)
      |>.aestronglyMeasurable
  have hlip : ∀ᵐ z ∂(gaussianReal 0 1), ∀ x ∈ Metric.ball r 1,
      |F x z - F r z| ≤
        (2 * τ * Real.exp (-((r - 1) * τ)) * bsTerminal S (r + 1) σ τ z) * |x - r| :=
    ae_of_all _ fun z x hx ↦ abs_payoff_r_le S K r σ τ 1 z x hS hτ hK one_pos hx
  have hbound : Integrable
      (fun z ↦ 2 * τ * Real.exp (-((r - 1) * τ)) * bsTerminal S (r + 1) σ τ z)
      (gaussianReal 0 1) := by
    have hexp : (fun z ↦ 2 * τ * Real.exp (-((r - 1) * τ)) * bsTerminal S (r + 1) σ τ z)
        = fun z ↦ (2 * τ * Real.exp (-((r - 1) * τ)) * S *
          Real.exp ((r + 1 - σ ^ 2 / 2) * τ)) * Real.exp (σ * Real.sqrt τ * z) := by
      funext z
      simp only [bsTerminal, Real.exp_add, mul_assoc]
    rw [hexp]
    exact (integrable_exp_mul_gaussianReal _).const_mul _
  obtain ⟨hF'i, hFD⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (s := Metric.ball r 1) (μ := gaussianReal 0 1) (F := F) (F' := F')
    (bound := fun z ↦ 2 * τ * Real.exp (-((r - 1) * τ)) * bsTerminal S (r + 1) σ τ z)
    (Metric.ball_mem_nhds r one_pos) hmeas hFint hF'meas hlip hbound hd
  have hval : (∫ z, F' z ∂gaussianReal 0 1) 1 = Real.exp (-(r * τ)) * τ * K *
      ∫ z, (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z ∂gaussianReal 0 1 := by
    rw [ContinuousLinearMap.integral_apply hF'i 1]
    simp only [hF', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
      integral_const_mul]
  have hFfun : (fun x ↦ ∫ a, F x a ∂gaussianReal 0 1) = fun x ↦ Real.exp (-(x * τ)) *
      ∫ z, max (bsTerminal S x σ τ z - K) 0 ∂gaussianReal 0 1 := by
    funext x
    simp only [hF]
    exact integral_const_mul ..
  rw [hrepr]
  have hstep := hFD.hasDerivAt
  rw [hval, hFfun] at hstep
  exact hstep

end MathFin
