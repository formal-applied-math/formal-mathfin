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
the price is the integral of the payoff (`bsV_eq_exp_mul_integral`, `bsP_eq_exp_mul_integral`),
so the call is non-decreasing and convex in the spot and the put non-increasing and convex.
In the strike the call payoff is non-increasing (`antitone_call_payoff`), so the call price is
non-increasing in `K` and the put non-decreasing. Convexity in the strike is
`convexOn_bsV_K` (`StrikeConvexity.lean`). `GreekSigns.lean` reads the signs of delta, the
strike derivatives and (through convexity) gamma off these, as `deriv` of the price.

Rho, which moves the flow *and* the discount, is also read off the payoff:
`hasDerivAt_bsV_r_pathwise` differentiates the discounted payoff `r ↦ e^{−rτ} (S_T − K)⁺`
under the integral, giving rho as `τ K e^{−rτ}` times the exercise probability `γ{S_T > K}`.
The monotonicity in the rate stays with the formulas (`GreekSigns.lean`).

## Main results

* `priceShape_of_payoffShape`: the transfer lemma — a payoff property preserved by the flow,
  the integration and the discount is a price property.
* `monotone_integral_bsTerminal`, `antitone_integral_bsTerminal`,
  `convexOn_integral_bsTerminal`: a monotone, antitone or convex payoff has a price of the same
  shape in the spot.
* `hasDerivAt_bsV_r_pathwise`: the call's rho as the pathwise derivative of the payoff under
  the flow, `τ K e^{−rτ} γ{S_T > K}`.
* `bsV_eq_exp_mul_integral`, `bsP_eq_exp_mul_integral`: the call and put prices as `e^{−rτ}`
  times the integral of the payoff against the standard normal law.
* `monotoneOn_bsV_S`, `convexOn_bsV_S`, `antitoneOn_bsV_K`: the call price is non-decreasing
  and convex in the spot and non-increasing in the strike.
* `antitoneOn_bsP_S`, `convexOn_bsP_S`, `monotoneOn_bsP_K`: the put price is non-increasing and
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

/-- **The call price is `e^{−rτ}` times the expected payoff**: `bsV` is the discounted integral
of `(S_T − K)⁺` against the standard normal law, `integral_bsCall_payoff_eq_bsV` with the
discount taken out of the integral. -/
lemma bsV_eq_exp_mul_integral {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    bsV K r σ S τ
      = Real.exp (-(r * τ)) * ∫ z, max (bsTerminal S r σ τ z - K) 0 ∂gaussianReal 0 1 := by
  have h := integral_bsCall_payoff_eq_bsV (Q := gaussianReal 0 1) (Z := id)
    (S_0 := S) (K := K) (r := r) (σ := σ) (T := τ) ⟨⟨hS, hσ, hτ, HasLaw.id⟩, hK⟩
  rw [integral_const_mul] at h
  simpa only [id_eq, neg_mul] using h.symm

/-- **The put price is `e^{−rτ}` times the expected payoff**: `bsP` is the discounted integral
of `(K − S_T)⁺` against the standard normal law (`bs_put_formula`). -/
lemma bsP_eq_exp_mul_integral {K r σ S τ : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    bsP K r σ S τ
      = Real.exp (-(r * τ)) * ∫ z, max (K - bsTerminal S r σ τ z) 0 ∂gaussianReal 0 1 := by
  have h := bs_put_formula (Q := gaussianReal 0 1) (Z := id)
    (S_0 := S) (K := K) (r := r) (σ := σ) (T := τ) ⟨⟨hS, hσ, hτ, HasLaw.id⟩, hK⟩
  rw [integral_const_mul] at h
  rw [bsP]
  simpa only [id_eq, neg_mul] using h.symm

/-! ## The call -/

/-- **The call price is non-decreasing in the spot** on `(0, ∞)`: the call payoff is monotone,
and the transfer lemma `priceShape_of_payoffShape` carries that to the discounted integral.
The sign of delta is `bsV_delta_nonneg`. -/
theorem monotoneOn_bsV_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun s ↦ bsV K r σ s τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simpa only [bsV_eq_exp_mul_integral (mem_Ioi.1 ha) hK hσ hτ,
    bsV_eq_exp_mul_integral (mem_Ioi.1 hb) hK hσ hτ] using
    priceShape_of_payoffShape (P := Monotone) (g := fun x ↦ max (x - K) 0)
      (c := Real.exp (-(r * τ))) (Real.exp_pos _)
      (fun _ hg z ↦ hg.comp (monotone_bsTerminal_spot r σ τ z))
      (fun _ hintg hz S₁ S₂ hS ↦ integral_mono (hintg S₁) (hintg S₂) fun z ↦ hz z hS)
      (fun _ hg c hc S₁ S₂ hS ↦ mul_le_mul_of_nonneg_left (hg hS) hc.le)
      (fun _ _ h ↦ max_le_max (sub_le_sub_right h K) le_rfl)
      (fun S ↦ integrable_call_bsTerminal K S r σ τ) hab

/-- **The call price is convex in the spot** on `(0, ∞)`: the call payoff is convex
(`convexOn_call_payoff_spot`), and the transfer lemma `priceShape_of_payoffShape` carries that
to the discounted integral. The strict form, `strictConvexOn_bsV_S`, is the positivity of
gamma, which the payoff does not see. -/
theorem convexOn_bsV_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ bsV K r σ s τ) := by
  have h := priceShape_of_payoffShape (P := ConvexOn ℝ univ) (g := fun x ↦ max (x - K) 0)
    (c := Real.exp (-(r * τ))) (Real.exp_pos _)
    (fun _ hg z ↦ convexOn_comp_bsTerminal hg r σ τ z)
    (fun _ hintg hz ↦ integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ hz)
      fun S _ ↦ hintg S)
    (fun _ hg c hc ↦ by simpa [smul_eq_mul] using hg.smul hc.le)
    (convexOn_call_payoff_spot K) (fun S ↦ integrable_call_bsTerminal K S r σ τ)
  exact (h.subset (subset_univ _) (convex_Ioi 0)).congr fun s hs ↦
    (bsV_eq_exp_mul_integral (mem_Ioi.1 hs) hK hσ hτ).symm

/-- **The call price is non-increasing in the strike** on `(0, ∞)`: the call payoff is
non-increasing in the strike (`antitone_call_payoff`). The sign of the strike derivative is
`bsV_partial_K_nonpos`. -/
theorem antitoneOn_bsV_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun k ↦ bsV k r σ S τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simp only [bsV_eq_exp_mul_integral hS (mem_Ioi.1 ha) hσ hτ,
    bsV_eq_exp_mul_integral hS (mem_Ioi.1 hb) hσ hτ]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_call_bsTerminal b S r σ τ) (integrable_call_bsTerminal a S r σ τ)
      fun z ↦ antitone_call_payoff _ hab) (Real.exp_pos _).le

/-! ## The put -/

/-- **The put price is non-increasing in the spot** on `(0, ∞)`: the put payoff is antitone,
and the transfer lemma `priceShape_of_payoffShape` carries that to the discounted integral.
The sign of put delta is `bsP_delta_nonpos`. -/
theorem antitoneOn_bsP_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun s ↦ bsP K r σ s τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simpa only [bsP_eq_exp_mul_integral (mem_Ioi.1 ha) hK hσ hτ,
    bsP_eq_exp_mul_integral (mem_Ioi.1 hb) hK hσ hτ] using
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
theorem convexOn_bsP_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ bsP K r σ s τ) := by
  have h := priceShape_of_payoffShape (P := ConvexOn ℝ univ) (g := fun x ↦ max (K - x) 0)
    (c := Real.exp (-(r * τ))) (Real.exp_pos _)
    (fun _ hg z ↦ convexOn_comp_bsTerminal hg r σ τ z)
    (fun _ hintg hz ↦ integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ hz)
      fun S _ ↦ hintg S)
    (fun _ hg c hc ↦ by simpa [smul_eq_mul] using hg.smul hc.le)
    (convexOn_call_payoff K) (fun S ↦ integrable_put_bsTerminal K S r σ τ)
  exact (h.subset (subset_univ _) (convex_Ioi 0)).congr fun s hs ↦
    (bsP_eq_exp_mul_integral (mem_Ioi.1 hs) hK hσ hτ).symm

/-- **The put price is non-decreasing in the strike** on `(0, ∞)`: the put payoff is
non-decreasing in the strike. The sign of the strike derivative is `bsP_partial_K_nonneg`. -/
theorem monotoneOn_bsP_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun k ↦ bsP k r σ S τ) (Ioi 0) := fun a ha b hb hab ↦ by
  simp only [bsP_eq_exp_mul_integral hS (mem_Ioi.1 ha) hσ hτ,
    bsP_eq_exp_mul_integral hS (mem_Ioi.1 hb) hσ hτ]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_put_bsTerminal a S r σ τ) (integrable_put_bsTerminal b S r σ τ)
      fun z ↦ max_le_max (sub_le_sub_right hab _) le_rfl) (Real.exp_pos _).le

end MathFin
