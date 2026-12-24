/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.StrikeConvexity
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Probability.Laws.ConvexOrder

/-!
# Monotonicity and convexity of the Black–Scholes price from the payoff

The Black–Scholes price of a European claim is the discounted expectation of its payoff
composed with the terminal flow `S ↦ bsTerminal S r σ τ z = S · e^{(r − σ²/2)τ + σ√τ z}`,
integrated against the standard normal law. One transfer lemma,
`sum_mul_price_nonneg_of_payoff`, takes a payoff property to a price property: a finite linear
combination of integrable payoffs that is non-negative at every sample has a non-negative price.
Monotonicity and convexity are such inequalities between two or three payoffs, so an integrable
payoff that is monotone, antitone or convex in a parameter has a price of the same shape
(`monotone_integral_bsTerminal`, `antitone_integral_bsTerminal`,
`convexOn_integral_bsTerminal`), with no formula for the price in sight. The parameter is the
spot, through the flow, which is increasing and linear in it, or the strike, through the payoff.

The call `x ↦ (x − K)⁺` is monotone and convex, the put `x ↦ (K − x)⁺` antitone and convex, and
the price is the integral of the payoff (`bsCallFormula_eq_exp_mul_integral`,
`bsPutFormula_eq_exp_mul_integral`),
so the call is non-decreasing and convex in the spot and the put non-increasing and convex.
In the strike the call payoff is non-increasing (`antitone_call_payoff`), so the call price is
non-increasing in `K` and the put non-decreasing. Convexity in the strike is
`convexOn_bsCallFormula_K` (`StrikeConvexity.lean`). `GreekSigns.lean` reads the signs of delta, the
strike derivatives and (through convexity) gamma off these, as `deriv` of the price.

The rate and the maturity move the flow *and* the discount, so their monotonicity is not a
statement about a monotone payoff and stays with the formulas (`GreekSigns.lean`). The derivative
in the rate is read off the payoff in `PathwiseRho.lean`.

## Main results

* `sum_mul_price_nonneg_of_payoff`: a linear inequality between integrable payoffs, at every
  sample, is one between their prices.
* `monotone_integral_bsTerminal`, `antitone_integral_bsTerminal`,
  `convexOn_integral_bsTerminal`: an integrable payoff monotone, antitone or convex in a
  parameter has a price of the same shape in it.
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

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

variable {r σ τ : ℝ}

/-! ## The terminal flow and a general payoff -/

/-- The terminal price is non-decreasing in the spot: `S ↦ S · e^{…}` with a positive factor. -/
lemma monotone_bsTerminal_spot (r σ τ z : ℝ) : Monotone fun S ↦ bsTerminal S r σ τ z :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The terminal price is linear in the spot, so a payoff convex in the terminal price is convex
in the spot (Mathlib's `ConvexOn.comp_affineMap`). -/
lemma convexOn_comp_bsTerminal {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (r σ τ z : ℝ) :
    ConvexOn ℝ univ fun S ↦ f (bsTerminal S r σ τ z) :=
  hf.comp_affineMap (LinearMap.mulRight ℝ
    (Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z))).toAffineMap

/-- **A payoff inequality is a price inequality.** Take finitely many claims with payoffs `f i`
on terminal prices started at `S i`, each integrable, and weights
`w i` of any sign. If the combination of the payoffs is non-negative at every sample `z`, so is
the same combination of the prices `e^{−rτ} ∫ f i (S_T(S i, z)) dγ(z)`. -/
theorem sum_mul_price_nonneg_of_payoff {ι : Type*} {s : Finset ι} {w S : ι → ℝ}
    {f : ι → ℝ → ℝ}
    (hint : ∀ i ∈ s, Integrable (fun z ↦ f i (bsTerminal (S i) r σ τ z)) (gaussianReal 0 1))
    (h : ∀ z, 0 ≤ ∑ i ∈ s, w i * f i (bsTerminal (S i) r σ τ z)) :
    0 ≤ ∑ i ∈ s, w i *
      (Real.exp (-(r * τ)) * ∫ z, f i (bsTerminal (S i) r σ τ z) ∂gaussianReal 0 1) := by
  simp only [mul_left_comm (w _), ← Finset.mul_sum, ← integral_const_mul (w _)]
  rw [← integral_finsetSum s fun i hi ↦ (hint i hi).const_mul (w i)]
  exact mul_nonneg (Real.exp_pos _).le (integral_nonneg h)

variable {S : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

/-- **An integrable payoff non-decreasing in a parameter has a price non-decreasing in it.**
The parameter `x` may move the spot `S x`, the payoff `f x`, or both. -/
theorem monotone_integral_bsTerminal
    (hint : ∀ x, Integrable (fun z ↦ f x (bsTerminal (S x) r σ τ z)) (gaussianReal 0 1))
    (h : ∀ z, Monotone fun x ↦ f x (bsTerminal (S x) r σ τ z)) :
    Monotone fun x ↦
      Real.exp (-(r * τ)) * ∫ z, f x (bsTerminal (S x) r σ τ z) ∂gaussianReal 0 1 :=
  fun x y hxy ↦ by
    simpa [Fin.sum_univ_two] using sum_mul_price_nonneg_of_payoff (s := Finset.univ)
      (w := ![1, -1]) (S := S ∘ ![y, x]) (f := f ∘ ![y, x]) (fun _ _ ↦ hint _)
      fun z ↦ by simpa [Fin.sum_univ_two] using h z hxy

/-- **An integrable payoff non-increasing in a parameter has a price non-increasing in it**:
the monotone case (`monotone_integral_bsTerminal`) in the reversed parameter. -/
theorem antitone_integral_bsTerminal
    (hint : ∀ x, Integrable (fun z ↦ f x (bsTerminal (S x) r σ τ z)) (gaussianReal 0 1))
    (h : ∀ z, Antitone fun x ↦ f x (bsTerminal (S x) r σ τ z)) :
    Antitone fun x ↦
      Real.exp (-(r * τ)) * ∫ z, f x (bsTerminal (S x) r σ τ z) ∂gaussianReal 0 1 :=
  fun x y hxy ↦ by
    simpa using monotone_integral_bsTerminal (S := fun x ↦ S (-x)) (f := fun x ↦ f (-x))
      (fun x ↦ hint (-x)) (fun z ↦ (h z).comp fun _ _ ↦ neg_le_neg) (neg_le_neg hxy)

/-- **An integrable payoff convex in a parameter has a price convex in it.** -/
theorem convexOn_integral_bsTerminal
    (hint : ∀ x, Integrable (fun z ↦ f x (bsTerminal (S x) r σ τ z)) (gaussianReal 0 1))
    (h : ∀ z, ConvexOn ℝ univ fun x ↦ f x (bsTerminal (S x) r σ τ z)) :
    ConvexOn ℝ univ fun x ↦
      Real.exp (-(r * τ)) * ∫ z, f x (bsTerminal (S x) r σ τ z) ∂gaussianReal 0 1 :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have := sum_mul_price_nonneg_of_payoff (r := r) (σ := σ) (τ := τ) (s := Finset.univ)
      (w := ![a, b, -1]) (S := S ∘ ![x, y, a • x + b • y]) (f := f ∘ ![x, y, a • x + b • y])
      (fun _ _ ↦ hint _) fun z ↦ by
        simpa [Fin.sum_univ_three] using (h z).2 (mem_univ x) (mem_univ y) ha hb hab
    simpa [Fin.sum_univ_three] using this⟩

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

/-- **The call price is non-decreasing in the spot** on `(0, ∞)`: the call payoff is monotone
(`monotone_integral_bsTerminal`). The sign of delta is `bsCallFormula_delta_nonneg`. -/
theorem monotoneOn_bsCallFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun s ↦ bsCallFormula K r σ s τ) (Ioi 0) :=
  ((monotone_integral_bsTerminal (S := id) (f := fun _ x ↦ max (x - K) 0)
    (fun S ↦ integrable_call_bsTerminal K S r σ τ) fun z _ _ h ↦
      max_le_max_right 0 (sub_le_sub_right (monotone_bsTerminal_spot r σ τ z h) K)).monotoneOn
    _).congr fun _ hs ↦ (bsCallFormula_eq_exp_mul_integral hs hK hσ hτ).symm

/-- **The call price is convex in the spot** on `(0, ∞)`: the call payoff is convex
(`convexOn_call_payoff_spot`), and the price is its integral over the terminal flow
(`convexOn_integral_bsTerminal`). The strict form, `strictConvexOn_bsCallFormula_S`, is the
positivity of
gamma, which the payoff does not see. -/
theorem convexOn_bsCallFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ bsCallFormula K r σ s τ) :=
  ((convexOn_integral_bsTerminal (S := id) (f := fun _ x ↦ max (x - K) 0)
    (fun S ↦ integrable_call_bsTerminal K S r σ τ)
    (convexOn_comp_bsTerminal (convexOn_call_payoff_spot K) r σ τ)).subset (subset_univ _)
    (convex_Ioi 0)).congr fun _ hs ↦ (bsCallFormula_eq_exp_mul_integral hs hK hσ hτ).symm

/-- **The call price is non-increasing in the strike** on `(0, ∞)`: the call payoff is
non-increasing in the strike (`antitone_call_payoff`). The sign of the strike derivative is
`bsCallFormula_partial_K_nonpos`. -/
theorem antitoneOn_bsCallFormula_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun k ↦ bsCallFormula k r σ S τ) (Ioi 0) :=
  ((antitone_integral_bsTerminal (S := fun _ ↦ S) (f := fun k x ↦ max (x - k) 0)
    (fun k ↦ integrable_call_bsTerminal k S r σ τ)
    fun _ ↦ antitone_call_payoff _).antitoneOn _).congr
    fun _ hk ↦ (bsCallFormula_eq_exp_mul_integral hS hk hσ hτ).symm

/-! ## The put -/

/-- **The put price is non-increasing in the spot** on `(0, ∞)`: the put payoff is antitone
(`antitone_integral_bsTerminal`). The sign of put delta is `bsPutFormula_delta_nonpos`. -/
theorem antitoneOn_bsPutFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    AntitoneOn (fun s ↦ bsPutFormula K r σ s τ) (Ioi 0) :=
  ((antitone_integral_bsTerminal (S := id) (f := fun _ x ↦ max (K - x) 0)
    (fun S ↦ integrable_put_bsTerminal K S r σ τ) fun z _ _ h ↦
      max_le_max_right 0 (sub_le_sub_left (monotone_bsTerminal_spot r σ τ z h) K)).antitoneOn
    _).congr fun _ hs ↦ (bsPutFormula_eq_exp_mul_integral hs hK hσ hτ).symm

/-- **The put price is convex in the spot** on `(0, ∞)`: the put payoff is convex
(`convexOn_call_payoff`, read in the spot). -/
theorem convexOn_bsPutFormula_S {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ bsPutFormula K r σ s τ) :=
  ((convexOn_integral_bsTerminal (S := id) (f := fun _ x ↦ max (K - x) 0)
    (fun S ↦ integrable_put_bsTerminal K S r σ τ)
    (convexOn_comp_bsTerminal (convexOn_call_payoff K) r σ τ)).subset (subset_univ _)
    (convex_Ioi 0)).congr fun _ hs ↦ (bsPutFormula_eq_exp_mul_integral hs hK hσ hτ).symm

/-- **The put price is non-decreasing in the strike** on `(0, ∞)`: the put payoff is
non-decreasing in the strike. The sign of the strike derivative is `bsPutFormula_partial_K_nonneg`.
-/
theorem monotoneOn_bsPutFormula_K {S r σ τ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    MonotoneOn (fun k ↦ bsPutFormula k r σ S τ) (Ioi 0) :=
  ((monotone_integral_bsTerminal (S := fun _ ↦ S) (f := fun k x ↦ max (k - x) 0)
    (fun k ↦ integrable_put_bsTerminal k S r σ τ) fun _ _ _ h ↦
      max_le_max_right 0 (sub_le_sub_right h _)).monotoneOn _).congr
    fun _ hk ↦ (bsPutFormula_eq_exp_mul_integral hS hk hσ hτ).symm

end MathFinLib
