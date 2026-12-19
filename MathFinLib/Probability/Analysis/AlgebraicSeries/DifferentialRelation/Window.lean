/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.AlgebraicSeries.DifferentialRelation.Transfer

/-!
# Local Fourier tests for the differential-algebra transfer

`FourierWindows r` packages analytic inputs about a class of functions on `(0, ∞)`: a relation
`R f a` saying that `f` has local Fourier coefficients given by the power series `a`, closed
under products and derivatives, together with test functionals `J n j k`. For a positive
lattice index `n` the functional pairs a function with the `j`-th derivative of a cutoff times
an oscillation, after normalizing the leading mode. Only the time-zero limits are assumed;
integration by parts (the field `parts`) transports multiplication by powers of time.

From this data the module builds the jump data required by `jet_transfer`. Everything is
conditional on a `FourierWindows` structure; constructing one is done elsewhere.

## Main definitions

* `FourierWindows r`: the relation `R` and test functionals `J` with their assumed properties.
* `FourierWindows.jump`: the `JumpAt` data at a positive index `n` built from the windows.

## Main results

* `FourierWindows.time_limit`: the rescaled tests of `t ^ l * f t` converge to the `n`-th
  coefficient of `a` when `j = 0`, and to `0` otherwise.
* `FourierWindows.monomial`: `R` relates a monomial in the derivatives of `f` to the same
  monomial in the Euler jets of `a`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, hypertranscendence, differential algebra, Fourier analysis,
MSC 12H05, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter PowerSeries AlgebraicSeries
open scoped Topology
noncomputable section

/-- Analytic inputs on the rate measures. The relation `R` records that the
function has a density or measure with the given local Fourier coefficients.
`J` may be extended linearly from the span of the spectral germs modulo
functions vanishing on a tail. `z` is the reciprocal of the time multiplier. -/
structure FourierWindows (r : ℂ) where
  /-- `R f a`: the function `f` has local Fourier coefficients `a`. -/
  R : (ℝ → ℂ) → PowerSeries ℂ → Prop
  /-- The constant `1` has coefficients `1`. -/
  unit : R 1 1
  /-- `R` is multiplicative. -/
  product : ∀ {f g a b}, R f a → R g b → R (f*g) (a*b)
  /-- The `i`-th derivative corresponds to `r ^ i` times the `i`-th Euler jet. -/
  jets : ∀ {f a}, R f a → ∀ {m : ℕ} (i : Fin m),
    R (iteratedDeriv i.val f) ((r ^ i.val) • eulerJet a i)
  /-- The test functional at lattice index `n`, cutoff derivative `j` and scale `k`. -/
  J : ℕ → ℕ → ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)
  /-- The reciprocal of the time multiplier at scale `k`. -/
  z : ℕ → ℂ
  /-- The scales are nonzero. -/
  nz : ∀ k, z k ≠ 0
  /-- The scales tend to zero. -/
  small : Tendsto z atTop (𝓝 0)
  /-- The tests at `j = 0` vanish on functions that vanish eventually. -/
  tail : ∀ n, 0 < n → ∀ g : ℝ → ℂ, (∀ᶠ t in atTop, g t = 0) → ∀ k, J n 0 k g = 0
  /-- The time-zero limits of the tests. -/
  base : ∀ {f a}, R f a → ∀ n, 0 < n → ∀ j : ℕ,
    Tendsto (fun k => J n j k f) atTop (𝓝 (if j = 0 then coeff n a else 0))
  /-- Integration by parts against one power of time. -/
  parts : ∀ {f a}, R f a → ∀ n, 0 < n → ∀ j k l : ℕ,
    z k * J n j k (fun t => (t : ℂ)^(l+1) * f t) =
      J n j k (fun t => (t : ℂ)^l * f t) -
      z k * J n (j+1) k (fun t => (t : ℂ)^l * f t)

namespace FourierWindows

variable {r : ℂ} (W : FourierWindows r) {a : PowerSeries ℂ} {f : ℝ → ℂ}
  {m n : ℕ}

/-- The tests of `t ^ l * f t`, rescaled by `z k ^ l`, converge to the `n`-th coefficient of
`a` when `j = 0` and to `0` otherwise. -/
theorem time_limit (h : W.R f a) (hn : 0 < n) (l j : ℕ) :
    Tendsto (fun k => W.z k ^ l * W.J n j k (fun t => (t : ℂ)^l * f t))
      atTop (𝓝 (if j = 0 then coeff n a else 0)) := by
  induction l generalizing j with
  | zero => simpa using W.base h n hn j
  | succ l ih =>
    have ht := (ih j).sub (W.small.mul (ih (j+1)))
    rw [zero_mul,sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [pow_succ, mul_assoc, W.parts h n hn j k l]
    ring

open MvPolynomial in
/-- `R` relates a monomial in the derivatives of `f` to the same monomial evaluated at the
scaled Euler jets of `a`. -/
theorem monomial (h : W.R f a) (u : Fin m →₀ ℕ) :
    W.R (jetTerm 0 f (monomial u 1))
      (aeval (fun i : Fin m => (r ^ i.val) • eulerJet a i) (monomial u (1 : ℂ))) := by
  induction u using Finsupp.induction₂ with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    rw [show jetTerm 0 f (1 : MvPolynomial (Fin m) ℂ) = 1 by funext t; simp [jetTerm]]
    exact W.unit
  | add_single i b u _ hb ih =>
    clear hb
    induction b with
    | zero => simpa using ih
    | succ b ib =>
      rw [Finsupp.single_add, ← add_assoc]
      have he : MvPolynomial.monomial (u + Finsupp.single i b + Finsupp.single i 1) (1 : ℂ) =
          MvPolynomial.monomial (u + Finsupp.single i b) (1 : ℂ) * MvPolynomial.X i := by
        rw [MvPolynomial.X, monomial_mul, one_mul]
      rw [he, map_mul, aeval_X]
      have hmul (Q : MvPolynomial (Fin m) ℂ) :
          jetTerm 0 f (Q * MvPolynomial.X i) = jetTerm 0 f Q * iteratedDeriv i.val f := by
        funext t
        simp [jetTerm]
      rw [hmul]
      exact W.product ib (W.jets h i)

/-- The `JumpAt` data at a positive index `n` built from the windows. No analytic germ of a
continued jump is required for this route. -/
def jump (h : W.R f a) (hn : 0 < n) (m d : ℕ) : JumpAt m d f a r n where
  J k := W.z k ^ d • W.J n 0 k
  z := W.z
  z_ne := W.nz
  z_lim := W.small
  amp _ := 1
  top_ne := one_ne_zero
  tail_zero g hg k := by simp [W.tail n hn g hg k]
  monomial_lim l hl u := by
    have ht := W.time_limit (W.monomial h u) hn l 0
    simp only [ite_true, one_mul] at ht ⊢
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    simp only [LinearMap.smul_apply, smul_eq_mul, jetTerm, pow_zero, one_mul]
    rw [eq_div_iff (pow_ne_zero _ (W.nz k))]
    conv_rhs => rw [← Nat.add_sub_of_le hl, pow_add]
    unfold jetTerm
    ring

end FourierWindows
end
end MathFinLib.BlackScholes.AmericanPut.Hyper
