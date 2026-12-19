/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.HigherGreeks
public import MathFinLib.Models.BlackScholes.CallSpot
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.PDE
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# The spot-derivative ladder of the Black–Scholes call

For every `k`, the `k`-th spot derivative of the Black–Scholes call price is explicit. With
`w = σ√τ` and `d₁ = d₁(S, K, r, σ, τ)`, the derivatives beyond the delta are

  `∂_S^k V = ϕ(d₁) · P_{k−2}(d₁) / (s w)^{k−1}`
  (`iteratedDeriv_add_two_bsCallFormula_eq_spotPoly`),

where `P_j = bsSpotPoly j w` is a polynomial in `d₁` with `P_0 = 1` and
`P_{j+1} = P_j' − (X + (j+1) w) P_j` (a deformed Hermite recursion; each `P_j` has degree
exactly `j`, with leading coefficient `(−1)^j` — `natDegree_bsSpotPoly_eq`,
`coeff_bsSpotPoly_self`). The ladder is built by one induction: the derivative of the `k`-th
closed form is the `(k+1)`-th, the recursion for `P` absorbing both the chain rule through `d₁`
and the derivative of the power `(s w)^{−(k−1)}`.

At `w = 0` the recursion is `P_{j+1} = P_j' − X P_j`, the negative of the probabilists' Hermite
recursion `He_{j+1} = X He_j − He_j'`, and `P_j = (−1)^j He_j` (`bsSpotPoly_zero_right`,
`Polynomial.hermite`).

Differentiating the Black–Scholes PDE `k` times in the spot gives the differentiated PDE (eq. (17)
of Gocsei–Sahel's Appendix A, read in the time to maturity `τ`, where the source's calendar time
`t` has `∂_τ = −∂_t`). By Leibniz's rule on `s² ∂_S² V` and `s ∂_S V` it reads, for the spot
derivative of order `k + 1`,

  `∂_τ ∂_S^{k+1} V = ½σ²s² ∂_S^{k+3}V + (r + (k+1)σ²) s ∂_S^{k+2}V + k((k+1)σ²/2 + r) ∂_S^{k+1}V`,

and is proved here for every `k` (`hasDerivAt_iteratedDeriv_bsCallFormula_pde`); `k = 0` is the
delta level
`∂_τ ∂_S V = ½σ²s² ∂_S³V + (r + σ²)s ∂_S²V` and `k = 1` the gamma level. For `k ≥ 1` the
proof differentiates the closed form in `τ`, through `d₁` and through `w`. The `w`-derivative of
`P_j` is the polynomial `bsSpotPolyDw j w`, defined by the derivative of the recursion, and
`w · ∂_w P_j` is a combination of `P_j, P_{j+1}, P_{j+2}` (`bsSpotPolyDw_relation`), which is
what closes the induction.

Through the Black–Scholes market the same ladder is the ladder of the call's market price as a
function of the spot (`iteratedDeriv_add_two_price_eq_spotPoly`).

Not proved here: the martingale property of the exponentially adjusted derivative processes of
Lemma A.2 (Corollary A.3 is its expectation form).

## Main definitions

* `bsSpotPoly`: the coefficient polynomials of the ladder, `P_0 = 1`,
  `P_{j+1} = P_j' − (X + (j+1) w) P_j`, a polynomial in `ℝ[X]` for each width `w`.
* `bsSpotPolyDw`: their derivative in `w`, as a polynomial.

## Main results

* `iteratedDeriv_add_two_bsCallFormula_eq_spotPoly`: the closed form of the `k`-th spot derivative,
for
  every `k ≥ 2`.
* `bsSpotPoly_zero_right`: `P_j = (−1)^j He_j` at `w = 0`.
* `natDegree_bsSpotPoly_eq`, `coeff_bsSpotPoly_self`: each `P_j` has degree exactly `j`, with
  leading coefficient `(−1)^j`.
* `hasDerivAt_iteratedDeriv_bsCallFormula_pde`: the differentiated PDE at every order, with the spot
  derivatives as `iteratedDeriv`.
* `bsSpotPoly_zero`, `bsSpotPoly_one`, `bsSpotPoly_two`: the first three polynomials,
  `P_1 = −(X + w)` and `P_2 = (X + w)(X + 2 w) − 1`.
* `iteratedDeriv_add_two_price_eq_spotPoly`: the ladder for the call's market price in the
  Black–Scholes market.
* `hasDerivAt_eval_comp_of_hasDerivAt_coeff`: the chain rule for a family of polynomials of
  bounded degree, evaluated along a curve, from the derivatives of its coefficients.

## References

* [A. Gocsei, F. Sahel, *Analysis of the sensitivity to discrete dividends: A new approach for
  pricing vanillas*][GocseiSahel2010], Appendix A, eq. (17)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 19.4

## Tags

Black–Scholes PDE, spot derivatives, higher-order Greeks, differentiated equation, ladder,
Hermite polynomials, MSC 91G20, MSC 35K10, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Topology Polynomial
open scoped NNReal

/-! ### The coefficient polynomials -/

/-- The coefficient polynomials of the spot-derivative ladder, for the width `w = σ√τ`:
`P_0 = 1` and `P_{j+1} = P_j' − (X + (j+1) w) P_j`. The first values are `P_1 = −(X + w)` and
`P_2 = (X + w)(X + 2 w) − 1`; at `w = 0` they are the Hermite polynomials up to the sign
`(−1)^j` (`bsSpotPoly_zero_right`). Each `P_j` has degree exactly `j`, with leading
coefficient `(−1)^j` (`natDegree_bsSpotPoly_eq`, `coeff_bsSpotPoly_self`). -/
noncomputable def bsSpotPoly : ℕ → ℝ → ℝ[X]
  | 0, _w => 1
  | j + 1, w => derivative (bsSpotPoly j w) - (X + C (((j : ℝ) + 1) * w)) * bsSpotPoly j w

/-- The derivative in the width `w` of `bsSpotPoly`, as a polynomial in `ℝ[X]`: the derivative of
the recursion for `bsSpotPoly` in `w` (`hasDerivAt_eval_bsSpotPoly`). -/
noncomputable def bsSpotPolyDw : ℕ → ℝ → ℝ[X]
  | 0, _w => 0
  | j + 1, w =>
      derivative (bsSpotPolyDw j w) - (X + C (((j : ℝ) + 1) * w)) * bsSpotPolyDw j w
        - C ((j : ℝ) + 1) * bsSpotPoly j w

/-- The zeroth polynomial is `1`. -/
lemma bsSpotPoly_zero (w : ℝ) : bsSpotPoly 0 w = 1 := rfl

lemma bsSpotPoly_succ (j : ℕ) (w : ℝ) :
    bsSpotPoly (j + 1) w
      = derivative (bsSpotPoly j w) - (X + C (((j : ℝ) + 1) * w)) * bsSpotPoly j w := rfl

lemma bsSpotPolyDw_zero (w : ℝ) : bsSpotPolyDw 0 w = 0 := rfl

lemma bsSpotPolyDw_succ (j : ℕ) (w : ℝ) :
    bsSpotPolyDw (j + 1) w
      = derivative (bsSpotPolyDw j w) - (X + C (((j : ℝ) + 1) * w)) * bsSpotPolyDw j w
        - C ((j : ℝ) + 1) * bsSpotPoly j w := rfl

/-- The recursion read backwards: `P_j' = P_{j+1} + (X + (j+1) w) P_j`. -/
lemma derivative_bsSpotPoly (j : ℕ) (w : ℝ) :
    derivative (bsSpotPoly j w)
      = bsSpotPoly (j + 1) w + (X + C (((j : ℝ) + 1) * w)) * bsSpotPoly j w := by
  rw [bsSpotPoly_succ]
  ring

lemma eval_bsSpotPoly_succ (j : ℕ) (x w : ℝ) :
    (bsSpotPoly (j + 1) w).eval x
      = (derivative (bsSpotPoly j w)).eval x
        - (x + ((j : ℝ) + 1) * w) * (bsSpotPoly j w).eval x := by
  simp [bsSpotPoly_succ]

/-- The first polynomial: `P_1 = −(X + w)`, so the third spot derivative (the speed of
`HigherGreeks`) reads `−ϕ(d₁)(d₁ + w) / (s w)²`. -/
lemma bsSpotPoly_one (w : ℝ) : bsSpotPoly 1 w = -(X + C w) := by
  rw [bsSpotPoly_succ, bsSpotPoly_zero]
  simp

/-- The second polynomial: `P_2 = (X + w)(X + 2 w) − 1`. -/
lemma bsSpotPoly_two (w : ℝ) : bsSpotPoly 2 w = (X + C w) * (X + 2 * C w) - 1 := by
  rw [bsSpotPoly_succ, bsSpotPoly_one]
  simp only [derivative_neg, derivative_add, derivative_X, derivative_C, Nat.cast_one, map_mul,
    map_add, map_one]
  ring

/-- **The Hermite polynomials at `w = 0`**: `P_j = (−1)^j He_j`, with `He_j = Polynomial.hermite j`
the probabilists' Hermite polynomial (`He_{j+1} = X He_j − He_j'`), mapped from `ℤ[X]` to `ℝ[X]`.
The sign is that of the Gaussian: `ϕ^{(j)} = (−1)^j He_j ϕ`. -/
theorem bsSpotPoly_zero_right (j : ℕ) :
    bsSpotPoly j 0 = C ((-1 : ℝ) ^ j) * (hermite j).map (Int.castRingHom ℝ) := by
  induction j with
  | zero => simp [bsSpotPoly_zero, hermite_zero]
  | succ j ih =>
    have hd : derivative ((hermite j).map (Int.castRingHom ℝ))
        = (derivative (hermite j)).map (Int.castRingHom ℝ) := derivative_map _ _
    rw [bsSpotPoly_succ, ih, hermite_succ]
    simp only [mul_zero, map_zero, add_zero, derivative_mul, derivative_C, zero_mul, zero_add, hd,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, pow_succ, map_mul, map_neg,
      map_one]
    ring

/-! ### The width-derivative of the polynomials -/

private lemma natDegree_bsSpotPoly_le (j : ℕ) (w : ℝ) : (bsSpotPoly j w).natDegree ≤ j := by
  induction j with
  | zero => simp [bsSpotPoly_zero]
  | succ j ih =>
    rw [bsSpotPoly_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_derivative_le _).trans (by omega)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_add_C]
      omega

private lemma natDegree_bsSpotPolyDw_le (j : ℕ) (w : ℝ) : (bsSpotPolyDw j w).natDegree ≤ j := by
  induction j with
  | zero => simp [bsSpotPolyDw_zero]
  | succ j ih =>
    rw [bsSpotPolyDw_succ]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_derivative_le _).trans (by omega)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_add_C]
      omega
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_bsSpotPoly_le j w).trans (by omega))

/-- The recursion step on the leading coefficient: the derivative in `P_{j+1} = P_j' −
(X + (j+1) w) P_j` has degree below `j + 1`, and the product's `(j + 1)`-st coefficient reads off
`P_j`'s `j`-th. -/
private lemma coeff_bsSpotPoly_succ_self (j : ℕ) (w : ℝ) :
    (bsSpotPoly (j + 1) w).coeff (j + 1) = -(bsSpotPoly j w).coeff j := by
  have hj := natDegree_bsSpotPoly_le j w
  have h1 : (bsSpotPoly j w).coeff (j + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hj (by omega))
  have h2 : (bsSpotPoly j w).coeff (j + 1 + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hj (by omega))
  have hx : ((X + C (((j : ℝ) + 1) * w)) * bsSpotPoly j w).coeff (j + 1)
      = (bsSpotPoly j w).coeff j := by
    rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul, h1]
    ring
  rw [bsSpotPoly_succ, coeff_sub, coeff_derivative, h2, hx]
  ring

/-- The leading coefficient of the ladder polynomial `P_j` is `(−1)^j`: the recursion
`P_{j+1} = P_j' − (X + (j+1) w) P_j` negates it at every rung, from `P_0 = 1`. -/
theorem coeff_bsSpotPoly_self (j : ℕ) (w : ℝ) : (bsSpotPoly j w).coeff j = (-1 : ℝ) ^ j := by
  induction j with
  | zero => simp [bsSpotPoly_zero]
  | succ j ih => rw [coeff_bsSpotPoly_succ_self, ih, pow_succ]; ring

/-- The ladder polynomial `P_j` has degree exactly `j`, not merely at most `j`. -/
theorem natDegree_bsSpotPoly_eq (j : ℕ) (w : ℝ) : (bsSpotPoly j w).natDegree = j := by
  have hne : (bsSpotPoly j w).coeff j ≠ 0 := by
    rw [coeff_bsSpotPoly_self]
    exact pow_ne_zero j (by norm_num)
  have hge : ¬ ((bsSpotPoly j w).natDegree < j) := fun h => hne (coeff_eq_zero_of_natDegree_lt h)
  exact le_antisymm (natDegree_bsSpotPoly_le j w) (by omega)

private lemma hasDerivAt_coeff_bsSpotPoly (j : ℕ) (w : ℝ) :
    ∀ i, HasDerivAt (fun v ↦ (bsSpotPoly j v).coeff i) ((bsSpotPolyDw j w).coeff i) w := by
  -- multiplication by `X + C c`, coefficientwise
  have hcoeff (c : ℝ) (p : ℝ[X]) (i : ℕ) :
      ((X + C c) * p).coeff (i + 1) = p.coeff i + c * p.coeff (i + 1) := by
    rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
  -- the recursion step, coefficientwise: if the coefficients of `f` are differentiable at `w`
  -- with derivative the coefficients of `f'`, so are those of `P ↦ P' − (X + (k+1) v) P` at
  -- `f v`, with derivative the coefficients of `f'' − (X + (k+1) w) f' − (k+1) f w`
  have step (k : ℕ) {f : ℝ → ℝ[X]} {f' : ℝ[X]}
      (hf : ∀ i, HasDerivAt (fun v ↦ (f v).coeff i) (f'.coeff i) w) (i : ℕ) :
      HasDerivAt (fun v ↦ (derivative (f v) - (X + C (((k : ℝ) + 1) * v)) * f v).coeff i)
        ((derivative f' - (X + C (((k : ℝ) + 1) * w)) * f' - C ((k : ℝ) + 1) * f w).coeff i)
        w := by
    have hc : HasDerivAt (fun v : ℝ ↦ ((k : ℝ) + 1) * v) ((k : ℝ) + 1) w := by
      simpa using (hasDerivAt_id w).const_mul ((k : ℝ) + 1)
    cases i with
    | zero =>
      have hA := (hf 1).mul_const (((0 : ℕ) : ℝ) + 1)
      have hB := hc.mul (hf 0)
      refine ((hA.sub hB).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ ?_)
      · simp [coeff_derivative] <;> ring
      · simp [coeff_derivative] <;> ring
    | succ i =>
      have hA := (hf (i + 1 + 1)).mul_const (((i + 1 : ℕ) : ℝ) + 1)
      have hB := (hf i).add (hc.mul (hf (i + 1)))
      refine ((hA.sub hB).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ ?_)
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, coeff_sub, coeff_derivative,
          coeff_C_mul, hcoeff]
        ring
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, coeff_sub, coeff_derivative,
          hcoeff]
  induction j with
  | zero =>
    intro i
    simpa only [bsSpotPoly_zero, bsSpotPolyDw_zero, coeff_zero] using
      hasDerivAt_const w ((1 : ℝ[X]).coeff i)
  | succ j ih =>
    intro i
    simpa only [bsSpotPoly_succ, bsSpotPolyDw_succ] using step j ih i

/-- The chain rule for a polynomial-valued family evaluated along a curve: the derivative of
`t ↦ (f (b t)).eval (a t)` is the sum of the `x`-derivative and the parameter derivative. All the
polynomials have degree at most `N`, so the evaluation is a finite sum of coefficients. -/
theorem hasDerivAt_eval_comp_of_hasDerivAt_coeff {f : ℝ → ℝ[X]} {f' : ℝ[X]} {N : ℕ} {a b : ℝ → ℝ}
    {τ a' b' : ℝ} (hdeg : ∀ v, (f v).natDegree ≤ N) (hdeg' : f'.natDegree ≤ N)
    (hf : ∀ i, HasDerivAt (fun v ↦ (f v).coeff i) (f'.coeff i) (b τ))
    (ha : HasDerivAt a a' τ) (hb : HasDerivAt b b' τ) :
    HasDerivAt (fun t ↦ (f (b t)).eval (a t))
      ((derivative (f (b τ))).eval (a τ) * a' + f'.eval (a τ) * b') τ := by
  have hfun : (fun t ↦ (f (b t)).eval (a t))
      = fun t ↦ ∑ i ∈ Finset.range (N + 1), (f (b t)).coeff i * a t ^ i := by
    funext t
    exact eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg _)) _
  have hterm (i : ℕ) : HasDerivAt (fun t ↦ (f (b t)).coeff i * a t ^ i)
      (f'.coeff i * b' * a τ ^ i + (f (b τ)).coeff i * (↑i * a τ ^ (i - 1) * a')) τ :=
    ((hf i).comp τ hb).mul (ha.pow i)
  have hsum := HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun i _ ↦ hterm i
  have h2 : ∑ i ∈ Finset.range (N + 1),
      (f (b τ)).coeff i * (↑i * a τ ^ (i - 1) * a') = (derivative (f (b τ))).eval (a τ) * a' := by
    have h1 : HasDerivAt (fun t ↦ ∑ i ∈ Finset.range (N + 1), (f (b τ)).coeff i * a t ^ i)
        (∑ i ∈ Finset.range (N + 1), (f (b τ)).coeff i * (↑i * a τ ^ (i - 1) * a')) τ :=
      HasDerivAt.fun_sum fun i _ ↦ (ha.pow i).const_mul _
    have h1' : HasDerivAt (fun t ↦ (f (b τ)).eval (a t))
        ((derivative (f (b τ))).eval (a τ) * a') τ :=
      ((f (b τ)).hasDerivAt (a τ)).comp τ ha
    have hfun' : (fun t ↦ ∑ i ∈ Finset.range (N + 1), (f (b τ)).coeff i * a t ^ i)
        = fun t ↦ (f (b τ)).eval (a t) := by
      funext t
      exact (eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg _)) _).symm
    rw [hfun'] at h1
    exact h1.unique h1'
  have h3 : ∑ i ∈ Finset.range (N + 1), f'.coeff i * b' * a τ ^ i = f'.eval (a τ) * b' := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg'), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib, h3, h2]
  ring

/-- **The chain rule for the ladder polynomials**: along curves `a` (the argument) and `b` (the
width), `t ↦ (bsSpotPoly j (b t)).eval (a t)` has the `x`-derivative `P_j'` times `a'` plus the
width-derivative `bsSpotPolyDw j` times `b'`. -/
lemma hasDerivAt_eval_bsSpotPoly (j : ℕ) {a b : ℝ → ℝ} {τ a' b' : ℝ}
    (ha : HasDerivAt a a' τ) (hb : HasDerivAt b b' τ) :
    HasDerivAt (fun t ↦ (bsSpotPoly j (b t)).eval (a t))
      ((derivative (bsSpotPoly j (b τ))).eval (a τ) * a'
        + (bsSpotPolyDw j (b τ)).eval (a τ) * b') τ :=
  hasDerivAt_eval_comp_of_hasDerivAt_coeff (f := bsSpotPoly j) (N := j) (natDegree_bsSpotPoly_le j)
    (natDegree_bsSpotPolyDw_le j _) (hasDerivAt_coeff_bsSpotPoly j _) ha hb

/-- **The width-derivative relation**: `w ∂_w P_n` is a combination of `P_n, P_{n+1}, P_{n+2}`,

  `w ∂_w P_n = P_{n+2} + (X + (2n+3) w) P_{n+1} + (n+1)(1 + w X + (n+1) w²) P_n`.

By induction: the derivative of the relation at `n` is the relation at `n + 1`, once `P_k'` is
replaced by `P_{k+1} + (X + (k+1) w) P_k`. -/
lemma bsSpotPolyDw_relation (n : ℕ) (w : ℝ) :
    C w * bsSpotPolyDw n w
      = bsSpotPoly (n + 2) w + (X + C ((2 * (n : ℝ) + 3) * w)) * bsSpotPoly (n + 1) w
        + C ((n : ℝ) + 1) * (1 + C w * X + C (((n : ℝ) + 1) * w ^ 2)) * bsSpotPoly n w := by
  induction n with
  | zero =>
    have h2 : bsSpotPoly (0 + 2) w = (X + C w) * (X + 2 * C w) - 1 := bsSpotPoly_two w
    have h1 : bsSpotPoly (0 + 1) w = -(X + C w) := bsSpotPoly_one w
    rw [h2, h1, bsSpotPolyDw_zero, bsSpotPoly_zero]
    simp only [Nat.cast_zero, zero_add, mul_zero, one_mul, map_mul, map_pow, map_one,
      map_ofNat]
    ring
  | succ n ih =>
    have e0 : derivative (bsSpotPoly n w)
        = bsSpotPoly (n + 1) w + (X + C (((n : ℝ) + 1) * w)) * bsSpotPoly n w :=
      derivative_bsSpotPoly n w
    have e1 : derivative (bsSpotPoly (n + 1) w)
        = bsSpotPoly (n + 2) w + (X + C ((((n + 1 : ℕ) : ℝ) + 1) * w)) * bsSpotPoly (n + 1) w :=
      derivative_bsSpotPoly (n + 1) w
    have e2 : derivative (bsSpotPoly (n + 2) w)
        = bsSpotPoly (n + 3) w + (X + C ((((n + 2 : ℕ) : ℝ) + 1) * w)) * bsSpotPoly (n + 2) w :=
      derivative_bsSpotPoly (n + 2) w
    have hQ : C w * bsSpotPolyDw (n + 1) w
        = derivative (C w * bsSpotPolyDw n w)
          - (X + C (((n : ℝ) + 1) * w)) * (C w * bsSpotPolyDw n w)
          - C (((n : ℝ) + 1) * w) * bsSpotPoly n w := by
      rw [bsSpotPolyDw_succ, derivative_C_mul]
      simp only [map_mul]
      ring
    change C w * bsSpotPolyDw (n + 1) w
      = bsSpotPoly (n + 3) w + (X + C ((2 * ((n + 1 : ℕ) : ℝ) + 3) * w)) * bsSpotPoly (n + 2) w
        + C (((n + 1 : ℕ) : ℝ) + 1)
          * (1 + C w * X + C ((((n + 1 : ℕ) : ℝ) + 1) * w ^ 2)) * bsSpotPoly (n + 1) w
    rw [hQ, ih]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_C, derivative_one, e0, e1,
      e2]
    push_cast
    simp only [map_mul, map_add, map_pow, map_natCast, map_one, map_ofNat]
    ring

/-! ### The ladder -/

/-- The ladder step: the derivative of the `j`-th closed form `ϕ(d₁) P_j(d₁) / (s w)^{j+1}`
is the `(j+1)`-th closed form. The recursion `P_{j+1} = P_j' − (X + (j+1) w) P_j` collects the
chain rule through `d₁` and the derivative of the power `(s w)^{−(j+1)}`. -/
private lemma hasDerivAt_spotPolyForm_succ {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    (j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u ↦ gaussianPDFReal 0 1 (bsd1 u K r σ τ)
          * (bsSpotPoly j (σ * Real.sqrt τ)).eval (bsd1 u K r σ τ)
          / (u * σ * Real.sqrt τ) ^ (j + 1))
      (gaussianPDFReal 0 1 (bsd1 s K r σ τ)
          * (bsSpotPoly (j + 1) (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
          / (s * σ * Real.sqrt τ) ^ (j + 2)) s := by
  have hx : HasDerivAt (fun u ↦ bsd1 u K r σ τ) (1 / (s * σ * Real.sqrt τ)) s :=
    hasDerivAt_bsd1_S (r := r) hK hσ hτ hs
  have hphi : HasDerivAt (fun u ↦ gaussianPDFReal 0 1 (bsd1 u K r σ τ))
      (-(bsd1 s K r σ τ * gaussianPDFReal 0 1 (bsd1 s K r σ τ))
        / (s * σ * Real.sqrt τ)) s :=
    ((hasDerivAt_gaussianPDFReal_zero_one _).comp s hx).congr_deriv (by field_simp)
  have hP : HasDerivAt (fun u ↦ (bsSpotPoly j (σ * Real.sqrt τ)).eval (bsd1 u K r σ τ))
      ((derivative (bsSpotPoly j (σ * Real.sqrt τ))).eval (bsd1 s K r σ τ)
        / (s * σ * Real.sqrt τ)) s :=
    (((bsSpotPoly j (σ * Real.sqrt τ)).hasDerivAt _).comp s hx).congr_deriv (by field_simp)
  have hN := hphi.mul hP
  have hden : HasDerivAt (fun u ↦ (u * σ * Real.sqrt τ) ^ (j + 1))
      ((j + 1) * (σ * Real.sqrt τ) * (s * σ * Real.sqrt τ) ^ j) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * σ * Real.sqrt τ) (σ * Real.sqrt τ) s := by
      simpa using ((hasDerivAt_id s).mul_const σ).mul_const (Real.sqrt τ)
    have h2 := h1.pow (j + 1)
    rw [Nat.succ_sub_one] at h2
    convert h2 using 1
    push_cast
    ring
  have hquot := hN.div hden (by positivity)
  simp only [Pi.mul_apply] at hquot
  rw [eval_bsSpotPoly_succ]
  convert hquot using 1
  field_simp
  ring

/-- Every higher spot derivative of any function that is pointwise the call price's delta
derivative on `s > 0` is the closed form of the ladder: the rung `j ≥ 2` of
`iteratedDeriv j f` is `ϕ(d₁) P_{j−2}(d₁) / (s w)^{j−1}`. One `EventuallyEq.deriv_eq` per
rung, the formula lemmas supplying each derivative. -/
private lemma iteratedDeriv_add_two_eq_form {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, 0 < y → HasDerivAt f (Phi (bsd1 y K r σ τ)) y) :
    ∀ (j : ℕ) (y : ℝ), 0 < y →
      iteratedDeriv (j + 2) f y
        = gaussianPDFReal 0 1 (bsd1 y K r σ τ)
            * (bsSpotPoly j (σ * Real.sqrt τ)).eval (bsd1 y K r σ τ)
            / (y * σ * Real.sqrt τ) ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro y hy
    have hfd : ∀ᶠ z in 𝓝 y, deriv f z = Phi (bsd1 z K r σ τ) :=
      (eventually_gt_nhds hy).mono fun z hz ↦ (hf z hz).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hfd,
      (hasDerivAt_Phi_bsd1_S (r := r) hK hσ hy hτ).deriv]
    simp only [bsSpotPoly_zero, eval_one, mul_one, pow_one, Nat.zero_add]
  | succ j ih =>
    intro y hy
    have hfd : iteratedDeriv (j + 2) f =ᶠ[𝓝 y] fun z ↦ gaussianPDFReal 0 1 (bsd1 z K r σ τ)
        * (bsSpotPoly j (σ * Real.sqrt τ)).eval (bsd1 z K r σ τ)
        / (z * σ * Real.sqrt τ) ^ (j + 1) :=
      (eventually_gt_nhds hy).mono fun z hz ↦ ih z hz
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hfd,
      (hasDerivAt_spotPolyForm_succ hK hσ hτ j hy).deriv]

/-- **The spot-derivative ladder**: for every `k ≥ 2`, the `k`-th spot derivative of the
Black–Scholes call is the closed form `ϕ(d₁) P_{k−2}(d₁) / (s w)^{k−1}` with `w = σ√τ` and
`P = bsSpotPoly · w` the ladder polynomials. The first values are the Greeks of
`HigherGreeks`: `P_1 = −(X + w)` gives the speed, and the first rung is the delta
`Φ(d₁)` (`hasDerivAt_bsCallFormula_S`). -/
theorem iteratedDeriv_add_two_bsCallFormula_eq_spotPoly (k : ℕ) {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 <
  σ)
    (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv (k + 2) (fun u ↦ bsCallFormula K r σ u τ) s
      = gaussianPDFReal 0 1 (bsd1 s K r σ τ)
          * (bsSpotPoly k (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
          / (s * σ * Real.sqrt τ) ^ (k + 1) :=
  iteratedDeriv_add_two_eq_form hK hσ hτ (fun _y hy ↦ hasDerivAt_bsCallFormula_S (r := r) hK hσ hy
    hτ) k s hs

/-! ### The differentiated Black–Scholes PDE -/

/-- The delta-level PDE with the spot derivatives written in their ladder closed forms. -/
private lemma hasDerivAt_delta_bsCallFormula_pde_closed {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {s τ : ℝ} (hs : 0 < s)
    (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (fun u ↦ bsCallFormula K r σ u t) s)
      (σ ^ 2 / 2 * s ^ 2 *
          (-(gaussianPDFReal 0 1 (bsd1 s K r σ τ) * (bsd1 s K r σ τ + σ * Real.sqrt τ))
            / (s * σ * Real.sqrt τ) ^ 2)
        + (r + σ ^ 2) * s
          * (gaussianPDFReal 0 1 (bsd1 s K r σ τ) / (s * σ * Real.sqrt τ))) τ := by
  refine (hasDerivAt_tau_deriv_bsCallFormula_S hK hσ hs hτ).congr_deriv ?_
  rw [bsd1]
  field_simp
  rw [Real.sq_sqrt hτ.le]
  ring

/-- The delta level of the differentiated PDE, with the spot derivatives `∂_S²V`, `∂_S³V` as
`iteratedDeriv` of the price: the case `k = 0` of `hasDerivAt_iteratedDeriv_bsCallFormula_pde`. -/
private lemma hasDerivAt_delta_bsCallFormula_pde {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) {s τ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (fun u ↦ bsCallFormula K r σ u t) s)
      (σ ^ 2 / 2 * s ^ 2 * iteratedDeriv 3 (fun u ↦ bsCallFormula K r σ u τ) s
        + (r + σ ^ 2) * s * iteratedDeriv 2 (fun u ↦ bsCallFormula K r σ u τ) s) τ := by
  have h3 : iteratedDeriv 3 (fun u ↦ bsCallFormula K r σ u τ) s
      = gaussianPDFReal 0 1 (bsd1 s K r σ τ)
          * (bsSpotPoly 1 (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
          / (s * σ * Real.sqrt τ) ^ 2 :=
    iteratedDeriv_add_two_bsCallFormula_eq_spotPoly 1 hK hσ hτ hs
  have h2 : iteratedDeriv 2 (fun u ↦ bsCallFormula K r σ u τ) s
      = gaussianPDFReal 0 1 (bsd1 s K r σ τ)
          * (bsSpotPoly 0 (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
          / (s * σ * Real.sqrt τ) ^ 1 :=
    iteratedDeriv_add_two_bsCallFormula_eq_spotPoly 0 hK hσ hτ hs
  refine (hasDerivAt_delta_bsCallFormula_pde_closed hK hσ hs hτ).congr_deriv ?_
  rw [h3, h2, bsSpotPoly_one, bsSpotPoly_zero]
  simp only [eval_neg, eval_add, eval_X, eval_C, eval_one]
  ring

/-- The differentiated PDE at order `n + 2`, with the spot derivatives written in their ladder
closed forms: the `τ`-derivative of `ϕ(d₁) P_n(d₁, w) / (s w)^{n+1}` through `d₁` and through `w`,
the `w`-derivative of `P_n` being `bsSpotPolyDw n w` (`bsSpotPolyDw_relation` closes it). -/
private lemma hasDerivAt_ladder_pde_closed {K r σ : ℝ} (hσ : 0 < σ) (n : ℕ) {s τ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (bsd1 s K r σ t)
          * (bsSpotPoly n (σ * Real.sqrt t)).eval (bsd1 s K r σ t)
          / (s * σ * Real.sqrt t) ^ (n + 1))
      (σ ^ 2 / 2 * s ^ 2 * (gaussianPDFReal 0 1 (bsd1 s K r σ τ)
            * (bsSpotPoly (n + 2) (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
            / (s * σ * Real.sqrt τ) ^ (n + 3))
        + (r + ((n : ℝ) + 2) * σ ^ 2) * s * (gaussianPDFReal 0 1 (bsd1 s K r σ τ)
            * (bsSpotPoly (n + 1) (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
            / (s * σ * Real.sqrt τ) ^ (n + 2))
        + ((n : ℝ) + 1) * (((n : ℝ) + 2) * σ ^ 2 / 2 + r) * (gaussianPDFReal 0 1 (bsd1 s K r σ τ)
            * (bsSpotPoly n (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
            / (s * σ * Real.sqrt τ) ^ (n + 1))) τ := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 < u ∧ τ = u ^ 2 :=
    ⟨Real.sqrt τ, Real.sqrt_pos.2 hτ, (Real.sq_sqrt hτ.le).symm⟩
  have hu0 : u ≠ 0 := hu.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hsq : Real.sqrt (u ^ 2) = u := Real.sqrt_sq hu.le
  have hd := hasDerivAt_bsd1_tau s K r σ hσ hτ
  have hsqrt := Real.hasDerivAt_sqrt hτ.ne'
  have hw : HasDerivAt (fun t : ℝ ↦ σ * Real.sqrt t) (σ * (1 / (2 * Real.sqrt (u ^ 2)))) (u ^ 2) :=
    hsqrt.const_mul σ
  have hD : HasDerivAt (fun t : ℝ ↦ s * σ * Real.sqrt t)
      (s * σ * (1 / (2 * Real.sqrt (u ^ 2)))) (u ^ 2) :=
    hsqrt.const_mul (s * σ)
  have hP := hasDerivAt_eval_bsSpotPoly n (a := fun t ↦ bsd1 s K r σ t)
    (b := fun t ↦ σ * Real.sqrt t) hd hw
  have hphi := (hasDerivAt_gaussianPDFReal_zero_one (bsd1 s K r σ (u ^ 2))).comp (u ^ 2) hd
  have hN := hphi.mul hP
  have hDen := hD.pow (n + 1)
  have hne : (s * σ * Real.sqrt (u ^ 2)) ^ (n + 1) ≠ 0 := by
    rw [hsq]
    positivity
  have hq := hN.div hDen hne
  refine hq.congr_deriv ?_
  have hx : bsd1 s K r σ (u ^ 2) * (σ * u) = Real.log (s / K) + (r + σ ^ 2 / 2) * u ^ 2 := by
    rw [bsd1, hsq]
    field_simp
  have hrel := congrArg (Polynomial.eval (bsd1 s K r σ (u ^ 2)))
    (bsSpotPolyDw_relation n (σ * u))
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_one] at hrel
  have hPw : (bsSpotPolyDw n (σ * u)).eval (bsd1 s K r σ (u ^ 2))
      = ((bsSpotPoly (n + 2) (σ * u)).eval (bsd1 s K r σ (u ^ 2))
          + (bsd1 s K r σ (u ^ 2) + (2 * (n : ℝ) + 3) * (σ * u))
            * (bsSpotPoly (n + 1) (σ * u)).eval (bsd1 s K r σ (u ^ 2))
          + ((n : ℝ) + 1) * (1 + σ * u * bsd1 s K r σ (u ^ 2) + ((n : ℝ) + 1) * (σ * u) ^ 2)
            * (bsSpotPoly n (σ * u)).eval (bsd1 s K r σ (u ^ 2))) / (σ * u) := by
    rw [eq_div_iff (by positivity)]
    linarith [hrel]
  have hL : Real.log (s / K) = bsd1 s K r σ (u ^ 2) * (σ * u) - (r + σ ^ 2 / 2) * u ^ 2 := by
    linarith [hx]
  simp only [Function.comp, Pi.pow_apply, Pi.mul_apply, hsq]
  rw [derivative_bsSpotPoly]
  simp only [eval_add, eval_mul, eval_X, eval_C, hPw, hL]
  push_cast
  field_simp
  ring

/-- **The differentiated Black–Scholes PDE at every order**: differentiating the Black–Scholes PDE
`k` times in the spot (Leibniz's rule on `s² ∂_S²V` and `s ∂_S V`) and reading it in the time to
maturity, the map `t ↦ ∂_S^{k+1} V(·, t)(s)` solves

  `∂_τ ∂_S^{k+1} V = ½σ²s² ∂_S^{k+3}V + (r + (k+1)σ²) s ∂_S^{k+2}V + k((k+1)σ²/2 + r) ∂_S^{k+1}V`,

with the spot derivatives as `iteratedDeriv` of the price (their closed forms are the ladder,
`iteratedDeriv_add_two_bsCallFormula_eq_spotPoly`). This is the differentiated equation (17) of
Gocsei–Sahel's Appendix A read in the time to maturity `τ` (the source differentiates in calendar
time `t`, so `∂_τ = −∂_t`): `k = 0` is the delta level (`∂_τ ∂_S V = ½σ²s² ∂_S³V + (r + σ²)s ∂_S²V`)
and `k = 1` the gamma level. The proof for `k ≥ 1` differentiates the ladder's closed form in `τ`,
through `d₁` and through `w = σ√τ`, the `w`-derivative of the polynomial `P_{k−1}` being
`bsSpotPolyDw` (`bsSpotPolyDw_relation`). -/
theorem hasDerivAt_iteratedDeriv_bsCallFormula_pde (k : ℕ) {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) {s
  τ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ iteratedDeriv (k + 1) (fun u ↦ bsCallFormula K r σ u t) s)
      (σ ^ 2 / 2 * s ^ 2 * iteratedDeriv (k + 3) (fun u ↦ bsCallFormula K r σ u τ) s
        + (r + ((k : ℝ) + 1) * σ ^ 2) * s * iteratedDeriv (k + 2) (fun u ↦ bsCallFormula K r σ u τ)
          s
        + (k : ℝ) * (((k : ℝ) + 1) * σ ^ 2 / 2 + r)
          * iteratedDeriv (k + 1) (fun u ↦ bsCallFormula K r σ u τ) s) τ := by
  cases k with
  | zero => simpa using hasDerivAt_delta_bsCallFormula_pde hK hσ hs hτ
  | succ n =>
    have h4 : iteratedDeriv (n + 1 + 3) (fun u ↦ bsCallFormula K r σ u τ) s
        = gaussianPDFReal 0 1 (bsd1 s K r σ τ)
            * (bsSpotPoly (n + 2) (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
            / (s * σ * Real.sqrt τ) ^ (n + 3) :=
      iteratedDeriv_add_two_bsCallFormula_eq_spotPoly (n + 2) hK hσ hτ hs
    have h3 : iteratedDeriv (n + 1 + 2) (fun u ↦ bsCallFormula K r σ u τ) s
        = gaussianPDFReal 0 1 (bsd1 s K r σ τ)
            * (bsSpotPoly (n + 1) (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
            / (s * σ * Real.sqrt τ) ^ (n + 2) :=
      iteratedDeriv_add_two_bsCallFormula_eq_spotPoly (n + 1) hK hσ hτ hs
    have h2 : iteratedDeriv (n + 1 + 1) (fun u ↦ bsCallFormula K r σ u τ) s
        = gaussianPDFReal 0 1 (bsd1 s K r σ τ)
            * (bsSpotPoly n (σ * Real.sqrt τ)).eval (bsd1 s K r σ τ)
            / (s * σ * Real.sqrt τ) ^ (n + 1) :=
      iteratedDeriv_add_two_bsCallFormula_eq_spotPoly n hK hσ hτ hs
    have hev : (fun t ↦ iteratedDeriv (n + 1 + 1) (fun u ↦ bsCallFormula K r σ u t) s)
        =ᶠ[𝓝 τ] fun t ↦ gaussianPDFReal 0 1 (bsd1 s K r σ t)
          * (bsSpotPoly n (σ * Real.sqrt t)).eval (bsd1 s K r σ t)
          / (s * σ * Real.sqrt t) ^ (n + 1) :=
      (eventually_gt_nhds hτ).mono fun t ht ↦
        iteratedDeriv_add_two_bsCallFormula_eq_spotPoly n hK hσ ht hs
    refine ((hasDerivAt_ladder_pde_closed (K := K) (r := r) hσ n hs hτ).congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [h4, h3, h2]
    push_cast
    ring

/-! ### The ladder for the call's market price -/

/-- **The ladder for the market price**: in the Black–Scholes market of a pre-Brownian motion `W`
with physical drift `m`, the `k+2`-th spot derivative of the European call's market price — its
price under the Girsanov pricing measure of `θ = (m − r)/σ`, read as a function of the spot — is
the same closed form as the ladder for the formula
(`iteratedDeriv_add_two_bsCallFormula_eq_spotPoly`):
the price is the Black–Scholes formula at the horizon `T` at every positive spot
(`price_europeanCall_constGirsanovMeasure`), so the ladder transports to the price verbatim. -/
theorem iteratedDeriv_add_two_price_eq_spotPoly {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {m r σ K : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {T H : ℝ≥0} (hTH : T ≤ H) (hT : 0 < (T : ℝ)) (k : ℕ) {S₀ : ℝ} (hS₀ : 0 < S₀) :
    iteratedDeriv (k + 2)
        (fun S ↦ (Contracts.BlackScholes.market μ hWmeas S m r σ).price
          (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (Contracts.europeanCall K T)) S₀
      = gaussianPDFReal 0 1 (bsd1 S₀ K r σ T)
          * (bsSpotPoly k (σ * Real.sqrt T)).eval (bsd1 S₀ K r σ T)
          / (S₀ * σ * Real.sqrt T) ^ (k + 1) :=
  iteratedDeriv_add_two_eq_form hK hσ hT
    (fun _y hy ↦ hasDerivAt_marketPrice_S hW hWmeas hTH hy hK hσ hT) k S₀ hS₀

end MathFinLib
