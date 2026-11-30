/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.HigherGreeks
public import MathFin.Models.BlackScholes.Market
public import MathFin.Models.BlackScholes.PDE
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The spot-derivative ladder of the Black–Scholes call

For every `k`, the `k`-th spot derivative of the Black–Scholes call price is explicit. With
`w = σ√τ` and `d₁ = d₁(S, K, r, σ, τ)`, the derivatives beyond the delta are

  `∂_S^k V = ϕ(d₁) · P_{k−2}(d₁, w) / (s w)^{k−1}`  (`iteratedDeriv_add_two_bsV_eq_spotPoly`),

where `P_0 = 1` and `P_{j+1} = ∂_x P_j − (x + (j+1) w) P_j` (`bsSpotPoly`). The ladder is built by
one induction: the derivative of the `k`-th closed form is the `(k+1)`-th, the recursion for `P`
absorbing both the chain rule through `d₁` and the derivative of the power `(s w)^{−k}`.

Differentiating the Black–Scholes PDE `k` times in the spot gives the differentiated PDE (the
maturity-time form of Gocsei–Sahel's eq. (17)); the delta and gamma levels are proved here:

  `∂_τ ∂_S V = ½σ²s² ∂_S³V + (r + σ²)s ∂_S²V` (`hasDerivAt_delta_bsV_pde`),
  `∂_τ ∂_S²V = ½σ²s² ∂_S⁴V + (r + 2σ²)s ∂_S³V + (r + σ²) ∂_S²V` (`hasDerivAt_gamma_bsV_pde`).

Through the Black–Scholes market the same ladder is the ladder of the call's market price as a
function of the spot (`iteratedDeriv_add_two_price_eq_spotPoly`).

Not proved here: the differentiated PDE for a symbolic `k` (it needs the `w`-partial derivatives
of `bsSpotPoly`, whose recursion does not close on the `x`-recursion alone), and the martingale
property of the discounted derivative processes.

## Main definitions

* `bsSpotPoly`: the coefficient polynomials of the ladder, `P_0 = 1`,
  `P_{j+1} x w = ∂_x P_j x w − (x + (j+1) w) P_j x w`.

## Main results

* `iteratedDeriv_add_two_bsV_eq_spotPoly`: the closed form of the `k`-th spot derivative, for
  every `k ≥ 2`.
* `iteratedDeriv_one_bsV_eq_delta`: the first rung, `∂_S V = Φ(d₁)`.
* `hasDerivAt_spotPolyLadder`: the ladder step, the derivative of one closed form is the next.
* `hasDerivAt_delta_bsV_pde`, `hasDerivAt_gamma_bsV_pde`: the differentiated PDE at the delta and
  gamma levels.
* `iteratedDeriv_add_two_price_eq_spotPoly`: the ladder for the call's market price in the
  Black–Scholes market.

## References

* [A. Gocsei, F. Sahel, *Analysis of the sensitivity to discrete dividends: A new approach for
  pricing vanillas*][GocseiSahel2010], Appendix A, eq. (17)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 19.4

## Tags

Black–Scholes PDE, spot derivatives, higher-order Greeks, differentiated equation, ladder,
MSC 91G20, MSC 35K10, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

/-! ### The coefficient polynomials -/

/-- The coefficient polynomials of the spot-derivative ladder: `P_0 = 1` and
`P_{j+1} x w = ∂_x P_j x w − (x + (j+1) w) P_j x w`. The first values are
`P_1 x w = −(x + w)` and `P_2 x w = (x + w)(x + 2 w) − 1`. -/
noncomputable def bsSpotPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _x, _w => 1
  | j + 1, x, w =>
      deriv (fun y ↦ bsSpotPoly j y w) x - (x + (j + 1) * w) * bsSpotPoly j x w

/-- The coefficient polynomials are smooth in the spot argument at every order from four up: the
recursion consumes one order per rung and the base is constant, so the tower closes. -/
private lemma contDiff_bsSpotPoly (j : ℕ) : ∀ (n : ℕ), 4 ≤ n → ∀ {w : ℝ},
    ContDiff ℝ n (fun y ↦ bsSpotPoly j y w) := by
  induction j with
  | zero => intro n _ w; simpa [bsSpotPoly] using contDiff_const (c := (1 : ℝ))
  | succ j ih =>
    intro n hn w
    refine ContDiff.sub (ContDiff.deriv' (ih (n + 1) (Nat.le_succ_of_le hn) (w := w))) ?_
    exact (contDiff_id.add contDiff_const).mul (ih n hn (w := w))

private lemma differentiable_bsSpotPoly (j : ℕ) {w : ℝ} :
    Differentiable ℝ (fun y ↦ bsSpotPoly j y w) :=
  (contDiff_bsSpotPoly j 5 (by norm_num) (w := w)).differentiable (by norm_num)

/-- The ladder step: the derivative of the `j`-th closed form `ϕ(d₁) P_j(d₁, w) / (s w)^{j+1}`
is the `(j+1)`-th closed form. The recursion `P_{j+1} = ∂_x P_j − (x + (j+1) w) P_j` collects the
chain rule through `d₁` and the derivative of the power `(s w)^{−(j+1)}`. -/
private lemma hasDerivAt_spotPolyForm_succ {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    (j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u ↦ gaussianPDFReal 0 1 (bsd1 u K r σ τ)
          * bsSpotPoly j (bsd1 u K r σ τ) (σ * Real.sqrt τ)
          / (u * σ * Real.sqrt τ) ^ (j + 1))
      (gaussianPDFReal 0 1 (bsd1 s K r σ τ) * bsSpotPoly (j + 1) (bsd1 s K r σ τ)
          (σ * Real.sqrt τ) / (s * σ * Real.sqrt τ) ^ (j + 2)) s := by
  have hw0 : σ * Real.sqrt τ ≠ 0 :=
    mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr hτ).ne'
  have hsw : s * σ * Real.sqrt τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs.ne' hσ.ne') (Real.sqrt_pos.mpr hτ).ne'
  have hx : HasDerivAt (fun u ↦ bsd1 u K r σ τ) (1 / (s * σ * Real.sqrt τ)) s :=
    hasDerivAt_bsd1_S (r := r) hK hσ hτ hs
  have hphi : HasDerivAt (fun u ↦ gaussianPDFReal 0 1 (bsd1 u K r σ τ))
      (-(bsd1 s K r σ τ * gaussianPDFReal 0 1 (bsd1 s K r σ τ))
        / (s * σ * Real.sqrt τ)) s :=
    ((hasDerivAt_gaussianPDFReal_zero_one _).comp s hx).congr_deriv (by field_simp)
  have hP : HasDerivAt (fun u ↦ bsSpotPoly j (bsd1 u K r σ τ) (σ * Real.sqrt τ))
      (deriv (fun y ↦ bsSpotPoly j y (σ * Real.sqrt τ)) (bsd1 s K r σ τ)
        / (s * σ * Real.sqrt τ)) s :=
    ((differentiable_bsSpotPoly j _).hasDerivAt.comp s hx).congr_deriv (by field_simp)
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
  simp only [Pi.mul_apply, bsSpotPoly] at hquot ⊢
  convert hquot using 1
  field_simp
  ring

/-! ### The ladder -/

/-- Every higher spot derivative of any function that is pointwise the call price's delta
derivative on `s > 0` is the closed form of the ladder: the rung `j ≥ 2` of
`iteratedDeriv j f` is `ϕ(d₁) P_{j−2}(d₁, w) / (s w)^{j−1}`. One `EventuallyEq.deriv_eq` per
rung, the formula lemmas supplying each derivative. -/
private lemma iteratedDeriv_add_two_eq_form {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, 0 < y → HasDerivAt f (Phi (bsd1 y K r σ τ)) y) :
    ∀ (j : ℕ) (y : ℝ), 0 < y →
      iteratedDeriv (j + 2) f y
        = gaussianPDFReal 0 1 (bsd1 y K r σ τ) * bsSpotPoly j (bsd1 y K r σ τ)
            (σ * Real.sqrt τ) / (y * σ * Real.sqrt τ) ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro y hy
    have hfd : ∀ᶠ z in 𝓝 y, deriv f z = Phi (bsd1 z K r σ τ) :=
      (eventually_gt_nhds hy).mono fun z hz ↦ (hf z hz).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hfd,
      (hasDerivAt_Phi_bsd1_S (r := r) hK hσ hy hτ).deriv]
    simp only [bsSpotPoly, mul_one, pow_one, Nat.zero_add]
  | succ j ih =>
    intro y hy
    have hfd : iteratedDeriv (j + 2) f =ᶠ[𝓝 y] fun z ↦ gaussianPDFReal 0 1 (bsd1 z K r σ τ)
        * bsSpotPoly j (bsd1 z K r σ τ) (σ * Real.sqrt τ) / (z * σ * Real.sqrt τ) ^ (j + 1) :=
      (eventually_gt_nhds hy).mono fun z hz ↦ ih z hz
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hfd,
      (hasDerivAt_spotPolyForm_succ hK hσ hτ j hy).deriv]

/-- **The first rung of the ladder**: the first spot derivative of the call is the delta. -/
theorem iteratedDeriv_one_bsV_eq_delta {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    {s : ℝ} (hs : 0 < s) :
    iteratedDeriv 1 (fun u ↦ bsV K r σ u τ) s = Phi (bsd1 s K r σ τ) := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_bsV_S (r := r) hK hσ hs hτ).deriv

/-- **The spot-derivative ladder**: for every `k ≥ 2`, the `k`-th spot derivative of the
Black–Scholes call is the closed form `ϕ(d₁) P_{k−2}(d₁, w) / (s w)^{k−1}` with `w = σ√τ` and
`P` the coefficient polynomials `bsSpotPoly`. The first values are the Greeks of
`HigherGreeks`: `P_1 x w = −(x + w)` gives the speed, and the rung `k = 1` is the delta. -/
theorem iteratedDeriv_add_two_bsV_eq_spotPoly (k : ℕ) {K r σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv (k + 2) (fun u ↦ bsV K r σ u τ) s
      = gaussianPDFReal 0 1 (bsd1 s K r σ τ) * bsSpotPoly k (bsd1 s K r σ τ)
          (σ * Real.sqrt τ) / (s * σ * Real.sqrt τ) ^ (k + 1) :=
  iteratedDeriv_add_two_eq_form hK hσ hτ (fun _y hy ↦ hasDerivAt_bsV_S (r := r) hK hσ hy hτ) k s hs

/-! ### The differentiated Black–Scholes PDE at the delta and the gamma -/

/-- **The differentiated Black–Scholes PDE at the delta**: differentiating the Black–Scholes PDE
once in the spot and reading it in the time to maturity, the map `t ↦ ∂_S V(·, t)(s)` solves

  `∂_τ ∂_S V = ½σ²s² ∂_S³V + (r + σ²)s ∂_S²V`,

the right-hand side in the closed forms of the ladder (the speed and the gamma). This is the
maturity-time form of the differentiated equation of Gocsei–Sahel (eq. (17) of Appendix A) at
`k = 1`; the source states it in the calendar time `t`, where the left-hand side reads
`−∂_t ∂_S V`. -/
theorem hasDerivAt_delta_bsV_pde {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) {s τ : ℝ} (hs : 0 < s)
    (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ deriv (fun u ↦ bsV K r σ u t) s)
      (σ ^ 2 / 2 * s ^ 2 *
          (-(gaussianPDFReal 0 1 (bsd1 s K r σ τ) * (bsd1 s K r σ τ + σ * Real.sqrt τ))
            / (s * σ * Real.sqrt τ) ^ 2)
        + (r + σ ^ 2) * s
          * (gaussianPDFReal 0 1 (bsd1 s K r σ τ) / (s * σ * Real.sqrt τ))) τ := by
  have hcharm : HasDerivAt (fun t ↦ Phi (bsd1 s K r σ t))
      (gaussianPDFReal 0 1 (bsd1 s K r σ τ)
        * (((r + σ ^ 2 / 2) * τ - Real.log (s / K)) / (2 * σ * τ * Real.sqrt τ))) τ :=
    (hasDerivAt_Phi (bsd1 s K r σ τ)).comp τ (hasDerivAt_bsd1_tau s K r σ hσ hτ)
  refine (hasDerivAt_deriv_param_of_eventually
    ((eventually_gt_nhds hτ).mono fun _ ht ↦ hasDerivAt_bsV_S (r := r) hK hσ hs ht)
    hcharm).congr_deriv ?_
  have hsw : σ * Real.sqrt τ ≠ 0 :=
    mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr hτ).ne'
  have hs0 : s ≠ 0 := hs.ne'
  rw [bsd1]
  field_simp
  rw [Real.sq_sqrt hτ.le]
  ring

/-- The first coefficient polynomial: `P_1 x w = −(x + w)`, so the third spot derivative
(the speed of `HigherGreeks`) reads `−ϕ(d₁)(d₁ + w) / (s w)²`. -/
lemma bsSpotPoly_one (x w : ℝ) : bsSpotPoly 1 x w = -(x + w) := by
  simp only [bsSpotPoly]
  simp

/-- The second coefficient polynomial: `P_2 x w = (x + w)(x + 2 w) − 1`. -/
lemma bsSpotPoly_two (x w : ℝ) : bsSpotPoly 2 x w = (x + w) * (x + 2 * w) - 1 := by
  simp only [bsSpotPoly]
  simp
  ring

/-- **The differentiated Black–Scholes PDE at the gamma**: differentiating the Black–Scholes PDE
twice in the spot and reading it in the time to maturity, the map
`t ↦ ∂_S² V(·, t)(s)` solves

  `∂_τ ∂_S²V = ½σ²s² ∂_S⁴V + (r + 2σ²)s ∂_S³V + (r + σ²) ∂_S²V`,

the right-hand side in the closed forms of the ladder (the fourth derivative through
`P_2 x w = (x + w)(x + 2 w) − 1`, the speed and the gamma). This is the maturity-time form of the
differentiated equation of Gocsei–Sahel (eq. (17) of Appendix A) at `k = 2`. -/
theorem hasDerivAt_gamma_bsV_pde {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) {s τ : ℝ} (hs : 0 < s)
    (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ iteratedDeriv 2 (fun u ↦ bsV K r σ u t) s)
      (σ ^ 2 / 2 * s ^ 2
          * (gaussianPDFReal 0 1 (bsd1 s K r σ τ) * ((bsd1 s K r σ τ + σ * Real.sqrt τ)
              * (bsd1 s K r σ τ + 2 * (σ * Real.sqrt τ)) - 1)
            / (s * σ * Real.sqrt τ) ^ 3)
        + (r + 2 * σ ^ 2) * s
          * (-(gaussianPDFReal 0 1 (bsd1 s K r σ τ) * (bsd1 s K r σ τ + σ * Real.sqrt τ))
            / (s * σ * Real.sqrt τ) ^ 2)
        + (r + σ ^ 2) * (gaussianPDFReal 0 1 (bsd1 s K r σ τ) / (s * σ * Real.sqrt τ))) τ := by
  have hw0 : σ * Real.sqrt τ ≠ 0 :=
    mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr hτ).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hgam : HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (bsd1 s K r σ t)
        / (s * σ * Real.sqrt t))
      (σ ^ 2 / 2 * s ^ 2
          * (gaussianPDFReal 0 1 (bsd1 s K r σ τ) * ((bsd1 s K r σ τ + σ * Real.sqrt τ)
              * (bsd1 s K r σ τ + 2 * (σ * Real.sqrt τ)) - 1)
            / (s * σ * Real.sqrt τ) ^ 3)
        + (r + 2 * σ ^ 2) * s
          * (-(gaussianPDFReal 0 1 (bsd1 s K r σ τ) * (bsd1 s K r σ τ + σ * Real.sqrt τ))
            / (s * σ * Real.sqrt τ) ^ 2)
        + (r + σ ^ 2) * (gaussianPDFReal 0 1 (bsd1 s K r σ τ) / (s * σ * Real.sqrt τ))) τ := by
    have hphi : HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (bsd1 s K r σ t))
        (-(bsd1 s K r σ τ * gaussianPDFReal 0 1 (bsd1 s K r σ τ))
          * (((r + σ ^ 2 / 2) * τ - Real.log (s / K)) / (2 * σ * τ * Real.sqrt τ))) τ :=
      (hasDerivAt_gaussianPDFReal_zero_one (bsd1 s K r σ τ)).comp τ
        (hasDerivAt_bsd1_tau s K r σ hσ hτ)
    have hden : HasDerivAt (fun t ↦ s * σ * Real.sqrt t) (s * σ / (2 * Real.sqrt τ)) τ := by
      have h := (Real.hasDerivAt_sqrt hτ.ne').const_mul σ
      convert h.const_mul s using 1
      field_simp
      ring
    have hquot := hphi.div hden (by positivity)
    have hrel1 : bsd1 s K r σ τ * (σ * Real.sqrt τ)
        = Real.log (s / K) + (r + σ ^ 2 / 2) * τ := by
      rw [bsd1]
      field_simp
    have hrel2 : (σ * Real.sqrt τ) ^ 2 = σ ^ 2 * τ := by
      rw [mul_pow, Real.sq_sqrt hτ.le]
    convert hquot using 1
    · rw [bsd1]
      field_simp
      rw [show Real.sqrt τ ^ 4 = (Real.sqrt τ ^ 2) ^ 2 from by ring, Real.sq_sqrt hτ.le]
      ring
  have hF : ∀ᶠ t in 𝓝 τ, HasDerivAt (fun u ↦ iteratedDeriv 1 (fun v ↦ bsV K r σ v t) u)
      (gaussianPDFReal 0 1 (bsd1 s K r σ t) / (s * σ * Real.sqrt t)) s := by
    filter_upwards [(eventually_gt_nhds hτ)] with t ht
    have h := hasDerivAt_deriv_of_eventually
      ((eventually_gt_nhds hs).mono fun _ hz ↦ hasDerivAt_bsV_S (r := r) hK hσ hz ht)
      (hasDerivAt_Phi_bsd1_S (r := r) hK hσ hs ht)
    rw [← iteratedDeriv_one] at h
    exact h
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_deriv_param_of_eventually hF hgam) ?_
  filter_upwards [(eventually_gt_nhds hτ)] with t ht
  rw [iteratedDeriv_succ]
/-! ### The ladder for the call's market price -/

/-- **The ladder for the market price**: in the Black–Scholes market of a pre-Brownian motion `W`
with physical drift `m`, the `k+2`-th spot derivative of the European call's market price — its
price under the Girsanov pricing measure of `θ = (m − r)/σ`, read as a function of the spot — is
the same closed form as the ladder for the formula (`iteratedDeriv_add_two_bsV_eq_spotPoly`):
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
      = gaussianPDFReal 0 1 (bsd1 S₀ K r σ T) * bsSpotPoly k (bsd1 S₀ K r σ T)
          (σ * Real.sqrt T) / (S₀ * σ * Real.sqrt T) ^ (k + 1) := by
  have hpoint : ∀ S : ℝ, 0 < S → (fun S' ↦ (Contracts.BlackScholes.market μ hWmeas S' m r σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (Contracts.europeanCall K T)) S
      = bsV K r σ S T := by
    intro S hS
    show (Contracts.BlackScholes.market μ hWmeas S m r σ).price
      (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      (Contracts.europeanCall K T) = bsV K r σ S T
    rw [bsV, ← neg_mul]
    exact Contracts.BlackScholes.price_europeanCall_constGirsanovMeasure hW hWmeas (m := m)
      (r := r) hTH hS hK hσ hT
  have hf : ∀ y : ℝ, 0 < y → HasDerivAt
      (fun S ↦ (Contracts.BlackScholes.market μ hWmeas S m r σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (Contracts.europeanCall K T)) (Phi (bsd1 y K r σ T)) y := fun y hy ↦
    (hasDerivAt_bsV_S (r := r) hK hσ hy hT).congr_of_eventuallyEq
      ((eventually_gt_nhds hy).mono fun z hz ↦ hpoint z hz)
  exact iteratedDeriv_add_two_eq_form hK hσ hT hf k S₀ hS₀

end MathFin
