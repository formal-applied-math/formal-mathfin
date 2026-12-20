/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Forwards.Black76

public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.Dividends
public import MathFinLib.Models.BlackScholes.HigherGreeks

/-!
# Black-76 Greeks

For the Black-76 futures call price `V_B(F, σ, T) = e^{-rT} · [F Φ(d₁) − K Φ(d₂)]`
with `d_i = bsdi F K 0 σ T` (i.e., zero drift), the Greeks are simply the BS
Greeks evaluated at `r = 0` and post-multiplied by the discount factor `e^{-rT}`:

* `hasDerivAt_black76CallFormula_F` — δ = e^{-rT} · Φ(d₁).
* `hasDerivAt_deriv_black76CallFormula_F` — γ = e^{-rT} · ϕ(d₁) / (F σ √T), the discount factor
  carried through the Black–Scholes gamma.
* `hasDerivAt_deriv_deriv_black76CallFormula_F` — speed = e^{-rT} · (-ϕ(d₁) (d₁ + σ√T) / (F² σ² T)).
* `hasDerivAt_black76CallFormula_sigma` — vega = e^{-rT} · F · ϕ(d₁) · √T.

## Main definitions

* `black76CallFormula`: the Black-76 futures call price `e^{−rT}·bsCallFormula(K, 0, σ, F, T)`
  as a function of `(F, σ, T)` and the discount rate `r`.

## Main results

* `hasDerivAt_black76CallFormula_F`: delta, `∂_F V_B = e^{−rT} Φ(d₁)`.
* `hasDerivAt_deriv_black76CallFormula_F`: gamma, `∂²_F V_B = e^{−rT} ϕ(d₁) / (F σ √T)`.
* `hasDerivAt_deriv_deriv_black76CallFormula_F`: speed, the third `F`-derivative of `V_B`.
* `hasDerivAt_black76CallFormula_sigma`: vega, `∂_σ V_B = e^{−rT} F ϕ(d₁) √T`.
* `hasDerivAt_black76CallFormula_r`: rho, `∂_r V_B = −T · V_B`.
* `hasDerivAt_black76CallFormula_T`: the `T`-derivative of `V_B`,
  `−r V_B + e^{−rT} σ F ϕ(d₁) / (2√T)`.
* `black76CallFormula_eq_bsDivCallFormula`: at the cost-of-carry forward `F = S e^{(r−q)T}` the
  futures call prices exactly as the dividend-adjusted spot call: the call case of the
  equivalence of European futures and spot options when the futures matures with the option.
* `hasDerivAt_black76CallFormula_spot`: the futures call's spot sensitivity is `e^{(r−q)T}`
  times its futures delta, the carry factor in Hull's remark that a futures contract on an
  asset paying a yield `q` has `e^{(r−q)T}` times the delta of a spot contract.
* `black76CallPrice_eq_bsDivCallPrice` compares the canonical values through the same prepaid
  forward at `T ≥ 0`. `hasDerivAt_black76CallPrice_spot` gives the carry-adjusted delta of that
  futures call value.

These hold for `K, σ, F, T > 0` (rho for all reals); `black76CallFormula_eq_bsDivCallFormula`
for `K, S > 0` and `hasDerivAt_black76CallFormula_spot` for `K, σ, S, T > 0`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §§18.3 and 18.8
  (futures and spot options at a common maturity) and §19.12 (the carry factor).

## Tags

Black-76 model, futures option, delta, gamma, vega, speed, option sensitivities, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

/-- **Black-76 delta**: `∂_F V_B = e^{-rT} · Φ(d₁)`. -/
lemma hasDerivAt_black76CallFormula_F {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (fun f ↦ black76CallFormula K σ r f T)
      (Real.exp (-(r * T)) * Phi (bsd1 F K 0 σ T)) F :=
  (hasDerivAt_bsCallFormula_S (r := 0) hK hσ hF hT).const_mul (Real.exp (-(r * T)))

/-- The Black-76 price is the discount factor times a zero-drift Black–Scholes call, so its
`F`-derivative is the discount times the call's (`deriv_const_mul_field'`). -/
private lemma deriv_black76CallFormula_F {K σ : ℝ} (r T : ℝ) :
    (deriv fun f ↦ black76CallFormula K σ r f T)
      = fun f ↦ Real.exp (-(r * T)) * deriv (fun f ↦ bsCallFormula K 0 σ f T) f :=
  deriv_const_mul_field' _

/-- **Black-76 gamma**: `∂²V_B/∂F² = e^{-rT} · ϕ(d₁) / (F σ √T)`, for the price itself: the
discount factor rides through the derivative (`deriv_black76CallFormula_F`) on the genuine
gamma of the zero-drift Black–Scholes call (`hasDerivAt_deriv_bsCallFormula_S`). -/
theorem hasDerivAt_deriv_black76CallFormula_F {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (deriv fun f ↦ black76CallFormula K σ r f T)
      (Real.exp (-(r * T)) * gaussianPDFReal 0 1 (bsd1 F K 0 σ T) / (F * σ * Real.sqrt T)) F := by
  rw [deriv_black76CallFormula_F]
  exact ((hasDerivAt_deriv_bsCallFormula_S (r := 0) hK hσ hF hT).const_mul _).congr_deriv
    (by unfold bsGamma; ring)

/-- **Black-76 speed**: `∂³V_B/∂F³ = e^{-rT} · (-ϕ(d₁) (d₁ + σ√T) / (F² σ² T))`, for the
price itself: the discount factor rides through both derivatives (`deriv_black76CallFormula_F`,
`deriv_const_mul_field'`) onto the genuine speed of the zero-drift Black–Scholes call
(`hasDerivAt_deriv_deriv_bsCallFormula_S`). -/
theorem hasDerivAt_deriv_deriv_black76CallFormula_F {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (deriv (deriv fun f ↦ black76CallFormula K σ r f T))
      (Real.exp (-(r * T)) * -(gaussianPDFReal 0 1 (bsd1 F K 0 σ T) *
        (bsd1 F K 0 σ T + σ * Real.sqrt T) / (F ^ 2 * σ ^ 2 * T))) F := by
  rw [deriv_black76CallFormula_F, deriv_const_mul_field']
  exact (hasDerivAt_deriv_deriv_bsCallFormula_S (r := 0) hK hσ hF hT).const_mul _

/-- **Black-76 vega**: `∂_σ V_B = e^{-rT} · F · ϕ(d₁) · √T`. -/
lemma hasDerivAt_black76CallFormula_sigma {K : ℝ} (hK : 0 < K) (r : ℝ)
    {F σ T : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < T) :
    HasDerivAt (fun s ↦ black76CallFormula K s r F T)
      (Real.exp (-(r * T)) * F * gaussianPDFReal 0 1 (bsd1 F K 0 σ T) * Real.sqrt T) σ := by
  have h_bs := hasDerivAt_bsCallFormula_sigma (r := 0) hK hF hσ hT
  unfold bsVega at h_bs
  have h := h_bs.const_mul (Real.exp (-(r * T)))
  convert h using 1 <;> try rfl
  ring

/-- **Black-76 rho**: `∂_r V_B = -T · V_B`.

`V_B = e^{-rT} · bsCallFormula(K, 0, σ, F, T)`; the inner bsCallFormula is `r`-independent
(zero-drift
futures setup), so only the discount factor contributes. Clean closed form. -/
lemma hasDerivAt_black76CallFormula_r (K σ F T : ℝ) (r : ℝ) :
    HasDerivAt (fun r' ↦ black76CallFormula K σ r' F T)
      (-T * black76CallFormula K σ r F T) r := by
  have h_neg : HasDerivAt (fun r' : ℝ ↦ -(r' * T)) (-T) r := by
    have h := (hasDerivAt_id r).mul_const T
    convert h.neg using 1 <;> first | rfl | ring
  have h_exp : HasDerivAt (fun r' : ℝ ↦ Real.exp (-(r' * T)))
      (Real.exp (-(r * T)) * (-T)) r := h_neg.exp
  have h := h_exp.mul_const (bsCallFormula K 0 σ F T)
  unfold black76CallFormula
  convert h using 1
  ring

/-- **Black-76 theta** (`∂_T` form): `∂_T V_B = -r · V_B + e^{-rT} · σ · F · ϕ(d₁) / (2√T)`.

Product rule on `V_B = e^{-rT} · bsCallFormula(K, 0, σ, F, T)`:
* `∂_T e^{-rT} = -r · e^{-rT}`
* `∂_T bsCallFormula(K, 0, σ, F, T) = σ · F · ϕ(d₁) / (2√T)` from `hasDerivAt_bsCallFormula_tau` at
`r = 0`. -/
lemma hasDerivAt_black76CallFormula_T {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (fun t ↦ black76CallFormula K σ r F t)
      (-r * black76CallFormula K σ r F T +
        Real.exp (-(r * T)) *
          (σ * F * gaussianPDFReal 0 1 (bsd1 F K 0 σ T) / (2 * Real.sqrt T))) T := by
  have h_neg : HasDerivAt (fun t : ℝ ↦ -(r * t)) (-r) T := by
    have h := (hasDerivAt_id T).const_mul r
    convert h.neg using 1 <;> first | rfl | ring
  have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(r * t)))
      (Real.exp (-(r * T)) * (-r)) T := h_neg.exp
  have h_bsCallFormula := hasDerivAt_bsCallFormula_tau (r := 0) hK hσ hF hT
  have h := h_exp.mul h_bsCallFormula
  unfold black76CallFormula
  convert h using 1
  simp
  ring

/-- The forward derivative of the Black-76 call value. -/
theorem hasDerivAt_black76CallPrice_F {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (fun f ↦ black76CallPrice K σ r f T)
      (Real.exp (-(r * T)) * Phi (bsd1 F K 0 σ T)) F :=
  (hasDerivAt_black76CallFormula_F hK hσ r hF hT).congr_of_eventuallyEq <|
    (eventually_gt_nhds hF).mono fun _ hp ↦ black76CallPrice_eq_formula hp hK hσ hT

/-- The second forward derivative of the Black-76 call value. -/
theorem hasDerivAt_deriv_black76CallPrice_F {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (deriv fun f ↦ black76CallPrice K σ r f T)
      (Real.exp (-(r * T)) * gaussianPDFReal 0 1 (bsd1 F K 0 σ T) / (F * σ * Real.sqrt T)) F := by
  refine (hasDerivAt_deriv_black76CallFormula_F hK hσ r hF hT).congr_of_eventuallyEq ?_
  have hEq : (fun f ↦ black76CallPrice K σ r f T) =ᶠ[𝓝 F]
      (fun f ↦ black76CallFormula K σ r f T) :=
    (eventually_gt_nhds hF).mono fun _ hp ↦ black76CallPrice_eq_formula hp hK hσ hT
  exact hEq.deriv

/-- The third forward derivative of the Black-76 call value. -/
theorem hasDerivAt_deriv_deriv_black76CallPrice_F {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (deriv (deriv fun f ↦ black76CallPrice K σ r f T))
      (Real.exp (-(r * T)) * -(gaussianPDFReal 0 1 (bsd1 F K 0 σ T) *
        (bsd1 F K 0 σ T + σ * Real.sqrt T) / (F ^ 2 * σ ^ 2 * T))) F := by
  refine (hasDerivAt_deriv_deriv_black76CallFormula_F hK hσ r hF hT).congr_of_eventuallyEq ?_
  have hEq : (fun f ↦ black76CallPrice K σ r f T) =ᶠ[𝓝 F]
      (fun f ↦ black76CallFormula K σ r f T) :=
    (eventually_gt_nhds hF).mono fun _ hp ↦ black76CallPrice_eq_formula hp hK hσ hT
  exact hEq.deriv.deriv

/-- The volatility derivative of the Black-76 call value. -/
theorem hasDerivAt_black76CallPrice_sigma {K : ℝ} (hK : 0 < K) (r : ℝ)
    {F σ T : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hT : 0 < T) :
    HasDerivAt (fun s ↦ black76CallPrice K s r F T)
      (Real.exp (-(r * T)) * F * gaussianPDFReal 0 1 (bsd1 F K 0 σ T) * Real.sqrt T) σ :=
  (hasDerivAt_black76CallFormula_sigma hK r hF hσ hT).congr_of_eventuallyEq <|
    (eventually_gt_nhds hσ).mono fun _ hp ↦ black76CallPrice_eq_formula hF hK hp hT

/-- The maturity derivative of the Black-76 call value. -/
theorem hasDerivAt_black76CallPrice_T {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (r : ℝ)
    {F T : ℝ} (hF : 0 < F) (hT : 0 < T) :
    HasDerivAt (fun t ↦ black76CallPrice K σ r F t)
      (-r * black76CallPrice K σ r F T +
        Real.exp (-(r * T)) *
          (σ * F * gaussianPDFReal 0 1 (bsd1 F K 0 σ T) / (2 * Real.sqrt T))) T := by
  rw [black76CallPrice_eq_formula hF hK hσ hT]
  exact (hasDerivAt_black76CallFormula_T hK hσ r hF hT).congr_of_eventuallyEq <|
    (eventually_gt_nhds hT).mono fun _ hp ↦ black76CallPrice_eq_formula hF hK hσ hp

/-- Only the discount factor contributes to the rate derivative of the Black-76 call value. -/
theorem hasDerivAt_black76CallPrice_r (K σ F T r : ℝ) :
    HasDerivAt (fun r' ↦ black76CallPrice K σ r' F T)
      (-(T.toNNReal : ℝ) * black76CallPrice K σ r F T) r := by
  simp only [black76CallPrice_eq_discounted_call]
  have hExp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x * T.toNNReal)))
      (Real.exp (-(r * T.toNNReal)) * -(T.toNNReal : ℝ)) r := by
    simpa only [Pi.neg_apply, id_eq, one_mul] using
      ((hasDerivAt_id r).mul_const (T.toNNReal : ℝ)).neg.exp
  simpa only [mul_left_comm (Real.exp (-(r * T.toNNReal))), mul_assoc] using
    hExp.mul_const (bsCallPrice K 0 σ F T)

/-! ### The futures call against the spot call -/

/-- Discounting the carry factor gives the dividend discount factor. -/
private lemma exp_carry_mul_discount (r q T : ℝ) :
    Real.exp ((r - q) * T) * Real.exp (-(r * T)) = Real.exp (-(q * T)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The `d₁` argument is invariant under reading the spot through the cost-of-carry forward:
`d₁(S e^{(r−q)T}, K, 0, σ, T) = d₁(S, K, r−q, σ, T)`, by the log-algebra bridge
`log_SexpNegQ_div_KexpNegR`. -/
private lemma bsd1_mul_exp {S K r q σ : ℝ} (hK : 0 < K) {T : ℝ} (hS : 0 < S) :
    bsd1 (S * Real.exp ((r - q) * T)) K 0 σ T = bsd1 S K (r - q) σ T := by
  have hlog : Real.log (S * Real.exp ((r - q) * T) / K)
      = Real.log (S / K) + (r - q) * T := by
    have harg : S * Real.exp ((r - q) * T) / K
        = S * Real.exp (-(q * T)) / (K * Real.exp (-(r * T))) := by
      rw [div_eq_div_iff hK.ne' (mul_ne_zero hK.ne' (Real.exp_ne_zero _)),
        ← exp_carry_mul_discount r q T]
      ring
    rw [harg]
    exact log_SexpNegQ_div_KexpNegR S K r q T hS hK
  rw [bsd1, bsd1, hlog]
  ring

/-- The same invariance for the `d₂` argument. -/
private lemma bsd2_mul_exp {S K r q σ : ℝ} (hK : 0 < K) {T : ℝ} (hS : 0 < S) :
    bsd2 (S * Real.exp ((r - q) * T)) K 0 σ T = bsd2 S K (r - q) σ T := by
  rw [bsd2, bsd2, bsd1_mul_exp hK hS]

/-- **European futures and spot calls are equivalent at a common maturity**: the Black-76
futures call at the cost-of-carry forward `F = S e^{(r−q)T}` prices exactly as the
dividend-adjusted spot call `bsDivCallFormula K r q σ S T`. -/
theorem black76CallFormula_eq_bsDivCallFormula {K r q σ : ℝ} (hK : 0 < K)
    {S T : ℝ} (hS : 0 < S) :
    black76CallFormula K σ r (S * Real.exp ((r - q) * T)) T
      = bsDivCallFormula K r q σ S T := by
  have he1 : Real.exp (-(r * T)) * Real.exp ((r - q) * T) = Real.exp (-(q * T)) := by
    rw [mul_comm, exp_carry_mul_discount]
  have he2 : Real.exp (-(q * T)) * Real.exp (-((r - q) * T)) = Real.exp (-(r * T)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he0 : Real.exp (-(0 * T)) = 1 := by
    rw [zero_mul, neg_zero, Real.exp_zero]
  rw [black76CallFormula, bsDivCallFormula, bsCallFormula, bsCallFormula,
    bsd1_mul_exp hK hS, bsd2_mul_exp hK hS, he0]
  linear_combination
    S * Phi (bsd1 S K (r - q) σ T) * he1 + K * Phi (bsd2 S K (r - q) σ T) * he2

/-- **The futures call's spot sensitivity is `e^{(r−q)T}` times its futures delta**:
differentiating the Black-76 price along the cost-of-carry forward `F = S e^{(r−q)T}` composes
the futures delta `hasDerivAt_black76CallFormula_F` with the carry factor `e^{(r−q)T}`, the
ratio of a futures contract's delta to a spot contract's for an asset paying a yield `q`. -/
theorem hasDerivAt_black76CallFormula_spot {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    HasDerivAt (fun s ↦ black76CallFormula K σ r (s * Real.exp ((r - q) * T)) T)
      (Real.exp ((r - q) * T) *
        (Real.exp (-(r * T)) * Phi (bsd1 (S * Real.exp ((r - q) * T)) K 0 σ T))) S := by
  have hFs : HasDerivAt (fun s : ℝ ↦ s * Real.exp ((r - q) * T))
      (Real.exp ((r - q) * T)) S := by
    simpa using (hasDerivAt_id S).mul_const (Real.exp ((r - q) * T))
  convert (hasDerivAt_black76CallFormula_F hK hσ r (F := S * Real.exp ((r - q) * T))
    (mul_pos hS (Real.exp_pos _)) hT).comp S hFs using 1
  · funext s
    simp only [Function.comp_apply, mul_comm]
  · ring

/-- At a common nonnegative maturity the cost-of-carry futures call and the dividend-adjusted
spot call are the same Garman value, with prepaid forward `S e^{−qT}`. -/
theorem black76CallPrice_eq_bsDivCallPrice {K r q σ S T : ℝ} (hT : 0 ≤ T) :
    black76CallPrice K σ r (S * Real.exp ((r - q) * T)) T = bsDivCallPrice K r q σ S T := by
  simp only [black76CallPrice, bsDivCallPrice, Real.coe_toNNReal _ hT, mul_assoc,
    exp_carry_mul_discount]

/-- The spot derivative of the canonical Black-76 call value along the cost-of-carry forward. -/
theorem hasDerivAt_black76CallPrice_spot {K r q σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    HasDerivAt (fun s ↦ black76CallPrice K σ r (s * Real.exp ((r - q) * T)) T)
      (Real.exp ((r - q) * T) *
        (Real.exp (-(r * T)) * Phi (bsd1 (S * Real.exp ((r - q) * T)) K 0 σ T))) S :=
  (hasDerivAt_black76CallFormula_spot hK hσ hS hT).congr_of_eventuallyEq <|
    (eventually_gt_nhds hS).mono fun _ hs ↦
      black76CallPrice_eq_formula (mul_pos hs (Real.exp_pos _)) hK hσ hT

end MathFinLib
