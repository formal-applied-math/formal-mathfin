/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.GSRBond
public import MathFinLib.Models.Rates.HullWhiteBond
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Models.Rates.TimingAdjustment
public import MathFinLib.Models.Rates.CMSContract

/-!
# Jamshidian: bond puts, caplets and swaptions in the Gaussian short-rate models

A put on `P(T₀, T₁)` struck at `k` expiring at `T₀` is worth `P(0, T₀)` times the put's
expectation under the `T₀`-forward measure (`forwardMeasure`, the change of numéraire
`forwardMeasure_price`). In a Gaussian short-rate model the bond is
`P(T₀, T₁) = a·exp(−β r_{T₀})` (`bondPrice_hullWhite`), and `r_{T₀}` stays Gaussian under the
`T₀`-forward measure, its mean shifted by `−Cov(r_{T₀}, ∫₀^{T₀} r)`
(`HullWhite.shortRate_hasLaw_forwardMeasure`; for the two-piece GSR,
`gsrShortRate_hasLaw_forwardMeasure`, both instances of `hasLaw_forwardMeasure_wienerIntegralLp`).
So the bond is lognormal there, and the put is a Black put (`bs_put_formula`) on it:

  `put = k·P(0, T₀)·Φ(−d₂) − P(0, T₁)·Φ(−d₁)`,   `d₁ = (ln(F/k) + s²/2)/s`,   `d₂ = d₁ − s`,

with forward price `F = P(0, T₁)/P(0, T₀)` and `s = B(T₁ − T₀)·sd(r_{T₀})`, the standard
deviation of `ln P(T₀, T₁)`. The forward price needs no computation with the affine coefficients:
it is the mean of the lognormal under `Q^{T₀}` (`discounted_terminal_eq_S0`) and, by the tower
property (`HasBondPrice.integral_discount_mul`), `𝔼^{T₀}[P(T₀, T₁)] = P(0, T₁)/P(0, T₀)`.

* `HasBondPrice.integral_bond_forward` — the forward price of the bond.
* `HasBondPrice.value_bondPut_gaussian` — the put, for a bond that is an exponential of a
  Gaussian under the `T₀`-forward measure.
* `value_bondPut_wiener` — the plumbing once: for an integrated short rate in Wiener
  representation `R T = M T + c T·∫₀ᵀ g_T dB`, the discount factor is integrable, the forward
  measure is a probability measure, and the put is the Gaussian one above.
* `value_bondPut_hullWhite`, `value_bondPut_vasicek` — the Hull–White put, with
  `s = B(T₁ − T₀)·sd(r_{T₀})`, and the Vasicek put as the constant forcing (`integratedRate_const`).
* `value_bondPut_gsr` — the put in the two-piece GSR model: `r_{T₀}` is Gaussian under `Q^{T₀}`
  with the variance `gsrShortRateV` of `Models/Rates/GSRBondPriceAt.lean`, and the coefficient
  `A(T₀, T₁)` of the bond, which depends on `T₀` and `T₁` separately, never enters.
* `value_bondPut_gsr_self` — at one volatility `σ₁ = σ₂` the GSR put is the Vasicek put
  (`zeroCurve_gsr_self`, `gsrShortRateV_self`).
* `value_caplet_hullWhite`, `value_caplet_vasicek`, `value_caplet_gsr` — the caplet of
  `value_caplet_eq_bondPut`, `(1 + δK)` such puts at strike `1/(1 + δK)`.

## The swaption: Jamshidian's decomposition

The library's `payerSwaption` pays `(1 − Σᵢ cᵢ P(T₀, Tᵢ))⁺` at `T₀`, with `cᵢ = Kδ` before the
last date and `cₙ = 1 + Kδ` (`swaptionCoupon`). In a one-factor model every bond `P(T₀, Tᵢ)` is a
decreasing function `Pᵢ(r)` of one state variable, so with `r*` the root of
`Σᵢ cᵢ Pᵢ(r*) = 1` and `Xᵢ = Pᵢ(r*)` the positive part of the sum is the sum of the positive
parts `cᵢ (Xᵢ − Pᵢ(r))⁺`: the swaption is a portfolio of bond puts
(`value_payerSwaption_eq_sum_bondPut`). In the Hull–White model the root exists and is unique for
`Kδ ≥ 0` (`existsUnique_swaption_root_hullWhite`) and each put is priced
(`value_payerSwaption_hullWhite`, `value_payerSwaption_hullWhite_closedForm`). Negative
`Kδ`, where the coupons change sign, and the receiver swaption are not covered.

## What this is, and is not

The measure `μ` is read as the pricing measure and the Wiener representation of the short rate is
the model (as in `bondPrice_vasicek`). The caplet is *not* priced as a Black-76 caplet in these
models: the forward LIBOR `L = (1/P − 1)/δ` of a lognormal bond is a shifted lognormal (a remark,
not a theorem here), so the hypothesis of `value_caplet_black76` is not claimed and not used;
the caplet is `(1 + δK)` bond puts, which are Black puts on the lognormal bond.

## Main definitions

* `swaptionCoupon`: the coupons `cᵢ` of the decomposition, `Kδ` before the last date and `1 + Kδ`
  at it.
* `hullWhiteBondOfRate`: the Hull–White bond price `P(T₀, T)` as a function of the short rate at
  `T₀`.

## Main results

* `HasBondPrice.integral_bond_forward`: under the `T₀`-forward measure, the expectation of the
  bond `X b T₀` is `zeroCurve Q D T₁ / zeroCurve Q D T₀`.
* `HasBondPrice.value_bondPut_gaussian`: if the bond is `a * exp (-(β r))` almost surely under
  the `T₀`-forward measure, with `r` Gaussian of variance `v > 0` there, the put on the bond
  struck at `k` is worth `P(0, T₀) k Φ(-d₂) - P(0, T₁) Φ(-d₁)`, with `d₁`, `d₂` the Black-Scholes
  quantities at forward `P(0, T₁)/P(0, T₀)`, rate `0` and volatility `β√v`.
* `value_bondPut_wiener`: the same price for an integrated short rate in Wiener
  representation `R T = M T + c T * ∫₀ᵀ g_T dB`.
* `value_bondPut_hullWhite`, `value_bondPut_vasicek`: the Hull-White and Vasicek bond
  puts (`σ ≠ 0`, `0 < T₀ < T₁`), with volatility `vasicekBondB κ (T₁ - T₀)` times the standard
  deviation of `r_{T₀}`.
* `value_bondPut_gsr`: the bond put in the two-piece GSR model with volatilities `σ1`, `σ2`.
* `value_bondPut_gsr_self`, `zeroCurve_gsr_self`: at `σ1 = σ2` the GSR zero curve and bond put
  are the Vasicek ones.
* `value_caplet_hullWhite`, `value_caplet_vasicek`, `value_caplet_gsr`: in a
  `BondModel` for each of these models, the caplet is worth `1 + δK` bond puts struck at
  `1/(1 + δK)`, each priced as above. The caplet is not priced as a Black-76 caplet.

* `max_sub_sum_eq_sum_max_sub`, `existsUnique_sum_mul_exp_neg_eq`: Jamshidian's identity
  for decreasing functions of one variable, and the unique root for exponential bonds.
* `value_payerSwaption_eq_sum_bondPut`: in any model with one-factor bonds, the payer swaption
  is worth the portfolio of bond puts struck at the bond prices at the critical state.
* `existsUnique_swaption_root_hullWhite`, `value_payerSwaption_hullWhite`,
  `value_payerSwaption_hullWhite_closedForm`: the critical rate and the price in Hull–White.
* `value_caplet_eq_payerSwaption_one`: a caplet is the one-period payer swaption.

## References

* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.2; section 3.3
* [Jamshidian, *An exact bond option formula*][Jamshidian1989]
* [The QuantLib contributors, *QuantLib*][QuantLib], Gsr model

## Tags

Jamshidian decomposition, bond put, caplet pricing, swaption pricing, Hull–White model,
Vasicek model,
forward measure, Gaussian short rate, MSC 91G30, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFinLib.Contracts

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

section Abstract

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
  {X : ι → ℝ≥0 → Ω → ℝ} {b : ι} {T₀ T₁ : ℝ≥0}

/-- **The forward price of the bond**: under the `T₀`-forward measure (`forwardMeasure` of the bank
account `1/D T₀`), `𝔼^{T₀}[P(T₀, T₁)] = P(0, T₁)/P(0, T₀)`. The tower property turns `D T₁` into
`D T₀ · P(T₀, T₁)`, and the change of numéraire divides by `P(0, T₀)`. -/
theorem HasBondPrice.integral_bond_forward (h : HasBondPrice Q 𝓕 D X b T₀ T₁)
    (hDm : Measurable (D T₀)) (hD0 : Integrable (D T₀) Q) :
    ∫ ω, X b T₀ ω ∂(forwardMeasure Q fun ω ↦ 1 / D T₀ ω)
      = zeroCurve Q D T₁ / zeroCurve Q D T₀ := by
  obtain ⟨hpos, key⟩ := integral_discount_mul_eq_forward h.D_pos hDm hD0 (X b T₀)
  rw [h.integral_discount] at key
  have hz : zeroCurve Q D T₀ = ∫ ω, D T₀ ω ∂Q := rfl
  rw [hz, eq_div_iff hpos.ne', mul_comm]
  exact key

/-- **A put on the bond is a Black put, when the bond is lognormal at the forward measure.** Let
`Q'` be the `T₀`-forward measure and suppose, under it, `r` is Gaussian `N(m, v)` and the bond
price is `P(T₀, T₁) = a·exp(−β r)` with `β > 0`: a lognormal with log-standard-deviation
`s = β√v`. Then the put paying `(k − P(T₀, T₁))⁺` at `T₀` is worth

  `P(0, T₀)·k·Φ(−d₂) − P(0, T₁)·Φ(−d₁)`,   `d₁ = bsd1 F k 0 s 1`,   `d₂ = bsd2 F k 0 s 1`,

with `F = P(0, T₁)/P(0, T₀)` the forward price of the bond. The mean of the lognormal is `F`
(`HasBondPrice.integral_bond_forward`), so the constants `a`, `m` enter only through `s`. -/
theorem HasBondPrice.value_bondPut_gaussian (h : HasBondPrice Q 𝓕 D X b T₀ T₁)
    {Q' : Measure Ω} [IsProbabilityMeasure Q'] (hQ' : Q' = forwardMeasure Q fun ω ↦ 1 / D T₀ ω)
    (hDm : Measurable (D T₀)) (hD0 : Integrable (D T₀) Q) {r : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hv : 0 < v) (hr : HasLaw r (gaussianReal m v) Q') {a β k : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hk : 0 < k) (hP : X b T₀ =ᵐ[Q'] fun ω ↦ a * Real.exp (-(β * r ω))) :
    (bondPut b T₀ k).value Q D X
      = zeroCurve Q D T₀ * k * Phi (-bsd2 (zeroCurve Q D T₁ / zeroCurve Q D T₀) k 0
            (β * Real.sqrt v) 1)
        - zeroCurve Q D T₁ * Phi (-bsd1 (zeroCurve Q D T₁ / zeroCurve Q D T₀) k 0
            (β * Real.sqrt v) 1) := by
  subst hQ'
  set sd : ℝ := Real.sqrt v with hsd_def
  have hsd : 0 < sd := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hsd2 : sd ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  set F₀ : ℝ := a * Real.exp (-(β * m) + β ^ 2 * v / 2) with hF₀
  set Z : Ω → ℝ := fun ω ↦ (-1 * r ω - (-1 * m)) / sd with hZdef
  have hZ : HasLaw Z (gaussianReal 0 1) (forwardMeasure Q fun ω ↦ 1 / D T₀ ω) :=
    hasLaw_sub_div_of_gaussianReal (gaussianReal_const_mul hr (-1)) hsd
      (by rw [NNReal.coe_mul, NNReal.coe_mk, hsd2]; ring)
  have hZmain : BSCallHyp (forwardMeasure Q fun ω ↦ 1 / D T₀ ω) F₀ k 0 (β * sd) 1 Z :=
    ⟨⟨mul_pos ha (Real.exp_pos _), mul_pos hβ hsd, one_pos, hZ⟩, hk⟩
  have hL : X b T₀ =ᵐ[forwardMeasure Q fun ω ↦ 1 / D T₀ ω]
      fun ω ↦ bsTerminal F₀ 0 (β * sd) 1 (Z ω) := hP.mono fun ω hω ↦ by
    have hsZ : β * sd * 1 * Z ω = β * (m - r ω) := by
      simp only [hZdef]; field_simp; ring
    have hs2 : (0 - (β * sd) ^ 2 / 2) * 1 = -(β ^ 2 * v / 2) := by rw [mul_pow, hsd2]; ring
    beta_reduce at hω ⊢
    rw [hω]
    unfold bsTerminal
    rw [Real.sqrt_one, hsZ, hs2, hF₀, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨hpos, key⟩ := integral_discount_mul_eq_forward h.D_pos hDm hD0
    (fun ω ↦ max (k - X b T₀ ω) 0)
  have hF : F₀ = zeroCurve Q D T₁ / zeroCurve Q D T₀ := by
    rw [← h.integral_bond_forward hDm hD0, integral_congr_ae hL]
    simpa using (discounted_terminal_eq_S0 hZmain).symm
  have hput : ∫ ω, max (k - X b T₀ ω) 0 ∂(forwardMeasure Q fun ω ↦ 1 / D T₀ ω)
      = k * Phi (-bsd2 F₀ k 0 (β * sd) 1) - F₀ * Phi (-bsd1 F₀ k 0 (β * sd) 1) := by
    rw [integral_congr_ae (g := fun ω ↦ max (k - bsTerminal F₀ 0 (β * sd) 1 (Z ω)) 0)
      (hL.mono fun ω hω ↦ by simp only [hω])]
    simpa using bs_put_formula hZmain
  simp only [bondPut, Contract.value_pay, Payoff.eval, scenarioAt]
  rw [← key, hput, ← hF]
  have hpos' : 0 < zeroCurve Q D T₀ := hpos
  have h1 : zeroCurve Q D T₁ = zeroCurve Q D T₀ * F₀ := by
    rw [hF]; field_simp [hpos'.ne']
  rw [h1]
  simp only [zeroCurve]
  ring

end Abstract

/-! ### The payer swaption: Jamshidian's decomposition -/

section Decomposition

variable {κι : Type*} {s : Finset κι}

/-- **Jamshidian's identity.** Let the `P i` be decreasing functions of one variable, `c i ≥ 0`,
and `r⋆` a point with `∑ c i · P i r⋆ = K`. Then at every `r` the put on the portfolio is the
portfolio of puts, `(K − ∑ c i · P i r)⁺ = ∑ c i · (P i r⋆ − P i r)⁺`: all the `P i r⋆ − P i r`
have the sign of `r − r⋆`. -/
theorem max_sub_sum_eq_sum_max_sub {c : κι → ℝ} {P : κι → ℝ → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hP : ∀ i ∈ s, Antitone (P i)) {K rstar : ℝ} (hroot : ∑ i ∈ s, c i * P i rstar = K) (r : ℝ) :
    max (K - ∑ i ∈ s, c i * P i r) 0 = ∑ i ∈ s, c i * max (P i rstar - P i r) 0 := by
  rcases le_total r rstar with h | h
  · rw [max_eq_right, Finset.sum_eq_zero]
    · intro i hi
      rw [max_eq_right (sub_nonpos.2 (hP i hi h)), mul_zero]
    · exact sub_nonpos.2 (hroot ▸ Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hP i hi h) (hc i hi))
  · have hle : ∑ i ∈ s, c i * P i r ≤ K := hroot ▸ Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hP i hi h) (hc i hi)
    rw [max_eq_left (sub_nonneg.2 hle), ← hroot, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [max_eq_left (sub_nonneg.2 (hP i hi h)), mul_sub]

/-- **The critical state exists and is unique.** A combination `∑ c i · a i · exp(−β i · r)` with
`c i ≥ 0`, one of them positive, `a i > 0` and `β i > 0` is strictly decreasing from `∞` to `0`,
so it takes each value `K > 0` exactly once. -/
theorem existsUnique_sum_mul_exp_neg_eq {c a β : κι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (ha : ∀ i ∈ s, 0 < a i) (hβ : ∀ i ∈ s, 0 < β i) (hpos : ∃ i ∈ s, 0 < c i) {K : ℝ}
    (hK : 0 < K) : ∃! r : ℝ, ∑ i ∈ s, c i * (a i * Real.exp (-(β i * r))) = K := by
  set f : ℝ → ℝ := fun r ↦ ∑ i ∈ s, c i * (a i * Real.exp (-(β i * r))) with hf
  obtain ⟨j, hj, hcj⟩ := hpos
  have hanti : StrictAnti f := fun x y hxy ↦ by
    have hexp : ∀ i ∈ s, Real.exp (-(β i * y)) < Real.exp (-(β i * x)) := fun i hi ↦
      Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hxy (hβ i hi)))
    exact Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hexp i hi).le (ha i hi).le) (hc i hi))
      ⟨j, hj, mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hexp j hj) (ha j hj)) hcj⟩
  have htop : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have h : ∀ i ∈ s, Filter.Tendsto (fun r ↦ c i * (a i * Real.exp (-(β i * r))))
        Filter.atTop (nhds (c i * (a i * 0))) := fun i hi ↦
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop (hβ i hi))).const_mul (a i)).const_mul (c i)
    simpa using tendsto_finsetSum s h
  have hbot : Filter.Tendsto f Filter.atBot Filter.atTop := by
    have hj' : Filter.Tendsto (fun r ↦ c j * (a j * Real.exp (-(β j * r))))
        Filter.atBot Filter.atTop :=
      ((Real.tendsto_exp_atTop.comp (Filter.tendsto_neg_atBot_atTop.comp
        (Filter.tendsto_id.const_mul_atBot (hβ j hj)))).const_mul_atTop (ha j hj)).const_mul_atTop
        hcj
    refine Filter.tendsto_atTop_mono (fun r ↦ ?_) hj'
    exact Finset.single_le_sum (f := fun i ↦ c i * (a i * Real.exp (-(β i * r))))
      (fun i hi ↦ mul_nonneg (hc i hi) (mul_nonneg (ha i hi).le (Real.exp_pos _).le)) hj
  have hcont : Continuous f := by rw [hf]; fun_prop
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hcont
    (htop.eventually (eventually_le_nhds hK)).exists (hbot.eventually_ge_atTop K).exists
  exact ⟨r, hr, fun y hy ↦ hanti.injective (hy.trans hr.symm)⟩

end Decomposition

/-- The coupon of the payer swaption at the `i`-th date: `Kδ`, plus the unit notional at the last
date `n`. The swaption pays `(1 − ∑ᵢ₌₁ⁿ cᵢ P(T₀, Tᵢ))⁺`. -/
noncomputable def swaptionCoupon (n : ℕ) (δ K : ℝ) (i : ℕ) : ℝ := K * δ + if i = n then 1 else 0

theorem sum_swaptionCoupon_mul {n : ℕ} (hn : 1 ≤ n) (δ K : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, swaptionCoupon n δ K i * f i
      = K * δ * ∑ i ∈ Finset.Icc 1 n, f i + f n := by
  simp [swaptionCoupon, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul,
    Finset.sum_ite_eq', hn]

theorem swaptionCoupon_nonneg {δ K : ℝ} (h : 0 ≤ K * δ) (n i : ℕ) :
    0 ≤ swaptionCoupon n δ K i :=
  add_nonneg h (by split <;> norm_num)

/-- **A payer swaption is a portfolio of bond puts** (Jamshidian), in any model in which the bond
prices at expiry are decreasing functions `P i` of one state variable `r`. With `r⋆` a root of
`∑ cᵢ P i r⋆ = 1` and `cᵢ = swaptionCoupon n δ K i ≥ 0`, the swaption is worth
`∑ cᵢ` puts on the `i`-th bond struck at `P i r⋆`. -/
theorem value_payerSwaption_eq_sum_bondPut {Q : Measure Ω} {D : ℝ≥0 → Ω → ℝ}
    {X : ι → ℝ≥0 → Ω → ℝ} {b : ℕ → ι} {T₀ : ℝ≥0} {n : ℕ} (hn : 1 ≤ n) {δ K : ℝ}
    (hKδ : 0 ≤ K * δ) {r : Ω → ℝ} {P : ℕ → ℝ → ℝ} (hPa : ∀ i ∈ Finset.Icc 1 n, Antitone (P i))
    {rstar : ℝ} (hroot : ∑ i ∈ Finset.Icc 1 n, swaptionCoupon n δ K i * P i rstar = 1)
    (hP : ∀ i ∈ Finset.Icc 1 n, X (b i) T₀ =ᵐ[Q] fun ω ↦ P i (r ω))
    (hint : ∀ i ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ D T₀ ω * max (P i rstar - X (b i) T₀ ω) 0) Q) :
    (payerSwaption b T₀ n δ K).value Q D X
      = ∑ i ∈ Finset.Icc 1 n,
          swaptionCoupon n δ K i * (bondPut (b i) T₀ (P i rstar)).value Q D X := by
  simp only [payerSwaption, bondPut, Contract.value_pay, Payoff.eval, Payoff.eval_obsSum,
    scenarioAt, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i hi ↦ (hint i hi).const_mul _]
  refine integral_congr_ae ?_
  filter_upwards [(Filter.eventually_all_finset _).2 hP] with ω hω
  have hsum : 1 - X (b n) T₀ ω - K * δ * ∑ i ∈ Finset.Icc 1 n, X (b i) T₀ ω
      = 1 - ∑ i ∈ Finset.Icc 1 n, swaptionCoupon n δ K i * P i (r ω) := by
    rw [sum_swaptionCoupon_mul hn, ← Finset.sum_congr rfl hω,
      ← hω n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)]
    ring
  rw [hsum, max_sub_sum_eq_sum_max_sub (fun i _ ↦ swaptionCoupon_nonneg hKδ n i) hPa hroot,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]; ring

/-- **A caplet is the one-period payer swaption.** In a model with bond prices, the caplet on
`L(T₀, T₁)` struck at `K` is worth the payer swaption on the single date `T₁`, both being
`(1 + δK)` puts on `P(T₀, T₁)` struck at `1/(1 + δK)`. -/
theorem value_caplet_eq_payerSwaption_one {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ} {b ℓ : ι} {T₀ T₁ : ℝ≥0}
    {δ K : ℝ} (h : BondModel Q 𝓕 D X b ℓ T₀ T₁ δ) (hK : 0 < 1 + δ * K)
    (hint : Integrable (fun ω ↦ D T₁ ω * (δ * max (X ℓ T₀ ω - K) 0)) Q) :
    (caplet ℓ T₀ T₁ δ K).value Q D X
      = (payerSwaption (fun _ ↦ b) T₀ 1 δ K).value Q D X := by
  rw [value_caplet_eq_bondPut h hK hint]
  simp only [payerSwaption, bondPut, Contract.value_pay, Payoff.eval, Payoff.eval_obsSum,
    scenarioAt, Finset.Icc_self, Finset.sum_singleton, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have e : 1 - X b T₀ ω - K * δ * X b T₀ ω = (1 + δ * K) * (1 / (1 + δ * K) - X b T₀ ω) := by
    rw [mul_sub, mul_one_div_cancel hK.ne']
    ring
  beta_reduce
  rw [e, mul_left_comm, mul_max_of_nonneg _ _ hK.le, mul_zero]

/-! ### The Gaussian short-rate models -/

section GaussianShortRate

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {X : ι → ℝ≥0 → Ω → ℝ} {b : ι}
  {T₀ T₁ : ℝ≥0}

/-- **The bond put for an integrated short rate in Wiener representation.** Let
`R T = M T + c T·∫₀ᵀ g_T dB` for every `T`, so the discount factor `shortRateDiscount R` is
`exp(−R)`. Then the discount factor is integrable and the `T₀`-forward measure, of density
`exp(R T₀)`, is a probability measure; if `r` is Gaussian `N(m, v)` under it and the bond
`P(T₀, T₁)` is a.e. `a·exp(−β r)`, the put is the Black put of
`HasBondPrice.value_bondPut_gaussian`. The Hull–White and GSR puts are its instances. -/
theorem value_bondPut_wiener (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    {R : ℝ≥0 → Ω → ℝ} {M c : ℝ≥0 → ℝ}
    {g : ∀ T : ℝ≥0, Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))}
    (hR : ∀ T ω, R T ω = M T + c T * WienerIntegralL2.wienerIntegralLp B hB T (g T) ω)
    (hb : X b T₀ =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount R) T₀ T₁) {r : Ω → ℝ} {m v : ℝ} (hv : 0 < v)
    (hr : HasLaw r (gaussianReal m v.toNNReal) (forwardMeasure μ fun ω ↦ Real.exp (R T₀ ω)))
    {a β k : ℝ} (ha : 0 < a) (hβ : 0 < β) (hk : 0 < k)
    (hP : bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount R) T₀ T₁ =ᵐ[μ] fun ω ↦ a * Real.exp (-(β * r ω))) :
    (bondPut b T₀ k).value μ (shortRateDiscount R) X
      = zeroCurve μ (shortRateDiscount R) T₀ * k
          * Phi (-bsd2 (zeroCurve μ (shortRateDiscount R) T₁ / zeroCurve μ (shortRateDiscount R) T₀)
            k 0 (β * Real.sqrt v) 1)
        - zeroCurve μ (shortRateDiscount R) T₁
          * Phi (-bsd1 (zeroCurve μ (shortRateDiscount R) T₁ / zeroCurve μ (shortRateDiscount R) T₀)
            k 0 (β * Real.sqrt v) 1) := by
  have hRm (T : ℝ≥0) : Measurable (R T) := by
    rw [show R T = _ from funext (hR T)]
    exact ((Lp.stronglyMeasurable _).measurable.const_mul _).const_add _
  have hDm (T : ℝ≥0) : Measurable (shortRateDiscount R T) := by
    unfold shortRateDiscount
    exact (hRm T).neg.exp
  have hDi (T : ℝ≥0) : Integrable (shortRateDiscount R T) μ :=
    (integrable_one_div_exp_add_mul_wienerIntegralLp hB T (M T) (c T) (g T)).congr <|
      ae_of_all _ fun ω ↦ by simp only [shortRateDiscount, hR, one_div, ← Real.exp_neg]
  have hbp : HasBondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount R) X b T₀ T₁ := ⟨fun ω ↦ Real.exp_pos _, hDi T₁, hb⟩
  have hfm : (forwardMeasure μ fun ω ↦ 1 / shortRateDiscount R T₀ ω)
      = forwardMeasure μ fun ω ↦ Real.exp (R T₀ ω) := by
    congr 1
    funext ω
    simp [shortRateDiscount, Real.exp_neg]
  have : IsProbabilityMeasure (forwardMeasure μ fun ω ↦ 1 / shortRateDiscount R T₀ ω) := by
    rw [hfm]
    exact forwardMeasure_isProbabilityMeasure (fun ω ↦ Real.exp_pos _)
      ((integrable_one_div_exp_add_mul_wienerIntegralLp hB T₀ (M T₀) (c T₀) (g T₀)).congr
        (ae_of_all _ fun ω ↦ by simp only [hR]))
  rw [← hfm] at hr
  have hac : (forwardMeasure μ fun ω ↦ 1 / shortRateDiscount R T₀ ω) ≪ μ :=
    withDensity_absolutelyContinuous _ _
  have := hbp.value_bondPut_gaussian rfl (hDm T₀) (hDi T₀) (Real.toNNReal_pos.2 hv) hr ha hβ
    hk (hac.ae_le (hb.trans hP))
  rwa [Real.coe_toNNReal _ hv.le] at this

/-- **The zero-coupon bond put in the Hull–White model** (Jamshidian). For continuous forcing `θ`,
`σ ≠ 0` and `0 < T₀ < T₁`, a put struck at `k` expiring at `T₀` on the bond `P(T₀, T₁)` (an
underlying `b` that is a.e. the conditional expectation `bondPrice` of the discount factor) is worth

  `P(0, T₀)·k·Φ(−d₂) − P(0, T₁)·Φ(−d₁)`,   `d₁ = bsd1 F k 0 s 1`,   `d₂ = bsd2 F k 0 s 1`,

with `P(0, T) = zeroCurve` the bond prices of the model (`HullWhite.bondPrice_affine`),
`F = P(0, T₁)/P(0, T₀)` and `s = B(T₁ − T₀)·sd(r_{T₀})`, the standard deviation of
`ln P(T₀, T₁)`: the bond is `a·exp(−B(T₁ − T₀) r_{T₀})` (`bondPrice_hullWhite`) and `r_{T₀}` is
Gaussian under the `T₀`-forward measure with the variance of `HullWhite.shortRate`
(`HullWhite.shortRate_hasLaw_forwardMeasure`), so `value_bondPut_wiener` prices the put as a
Black put. The measure is read as the pricing measure. -/
theorem value_bondPut_hullWhite (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    {θ : ℝ → ℝ} (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ) (h0 : 0 < T₀) (hT : T₀ < T₁)
    (hσ : σ ≠ 0)
    (hb : X b T₀ =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀ T₁) {k : ℝ} (hk : 0 < k) :
    (bondPut b T₀ k).value μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) X
      = zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀ * k
          * Phi (-bsd2 (zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀) k 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ)
              * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1)
        - zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₁
          * Phi (-bsd1 (zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀) k 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ)
              * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1) := by
  exact value_bondPut_wiener hB hBm (M := fun T ↦ HullWhite.integratedMean θ κ r₀ T)
    (c := fun _ ↦ σ) (g := fun T ↦ vasicekIntegratedKernelLp hκ T) (fun _ _ ↦ rfl) hb
    (vasicekSDE_variance_pos σ κ T₀ hκ (NNReal.coe_pos.2 h0) hσ)
    (HullWhite.shortRate_hasLaw_forwardMeasure hB θ κ σ r₀ hκ T₀) (Real.exp_pos _)
    (vasicekBondB_pos hκ (NNReal.coe_pos.2 (tsub_pos_of_lt hT))) hk
    (bondPrice_hullWhite hB hBm hθ κ σ r₀ hκ hT.le)

/-- **The caplet in the Hull–White model.** In a `BondModel` for the Hull–White discount factor,
the caplet paying `δ (L(T₀, T₁) − K)⁺` at `T₁` is worth `(1 + δK)` bond puts struck at
`1/(1 + δK)` (`value_caplet_eq_bondPut`), each priced by `value_bondPut_hullWhite`. The
forward LIBOR is a shifted lognormal here, not a lognormal: this is not
`value_caplet_black76`. -/
theorem value_caplet_hullWhite (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    {θ : ℝ → ℝ} (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ) (h0 : 0 < T₀) (hT : T₀ < T₁)
    (hσ : σ ≠ 0) {ℓ : ι} {δ K : ℝ}
    (h : BondModel μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) X b ℓ T₀ T₁ δ)
    (hK : 0 < 1 + δ * K)
    (hint : Integrable (fun ω ↦ shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ) T₁ ω
      * (δ * max (X ℓ T₀ ω - K) 0)) μ) :
    (caplet ℓ T₀ T₁ δ K).value μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) X
      = (1 + δ * K) *
        (zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀
            * (1 / (1 + δ * K))
          * Phi (-bsd2 (zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀)
            (1 / (1 + δ * K)) 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ) * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1)
          - zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₁
            * Phi (-bsd1
              (zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀)
            (1 / (1 + δ * K)) 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ) * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1)) := by
  rw [value_caplet_eq_bondPut h hK hint]
  exact congrArg _ (value_bondPut_hullWhite hB hBm hθ κ σ r₀ hκ h0 hT hσ h.bond_eq
    (one_div_pos.2 hK))

/-- **The zero-coupon bond put in the Vasicek model**: the Hull–White put at the constant forcing
`θ ≡ κθ_v` (`HullWhite.integratedRate_const`), for the Vasicek integrated rate. -/
theorem value_bondPut_vasicek (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (h0 : 0 < T₀) (hT : T₀ < T₁) (hσ : σ ≠ 0)
    (hb : X b T₀ =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀ T₁) {k : ℝ} (hk : 0 < k) :
    (bondPut b T₀ k).value μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) X
      = zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀ * k
          * Phi (-bsd2 (zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀) k 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ)
              * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1)
        - zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
          * Phi (-bsd1 (zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀) k 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ)
              * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1) := by
  have hD : shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)
      = shortRateDiscount (HullWhite.integratedRate hB (fun _ ↦ κ * θ) κ σ r₀ hκ) := by
    funext T ω
    simp only [shortRateDiscount, HullWhite.integratedRate_const]
  rw [hD] at hb ⊢
  exact value_bondPut_hullWhite hB hBm continuous_const κ σ r₀ hκ h0 hT hσ hb hk

/-- **The caplet in the Vasicek model**: `(1 + δK)` bond puts at strike `1/(1 + δK)`
(`value_caplet_eq_bondPut`), each `value_bondPut_vasicek`. Not a Black-76 caplet: the
forward LIBOR is a shifted lognormal. -/
theorem value_caplet_vasicek (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (h0 : 0 < T₀) (hT : T₀ < T₁) (hσ : σ ≠ 0) {ℓ : ι}
    {δ K : ℝ}
    (h : BondModel μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) X b ℓ T₀ T₁ δ)
    (hK : 0 < 1 + δ * K)
    (hint : Integrable (fun ω ↦ shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ) T₁ ω
      * (δ * max (X ℓ T₀ ω - K) 0)) μ) :
    (caplet ℓ T₀ T₁ δ K).value μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) X
      = (1 + δ * K) *
        (zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀
            * (1 / (1 + δ * K))
          * Phi (-bsd2 (zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀)
            (1 / (1 + δ * K)) 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ) * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1)
          - zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
            * Phi (-bsd1 (zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀)
            (1 / (1 + δ * K)) 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ) * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1)) := by
  rw [value_caplet_eq_bondPut h hK hint]
  exact congrArg _ (value_bondPut_vasicek hB hBm r₀ θ σ hκ h0 hT hσ h.bond_eq
    (one_div_pos.2 hK))

/-- **The zero-coupon bond put in the two-piece GSR model.** With volatility `σ₁` up to the
breakpoint `T*` and `σ₂` after, for `0 < T₀ < T₁`, `T* ≤ T₁` and `σ₁, σ₂ ≠ 0`, a put struck at `k`
expiring at `T₀` on the bond `P(T₀, T₁)` (an underlying `b` that is a.e. the conditional
expectation `bondPrice` of the GSR discount factor) is worth

  `P(0, T₀)·k·Φ(−d₂) − P(0, T₁)·Φ(−d₁)`,   `d₁ = bsd1 F k 0 s 1`,   `d₂ = bsd2 F k 0 s 1`,

with `P(0, T) = zeroCurve` the bond prices of the model (`gsrBondPrice_eq`, for `T ≥ T*`),
`F = P(0, T₁)/P(0, T₀)` and `s = B(T₁ − T₀)·sd(r_{T₀})`, the standard deviation of `ln P(T₀, T₁)`:
the bond is `A(T₀, T₁)·exp(−B(T₁ − T₀) r_{T₀})` (`bondPrice_gsr`) and `r_{T₀}` is Gaussian under the
`T₀`-forward measure with variance `gsrShortRateV`, the volatility-weighted
`∫₀^{T₀} σ(u)² e^{−2κ(T₀−u)} du` (`gsrShortRate_hasLaw_forwardMeasure`), so
`value_bondPut_wiener` prices the put as a Black put. The coefficient `A(T₀, T₁)`, which
depends on `T₀` and `T₁` separately, plays no role: only `s` enters. The measure is read as the
pricing measure. -/
theorem value_bondPut_gsr (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ1 σ2 : ℝ) {κ : ℝ} (hκ : 0 < κ) {Tstar : ℝ≥0} (h0 : 0 < T₀) (hT : T₀ < T₁)
    (hTstar : Tstar ≤ T₁) (hσ1 : σ1 ≠ 0) (hσ2 : σ2 ≠ 0)
    (hb : X b T₀ =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₀ T₁) {k : ℝ} (hk : 0 < k) :
    (bondPut b T₀ k).value μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) X
      = zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₀ * k
          * Phi (-bsd2 (zeroCurve μ
              (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₁
              / zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₀) k 0
            (vasicekBondB κ ((T₁ : ℝ) - T₀)
              * Real.sqrt (gsrShortRateV κ σ1 σ2 (Tstar : ℝ) T₀)) 1)
        - zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₁
          * Phi (-bsd1 (zeroCurve μ
              (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₁
              / zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₀) k 0
            (vasicekBondB κ ((T₁ : ℝ) - T₀)
              * Real.sqrt (gsrShortRateV κ σ1 σ2 (Tstar : ℝ) T₀)) 1) := by
  exact value_bondPut_wiener hB hBm (M := fun T ↦ vasicekIntegratedMean r₀ θ κ T)
    (c := fun _ ↦ 1) (g := fun T ↦ gsrKernelLp hκ σ1 σ2 (Tstar : ℝ) T)
    (fun _ _ ↦ by simp [gsrIntegratedRate]) hb
    (gsrShortRateV_pos hκ hσ1 hσ2 Tstar.coe_nonneg (t := (T₀ : ℝ)) (NNReal.coe_pos.2 h0))
    (gsrShortRate_hasLaw_forwardMeasure hB r₀ θ σ1 σ2 hκ Tstar T₀) (Real.exp_pos _)
    (vasicekBondB_pos hκ (sub_pos.2 (NNReal.coe_lt_coe.2 hT))) hk
    (bondPrice_gsr hB hBm r₀ θ σ1 σ2 hκ hT.le hTstar)

/-- **The caplet in the two-piece GSR model**: `(1 + δK)` bond puts struck at `1/(1 + δK)`
(`value_caplet_eq_bondPut`), each priced by `value_bondPut_gsr`. As for Hull–White, the
forward LIBOR is a shifted lognormal here, not a lognormal: this is not
`value_caplet_black76`. -/
theorem value_caplet_gsr (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ1 σ2 : ℝ) {κ : ℝ} (hκ : 0 < κ) {Tstar : ℝ≥0} (h0 : 0 < T₀) (hT : T₀ < T₁)
    (hTstar : Tstar ≤ T₁) (hσ1 : σ1 ≠ 0) (hσ2 : σ2 ≠ 0) {ℓ : ι} {δ K : ℝ}
    (h : BondModel μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) X b ℓ T₀ T₁ δ)
    (hK : 0 < 1 + δ * K)
    (hint : Integrable (fun ω ↦ shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar) T₁ ω
      * (δ * max (X ℓ T₀ ω - K) 0)) μ) :
    (caplet ℓ T₀ T₁ δ K).value μ
        (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) X
      = (1 + δ * K) *
        (zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₀
            * (1 / (1 + δ * K))
          * Phi (-bsd2 (zeroCurve μ
              (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₁
              / zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₀)
            (1 / (1 + δ * K)) 0
            (vasicekBondB κ ((T₁ : ℝ) - T₀) * Real.sqrt (gsrShortRateV κ σ1 σ2 (Tstar : ℝ) T₀)) 1)
          - zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₁
            * Phi (-bsd1 (zeroCurve μ
              (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₁
              / zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ1 σ2 hκ Tstar)) T₀)
            (1 / (1 + δ * K)) 0
            (vasicekBondB κ ((T₁ : ℝ) - T₀) * Real.sqrt (gsrShortRateV κ σ1 σ2 (Tstar : ℝ) T₀))
              1)) := by
  rw [value_caplet_eq_bondPut h hK hint]
  exact congrArg _ (value_bondPut_gsr hB hBm r₀ θ σ1 σ2 hκ h0 hT hTstar hσ1 hσ2 h.bond_eq
    (one_div_pos.2 hK))

/-! ### One volatility: the GSR put is the Vasicek put -/

omit [IsProbabilityMeasure μ] in
/-- **The zero curve of the one-volatility GSR model is Vasicek's**: the integrated rates agree
almost surely (`gsrIntegratedRate_self_ae`), so every `𝔼[D T]` does. -/
theorem zeroCurve_gsr_self (hB : IsPreBrownianReal B μ) (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (Tstar T : ℝ≥0) :
    zeroCurve μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ σ hκ Tstar)) T
      = zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T :=
  integral_congr_ae <| (gsrIntegratedRate_self_ae hB r₀ θ σ hκ Tstar T).mono fun ω h ↦ by
    simp only [shortRateDiscount, h]

/-- **The GSR put at `σ₁ = σ₂` is the Vasicek put.** With one volatility `σ` on both sides of the
breakpoint `T*`, the GSR put of `value_bondPut_gsr` is worth the closed form of
`value_bondPut_vasicek`: the zero curve is Vasicek's (`zeroCurve_gsr_self`) and the variance of
`r_{T₀}` is `σ²(1 − e^{−2κT₀})/(2κ)` (`gsrShortRateV_self`), whatever `T*`. -/
theorem value_bondPut_gsr_self (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {Tstar : ℝ≥0} (h0 : 0 < T₀) (hT : T₀ < T₁)
    (hTstar : Tstar ≤ T₁) (hσ : σ ≠ 0)
    (hb : X b T₀ =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
      (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ σ hκ Tstar)) T₀ T₁) {k : ℝ} (hk : 0 < k) :
    (bondPut b T₀ k).value μ (shortRateDiscount (gsrIntegratedRate hB r₀ θ σ σ hκ Tstar)) X
      = zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀ * k
          * Phi (-bsd2 (zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀) k 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ)
              * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1)
        - zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
          * Phi (-bsd1 (zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₁
              / zeroCurve μ (shortRateDiscount (vasicekIntegratedRate hB r₀ θ σ hκ)) T₀) k 0
            (vasicekBondB κ ((T₁ - T₀ : ℝ≥0) : ℝ)
              * Real.sqrt (vasicekSDEVariance σ κ T₀)) 1) := by
  rw [value_bondPut_gsr hB hBm r₀ θ σ σ hκ h0 hT hTstar hσ hσ hb hk]
  simp only [zeroCurve_gsr_self hB r₀ θ σ hκ Tstar, gsrShortRateV_self, NNReal.coe_sub hT.le]

/-! ### The Hull–White swaption -/

/-- The Hull–White discount factor `exp(−∫₀ᵀ r)` is integrable at every date. -/
theorem integrable_shortRateDiscount_hullWhite (hB : IsPreBrownianReal B μ) (θ : ℝ → ℝ)
    (κ σ r₀ : ℝ) (hκ : 0 < κ) (T : ℝ≥0) :
    Integrable (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ) T) μ :=
  (integrable_one_div_exp_add_mul_wienerIntegralLp hB T
    (HullWhite.integratedMean θ κ r₀ T) σ (vasicekIntegratedKernelLp hκ T)).congr <|
    ae_of_all _ fun ω ↦ by
      simp only [shortRateDiscount, one_div, ← Real.exp_neg]
      rfl

/-- The Hull–White bond price `P(T₀, T)` as a function of the short rate `r` at `T₀`
(`bondPrice_hullWhite`): `A(T₀, T) · exp(−B(T − T₀) · r)`. -/
noncomputable def hullWhiteBondOfRate (θ : ℝ → ℝ) (κ σ : ℝ) (T₀ T : ℝ≥0) (r : ℝ) : ℝ :=
  HullWhite.bondA (fun s ↦ θ ((T₀ : ℝ) + s)) σ κ ((T - T₀ : ℝ≥0) : ℝ)
    * Real.exp (-(vasicekBondB κ ((T - T₀ : ℝ≥0) : ℝ) * r))

theorem hullWhiteBondOfRate_pos (θ : ℝ → ℝ) (κ σ : ℝ) (T₀ T : ℝ≥0) (r : ℝ) :
    0 < hullWhiteBondOfRate θ κ σ T₀ T r :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem hullWhiteBondOfRate_antitone (θ : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) {T₀ T : ℝ≥0}
    (hT : T₀ < T) : Antitone (hullWhiteBondOfRate θ κ σ T₀ T) := fun _ _ hxy ↦
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy
    (vasicekBondB_pos hκ (NNReal.coe_pos.2 (tsub_pos_of_lt hT))).le))) (Real.exp_pos _).le

/-- **Jamshidian's critical rate in Hull–White**: for payment dates after the expiry, `Kδ ≥ 0` and
at least one period, there is exactly one short rate `r⋆` at which the coupon bond
`∑ cᵢ P(T₀, Tᵢ; r⋆)` is at par. -/
theorem existsUnique_swaption_root_hullWhite (θ : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) (σ : ℝ)
    {T₀ : ℝ≥0} {T : ℕ → ℝ≥0} {n : ℕ} (hn : 1 ≤ n) (hT : ∀ i ∈ Finset.Icc 1 n, T₀ < T i)
    {δ K : ℝ} (hKδ : 0 ≤ K * δ) :
    ∃! rstar : ℝ, ∑ i ∈ Finset.Icc 1 n,
      swaptionCoupon n δ K i * hullWhiteBondOfRate θ κ σ T₀ (T i) rstar = 1 :=
  existsUnique_sum_mul_exp_neg_eq (fun i _ ↦ swaptionCoupon_nonneg hKδ n i)
    (fun _ _ ↦ Real.exp_pos _)
    (fun i hi ↦ vasicekBondB_pos hκ (NNReal.coe_pos.2 (tsub_pos_of_lt (hT i hi))))
    ⟨n, Finset.mem_Icc.2 ⟨hn, le_rfl⟩, by
      simp only [swaptionCoupon, ite_true]; linarith⟩ one_pos

/-- **The Hull–White payer swaption is a portfolio of bond puts** (Jamshidian). For continuous
forcing `θ`, mean reversion `κ > 0`, expiry `T₀`, payment dates `T i > T₀`, underlyings `b i`
that are a.e. the conditional expectations `bondPrice` of the discount factor, and `Kδ ≥ 0`: with
`r⋆` the critical rate (`existsUnique_swaption_root_hullWhite`), the swaption is worth
`∑ cᵢ` puts on `P(T₀, Tᵢ)` struck at `Xᵢ = P(T₀, Tᵢ; r⋆)`. The measure is read as the pricing
measure. -/
theorem value_payerSwaption_hullWhite (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    {θ : ℝ → ℝ} (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ) {b : ℕ → ι} {T : ℕ → ℝ≥0} {n : ℕ}
    (hn : 1 ≤ n) (hT : ∀ i ∈ Finset.Icc 1 n, T₀ < T i)
    (hb : ∀ i ∈ Finset.Icc 1 n, X (b i) T₀
      =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
        (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀ (T i))
    {δ K : ℝ} (hKδ : 0 ≤ K * δ) {rstar : ℝ}
    (hroot : ∑ i ∈ Finset.Icc 1 n,
      swaptionCoupon n δ K i * hullWhiteBondOfRate θ κ σ T₀ (T i) rstar = 1) :
    (payerSwaption b T₀ n δ K).value μ
        (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) X
      = ∑ i ∈ Finset.Icc 1 n, swaptionCoupon n δ K i
          * (bondPut (b i) T₀ (hullWhiteBondOfRate θ κ σ T₀ (T i) rstar)).value μ
            (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) X := by
  set D := shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ) with hD
  have hDi : Integrable (D T₀) μ := integrable_shortRateDiscount_hullWhite hB θ κ σ r₀ hκ T₀
  have hP : ∀ i ∈ Finset.Icc 1 n, X (b i) T₀ =ᵐ[μ] fun ω ↦
      hullWhiteBondOfRate θ κ σ T₀ (T i) (HullWhite.shortRate hB θ κ σ r₀ hκ T₀ ω) := fun i hi ↦
    (hb i hi).trans (bondPrice_hullWhite hB hBm hθ κ σ r₀ hκ (hT i hi).le)
  refine value_payerSwaption_eq_sum_bondPut hn hKδ
    (fun i hi ↦ hullWhiteBondOfRate_antitone θ hκ σ (hT i hi)) hroot hP fun i hi ↦ ?_
  set k := hullWhiteBondOfRate θ κ σ T₀ (T i) rstar with hk
  have hXm : AEStronglyMeasurable (X (b i) T₀) μ :=
    (((stronglyMeasurable_condExp.mono (Filtration.le _ _)).measurable.div
      (by
        rw [show D T₀ = fun ω ↦ Real.exp (-HullWhite.integratedRate hB θ κ σ r₀ hκ T₀ ω) from rfl]
        exact ((Lp.stronglyMeasurable _).measurable.const_mul _ |>.const_add _).neg.exp)
      ).aestronglyMeasurable).congr (hb i hi).symm
  refine hDi.mul_bdd (c := k)
    ((aestronglyMeasurable_const.sub hXm).sup aestronglyMeasurable_const) ?_
  filter_upwards [hP i hi] with ω hω
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  refine max_le (sub_le_self _ ?_) (hullWhiteBondOfRate_pos _ _ _ _ _ _).le
  rw [hω]
  exact (hullWhiteBondOfRate_pos _ _ _ _ _ _).le

/-- **The Hull–White payer swaption in closed form**: the portfolio of Black puts of
`value_bondPut_hullWhite`, struck at `Xᵢ = P(T₀, Tᵢ; r⋆)`, for `0 < T₀` and `σ ≠ 0`. -/
theorem value_payerSwaption_hullWhite_closedForm (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) {θ : ℝ → ℝ} (hθ : Continuous θ) (κ σ r₀ : ℝ) (hκ : 0 < κ)
    (h0 : 0 < T₀) (hσ : σ ≠ 0) {b : ℕ → ι} {T : ℕ → ℝ≥0} {n : ℕ} (hn : 1 ≤ n)
    (hT : ∀ i ∈ Finset.Icc 1 n, T₀ < T i)
    (hb : ∀ i ∈ Finset.Icc 1 n, X (b i) T₀
      =ᵐ[μ] bondPrice μ (Filtration.natural B fun s ↦ (hBm s).stronglyMeasurable)
        (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) T₀ (T i))
    {δ K : ℝ} (hKδ : 0 ≤ K * δ) {rstar : ℝ}
    (hroot : ∑ i ∈ Finset.Icc 1 n,
      swaptionCoupon n δ K i * hullWhiteBondOfRate θ κ σ T₀ (T i) rstar = 1) :
    (payerSwaption b T₀ n δ K).value μ
        (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ)) X
      = ∑ i ∈ Finset.Icc 1 n, swaptionCoupon n δ K i *
        (let P := zeroCurve μ (shortRateDiscount (HullWhite.integratedRate hB θ κ σ r₀ hκ))
         let k := hullWhiteBondOfRate θ κ σ T₀ (T i) rstar
         let s := vasicekBondB κ ((T i - T₀ : ℝ≥0) : ℝ) * Real.sqrt (vasicekSDEVariance σ κ T₀)
         P T₀ * k * Phi (-bsd2 (P (T i) / P T₀) k 0 s 1)
           - P (T i) * Phi (-bsd1 (P (T i) / P T₀) k 0 s 1)) := by
  rw [value_payerSwaption_hullWhite hB hBm hθ κ σ r₀ hκ hn hT hb hKδ hroot]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg _ <|
    value_bondPut_hullWhite hB hBm hθ κ σ r₀ hκ h0 (hT i hi) hσ (hb i hi)
      (hullWhiteBondOfRate_pos _ _ _ _ _ _)

end GaussianShortRate

end MathFinLib.Contracts
