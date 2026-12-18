/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.Market
public import MathFin.Pricing.AmericanPrice

/-!
# The American call with a cash dividend: the ex-date threshold and Black's bound

An American call on a stock paying one cash dividend `D` at the ex-date `t₁` has two candidate
exercises: stopping at the ex-date, which captures the dividend at the unshifted strike, and
waiting to the horizon, which keeps the call on the now dividend-free stock at the strike
shifted by the dividend grown at the money-market rate — the reading of
`Models/BlackScholes/DiscreteDividends.lean`, whose market asset is the cum-dividend wealth
with dividends retained and reinvested. In the Black–Scholes market under its Girsanov pricing
measure this file proves the two classical statements about that pair.

The **ex-date threshold**: if the dividend does not exceed the interest forgone on the strike
over the remaining life, `D ≤ K · (1 − e^{−r(T − t₁)})`, then the expected deflated exercise
value of stopping at the ex-date is at most the value of waiting to the horizon
(`expectedExercise_exDate_le_expectedExercise_expiry`). The proof is conditional Jensen for the
positive part on the deflated-asset martingale plus the pointwise threshold algebra; only a
dividend above the threshold can make stopping at the ex-date the better of the two.

**Black's approximation** is the maximum of the two European values, and it is a proved lower
bound: both candidates are stopping rules of the exercise right, so the maximum is at most the
market's American price (`blackApproximation_le_americanPrice`). Under the threshold the
maximum collapses to the shifted-strike European value
(`blackApproximation_eq_expiry_of_dividend_le_threshold`).

Black's printed first leg substitutes the escrowed spot `S₀ − PV(D)` into Black–Scholes; that
substitution prices the dividend-adjusted forward exactly but is a different approximation of
the European value than this file's exact shifted-strike price, which the lower bound needs.
The timing structure (that exercise, if at all, happens only just before the ex-date) is not
claimed here; it needs the continuous-time exercise-boundary analysis.

## Main definitions

* `MathFin.Contracts.BlackScholes.dividendCallExercise D K r t₁ t`: the exercise right of the
  call — the plain call payoff at `t ≤ t₁`, the call at the strike shifted by
  `D · e^{r(t − t₁)}` after the ex-date.

## Main results

* `MathFin.Contracts.BlackScholes.expectedExercise_exDate_eq_bsCallFormula`,
  `expectedExercise_expiry_eq_bsCallFormula`: the two candidate stopping values are the two
  European call values, at the unshifted and the shifted strike.
* `MathFin.Contracts.BlackScholes.expectedExercise_exDate_le_expectedExercise_expiry`: the
  ex-date threshold.
* `MathFin.Contracts.BlackScholes.blackApproximation_le_americanPrice`: the maximum of the two
  European values bounds the American price from below.
* `MathFin.Contracts.BlackScholes.blackApproximation_eq_expiry_of_dividend_le_threshold`:
  under the threshold the maximum collapses to the shifted-strike value.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives, 11th edition, lecture
  slides*][HullOFOD11eSlides], ch. 15 slide 31 "Dividends" (the escrowed substitution), slide
  32 "American Calls" (early exercise only immediately prior to an ex-dividend date, and only
  when the dividend exceeds the interest forgone on the strike — the slide carries the
  condition in words; the algebraic threshold is derived here, not transcribed), slide 33
  "Black's Approximation" (the maximum of two European prices). The two-leg structure was
  checked against a second source opened on 2026-12-18 (the Wikipedia article "Black's
  approximation": European values at maturities `T` and the ex-dividend date, one strike).

## Tags

American option, early exercise, ex-dividend, Black's approximation, discrete dividends,
Black–Scholes market, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathFin.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- The exercise right of an American call with strike `K` on a stock paying one cash dividend
`D` at its ex-date `t₁`: at each exercise time `t` the payoff is the call on the stock read on
the market's asset. Up to the ex-date (`t ≤ t₁`) exercising buys the cum-dividend stock, so the
strike is unshifted; after the ex-date (`t > t₁`) the stock has dropped by the dividend grown to
`t` at the money-market rate `r`, which raises the strike by that amount — the reading of
`Models/BlackScholes/DiscreteDividends.lean`, whose market asset is the cum-dividend wealth with
the dividends retained and reinvested. -/
noncomputable def dividendCallExercise (D K r : ℝ) (t₁ t : ℝ≥0) : Payoff Unit :=
  europeanCallPayoff (K + if t₁ < t then D * Real.exp (r * ((t : ℝ) - t₁)) else 0) t

variable (hWmeas : ∀ t, Measurable (W t)) (S₀ m r σ : ℝ)

/-- The threshold algebra: when the dividend grown at the money-market rate does not exceed the
strike's own growth over the remaining life, the ex-date payoff carried to the horizon does not
exceed the horizon payoff of the shifted-strike call. -/
private theorem grown_payoff_le_shifted_payoff (K D e w : ℝ) (he : 0 ≤ e)
    (h : D * e ≤ K * (e - 1)) :
    e * max (w - K) 0 ≤ max (e * w - (K + D * e)) 0 := by
  rcases le_or_gt K w with hw | hw
  · have h1 : 0 ≤ e * w - (K + D * e) := by
      have hew : e * K ≤ e * w := by
        have h5 := mul_le_mul_of_nonneg_right hw he
        rw [mul_comm K e, mul_comm w e] at h5
        exact h5
      have h2 : D * e ≤ e * K - K := by
        rw [mul_sub, mul_comm K e] at h
        linarith
      linarith
    rw [max_eq_left (show 0 ≤ w - K by linarith), max_eq_left h1, mul_sub]
    have h3 : K * e ≥ K + D * e := by linarith
    linarith
  · rw [max_eq_right (show w - K ≤ 0 by linarith), mul_zero]
    exact le_max_of_le_right le_rfl

/-- The positive part of a shifted argument is convex, the conditional Jensen step of the
ex-date threshold. -/
private theorem convexOn_max_sub (b : ℝ) : ConvexOn ℝ Set.univ fun x => max (x - b) 0 :=
  ⟨convex_univ (𝕜 := ℝ), fun x _ y _ a₁ a₂ ha₁ ha₂ hab => by
    simp only [smul_eq_mul]
    have hseg : a₁ * x + a₂ * y - b = a₁ * (x - b) + a₂ * (y - b) := by
      have hb2 : a₁ * b + a₂ * b = b := by rw [← add_mul, hab, one_mul]
      linarith
    rcases le_or_gt (a₁ * (x - b) + a₂ * (y - b)) 0 with hle | hgt
    · rw [hseg, max_eq_right hle]
      exact add_nonneg (mul_nonneg ha₁ (le_max_of_le_right le_rfl))
        (mul_nonneg ha₂ (le_max_of_le_right le_rfl))
    · rw [hseg, max_eq_left (le_of_lt hgt)]
      have e1 : a₁ * (x - b) ≤ a₁ * max (x - b) 0 :=
        mul_le_mul_of_nonneg_left (le_max_of_le_left le_rfl) ha₁
      have e2 : a₂ * (y - b) ≤ a₂ * max (y - b) 0 :=
        mul_le_mul_of_nonneg_left (le_max_of_le_left le_rfl) ha₂
      linarith⟩

private theorem price_eq_integral_exerciseValue {g : ℝ≥0 → Payoff Unit}
    (M : Market Unit Ω) (Q : Measure Ω) (t : ℝ≥0) :
    M.price Q (.pay t (g t)) = ∫ ω, M.exerciseValue g t ω ∂Q := by
  simp [Market.price_contract, Contract.value_pay, Market.exerciseValue]

/-- **The value of stopping at the ex-date is the European call at the unshifted strike.** At
`t₁` the dividend has not gone ex, so the exercise family is the plain call payoff, and the
expected deflated exercise value is the market's European call price at maturity `t₁`. -/
theorem expectedExercise_exDate_eq_bsCallFormula
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ H : ℝ≥0} (ht₁H : t₁ ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) t₁ ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      = bsCallFormula K r σ S₀ t₁ := by
  have hex : dividendCallExercise D K r t₁ t₁ = europeanCallPayoff K t₁ := by
    simp [dividendCallExercise]
  rw [← price_eq_integral_exerciseValue (market μ hWmeas S₀ m r σ)
    (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) t₁, hex]
  exact price_europeanCall_eq_bsCallFormula hW hWmeas ht₁H hS₀ hK hσ ht₁

/-- **The value of waiting to the horizon is the European call at the shifted strike.** After
the ex-date the stock has dropped by the dividend grown to `T` at the money-market rate, so the
call on the stock is the call on the market's asset at the strike `K + D · e^{r(T − t₁)}` (the
reading of `Models/BlackScholes/DiscreteDividends.lean`), and the expected deflated exercise
value at the horizon is its market price. -/
theorem expectedExercise_expiry_eq_bsCallFormula
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ < T) (hTH : T ≤ H) (hS₀ : 0 < S₀)
    (hKC : 0 < K + D * Real.exp (r * ((T : ℝ) - t₁))) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) T ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      = bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T := by
  have hopen : dividendCallExercise D K r t₁ T
      = europeanCallPayoff (K + D * Real.exp (r * ((T : ℝ) - t₁))) T := by
    simp [dividendCallExercise, ht₁T]
  rw [← price_eq_integral_exerciseValue (market μ hWmeas S₀ m r σ)
    (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) T, hopen]
  exact price_europeanCall_eq_bsCallFormula hW hWmeas hTH hS₀ hKC hσ hT

/-- **The ex-date threshold.** If the dividend does not exceed the interest forgone on the
strike over the remaining life, `D ≤ K · (1 − e^{−r(T−t₁)})`, then the expected deflated
exercise value of stopping at the ex-date `t₁` is at most the expected deflated exercise value
of waiting to the horizon `T`: stopping at the ex-date captures the dividend, but waiting keeps
the strike invested and holds the call on the now dividend-free stock, whose conditional Jensen
inequality dominates the forward-compensated ex-date payoff. Only a dividend above the
threshold can make stopping at the ex-date the better of the two. -/
theorem expectedExercise_exDate_le_expectedExercise_expiry
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ ≤ T) (hTH : T ≤ H) (hσ : 0 < σ)
    (hD : D ≤ K * (1 - Real.exp (-r * ((T : ℝ) - t₁)))) :
    ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) t₁ ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      ≤ ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
          (dividendCallExercise D K r t₁) T ω
          ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) := by
  rcases eq_or_lt_of_le ht₁T with rfl | hlt
  · exact le_rfl
  set Q := constGirsanovMeasure hW hWmeas ((m - r) / σ) H with hQdef
  set M := market μ hWmeas S₀ m r σ with hMdef
  set Δ := ((T : ℝ) - (t₁ : ℝ)) with hΔ
  set b := K + D * Real.exp (r * Δ) with hb
  have hQprob := constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hpmT := isPricingMeasure_constGirsanovMeasure (hW := hW) (hWmeas := hWmeas)
    (S_0 := S₀) (m := m) (r := r) hσ.ne' hTH
  have hpm1 := isPricingMeasure_constGirsanovMeasure (hW := hW) (hWmeas := hWmeas)
    (S_0 := S₀) (m := m) (r := r) hσ.ne' (ht₁T.trans hTH)
  have hintT := integrable_integral_discounted_pathAssets hW hWmeas hpmT
    (isEquivProbMeasure_constGirsanovMeasure hW hWmeas ((m - r) / σ) H).ac
  have hint1 := integrable_integral_discounted_pathAssets hW hWmeas hpm1
    (isEquivProbMeasure_constGirsanovMeasure hW hWmeas ((m - r) / σ) H).ac
  -- the deflated asset is the discounted asset
  have hd : ∀ (u : ℝ≥0) (ω : Ω), M.deflated () u ω
      = Real.exp (-r * (u : ℝ)) * pathAssets S₀ m σ W () u ω := by
    intro u ω
    simp [Market.deflated, hMdef, market, pathAssets, Real.exp_neg]
    ring
  -- the discounted asset is a martingale between `t₁` and `T`
  have hmg := (hpmT.martingale ()).2 t₁ T ht₁T
  simp only [min_self, min_eq_left ht₁T] at hmg
  have hmg' : (Q)[(fun ω => Real.exp (-r * (T : ℝ)) * pathAssets S₀ m σ W () T ω) | M.𝓕 t₁]
      =ᵐ[Q] (fun ω => Real.exp (-r * (t₁ : ℝ)) * pathAssets S₀ m σ W () t₁ ω) := by
    have h1 := condExp_congr_ae (μ := Q) (m := M.𝓕 t₁) (m₀ := mΩ)
      (Filter.Eventually.of_forall fun ω => hd T ω)
    exact h1.symm.trans (hmg.trans (Filter.Eventually.of_forall fun ω => hd t₁ ω))
  -- integrability of the asset at both times
  have hintPAT : Integrable (fun ω => pathAssets S₀ m σ W () T ω) Q := by
    have h := hintT.1.const_mul (Real.exp (-r * (T : ℝ)))⁻¹
    rw [(show (fun ω => (Real.exp (-r * (T : ℝ)))⁻¹
          * (Real.exp (-r * (T : ℝ)) * pathAssets S₀ m σ W () T ω))
        = (fun ω => pathAssets S₀ m σ W () T ω) from by
        funext ω; field_simp [Real.exp_ne_zero])] at h
    exact h
  have hintPA1 : Integrable (fun ω => pathAssets S₀ m σ W () t₁ ω) Q := by
    have h := hint1.1.const_mul (Real.exp (-r * (t₁ : ℝ)))⁻¹
    rw [(show (fun ω => (Real.exp (-r * (t₁ : ℝ)))⁻¹
          * (Real.exp (-r * (t₁ : ℝ)) * pathAssets S₀ m σ W () t₁ ω))
        = (fun ω => pathAssets S₀ m σ W () t₁ ω) from by
        funext ω; field_simp [Real.exp_ne_zero])] at h
    exact h
  have hsf : SigmaFinite (Q.trim ((M.𝓕).le' t₁)) :=
    (isFiniteMeasure_trim _).toSigmaFinite
  have hle : M.𝓕 t₁ ≤ mΩ := (M.𝓕).le' t₁
  -- conditional Jensen for the positive part
  have hJ := ConvexOn.map_condExp_le_univ (E := ℝ) (m := M.𝓕 t₁) (mα := mΩ) (μ := Q)
    (f := fun ω => pathAssets S₀ m σ W () T ω) (φ := fun x => max (x - b) 0)
    hle (convexOn_max_sub b)
    ((continuous_id.sub continuous_const).max continuous_const).lowerSemicontinuous
    hintPAT (hintPAT.sub (integrable_const b)).pos_part
  -- the martingale identity evaluates the conditional expectation of the asset
  have hsmul := condExp_smul (c := Real.exp (-r * (T : ℝ)))
    (f := fun ω => pathAssets S₀ m σ W () T ω) (m := M.𝓕 t₁) (μ := Q)
  have hae : ∀ᵐ ω ∂Q, max (Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω - b) 0
      ≤ (Q)[fun ω => max (pathAssets S₀ m σ W () T ω - b) 0 | M.𝓕 t₁] ω := by
    filter_upwards [hJ, hsmul, hmg'] with ω hJω hsmulω hmgω
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hJω hsmulω hmgω
    have h0 : Real.exp (-r * (T : ℝ)) ≠ 0 := Real.exp_ne_zero _
    have hscal : Real.exp (-r * (t₁ : ℝ))
        = Real.exp (-r * (T : ℝ)) * Real.exp (r * Δ) := by
      rw [← Real.exp_add, show -r * (t₁ : ℝ) = -r * (T : ℝ) + r * Δ from by rw [hΔ]; ring]
    have h2 : Real.exp (-r * (T : ℝ)) * (Q)[fun ω => pathAssets S₀ m σ W () T ω | M.𝓕 t₁] ω
        = Real.exp (-r * (T : ℝ)) * (Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω) := by
      rw [← hsmulω]
      change (Q)[fun ω => Real.exp (-r * (T : ℝ)) * pathAssets S₀ m σ W () T ω | M.𝓕 t₁] ω
          = Real.exp (-r * (T : ℝ)) * (Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω)
      rw [hmgω, hscal]
      ring
    have hiden : (Q)[fun ω => pathAssets S₀ m σ W () T ω | M.𝓕 t₁] ω
        = Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω :=
      mul_right_cancel₀ h0 (show (Q)[fun ω => pathAssets S₀ m σ W () T ω | M.𝓕 t₁] ω
          * Real.exp (-r * (T : ℝ))
        = Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω * Real.exp (-r * (T : ℝ)) from by
          rw [mul_comm ((Q)[fun ω => pathAssets S₀ m σ W () T ω | M.𝓕 t₁] ω)
            (Real.exp (-r * (T : ℝ))), h2]
          ring)
    rw [hiden] at hJω
    exact hJω
  -- integrate the Jensen chain
  have hintJ : ∫ ω, max (Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω - b) 0 ∂Q
      ≤ ∫ ω, max (pathAssets S₀ m σ W () T ω - b) 0 ∂Q := by
    refine le_trans (integral_mono_ae
      (((hintPA1.const_mul (Real.exp (r * Δ))).sub (integrable_const b)).pos_part)
      (integrable_condExp (m := M.𝓕 t₁) (m₀ := mΩ)) hae) ?_
    · rw [integral_condExp hle]
  -- the pointwise threshold algebra, integrated
  have hepos : 0 < Real.exp (r * Δ) := Real.exp_pos _
  have hD' : D * Real.exp (r * Δ) ≤ K * (Real.exp (r * Δ) - 1) := by
    have h2 : Real.exp (-r * Δ) = (Real.exp (r * Δ))⁻¹ := by simp [Real.exp_neg]
    rw [h2] at hD
    have hne : Real.exp (r * Δ) ≠ 0 := ne_of_gt hepos
    field_simp at hD ⊢
    linarith
  have hpt : ∀ ω, Real.exp (r * Δ) * max (pathAssets S₀ m σ W () t₁ ω - K) 0
      ≤ max (Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω - b) 0 := by
    intro ω
    rw [hb]
    exact grown_payoff_le_shifted_payoff K D (Real.exp (r * Δ)) _ hepos.le hD'
  have hptI : Real.exp (r * Δ) * ∫ ω, max (pathAssets S₀ m σ W () t₁ ω - K) 0 ∂Q
      ≤ ∫ ω, max (Real.exp (r * Δ) * pathAssets S₀ m σ W () t₁ ω - b) 0 ∂Q := by
    rw [← integral_const_mul]
    refine integral_mono ?_ ?_ ?_
    · exact ((hintPA1.sub (integrable_const K)).pos_part).const_mul (Real.exp (r * Δ))
    · exact ((hintPA1.const_mul (Real.exp (r * Δ))).sub (integrable_const b)).pos_part
    · exact hpt
  -- the two legs
  have hleg1 : ∫ ω, M.exerciseValue (dividendCallExercise D K r t₁) t₁ ω ∂Q
      = Real.exp (-r * (t₁ : ℝ)) * ∫ ω, max (pathAssets S₀ m σ W () t₁ ω - K) 0 ∂Q := by
    have hpt1 : ∀ ω, M.exerciseValue (dividendCallExercise D K r t₁) t₁ ω
        = Real.exp (-r * (t₁ : ℝ)) * max (pathAssets S₀ m σ W () t₁ ω - K) 0 := by
      intro ω
      rw [Market.exerciseValue, hMdef, deflator_market]
      simp [dividendCallExercise, europeanCallPayoff, Payoff.eval, scenarioAt, market, pathAssets]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt1), integral_const_mul]
  have hlegT : ∫ ω, M.exerciseValue (dividendCallExercise D K r t₁) T ω ∂Q
      = Real.exp (-r * (T : ℝ)) * ∫ ω, max (pathAssets S₀ m σ W () T ω - b) 0 ∂Q := by
    have hptT : ∀ ω, M.exerciseValue (dividendCallExercise D K r t₁) T ω
        = Real.exp (-r * (T : ℝ)) * max (pathAssets S₀ m σ W () T ω - b) 0 := by
      intro ω
      rw [Market.exerciseValue, hMdef, deflator_market]
      simp [dividendCallExercise, hlt, europeanCallPayoff, Payoff.eval, scenarioAt, market,
        pathAssets, hb, hΔ]
    rw [integral_congr_ae (Filter.Eventually.of_forall hptT), integral_const_mul]
  rw [hleg1, hlegT]
  have hexp : Real.exp (-r * (T : ℝ)) * Real.exp (r * Δ) = Real.exp (-r * (t₁ : ℝ)) := by
    rw [← Real.exp_add, show -r * (T : ℝ) + r * Δ = -r * (t₁ : ℝ) from by rw [hΔ]; ring]
  have hscale : Real.exp (r * Δ) * ∫ ω, max (pathAssets S₀ m σ W () t₁ ω - K) 0 ∂Q
      ≤ ∫ ω, max (pathAssets S₀ m σ W () T ω - b) 0 ∂Q := le_trans hptI hintJ
  have hnonneg : 0 ≤ Real.exp (-r * (T : ℝ)) :=
    Real.exp_nonneg _
  calc Real.exp (-r * (t₁ : ℝ)) * ∫ ω, max (pathAssets S₀ m σ W () t₁ ω - K) 0 ∂Q
      = Real.exp (-r * (T : ℝ)) * (Real.exp (r * Δ) *
          ∫ ω, max (pathAssets S₀ m σ W () t₁ ω - K) 0 ∂Q) := by
        rw [← hexp, mul_assoc]
    _ ≤ Real.exp (-r * (T : ℝ)) * ∫ ω, max (pathAssets S₀ m σ W () T ω - b) 0 ∂Q :=
        mul_le_mul_of_nonneg_left hscale hnonneg

/-- **Black's approximation bounds the American price from below.** Both candidate exercises —
waiting to the horizon (the European call at the strike shifted by the dividend grown at the
money-market rate) and stopping at the ex-date (the European call at the unshifted strike) —
are stopping rules of the exercise right, so under the bound on the expected exercise values
that makes `Market.americanPrice` a price, the maximum of the two European values is at most
the American price. Black's approximation is this maximum; the true American price is at
least it. -/
theorem blackApproximation_le_americanPrice
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K C : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ < T) (hTH : T ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) (hT : 0 < (T : ℝ)) (hD : 0 ≤ D)
    (hC : ∀ θ : StoppingRule (market μ hWmeas S₀ m r σ).𝓕 T,
        ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
            (dividendCallExercise D K r t₁) (θ.time ω) ω
            ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) ≤ C) :
    max (bsCallFormula K r σ S₀ t₁)
        (bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T)
      ≤ (market μ hWmeas S₀ m r σ).americanPrice
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (dividendCallExercise D K r t₁) T := by
  have hKC : 0 < K + D * Real.exp (r * ((T : ℝ) - t₁)) := by
    have hexp := Real.exp_pos (r * ((T : ℝ) - t₁))
    have hprod : 0 ≤ D * Real.exp (r * ((T : ℝ) - t₁)) := mul_nonneg hD hexp.le
    linarith
  have hleg1 := expectedExercise_exDate_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := m)
    (ht₁T.le.trans hTH) hS₀ hK hσ ht₁
  have hlegT := expectedExercise_expiry_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := m)
    ht₁T hTH hS₀ hKC hσ hT
  have h1 : ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) t₁ ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      ≤ (market μ hWmeas S₀ m r σ).americanPrice
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (dividendCallExercise D K r t₁) T := by
    simpa [StoppingRule.constant] using Market.integral_le_americanPrice hC
      (StoppingRule.constant _ _ t₁ ht₁T.le)
  have h2 : ∫ ω, (market μ hWmeas S₀ m r σ).exerciseValue
        (dividendCallExercise D K r t₁) T ω ∂ (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
      ≤ (market μ hWmeas S₀ m r σ).americanPrice
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (dividendCallExercise D K r t₁) T := by
    simpa [StoppingRule.constant] using Market.integral_le_americanPrice hC
      (StoppingRule.constant _ _ T le_rfl)
  rw [← hleg1, ← hlegT]
  exact max_le h1 h2

/-- **Under the ex-date threshold, Black's approximation is its first European value.** When the
dividend does not exceed the interest forgone on the strike, stopping at the ex-date is
dominated by waiting to the horizon, so the maximum of the two European values collapses to
the shifted-strike European value at the horizon. -/
theorem blackApproximation_eq_expiry_of_dividend_le_threshold
    (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S₀ m r σ D K : ℝ} {t₁ T H : ℝ≥0} (ht₁T : t₁ < T) (hTH : T ≤ H) (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) (hT : 0 < (T : ℝ)) (hD : 0 ≤ D)
    (hDthr : D ≤ K * (1 - Real.exp (-r * ((T : ℝ) - t₁)))) :
    max (bsCallFormula K r σ S₀ t₁)
        (bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T)
      = bsCallFormula (K + D * Real.exp (r * ((T : ℝ) - t₁))) r σ S₀ T := by
  have hKC : 0 < K + D * Real.exp (r * ((T : ℝ) - t₁)) := by
    have hexp := Real.exp_pos (r * ((T : ℝ) - t₁))
    have hprod : 0 ≤ D * Real.exp (r * ((T : ℝ) - t₁)) := mul_nonneg hD hexp.le
    linarith
  have hleg1 := expectedExercise_exDate_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := m)
    (ht₁T.le.trans hTH) hS₀ hK hσ ht₁
  have hlegT := expectedExercise_expiry_eq_bsCallFormula hW hWmeas (D := D) (r := r) (m := m)
    ht₁T hTH hS₀ hKC hσ hT
  have hthr := expectedExercise_exDate_le_expectedExercise_expiry hW hWmeas (S₀ := S₀)
    (m := m) ht₁T.le hTH hσ hDthr
  rw [← hleg1, ← hlegT]
  exact max_eq_right hthr

end MathFin.Contracts.BlackScholes
