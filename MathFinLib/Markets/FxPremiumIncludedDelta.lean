/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.DividendsGreeks
public import MathFinLib.Models.BlackScholes.StrikeGreeks
public import MathFinLib.Models.Forwards.FxForwardParity

/-!
# The premium-included delta and the two at-the-money strikes of an FX smile

An FX rate `S` is the price of one unit of the foreign currency in the domestic currency. When the
option premium `V S` is paid in the foreign currency, the premium itself is a position of `V S / S`
units of that currency, and the market quotes the delta net of it, `V' S − V S / S`: the
**premium-included delta** (Reiswich and Wystup, eq. (9)). It is `S` times the spot derivative of
the option's value in foreign currency, `V S / S`. The foreign-measure delta of Bossens, Rayée,
Skantzos and Deelstra, eq. (59), is `S` times this one.

For the Garman–Kohlhagen call and put (`bsDivCallPrice`, `bsDivPutPrice` with the domestic rate
`r_d` as the rate and the foreign rate `r_f` as the yield) the premium-included deltas are
`(K / S) e^{−r_d τ} Φ(d₂)` and `−(K / S) e^{−r_d τ} Φ(−d₂)` (Bossens et al., eq. (3)).
Two consequences for the quoted smile are proved.

* **At the money.** The delta-neutral straddle has strike `F e^{σ²τ/2}` for the Black–Scholes delta
  and `F e^{−σ²τ/2}` for the premium-included delta (Bossens et al., eq. (5)), with `F` the
  forward rate `fxForward S r_d r_f τ`.
* **In the wings.** A put strike is determined by its premium-included delta. A call strike is not:
  every level between `0` and the at-the-money call delta is attained on both sides of the
  at-the-money strike. Reiswich and Wystup (§1.5) state both facts without proof and give the
  market's choice, the strike to the right of the maximum of the call delta.

## Scope

One volatility `σ` is used at every strike, so the wing results are statements about a flat smile.
The number of call strikes at a given level is shown to be at least two; that it is exactly two is
not proved. The strike at which the premium-included call delta is largest is not located.

## Main definitions

* `fxPremiumIncludedDelta`: the premium-included delta `V' S − V S / S` of a value function `V`.

## Main results

* `fxPremiumIncludedDelta_eq_mul_deriv_div`: it is `S` times the spot derivative of `V S / S`.
* `fxPremiumIncludedDelta_add`: it is additive in the option.
* `fxPremiumIncludedDelta_bsDivCallPrice`, `fxPremiumIncludedDelta_bsDivPutPrice`: the closed forms.
* `exp_mul_fxPremiumIncludedDelta_bsDivCallPrice`, `exp_mul_fxPremiumIncludedDelta_bsDivPutPrice`:
  the forward-delta variants, `(K / F) Φ(d₂)` and `−(K / F) Φ(−d₂)`.
* `deriv_bsDivStraddle_eq_zero_iff`, `fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff`: the two
  delta-neutral-straddle strikes.
* `fxPremiumIncludedDelta_bsDivCallPrice_atm`: the call delta at the second of them is
  `e^{−r_f τ} e^{−σ²τ/2} / 2`.
* `exists_two_strikes_fxPremiumIncludedDelta_call`: a call delta below that level has a strike on
  each side of the at-the-money strike.
* `existsUnique_strike_fxPremiumIncludedDelta_put`: every negative put delta has exactly one strike.

## References

* [F. Bossens, G. Rayée, N. S. Skantzos and G. Deelstra, *Vanna-Volga methods applied to FX
  derivatives: from theory to market practice*][BossensRayeeSkantzosDeelstra2010], §3.1, eqs.
  (3)–(4); §3.2, eq. (5); Appendix B, eqs. (57) and (59)
* [D. Reiswich and U. Wystup, *FX volatility smile construction*][ReiswichWystup2009], §1.3, eqs.
  (9), (10) and (12); §1.4, Table 3, the at-the-money strikes and deltas; §1.5, the two strikes of a
  call delta and the monotone put delta

## Tags

premium-included delta, premium-adjusted delta, FX option, Garman–Kohlhagen, at-the-money strike,
delta-neutral straddle, delta convention, MSC 91G20, JEL F31, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Real Set

/-- **The premium-included delta** of an option worth `V s` in domestic currency at spot `s`: the
spot derivative less the premium in units of the foreign currency. It has this meaning for `S > 0`
and `V` differentiable at `S`. -/
noncomputable def fxPremiumIncludedDelta (V : ℝ → ℝ) (S : ℝ) : ℝ := deriv V S - V S / S

/-- The premium-included delta is `S` times the spot derivative of the option's value in foreign
currency, `V s / s`. -/
theorem fxPremiumIncludedDelta_eq_mul_deriv_div {V : ℝ → ℝ} {S : ℝ} (hS : S ≠ 0)
    (hV : DifferentiableAt ℝ V S) :
    fxPremiumIncludedDelta V S = S * deriv (fun s ↦ V s / s) S := by
  rw [fxPremiumIncludedDelta, (hV.hasDerivAt.fun_div (hasDerivAt_id' S) hS).deriv]
  field_simp

/-- The premium-included delta of two options held together is the sum of their premium-included
deltas. -/
theorem fxPremiumIncludedDelta_add {V W : ℝ → ℝ} {S : ℝ} (hV : DifferentiableAt ℝ V S)
    (hW : DifferentiableAt ℝ W S) :
    fxPremiumIncludedDelta (fun s ↦ V s + W s) S
      = fxPremiumIncludedDelta V S + fxPremiumIncludedDelta W S := by
  simp only [fxPremiumIncludedDelta]
  rw [deriv_fun_add hV hW]
  ring

section GarmanKohlhagen

variable {S K r_d r_f σ τ : ℝ}

/-- **The premium-included call delta** is `(K / S) e^{−r_d τ} Φ(d₂)`. -/
theorem fxPremiumIncludedDelta_bsDivCallPrice (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    fxPremiumIncludedDelta (fun s ↦ bsDivCallPrice K r_d r_f σ s τ) S
      = K / S * exp (-(r_d * τ)) * Phi (bsd2 S K (r_d - r_f) σ τ) := by
  have h : exp (-(r_d * τ)) = exp (-(r_f * τ)) * exp (-((r_d - r_f) * τ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [fxPremiumIncludedDelta, (hasDerivAt_bsDivCallPrice_S hK hσ hS hτ).deriv,
    bsDivCallPrice_eq_formula hS hK hσ hτ, bsDivCallFormula, bsCallFormula, h]
  field_simp
  ring

/-- **The premium-included put delta** is `−(K / S) e^{−r_d τ} Φ(−d₂)`. -/
theorem fxPremiumIncludedDelta_bsDivPutPrice (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    fxPremiumIncludedDelta (fun s ↦ bsDivPutPrice K r_d r_f σ s τ) S
      = -(K / S * exp (-(r_d * τ)) * Phi (-bsd2 S K (r_d - r_f) σ τ)) := by
  have h : exp (-(r_d * τ)) = exp (-(r_f * τ)) * exp (-((r_d - r_f) * τ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [fxPremiumIncludedDelta, (hasDerivAt_bsDivPutPrice_S hK hσ hS hτ).deriv,
    bsDivPutPrice_eq_formula hS hK hσ hτ, bsDivPutFormula, bsPutFormula, h]
  field_simp
  ring

private lemma exp_mul_strike_ratio (hS : 0 < S) (K r_d r_f τ : ℝ) :
    exp (r_f * τ) * (K / S * exp (-(r_d * τ))) = K / fxForward S r_d r_f τ := by
  have h : exp (r_f * τ) * exp (-(r_d * τ)) * exp ((r_d - r_f) * τ) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
    ring
  rw [fxForward, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff hS.ne' (by positivity)]
  linear_combination K * S * h

/-- The premium-included call delta against the forward, the spot delta divided by the foreign
discount factor, is `(K / F) Φ(d₂)`. -/
theorem exp_mul_fxPremiumIncludedDelta_bsDivCallPrice (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    exp (r_f * τ) * fxPremiumIncludedDelta (fun s ↦ bsDivCallPrice K r_d r_f σ s τ) S
      = K / fxForward S r_d r_f τ * Phi (bsd2 S K (r_d - r_f) σ τ) := by
  rw [fxPremiumIncludedDelta_bsDivCallPrice hS hK hσ hτ, ← mul_assoc, exp_mul_strike_ratio hS]

/-- The premium-included put delta against the forward is `−(K / F) Φ(−d₂)`. -/
theorem exp_mul_fxPremiumIncludedDelta_bsDivPutPrice (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    exp (r_f * τ) * fxPremiumIncludedDelta (fun s ↦ bsDivPutPrice K r_d r_f σ s τ) S
      = -(K / fxForward S r_d r_f τ * Phi (-bsd2 S K (r_d - r_f) σ τ)) := by
  rw [fxPremiumIncludedDelta_bsDivPutPrice hS hK hσ hτ, mul_neg, ← mul_assoc,
    exp_mul_strike_ratio hS]

/-! ## The two at-the-money strikes -/

private lemma eq_fxForward_mul_exp_iff (hS : 0 < S) (hK : 0 < K) (a : ℝ) :
    K = fxForward S r_d r_f τ * exp a ↔ log (S / K) + ((r_d - r_f) * τ + a) = 0 := by
  rw [fxForward, mul_assoc, ← Real.exp_add, log_div hS.ne' hK.ne',
    ← Real.log_injOn_pos.eq_iff (mem_Ioi.2 hK) (mem_Ioi.2 (mul_pos hS (exp_pos _))),
    log_mul hS.ne' (exp_pos _).ne', log_exp]
  constructor <;> intro h <;> linarith

private lemma bsd1_eq_zero_iff (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    bsd1 S K (r_d - r_f) σ τ = 0 ↔ K = fxForward S r_d r_f τ * exp (σ ^ 2 * τ / 2) := by
  rw [bsd1, div_eq_zero_iff, or_iff_left (mul_pos hσ (sqrt_pos.2 hτ)).ne',
    eq_fxForward_mul_exp_iff hS hK]
  ring_nf

private lemma bsd2_eq_zero_iff (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    bsd2 S K (r_d - r_f) σ τ = 0 ↔ K = fxForward S r_d r_f τ * exp (-(σ ^ 2 * τ / 2)) := by
  rw [bsd2_eq hσ hτ, div_eq_zero_iff, or_iff_left (mul_pos hσ (sqrt_pos.2 hτ)).ne',
    eq_fxForward_mul_exp_iff hS hK]
  ring_nf

private lemma Phi_sub_Phi_neg_eq_zero_iff (x : ℝ) : Phi x - Phi (-x) = 0 ↔ x = 0 := by
  rw [sub_eq_zero, strictMono_Phi.injective.eq_iff]
  constructor <;> intro h <;> linarith

/-- **The at-the-money strike of the Black–Scholes delta.** The straddle's spot delta vanishes
exactly at the strike `F e^{σ²τ/2}`. Its log-strike against the forward is the `σ²τ/2` of
`fxDeltaStrike_zero`, where `fxAtmStrike_delta` gives the call the driftless forward delta `1/2`
(`FxSmileQuotes.lean`). -/
theorem deriv_bsDivStraddle_eq_zero_iff (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    deriv (fun s ↦ bsDivCallPrice K r_d r_f σ s τ + bsDivPutPrice K r_d r_f σ s τ) S = 0
      ↔ K = fxForward S r_d r_f τ * exp (σ ^ 2 * τ / 2) := by
  rw [((hasDerivAt_bsDivCallPrice_S hK hσ hS hτ).fun_add
    (hasDerivAt_bsDivPutPrice_S hK hσ hS hτ)).deriv, ← sub_eq_add_neg, ← mul_sub,
    mul_eq_zero, or_iff_right (exp_pos _).ne', Phi_sub_Phi_neg_eq_zero_iff,
    bsd1_eq_zero_iff hS hK hσ hτ]

/-- **The at-the-money strike of the premium-included delta.** The straddle's premium-included
delta vanishes exactly at the strike `F e^{−σ²τ/2}`. -/
theorem fxPremiumIncludedDelta_bsDivStraddle_eq_zero_iff (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hτ : 0 < τ) :
    fxPremiumIncludedDelta
        (fun s ↦ bsDivCallPrice K r_d r_f σ s τ + bsDivPutPrice K r_d r_f σ s τ) S = 0
      ↔ K = fxForward S r_d r_f τ * exp (-(σ ^ 2 * τ / 2)) := by
  have hadd := fxPremiumIncludedDelta_add
    (hasDerivAt_bsDivCallPrice_S (r := r_d) (q := r_f) hK hσ hS hτ).differentiableAt
    (hasDerivAt_bsDivPutPrice_S (r := r_d) (q := r_f) hK hσ hS hτ).differentiableAt
  rw [hadd, fxPremiumIncludedDelta_bsDivCallPrice hS hK hσ hτ,
    fxPremiumIncludedDelta_bsDivPutPrice hS hK hσ hτ, ← sub_eq_add_neg, ← mul_sub, mul_eq_zero,
    or_iff_right (by positivity), Phi_sub_Phi_neg_eq_zero_iff, bsd2_eq_zero_iff hS hK hσ hτ]

/-- **The at-the-money call delta** in the premium-included convention is
`e^{−r_f τ} e^{−σ²τ/2} / 2`, the factor `e^{−σ²τ/2}` below the `e^{−r_f τ} / 2` of the
Black–Scholes convention. -/
theorem fxPremiumIncludedDelta_bsDivCallPrice_atm (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    fxPremiumIncludedDelta (fun s ↦
        bsDivCallPrice (fxForward S r_d r_f τ * exp (-(σ ^ 2 * τ / 2))) r_d r_f σ s τ) S
      = exp (-(r_f * τ)) * exp (-(σ ^ 2 * τ / 2)) / 2 := by
  have hF : 0 < fxForward S r_d r_f τ := mul_pos hS (exp_pos _)
  have hK := mul_pos hF (exp_pos (-(σ ^ 2 * τ / 2)))
  have h := exp_mul_fxPremiumIncludedDelta_bsDivCallPrice (r_d := r_d) (r_f := r_f) hS hK hσ hτ
  rw [(bsd2_eq_zero_iff hS hK hσ hτ).2 rfl, Phi_zero, mul_div_cancel_left₀ _ hF.ne'] at h
  rw [eq_div_iff two_ne_zero, Real.exp_neg (r_f * τ), eq_inv_mul_iff_mul_eq₀ (exp_pos _).ne']
  linear_combination 2 * h

/-! ## Strikes from premium-included deltas -/

private lemma continuousOn_bsd2_K (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) (r : ℝ) :
    ContinuousOn (fun k ↦ bsd2 S k r σ τ) (Ioi 0) := fun _ hk ↦
  (hasDerivAt_bsd2_K S r σ τ hS hσ hτ hk).continuousAt.continuousWithinAt

private lemma strictAntiOn_bsd2_K (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) (r : ℝ) :
    StrictAntiOn (fun k ↦ bsd2 S k r σ τ) (Ioi 0) := fun k hk l hl hkl ↦ by
  have hk : 0 < k := hk
  have hl : 0 < l := hl
  simp only [bsd2_eq hσ hτ]
  gcongr

/-- **A premium-included call delta does not determine the strike.** Every level strictly between
`0` and the at-the-money call delta is the premium-included delta of a call struck below the
at-the-money strike `F e^{−σ²τ/2}` and of one struck above it. -/
theorem exists_two_strikes_fxPremiumIncludedDelta_call (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ < exp (-(r_f * τ)) * exp (-(σ ^ 2 * τ / 2)) / 2) :
    ∃ K₁ K₂, 0 < K₁ ∧ K₁ < fxForward S r_d r_f τ * exp (-(σ ^ 2 * τ / 2)) ∧
      fxForward S r_d r_f τ * exp (-(σ ^ 2 * τ / 2)) < K₂ ∧
      fxPremiumIncludedDelta (fun s ↦ bsDivCallPrice K₁ r_d r_f σ s τ) S = Δ ∧
      fxPremiumIncludedDelta (fun s ↦ bsDivCallPrice K₂ r_d r_f σ s τ) S = Δ := by
  set A := fxForward S r_d r_f τ * exp (-(σ ^ 2 * τ / 2)) with hA
  have hA0 : 0 < A := mul_pos (mul_pos hS (exp_pos _)) (exp_pos _)
  let g : ℝ → ℝ := fun k ↦ k / S * exp (-(r_d * τ)) * Phi (bsd2 S k (r_d - r_f) σ τ)
  have hg {k : ℝ} (hk : 0 < k) :
      fxPremiumIncludedDelta (fun s ↦ bsDivCallPrice k r_d r_f σ s τ) S = g k :=
    fxPremiumIncludedDelta_bsDivCallPrice hS hk hσ hτ
  have hcont : ContinuousOn g (Ioi 0) :=
    ((continuousOn_id.div_const S).mul_const _).mul
      (continuous_Phi.comp_continuousOn (continuousOn_bsd2_K hS hσ hτ _))
  have hgA : Δ < g A := by
    rw [← hg hA0, hA, fxPremiumIncludedDelta_bsDivCallPrice_atm hS hσ hτ]
    exact hΔ'
  -- Below the money: `Φ < 1` puts the strike `Δ S e^{r_d τ}` under the level `Δ`.
  let a := Δ * S / exp (-(r_d * τ))
  have ha0 : 0 < a := by positivity
  have hga {k : ℝ} : g k = Δ * (k / a) * Phi (bsd2 S k (r_d - r_f) σ τ) := by
    simp only [g, a]
    field_simp
  have haA : a < A := by
    by_contra! h
    have h1 : A / a ≤ 1 := (div_le_one ha0).2 h
    have h2 := (Phi_mem_Ioo (bsd2 S A (r_d - r_f) σ τ)).2
    rw [hga] at hgA
    nlinarith [Phi_pos (bsd2 S A (r_d - r_f) σ τ), div_pos hA0 ha0,
      mul_le_mul_of_nonneg_left h1 hΔ.le]
  have hgaΔ : g a ≤ Δ := by
    rw [hga, div_self ha0.ne', mul_one]
    exact mul_le_of_le_one_right hΔ.le (Phi_le_one _)
  obtain ⟨K₁, ⟨h1a, h1A⟩, h1⟩ := intermediate_value_Icc haA.le
    (hcont.mono fun k hk ↦ ha0.trans_le hk.1) ⟨hgaΔ, hgA.le⟩
  -- Above the money: the premium is nonnegative, so the Black–Scholes delta bounds this one.
  have hp : Δ * exp (r_f * τ) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    have h1 : exp (-(σ ^ 2 * τ / 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg σ])
    calc Δ * exp (r_f * τ)
        < exp (-(r_f * τ)) * exp (-(σ ^ 2 * τ / 2)) / 2 * exp (r_f * τ) := by gcongr
      _ = exp (-(σ ^ 2 * τ / 2)) / 2 := by rw [Real.exp_neg (r_f * τ)]; field_simp
      _ ≤ 1 / 2 := by gcongr
  have hp' : Δ * exp (r_f * τ) ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  set z := PhiInv (Δ * exp (r_f * τ))
  have hz : z < 0 := by
    by_contra! h
    linarith [(PhiInv_nonneg_iff hp').1 h, hp.2]
  have hsq : 0 < σ * √τ := mul_pos hσ (sqrt_pos.2 hτ)
  let b := S * exp ((r_d - r_f + σ ^ 2 / 2) * τ - σ * √τ * z)
  have hb0 : 0 < b := mul_pos hS (exp_pos _)
  have hd1 : bsd1 S b (r_d - r_f) σ τ = z := by
    rw [bsd1, div_eq_iff hsq.ne', log_div hS.ne' hb0.ne', log_mul hS.ne' (exp_pos _).ne', log_exp]
    ring
  have hAb : A < b := by
    rw [hA, fxForward, mul_assoc, ← Real.exp_add]
    refine mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) hS
    nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos hsq) hz, mul_pos (pow_pos hσ 2) hτ]
  have hgb : g b ≤ Δ := by
    have hC : 0 ≤ bsDivCallPrice b r_d r_f σ S τ := bsCallPrice_nonneg _ _ _ _ _
    rw [← hg hb0, fxPremiumIncludedDelta, (hasDerivAt_bsDivCallPrice_S hb0 hσ hS hτ).deriv, hd1,
      Phi_PhiInv hp', mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact sub_le_self _ (div_nonneg hC hS.le)
  obtain ⟨K₂, ⟨h2A, h2b⟩, h2⟩ := intermediate_value_Icc' hAb.le
    (hcont.mono fun k hk ↦ hA0.trans_le hk.1) ⟨hgb, hgA.le⟩
  have hK₁ := ha0.trans_le h1a
  have hK₂ := hA0.trans_le h2A
  exact ⟨K₁, K₂, hK₁, h1A.lt_of_ne fun h ↦ hgA.ne' (h ▸ h1),
    h2A.lt_of_ne fun h ↦ hgA.ne' (h ▸ h2), (hg hK₁).trans h1, (hg hK₂).trans h2⟩

/-- **A premium-included put delta determines the strike.** Every negative level,
below `−1` too, is the premium-included delta of exactly one put. -/
theorem existsUnique_strike_fxPremiumIncludedDelta_put (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ)
    {Δ : ℝ} (hΔ : Δ < 0) :
    ∃! K, 0 < K ∧ fxPremiumIncludedDelta (fun s ↦ bsDivPutPrice K r_d r_f σ s τ) S = Δ := by
  let g : ℝ → ℝ := fun k ↦ k / S * exp (-(r_d * τ)) * Phi (-bsd2 S k (r_d - r_f) σ τ)
  have hg {k : ℝ} (hk : 0 < k) :
      fxPremiumIncludedDelta (fun s ↦ bsDivPutPrice k r_d r_f σ s τ) S = -g k :=
    fxPremiumIncludedDelta_bsDivPutPrice hS hk hσ hτ
  have hcont : ContinuousOn g (Ioi 0) :=
    ((continuousOn_id.div_const S).mul_const _).mul
      (continuous_Phi.comp_continuousOn (continuousOn_bsd2_K hS hσ hτ _).neg)
  have hmono : StrictMonoOn g (Ioi 0) := fun k hk l hl hkl ↦ by
    have hk0 : 0 < k := hk
    have h := Phi_lt_Phi (neg_lt_neg (strictAntiOn_bsd2_K hS hσ hτ (r_d - r_f) hk hl hkl))
    have := Phi_pos (-bsd2 S k (r_d - r_f) σ τ)
    simp only [g]
    gcongr
  let a := -Δ * S / exp (-(r_d * τ))
  have ha0 : 0 < a := div_pos (mul_pos (neg_pos.2 hΔ) hS) (exp_pos _)
  have hga {k : ℝ} : g k = -Δ * (k / a) * Phi (-bsd2 S k (r_d - r_f) σ τ) := by
    have := hΔ.ne
    simp only [g, a]
    field_simp
  have hgaΔ : g a ≤ -Δ := by
    rw [hga, div_self ha0.ne', mul_one]
    exact mul_le_of_le_one_right (neg_pos.2 hΔ).le (Phi_le_one _)
  set A := fxForward S r_d r_f τ * exp (-(σ ^ 2 * τ / 2))
  have hA0 : 0 < A := mul_pos (mul_pos hS (exp_pos _)) (exp_pos _)
  let b := max A (2 * a)
  have hb0 : 0 < b := hA0.trans_le (le_max_left _ _)
  have hgb : -Δ ≤ g b := by
    have h1 : 1 / 2 ≤ Phi (-bsd2 S b (r_d - r_f) σ τ) := by
      have h := (strictAntiOn_bsd2_K hS hσ hτ (r_d - r_f)).antitoneOn hA0 hb0 (le_max_left _ _)
      simp only [(bsd2_eq_zero_iff hS hA0 hσ hτ).2 rfl] at h
      rw [← Phi_zero]
      exact Phi_le_Phi (by linarith)
    have h2 : 2 ≤ b / a := (le_div_iff₀ ha0).2 (le_max_right _ _)
    rw [hga]
    nlinarith [mul_le_mul h2 h1 (by norm_num) (by positivity)]
  obtain ⟨K, ⟨haK, _⟩, hK⟩ := intermediate_value_Icc
    ((by linarith : a ≤ 2 * a).trans (le_max_right _ _))
    (hcont.mono fun k hk ↦ ha0.trans_le hk.1) ⟨hgaΔ, hgb⟩
  have hK0 := ha0.trans_le haK
  refine ⟨K, ⟨hK0, by rw [hg hK0, hK, neg_neg]⟩, fun l ⟨hl0, hl⟩ ↦ ?_⟩
  exact hmono.injOn hl0 hK0 (by rw [hK, ← hl, hg hl0, neg_neg])

end GarmanKohlhagen

end MathFinLib
