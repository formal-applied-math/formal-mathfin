/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Models.BlackScholes.Price
public import MathFinLib.Probability.Gaussian.NormalTail

/-!
# Limiting values of the Black–Scholes call price

The spot and maturity limits of the call closed form `bsCallFormula`, completing the
volatility limits `tendsto_bsCallFormula_sigma_atTop` of
`MathFinLib/Models/BlackScholes/ImpliedVolatility.lean` and `tendsto_bsCallFormula_sigma_zero`
of `MathFinLib/Models/BlackScholes/ImpliedVolExistence.lean`: as the spot `S → ∞` the difference
between the call and its forward-adjusted intrinsic value `S − K e^{−rτ}` tends to zero; as
`S → 0⁺` it tends to `0`; and as the maturity `τ → ∞` with `r > 0` it tends to the spot `S`. Each
limit composes the tails of the standard normal distribution function with the `d₁`, `d₂` arguments.
The deep-in-the-money rate comes from the Mills bound `-x Φ(x) ≤ φ(x)` transported by the
Black–Scholes identity `S φ(d₁) = K e^{−rτ} φ(d₂)`, the same kind of transport as in the
Black-form tail condition (`blackForm_tendsto_zero_iff_dpl_tendsto_atBot`), which carries the
bound by `eᵏ φ(d₋) = φ(d₊)`.

## Main results

* `tendsto_bsCallFormula_S_atTop` — `bsCallFormula K r σ S τ − (S − K e^{−rτ}) → 0` as `S → ∞`.
* `tendsto_bsCallFormula_S_zero` — `bsCallFormula K r σ S τ → 0` as `S → 0⁺`.
* `tendsto_bsCallFormula_tau_atTop` — `bsCallFormula K r σ S τ → S` as `τ → ∞`, for `r > 0`.
* `tendsto_bsCallPrice_S_atTop`, `tendsto_bsCallPrice_S_zero`, and
  `tendsto_bsCallPrice_tau_atTop` give the limits of the canonical contract value.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 15, eqs. (15.20)–(15.21)
  (the price formulas; the properties-of-the-formula discussion gives the spot limits and poses
  the maturity limit)
* [Roper, *Arbitrage free implied volatility surfaces*][Roper2010], Theorem 2.1
  (related strike-limit condition). The spot-limit argument here uses
  `neg_mul_Phi_le_gaussianPDFReal` from `Probability/Gaussian/NormalTail.lean`.

## Tags

price limits, Black–Scholes call, deep in the money, deep out of the money, perpetual option,
standard normal tail, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter Topology ProbabilityTheory MeasureTheory Real

/-! ### The `d₁` argument in the spot

The log term `log (S / K)` dominates the fixed constant, so `(log (S/K) + c)/(σ√τ)` follows
the log to `+∞` as `S → ∞` and to `−∞` as `S → 0⁺`, for every fixed constant `c`. -/

/-- `d₂` expands to `(log (S / K) + (r − σ²/2) τ) / (σ √τ)`. -/
private lemma bsd2_eq_log_term {K r σ : ℝ} (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) (S : ℝ) :
    bsd2 S K r σ τ = (Real.log (S / K) + (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ) := by
  simp only [bsd2, bsd1]
  field_simp
  rw [Real.sq_sqrt hτ.le]
  ring

/-- Both `d₁` and `d₂` tend to `+∞` as the spot tends to `+∞`: the log term `log (S / K)`
dominates the fixed drift terms. -/
private lemma tendsto_bsd_S_atTop {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun S : ℝ ↦ bsd1 S K r σ τ) atTop atTop ∧
      Tendsto (fun S : ℝ ↦ bsd2 S K r σ τ) atTop atTop := by
  have hστ : 0 < σ * Real.sqrt τ := mul_pos hσ (Real.sqrt_pos.mpr hτ)
  -- `c - |c| ≤ c` whatever the sign of the drift term `c`, so one bound serves `d₁` and `d₂`
  have hmap (c : ℝ) : Tendsto (fun S : ℝ ↦ Real.log (Real.exp (c - |c|) / K * S)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_const_mul_atTop_of_pos (div_pos (Real.exp_pos _) hK)).mpr tendsto_id)
  have hlb (c : ℝ) (f : ℝ → ℝ)
      (hf : ∀ S : ℝ, f S = (Real.log (S / K) + c) / (σ * Real.sqrt τ)) :
      ∀ᶠ S in atTop, Real.log (Real.exp (c - |c|) / K * S) / (σ * Real.sqrt τ) ≤ f S := by
    refine (eventually_gt_atTop 0).mono fun S hS ↦ ?_
    rw [hf S]
    have hls : Real.log (S / K) = Real.log S - Real.log K :=
      Real.log_div (by positivity) hK.ne'
    have hle : Real.log (Real.exp (c - |c|) / K * S) = Real.log (Real.exp (c - |c|) / K)
        + Real.log S := Real.log_mul (by positivity) hS.ne'
    have hld : Real.log (Real.exp (c - |c|) / K) = c - |c| - Real.log K := by
      rw [Real.log_div (Real.exp_ne_zero _) hK.ne', Real.log_exp]
    rw [div_le_div_iff_of_pos_right hστ, hle, hld, hls]
    linarith [abs_nonneg c]
  refine ⟨?_, ?_⟩
  · exact Filter.tendsto_atTop_mono' atTop
      (hlb ((r + σ ^ 2 / 2) * τ) (fun S ↦ bsd1 S K r σ τ) fun S ↦ rfl)
      ((Filter.Tendsto.atTop_div_const hστ (hmap ((r + σ ^ 2 / 2) * τ))))
  · exact Filter.tendsto_atTop_mono' atTop
      (hlb ((r - σ ^ 2 / 2) * τ) (fun S ↦ bsd2 S K r σ τ) fun S ↦
        bsd2_eq_log_term hσ hτ S)
      (Filter.Tendsto.atTop_div_const hστ (hmap ((r - σ ^ 2 / 2) * τ)))

/-- Both `d₁` and `d₂` tend to `−∞` as the spot tends to `0⁺`. -/
private lemma tendsto_bsd_S_atBot {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun S : ℝ ↦ bsd1 S K r σ τ) (𝓝[>] (0 : ℝ)) atBot ∧
      Tendsto (fun S : ℝ ↦ bsd2 S K r σ τ) (𝓝[>] (0 : ℝ)) atBot := by
  have hστ : 0 < σ * Real.sqrt τ := mul_pos hσ (Real.sqrt_pos.mpr hτ)
  have hpos : ∀ᶠ S in 𝓝[>] (0 : ℝ), 0 < S :=
    eventually_mem_nhdsWithin.mono fun S hS ↦ Set.mem_Ioi.mp hS
  -- `|c| ≥ c` whatever the sign of the drift term `c`, so one bound serves `d₁` and `d₂`
  have hmap (c : ℝ) : Tendsto (fun S : ℝ ↦ Real.log (Real.exp |c| / K * S)
        / (σ * Real.sqrt τ)) (𝓝[>] (0 : ℝ)) atBot := by
    have hbase : Tendsto (fun S : ℝ ↦ Real.exp |c| / K * S) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ((continuous_const_mul (Real.exp |c| / K)).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    have hmem : ∀ᶠ S in 𝓝[>] (0 : ℝ), Real.exp |c| / K * S ∈ Set.Ioi (0 : ℝ) := by
      refine hpos.mono fun S hS ↦ ?_
      rw [Set.mem_Ioi]
      positivity
    have h : Tendsto (fun S : ℝ ↦ Real.exp |c| / K * S) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbase hmem
    exact (Real.tendsto_log_nhdsGT_zero.comp h).atBot_div_const hστ
  have hub (c : ℝ) (f : ℝ → ℝ)
      (hf : ∀ S : ℝ, f S = (Real.log (S / K) + c) / (σ * Real.sqrt τ)) :
      ∀ᶠ S in 𝓝[>] (0 : ℝ), f S ≤ Real.log (Real.exp |c| / K * S) / (σ * Real.sqrt τ) := by
    refine hpos.mono fun S hS ↦ ?_
    rw [hf S]
    have hls : Real.log (S / K) = Real.log S - Real.log K :=
      Real.log_div (by positivity) hK.ne'
    have hle : Real.log (Real.exp |c| / K * S) = Real.log (Real.exp |c| / K) + Real.log S :=
      Real.log_mul (by positivity) hS.ne'
    have hld : Real.log (Real.exp |c| / K) = |c| - Real.log K := by
      rw [Real.log_div (Real.exp_ne_zero _) hK.ne', Real.log_exp]
    rw [div_le_div_iff_of_pos_right hστ, hle, hld, hls]
    linarith [le_abs_self c]
  refine ⟨?_, ?_⟩
  · exact tendsto_atBot_mono' (𝓝[>] (0 : ℝ))
      (hub ((r + σ ^ 2 / 2) * τ) (fun S ↦ bsd1 S K r σ τ) fun S ↦ rfl)
      (hmap ((r + σ ^ 2 / 2) * τ))
  · exact tendsto_atBot_mono' (𝓝[>] (0 : ℝ))
      (hub ((r - σ ^ 2 / 2) * τ) (fun S ↦ bsd2 S K r σ τ) fun S ↦
        bsd2_eq_log_term hσ hτ S)
      (hmap ((r - σ ^ 2 / 2) * τ))

/-! ### The spot and maturity limits -/

/-- **Deep in the money**: the difference between the call and its forward-adjusted intrinsic
value `S − K e^{−rτ}` tends to zero as spot tends to `+∞`. The bound on the out-of-the-money leg
is the Mills bound transported by the Black–Scholes identity `S φ(d₁) = K e^{−rτ} φ(d₂)`. -/
theorem tendsto_bsCallFormula_S_atTop {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun S : ℝ ↦ bsCallFormula K r σ S τ - (S - K * Real.exp (-(r * τ)))) atTop (𝓝 0) := by
  have hd := tendsto_bsd_S_atTop (K := K) (r := r) (σ := σ) hK hσ hτ
  have hd1 := hd.1
  have hd2 := hd.2
  have hdcmp : (fun S : ℝ ↦ bsCallFormula K r σ S τ - (S - K * Real.exp (-(r * τ))))
      = fun S ↦ -(S * Phi (-bsd1 S K r σ τ))
        + K * Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ) := by
    funext S
    rw [bsCallFormula, Phi_neg, Phi_neg]
    ring
  rw [hdcmp]
  have hbound : ∀ᶠ S in atTop,
      S * Phi (-bsd1 S K r σ τ) ≤ K * Real.exp (-(r * τ)) * (bsd1 S K r σ τ)⁻¹ := by
    refine ((eventually_gt_atTop 0).and (hd1.eventually_gt_atTop 0)).mono fun S h ↦ ?_
    obtain ⟨hS, hpos⟩ := h
    have hm := neg_mul_Phi_le_gaussianPDFReal (-bsd1 S K r σ τ)
    rw [neg_neg, gaussianPDFReal_zero_one_neg] at hm
    have hid := bs_identity (S := S) (K := K) (r := r) (σ := σ) (τ := τ) hS hK hσ hτ
    have hbnd : K * Real.exp (-(r * τ)) * (gaussianPDFReal 0 1 (bsd2 S K r σ τ)
          * (bsd1 S K r σ τ)⁻¹)
        ≤ K * Real.exp (-(r * τ)) * (1 * (bsd1 S K r σ τ)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (gaussianPDFReal_zero_one_le_one _)
          (inv_nonneg.2 hpos.le)) (mul_nonneg hK.le (Real.exp_pos _).le)
    have hΦd : Phi (-bsd1 S K r σ τ)
        ≤ gaussianPDFReal 0 1 (bsd1 S K r σ τ) / bsd1 S K r σ τ :=
      (le_div_iff₀ hpos).2 (by rw [mul_comm]; exact hm)
    rw [div_eq_mul_inv] at hΦd
    calc S * Phi (-bsd1 S K r σ τ)
        ≤ S * (gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ)⁻¹) :=
          mul_le_mul_of_nonneg_left hΦd hS.le
      _ = S * gaussianPDFReal 0 1 (bsd1 S K r σ τ) * (bsd1 S K r σ τ)⁻¹ :=
          (mul_assoc _ _ _).symm
      _ = K * Real.exp (-(r * τ)) * gaussianPDFReal 0 1 (bsd2 S K r σ τ)
            * (bsd1 S K r σ τ)⁻¹ := by rw [hid]
      _ ≤ K * Real.exp (-(r * τ)) * 1 * (bsd1 S K r σ τ)⁻¹ :=
          by simpa [mul_assoc] using hbnd
      _ = K * Real.exp (-(r * τ)) * (bsd1 S K r σ τ)⁻¹ := by rw [mul_one]
  have hg : Tendsto (fun S : ℝ ↦ K * Real.exp (-(r * τ)) * (bsd1 S K r σ τ)⁻¹) atTop (𝓝 0) := by
    simpa using (Filter.Tendsto.inv_tendsto_atTop hd1).const_mul (K * Real.exp (-(r * τ)))
  have h1 : Tendsto (fun S : ℝ ↦ S * Phi (-bsd1 S K r σ τ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ hbound
    exact (eventually_ge_atTop 0).mono fun S hS ↦ mul_nonneg hS (Phi_nonneg _)
  have h2 : Tendsto (fun S : ℝ ↦ K * Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ)) atTop (𝓝 0) :=
    by
      simpa using (tendsto_Phi_atBot.comp (tendsto_neg_atTop_atBot.comp hd2)).const_mul
        (K * Real.exp (-(r * τ)))
  have hfinal : Tendsto (fun S : ℝ ↦ -(S * Phi (-bsd1 S K r σ τ))
      + K * Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ)) atTop (𝓝 0) :=
    by simpa using h1.neg.add h2
  exact hfinal

/-- **Deep out of the money**: the call tends to `0` as the spot tends to `0⁺`. -/
theorem tendsto_bsCallFormula_S_zero {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun S : ℝ ↦ bsCallFormula K r σ S τ) (𝓝[>] 0) (𝓝 0) := by
  have hd := tendsto_bsd_S_atBot (K := K) (r := r) (σ := σ) hK hσ hτ
  have hd1 := hd.1
  have hd2 := hd.2
  have hfun : (fun S : ℝ ↦ bsCallFormula K r σ S τ)
      = fun S ↦ S * Phi (bsd1 S K r σ τ) - K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ) :=
    funext fun S ↦ rfl
  have hterm1 : Tendsto (fun S : ℝ ↦ S * Phi (bsd1 S K r σ τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul (tendsto_Phi_atBot.comp hd1)
  have hterm2 : Tendsto (fun S : ℝ ↦ K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_Phi_atBot.comp hd2).const_mul (K * Real.exp (-(r * τ)))
  rw [hfun]
  simpa using hterm1.sub hterm2

/-- **The perpetual limit**: as the maturity tends to `+∞` with `r > 0`, the call tends to the
spot `S`: the discount `K e^{−rτ}` dies and `Φ(d₁)` tends to `1`. -/
theorem tendsto_bsCallFormula_tau_atTop {K σ : ℝ} (hK : 0 < K) {r : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (S : ℝ) : Tendsto (fun τ : ℝ ↦ bsCallFormula K r σ S τ) atTop (𝓝 S) := by
  have ha : 0 < r + σ ^ 2 / 2 := by positivity
  have hd1 : Tendsto (fun τ : ℝ ↦ bsd1 S K r σ τ) atTop atTop := by
    have hlb : ∀ᶠ τ in atTop,
        ((r + σ ^ 2 / 2) / 2 / σ) * Real.sqrt τ ≤ bsd1 S K r σ τ := by
      refine (eventually_ge_atTop (max 1 (2 * |Real.log (S / K)| / (r + σ ^ 2 / 2)))).mono
        fun τ hτ ↦ ?_
      have h1 : (1 : ℝ) ≤ τ := le_trans (le_max_left _ _) hτ
      have hτpos : 0 ≤ τ := le_trans (by norm_num) h1
      have hM : 0 < σ * Real.sqrt τ :=
        mul_pos hσ (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) h1))
      have hlog : |Real.log (S / K)| ≤ ((r + σ ^ 2 / 2) / 2) * τ := by
        have h2 : 2 * |Real.log (S / K)| / (r + σ ^ 2 / 2) ≤ τ := (le_max_right _ _).trans hτ
        rw [div_le_iff₀ ha] at h2
        linarith [abs_nonneg (Real.log (S / K))]
      rw [bsd1, le_div_iff₀ hM]
      calc ((r + σ ^ 2 / 2) / 2 / σ) * Real.sqrt τ * (σ * Real.sqrt τ)
          = (r + σ ^ 2 / 2) / 2 * ((Real.sqrt τ * Real.sqrt τ) * (σ / σ)) := by
            ring
        _ = (r + σ ^ 2 / 2) / 2 * τ := by
            rw [Real.mul_self_sqrt hτpos, div_self hσ.ne', mul_one]
        _ ≤ Real.log (S / K) + (r + σ ^ 2 / 2) * τ := by
            have h4 : (r + σ ^ 2 / 2) * τ = 2 * (((r + σ ^ 2 / 2) / 2) * τ) := by ring
            have hneg := neg_abs_le (Real.log (S / K))
            linarith [h4, hlog, hneg]
    exact Filter.tendsto_atTop_mono' atTop hlb
      ((tendsto_const_mul_atTop_of_pos (by positivity)).mpr Real.tendsto_sqrt_atTop)
  have hPhi := (tendsto_Phi_atTop.comp hd1).const_mul S
  have hexp0 : Tendsto (fun τ : ℝ ↦ K * Real.exp (-(r * τ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hr).mpr
        tendsto_id))).const_mul K
  have hterm : Tendsto (fun τ : ℝ ↦ K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun τ ↦
        mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (Phi_nonneg _))
      (Eventually.of_forall fun τ ↦ by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (Phi_le_one _)
          (mul_nonneg hK.le (Real.exp_pos _).le))
  have hfun : (fun τ : ℝ ↦ bsCallFormula K r σ S τ)
      = fun τ ↦ S * Phi (bsd1 S K r σ τ) - K * Real.exp (-(r * τ)) * Phi (bsd2 S K r σ τ) :=
    funext fun τ ↦ rfl
  rw [hfun]
  simpa using hPhi.sub hterm

/-! ### Limits of the canonical call value -/

/-- The canonical call value minus the forward's value tends to zero as spot tends to infinity. -/
theorem tendsto_bsCallPrice_S_atTop {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun S ↦ bsCallPrice K r σ S τ - (S - K * Real.exp (-(r * τ)))) atTop (𝓝 0) := by
  refine (tendsto_bsCallFormula_S_atTop (r := r) hK hσ hτ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using by
    rw [bsCallPrice_eq_formula hs hK hσ hτ]

/-- The canonical call value tends to zero as spot tends to zero from above. -/
theorem tendsto_bsCallPrice_S_zero {K r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun S ↦ bsCallPrice K r σ S τ) (𝓝[>] 0) (𝓝 0) := by
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := eventually_mem_nhdsWithin
  exact (tendsto_bsCallFormula_S_zero (r := r) hK hσ hτ).congr' <|
    hPos.mono fun _ hs ↦ (bsCallPrice_eq_formula hs hK hσ hτ).symm

/-- At positive rates, the canonical call value tends to the positive spot as maturity grows. -/
theorem tendsto_bsCallPrice_tau_atTop {K r σ S : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hσ : 0 < σ) (hS : 0 < S) : Tendsto (fun τ ↦ bsCallPrice K r σ S τ) atTop (𝓝 S) :=
  (tendsto_bsCallFormula_tau_atTop hK hr hσ S).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ (bsCallPrice_eq_formula hS hK hσ ht).symm

end MathFinLib
