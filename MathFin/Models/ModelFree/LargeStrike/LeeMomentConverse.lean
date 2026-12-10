/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.ModelFree.LargeStrike.LeeMomentMarket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lee's moment formula, the converse: a capped implied variance forces moments

If the implied total variance of a market's calls is eventually at most `β log(K/S₀)` with
`0 < β < 2`, then the call prices are `O(K^{−q})` with `q = (2 − β)²/(8β)`: the Black–Scholes call
at total variance `βx` is at most `S exp(−x(2 − β)²/(8β))`, the Chernoff bound at the sharp
exponent. A call price `O(K^{−q})` makes the moments `𝔼[S_T^{1+p}]`, `p < q`, finite: by the layer
cake formula `𝔼[Y^{1+p}] = (1+p)∫ t^p Q(Y ≥ t) dt`, and Markov's inequality on the call bounds
`Q(Y ≥ 2K) ≤ C(K)/K`. With `leeSlope_le_iff`, this says `ψ(p̃) ≤ β`, the other half of Lee's
formula `limsup I(K)² T/ log(K/F) = ψ(p̃)`
(`Market.IsPricingMeasure.leeSlope_sSup_le_of_eventually_impliedVol_sq_le`).

## Main results

* `bsV_curve_le`: `bsV ≤ S exp(−x(2 − β)²/(8β))` at the total variance `βx`, for `0 < β < 2`.
* `integrable_rpow_of_tail`: a call price `O(K^{−q})` makes `Y^{1+p}` integrable for `p < q`.
* `leeSlope_le_iff`: for `0 < β < 2`, `ψ(p) ≤ β` iff `(2 − β)² ≤ 8pβ`.
* `Market.IsPricingMeasure.integrable_rpow_of_eventually_impliedVol_sq_le`: if the implied
  variance is eventually at most `β log(K/S₀)`, `0 < β < 2`, then `𝔼[S_T^{1+p}] < ∞` for
  `0 < p < (2 − β)²/(8β)`.
* `Market.IsPricingMeasure.leeSlope_sSup_le_of_eventually_impliedVol_sq_le`: `ψ(p̃) ≤ β`.

## References

* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]

## Tags

Lee moment formula, implied volatility, extreme strikes, moment index, layer cake,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-- For `0 < β < 2` and `p > 0`: `ψ(p) ≤ β` iff `(2 − β)² ≤ 8pβ`, that is `p ≥ (2 − β)²/(8β)`. -/
theorem leeSlope_le_iff {p β : ℝ} (hp : 0 < p) (hβ0 : 0 < β) (hβ2 : β < 2) :
    leeSlope p ≤ β ↔ (2 - β) ^ 2 ≤ 8 * p * β := by
  have hs2 : √(p ^ 2 + p) ^ 2 = p ^ 2 + p := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(p ^ 2 + p) := Real.sqrt_nonneg _
  have hup : 0 < (2 + 4 * p + 4 * √(p ^ 2 + p)) - β := by linarith
  constructor
  · intro h
    have h1 : 0 ≤ β - (2 + 4 * p - 4 * √(p ^ 2 + p)) := by unfold leeSlope at h; linarith
    nlinarith [mul_nonneg h1 hup.le]
  · intro h
    by_contra hlt
    have h1 : 0 < (2 + 4 * p - 4 * √(p ^ 2 + p)) - β := by unfold leeSlope at hlt; linarith
    nlinarith [mul_pos h1 hup]

/-- **The sharp upper bound of the Black–Scholes call at a large strike.** For `0 < β < 2` and
`x = log(K/S) − rT > 0`, the call at total variance `βx` is at most `S exp(−x(2 − β)²/(8β))`. -/
theorem bsV_curve_le {S r T β K : ℝ} (hS : 0 < S) (hT : 0 < T) (hK : 0 < K) (hβ0 : 0 < β)
    (hβ2 : β < 2) (hx : 0 < Real.log (K / S) - r * T) :
    bsV K r (√(β * (Real.log (K / S) - r * T) / T)) S T ≤
      S * Real.exp (-((2 - β) ^ 2 / (8 * β)) * (Real.log (K / S) - r * T)) := by
  set x := Real.log (K / S) - r * T with hxdef
  set σ := √(β * x / T) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hn2 : (σ * √T) ^ 2 = β * x := by
    rw [mul_pow, hσ, Real.sq_sqrt (by positivity), Real.sq_sqrt hT.le]
    field_simp
  have hn0 : 0 < σ * √T := mul_pos hσ0 (Real.sqrt_pos.2 hT)
  have hd : bsd1 S K r σ T = -(x / (σ * √T) - σ * √T / 2) :=
    bsd1_eq_neg_sub S K r hσ0.ne' hT
  have hd0 : bsd1 S K r σ T ≤ 0 := by
    rw [hd, neg_nonpos, sub_nonneg, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div,
      le_div_iff₀ hn0]
    nlinarith [hn2]
  refine (bsV_le_mul_exp_neg_bsd1_sq hS.le hK.le hd0).trans (le_of_eq ?_)
  have hsq := sq_div_sub_eq hβ0 hn0 hn2 hx
  rw [hd, neg_sq, hsq]
  congr 2
  field_simp
  ring

/-- **A capped implied variance caps the call price.** If eventually `I(K)² T ≤ β x_K`,
`x_K = log(K/S) − rT`, `0 < β < 2`, and `I` is the implied volatility of the calls `C`, then
eventually `C K ≤ S exp(q(log S + rT)) · exp(−q log K)` with `q = (2 − β)²/(8β)`. -/
theorem eventually_call_le_of_impliedVol_sq_le {S r T β : ℝ} (hS : 0 < S) (hT : 0 < T)
    (hβ0 : 0 < β) (hβ2 : β < 2) {C I : ℝ → ℝ}
    (hI : ∀ᶠ K in atTop, 0 < I K ∧ bsV K r (I K) S T = C K)
    (hle : ∀ᶠ K in atTop, I K ^ 2 * T ≤ β * (Real.log (K / S) - r * T)) :
    ∀ᶠ K in atTop, C K ≤ S * Real.exp ((2 - β) ^ 2 / (8 * β) * (Real.log S + r * T)) *
      Real.exp (-((2 - β) ^ 2 / (8 * β)) * Real.log K) := by
  have hlog : Tendsto (fun K : ℝ ↦ Real.log (K / S)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hS)
  have hx : Tendsto (fun K ↦ Real.log (K / S) - r * T) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(r * T)) hlog
  filter_upwards [hI, hle, hx.eventually_gt_atTop 0, eventually_gt_atTop 0] with K hIK hleK hx0 hK0
  set x := Real.log (K / S) - r * T with hxdef
  have hσ0 : 0 < √(β * x / T) := Real.sqrt_pos.2 (by positivity)
  have hIle : I K ≤ √(β * x / T) :=
    (Real.le_sqrt' hIK.1).2 ((le_div_iff₀ hT).2 (by simpa [sq] using hleK))
  have hlogK : Real.log K = x + (Real.log S + r * T) := by
    rw [hxdef, Real.log_div hK0.ne' hS.ne']; ring
  calc C K = bsV K r (I K) S T := hIK.2.symm
    _ ≤ bsV K r (√(β * x / T)) S T :=
        ((strictMonoOn_bsV_sigma (r := r) hK0 hT hS).le_iff_le (mem_Ioi.2 hIK.1)
          (mem_Ioi.2 hσ0)).2 hIle
    _ ≤ S * Real.exp (-((2 - β) ^ 2 / (8 * β)) * x) := bsV_curve_le hS hT hK0 hβ0 hβ2 hx0
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add, hlogK]
        congr 2
        ring

/-- **A call price `O(K^{−q})` makes the moments of order `< 1 + q` finite.** Let `Y ≥ 0` be
integrable under a probability measure, with `𝔼[(Y − K)⁺] ≤ A exp(−q log K)` for `K ≥ K₀ > 0`.
Then `Y^{1+p}` is integrable for `0 < p < q`: the layer cake formula and Markov's inequality
`Q(Y ≥ 2K) ≤ 𝔼[(Y − K)⁺]/K`. -/
theorem integrable_rpow_of_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : Ω → ℝ} (hY : Integrable Y Q) (hnn : 0 ≤ᵐ[Q] Y)
    {A q K₀ p : ℝ} (hA0 : 0 ≤ A) (hK₀ : 0 < K₀) (hp : 0 < p) (hpq : p < q)
    (hA : ∀ K ≥ K₀, ∫ ω, max (Y ω - K) 0 ∂Q ≤ A * Real.exp (-q * Real.log K)) :
    Integrable (fun ω ↦ Y ω ^ (1 + p)) Q := by
  have hp1 : 0 < 1 + p := by linarith
  have hmeas : AEStronglyMeasurable (fun ω ↦ Y ω ^ (1 + p)) Q :=
    (hY.aemeasurable.pow_const _).aestronglyMeasurable
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas
    (hnn.mono fun ω hω ↦ Real.rpow_nonneg hω _)).1 ?_
  rw [lintegral_rpow_eq_lintegral_meas_le_mul Q hnn hY.aemeasurable hp1]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt ?_)
  simp only [add_sub_cancel_left]
  -- Markov: `Q(t ≤ Y) · t^p ≤ (A / 2^{−q−1}) t^{p−q−1}` for `t ≥ 2 K₀`
  set Cc := A / (2 : ℝ) ^ (-q - 1) with hCc
  have hmarkov : ∀ t : ℝ, 2 * K₀ ≤ t → Q {a | t ≤ Y a} * ENNReal.ofReal (t ^ p) ≤
      ENNReal.ofReal (Cc * t ^ (p - q - 1)) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hu : 0 < t / 2 := by linarith
    have hf : Integrable (fun ω ↦ max (Y ω - t / 2) 0) Q :=
      (hY.sub (integrable_const _)).pos_part
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := Q)
      (.of_forall fun ω ↦ le_max_right _ _) hf (t / 2)
    have hsub : {a | t ≤ Y a} ⊆ {a | t / 2 ≤ max (Y a - t / 2) 0} := fun a (ha : t ≤ Y a) ↦ by
      have h2 : t / 2 ≤ Y a - t / 2 := by linarith
      exact le_max_of_le_left h2
    have hc := hA (t / 2) (by linarith)
    have e : t / 2 * (A * (t / 2) ^ (-q - 1)) = A * Real.exp (-q * Real.log (t / 2)) := by
      calc t / 2 * (A * (t / 2) ^ (-q - 1))
          = A * ((t / 2) ^ (1 : ℝ) * (t / 2) ^ (-q - 1)) := by rw [Real.rpow_one]; ring
        _ = A * (t / 2) ^ (1 + (-q - 1)) := by rw [← Real.rpow_add hu]
        _ = A * Real.exp (-q * Real.log (t / 2)) := by
            rw [Real.rpow_def_of_pos hu]; congr 2; ring
    have hB : 0 ≤ A * (t / 2) ^ (-q - 1) := mul_nonneg hA0 (Real.rpow_nonneg hu.le _)
    have h1 : t / 2 * Q.real {a | t ≤ Y a} ≤ t / 2 * (A * (t / 2) ^ (-q - 1)) := by
      rw [e]
      exact (mul_le_mul_of_nonneg_left
        (measureReal_mono hsub) hu.le).trans (hM.trans hc)
    have h2 : Q.real {a | t ≤ Y a} ≤ A * (t / 2) ^ (-q - 1) := le_of_mul_le_mul_left h1 hu
    calc Q {a | t ≤ Y a} * ENNReal.ofReal (t ^ p)
        = ENNReal.ofReal (Q.real {a | t ≤ Y a} * t ^ p) := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (A * (t / 2) ^ (-q - 1) * t ^ p) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _))
      _ = ENNReal.ofReal (Cc * t ^ (p - q - 1)) := by
          congr 1
          rw [Real.div_rpow ht0.le (by norm_num), hCc, show p - q - 1 = -q - 1 + p by ring,
            Real.rpow_add ht0]
          have : (2 : ℝ) ^ (-q - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          field_simp
  rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ 2 * K₀),
    lintegral_union measurableSet_Ioi (Set.disjoint_left.2
      fun t (h1 : t ∈ Ioc 0 (2 * K₀)) (h2 : t ∈ Ioi (2 * K₀)) ↦ absurd h2 (not_lt.2 h1.2))]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · have hint : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 (2 * K₀)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 * K₀)
        (by linarith : (-1 : ℝ) < p)).1
    calc ∫⁻ t in Ioc 0 (2 * K₀), Q {a | t ≤ Y a} * ENNReal.ofReal (t ^ p)
        ≤ ∫⁻ t in Ioc 0 (2 * K₀), ENNReal.ofReal (t ^ p) :=
          lintegral_mono fun t ↦ (mul_le_mul_left prob_le_one _).trans_eq (one_mul _)
      _ < ∞ := hint.lintegral_lt_top
  · have hint : IntegrableOn (fun t : ℝ ↦ Cc * t ^ (p - q - 1)) (Ioi (2 * K₀)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul Cc
    calc ∫⁻ t in Ioi (2 * K₀), Q {a | t ≤ Y a} * ENNReal.ofReal (t ^ p)
        ≤ ∫⁻ t in Ioi (2 * K₀), ENNReal.ofReal (Cc * t ^ (p - q - 1)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hmarkov t (le_of_lt ht)
      _ < ∞ := hint.lintegral_lt_top

end MathFin

namespace MathFin.Market

open Filter MeasureTheory Real Set MathFin.Contracts
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ}
  {T : ℝ≥0}

/-- **A capped implied variance forces moments.** In a market with the money-market numéraire, a
pricing measure `Q`, a nonnegative asset of positive price `S₀` and an implied volatility `I` of
the calls at large strikes: if eventually `I(K)² T ≤ β (log(K/S₀) − rT)` with `0 < β < 2`, then
`𝔼_Q[S_T^{1+p}] < ∞` for every `0 < p < (2 − β)²/(8β)`. -/
theorem IsPricingMeasure.integrable_rpow_of_eventually_impliedVol_sq_le
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket r) (hT : 0 < T)
    (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) (hS : 0 < M.price Q (.pay T (.obs () T)))
    {I : ℝ → ℝ} (hI : M.IsLargeStrikeImpliedVol Q r T I) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hle : ∀ᶠ K in atTop, I K ^ 2 * T ≤
      β * (Real.log (K / M.price Q (.pay T (.obs () T))) - r * T))
    {p : ℝ} (hp : 0 < p) (hpq : p < (2 - β) ^ 2 / (8 * β)) :
    Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q := by
  have := hQ.isProb
  have hY : Integrable (M.asset () T) Q := hQ.integrable_asset_of_numeraire_exp hN
  have hev := eventually_call_le_of_impliedVol_sq_le hS (NNReal.coe_pos.2 hT) hβ0 hβ2 hI hle
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hev
  set S₀ := M.price Q (.pay T (.obs () T))
  set q := (2 - β) ^ 2 / (8 * β) with hq
  refine integrable_rpow_of_tail hY hnn (A := Real.exp (r * T) *
      (S₀ * Real.exp (q * (Real.log S₀ + r * T)))) (q := q) (K₀ := max K₁ 1) (by positivity)
    (by positivity) hp hpq fun K hK ↦ ?_
  have h := price_europeanCall_of_numeraire_exp hN Q K T
  have hint : ∫ ω, max (M.asset () T ω - K) 0 ∂Q =
      Real.exp (r * T) * M.price Q (europeanCall K T) := by
    rw [h, ← mul_assoc, ← Real.exp_add, show r * T + -r * T = 0 by ring, Real.exp_zero, one_mul]
  rw [hint, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK₁ K ((le_max_left _ _).trans hK)) (Real.exp_pos _).le

/-- **Lee's lower bound for the moment index.** With `p̃ = sup{p > 0 : 𝔼_Q[S_T^{1+p}] < ∞}`
bounded, if eventually `I(K)² T ≤ β (log(K/S₀) − rT)` with `0 < β < 2`, then `ψ(p̃) ≤ β`: the
implied variance does not stay below `β log(K/F)` for any `β < ψ(p̃)`. -/
theorem IsPricingMeasure.leeSlope_sSup_le_of_eventually_impliedVol_sq_le
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket r) (hT : 0 < T)
    (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) (hS : 0 < M.price Q (.pay T (.obs () T)))
    {I : ℝ → ℝ} (hI : M.IsLargeStrikeImpliedVol Q r T I)
    (hbdd : BddAbove {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q})
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hle : ∀ᶠ K in atTop, I K ^ 2 * T ≤
      β * (Real.log (K / M.price Q (.pay T (.obs () T))) - r * T)) :
    leeSlope (sSup {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q}) ≤ β := by
  set P := {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q} with hP
  set q := (2 - β) ^ 2 / (8 * β) with hq
  have hq0 : 0 < q := div_pos (pow_pos (sub_pos.2 hβ2) 2) (by positivity)
  have hmem (p : ℝ) (hp : 0 < p) (hpq : p < q) : p ∈ P :=
    ⟨hp, hQ.integrable_rpow_of_eventually_impliedVol_sq_le hN hT hnn hS hI hβ0 hβ2 hle hp hpq⟩
  have hne : P.Nonempty := ⟨q / 2, hmem _ (by linarith) (by linarith)⟩
  have hpos : 0 < sSup P := by
    obtain ⟨p, hp⟩ := hne
    exact hp.1.trans_le (le_csSup hbdd hp)
  have hqle : q ≤ sSup P := by
    by_contra h
    rw [not_le] at h
    have hm := hmem ((sSup P + q) / 2) (by linarith) (by linarith)
    have := le_csSup hbdd hm
    linarith
  refine (leeSlope_le_iff hpos hβ0 hβ2).2 ?_
  rw [hq, div_le_iff₀ (by positivity)] at hqle
  linarith

/-- **Lee's moment formula** (finite moment index). In a market with the money-market numéraire,
a pricing measure `Q`, a nonnegative asset of positive price `S₀` and an implied volatility `I` of
the calls at large strikes, if `p̃ = sup{p > 0 : 𝔼_Q[S_T^{1+p}] < ∞}` is a finite, attained-from-below
supremum (the set nonempty and bounded above), then
`limsup_{K→∞} I(K)² T / (log(K/S₀) − rT) = ψ(p̃)`, `ψ(p) = 2 − 4(√(p²+p) − p)`.
The case `p̃ = ∞` (where `ψ → 0`) and the empty moment set are not covered. -/
theorem IsPricingMeasure.limsup_impliedVol_sq_eq_leeSlope
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket r) (hT : 0 < T)
    (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω) (hS : 0 < M.price Q (.pay T (.obs () T)))
    {I : ℝ → ℝ} (hI : M.IsLargeStrikeImpliedVol Q r T I)
    (hne : {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q}.Nonempty)
    (hbdd : BddAbove {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q}) :
    limsup (fun K ↦ I K ^ 2 * T / (Real.log (K / M.price Q (.pay T (.obs () T))) - r * T))
        atTop =
      leeSlope (sSup {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q}) := by
  set S₀ := M.price Q (.pay T (.obs () T))
  set P := {p : ℝ | 0 < p ∧ Integrable (fun ω ↦ M.asset () T ω ^ (1 + p)) Q} with hP
  obtain ⟨p₀, hp₀⟩ := hne
  have hpos : 0 < sSup P := hp₀.1.trans_le (le_csSup hbdd hp₀)
  set L := leeSlope (sSup P) with hL
  have hL0 : 0 < L := leeSlope_pos hpos
  have hL2 : L < 2 := leeSlope_lt_two hpos
  have hlog : Tendsto (fun K : ℝ ↦ Real.log (K / S₀)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hS)
  have hx : Tendsto (fun K ↦ Real.log (K / S₀) - r * T) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(r * T)) hlog
  have hx0 := hx.eventually_gt_atTop 0
  have hratio0 : ∀ᶠ K in atTop, 0 ≤ I K ^ 2 * T / (Real.log (K / S₀) - r * T) := by
    filter_upwards [hx0] with K hK
    positivity
  have hup (β : ℝ) (hβ : L < β) : ∀ᶠ K in atTop,
      I K ^ 2 * T / (Real.log (K / S₀) - r * T) ≤ β := by
    filter_upwards [hQ.eventually_impliedVol_sq_le_of_lt_sSup hN hT hnn hS hI ⟨p₀, hp₀⟩ hbdd hβ,
      hx0] with K hK hK0
    exact (div_le_iff₀ hK0).2 hK
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun K ↦ I K ^ 2 * T / (Real.log (K / S₀) - r * T)) :=
    isCoboundedUnder_le_of_eventually_le atTop hratio0
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_) ?_
  · exact limsup_le_of_le hcob (hup (min a ((L + 2) / 2)) (lt_min ha (by linarith)) |>.mono
      fun K hK ↦ hK.trans (min_le_left _ _))
  · refine le_of_forall_lt fun a ha ↦ ?_
    have hb : IsBoundedUnder (· ≤ ·) atTop
        (fun K ↦ I K ^ 2 * T / (Real.log (K / S₀) - r * T)) :=
      ⟨(L + 2) / 2, hup _ (by linarith)⟩
    refine lt_of_lt_of_le (b := (a + L) / 2) (by linarith) (le_limsup_of_frequently_le ?_ hb)
    intro hev
    rw [not_frequently] at hev
    have hev' : ∀ᶠ K in atTop,
        I K ^ 2 * T / (Real.log (K / S₀) - r * T) < (a + L) / 2 :=
      hev.mono fun K hK ↦ not_le.1 hK
    obtain ⟨K, hK1, hK2⟩ := (hev'.and hratio0).exists
    have hapos : 0 < (a + L) / 2 := hK2.trans_lt hK1
    refine absurd (hQ.leeSlope_sSup_le_of_eventually_impliedVol_sq_le hN hT hnn hS hI hbdd hapos
      (by linarith) ?_) (by simp only [← hL]; linarith)
    filter_upwards [hev', hx0] with K hK hK0
    exact ((div_lt_iff₀ hK0).1 hK).le

end MathFin.Market
