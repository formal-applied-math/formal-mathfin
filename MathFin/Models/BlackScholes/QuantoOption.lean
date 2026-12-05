/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.Dividends
public import MathFin.Models.BlackScholes.QuantoGrounding
public import MathFin.Pricing.Numeraire
public import MathFin.Models.BlackScholes.GaussianGirsanov
public import MathFin.Probability.Brownian.BrownianMartingale
public import Mathlib.Probability.Independence.Integration

/-!
# The quanto option is Black on the quanto forward

The quanto call pays `max(S_T − K, 0)` domestic-currency units, where `S_T` is a foreign asset's
terminal. In the joint-Gaussian model of `quantoForward_of_gaussian` — the asset driver `Z_S` and
an independent orthogonal driver `Z_⊥`, both standard normal, with the FX log-driver
`Z_FX = ρ·Z_S + √(1−ρ²)·Z_⊥` — the price of that payoff, defined as the FX-density-weighted
discounted expectation, is

  `e^{−r_dom·T}·(F_quanto·Φ(d₁) − K·Φ(d₂))`,

with `F_quanto = quantoForward S₀ r_dom ρ σ_S σ_FX T` and `d₁, d₂` at the volatility `σ_S`
alone. The proof tilts along the FX driver exactly as the forward grounding does: the density
splits into an Esscher factor in `Z_S` of shift `c = −ρ σ_FX √T` and a residual factor in `Z_⊥`
of mean `1`; under the tilted measure the recentred driver `Z_S − c` satisfies `BSCallHyp` at the
quanto-adjusted drift `r_dom − ρ σ_S σ_FX` (`BSCallHyp.exists_of_physical`), and
`bs_dividends_call_formula` applies at the discount rate `r_dom` with the quanto adjustment
`ρ σ_S σ_FX` in the dividend slot. The shift changes the drift and not the diffusion
coefficient, so no FX volatility enters the `d`'s.

**Scope.** The module inherits the single-rate parametrization of `quantoForward` and
`quantoForward_of_gaussian`: one rate `r_dom` plays both the foreign asset's pre-tilt drift
and the domestic discounting — the specialization with equal foreign and domestic rates of
the two-rate source (there `S` drifts at the foreign rate `r_f` pre-tilt and the payoff is
discounted at the domestic rate `r_d`; in general `r_d − r_f + ρ σ_S σ_FX` sits in the
dividend slot). The exchange rate is quoted domestic per foreign, which is what fixes the
minus sign of the `−ρ σ_S σ_FX` adjustment.

`quantoOption_eq_blackOnQuantoForward` restates the closed form with the `d`'s evaluated on the
quanto forward itself, making the price Black's formula on `quantoForward` literally.

## Main results

* `quantoOption_of_gaussian` — the FX-density-weighted discounted expectation of the quanto call
  payoff is `e^{−r_dom T}·(quantoForward·Φ(d₁) − K·Φ(d₂))`, `d₁, d₂` at `σ_S` alone.
* `quantoOption_eq_blackOnQuantoForward` — the same price as Black's formula on the quanto
  forward at the unchanged volatility.
* `quantoOption_eq_integral_numeraireMeasure` — the FX-density-weighted expectation is the plain
  discounted expectation under the numéraire measure of the FX-converted account
  (`numeraireMeasure`).

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 17 §17.2
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 30.4
* [Reiner (1992)][Reiner1992]

## Tags

quanto option, quanto forward, Black formula, foreign exchange correlation, change of measure,
MSC 91G20, JEL G13, JEL F31
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **The quanto call in the joint-Gaussian FX model** — Black on the quanto forward, at the
volatility of the asset alone. In the model of `quantoForward_of_gaussian` (asset driver `Z_S`,
orthogonal driver `Z_⊥`, both standard normal and independent; FX log-driver
`Z_FX = ρ·Z_S + √(1−ρ²)·Z_⊥`; terminal `S_T = bsTerminal S₀ r_dom σ_S T Z_S`), the
FX-density-weighted discounted expectation of the quanto call payoff `max(S_T − K, 0)` equals

  `e^{−r_dom·T}·(F_quanto·Φ(d₁) − K·Φ(d₂))`,

with `F_quanto = quantoForward S₀ r_dom ρ σ_S σ_FX T` and `d₁, d₂` evaluated at
`S₀ K (r_dom − ρ σ_S σ_FX) σ_S T` — no FX volatility enters. The FX density splits into an
Esscher factor in `Z_S` of shift `c = −ρ σ_FX √T` and a residual factor in `Z_⊥` of mean `1`;
`BSCallHyp.exists_of_physical` turns the Esscher factor into a measure under which `Z_S − c`
satisfies `BSCallHyp` at the drift `r_dom − ρ σ_S σ_FX`, and `bs_dividends_call_formula`
prices the payoff there at the discount rate `r_dom` with the quanto adjustment `ρ σ_S σ_FX` in
the dividend slot. -/
theorem quantoOption_of_gaussian
    (S₀ r_dom K σ_S σ_FX ρ T : ℝ) (hT : 0 < T) (hρ : ρ ^ 2 ≤ 1)
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ_S : 0 < σ_S)
    {Z_S Z_perp : Ω → ℝ}
    (hZS : HasLaw Z_S (gaussianReal 0 1) μ) (hZperp : HasLaw Z_perp (gaussianReal 0 1) μ)
    (hZSm : Measurable Z_S) (hZperpm : Measurable Z_perp)
    (hindep : IndepFun Z_S Z_perp μ) :
    ∫ ω, Real.exp (-r_dom * T) * max (bsTerminal S₀ r_dom σ_S T (Z_S ω) - K) 0 *
        Real.exp (-(σ_FX * Real.sqrt T) *
            (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2) ∂μ
      = Real.exp (-(r_dom * T)) *
        (quantoForward S₀ r_dom ρ σ_S σ_FX T * Phi (bsd1 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T)
          - K * Phi (bsd2 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T)) := by
  set c : ℝ := -(ρ * σ_FX) * Real.sqrt T with hc
  have hc2 : c ^ 2 = ρ ^ 2 * σ_FX ^ 2 * T := by
    rw [hc, mul_pow, Real.sq_sqrt hT.le]
    ring
  -- the FX density is an Esscher factor in `Z_S` times a residual factor in `Z_⊥`
  have hdens_pt (ω : Ω) :
      Real.exp (-(σ_FX * Real.sqrt T) *
            (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2)
      = Real.exp (c * Z_S ω - c ^ 2 / 2) *
        Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * Z_perp ω
          - σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2) := by
    rw [← Real.exp_add, hc2, hc]
    congr 2
    ring
  -- the residual factor has mean `1` (normalized Esscher density in `Z_⊥`)
  have hb2 : (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T) ^ 2
      = σ_FX ^ 2 * (1 - ρ ^ 2) * T := quantoOrthogonalLoading_sq hρ hT.le σ_FX
  have hres : ∫ ω, Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * Z_perp ω
        - σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2) ∂μ = 1 := by
    have hfun : (fun ω ↦ Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * Z_perp ω
          - σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2))
        = fun ω ↦ Real.exp (-(σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2)) *
          Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * Z_perp ω) := by
      funext ω
      rw [← Real.exp_add]
      congr 2
      ring
    rw [hfun, integral_const_mul, integral_exp_mul_stdNormal hZperp
      (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T), ← Real.exp_add, hb2]
    rw [show -(σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2) + σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2 = 0 from by ring,
      Real.exp_zero]
  -- static Girsanov: under the Esscher tilt at `c`, `Z_S − c` carries `BSCallHyp` at the
  -- quanto-adjusted drift
  obtain ⟨Q, _, hQeq, hbs⟩ :=
    BSCallHyp.exists_of_physical (r := r_dom - ρ * σ_S * σ_FX) c hS₀ hK hσ_S hT hZSm hZS
  have hd := bs_dividends_call_formula (r := r_dom) (q := ρ * σ_S * σ_FX) hbs
  -- the payoff at drift `r_dom` is the payoff at drift `r_dom − ρ σ_S σ_FX` driven by `Z_S − c`
  have hσSne : σ_S ≠ 0 := ne_of_gt hσ_S
  have hpay (z : ℝ) : bsTerminal S₀ r_dom σ_S T z
      = bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T (z - c) := by
    rw [bsTerminal_physical_eq_riskNeutral S₀ r_dom (r_dom - ρ * σ_S * σ_FX) σ_S T z
      (ne_of_gt hσ_S) hT.le, hc]
    congr 2
    rw [div_eq_iff hσSne]
    ring
  -- the tilted-measure integral is the integral against the Esscher density
  have hdensM : Measurable fun ω ↦ Real.exp (c * Z_S ω - c ^ 2 / 2) := by fun_prop
  have htilt : ∫ ω, Real.exp (c * Z_S ω - c ^ 2 / 2) *
        max (bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T (Z_S ω - c) - K) 0 ∂μ
      = ∫ ω, max (bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T (Z_S ω - c) - K) 0 ∂Q := by
    rw [hQeq, integral_withDensity_eq_integral_toReal_smul hdensM.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  -- `S₀ e^{−qT}` is the discounted quanto forward
  have hqf' : S₀ * Real.exp (-(ρ * σ_S * σ_FX * T))
      = Real.exp (-(r_dom * T)) * quantoForward S₀ r_dom ρ σ_S σ_FX T := by
    rw [quantoForward, mul_comm S₀ (Real.exp ((r_dom - ρ * σ_S * σ_FX) * T)),
      ← mul_assoc (Real.exp (-(r_dom * T))) (Real.exp ((r_dom - ρ * σ_S * σ_FX) * T)) S₀,
      ← Real.exp_add (-(r_dom * T)) ((r_dom - ρ * σ_S * σ_FX) * T),
      mul_comm (Real.exp (-(r_dom * T) + (r_dom - ρ * σ_S * σ_FX) * T)) S₀]
    congr 2
    ring
  -- the discounted payoff factors as tilt × payoff_adj × residual under the constant discount
  have hpt (ω : Ω) :
      Real.exp (-r_dom * T) * max (bsTerminal S₀ r_dom σ_S T (Z_S ω) - K) 0 *
          Real.exp (-(σ_FX * Real.sqrt T) *
              (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2)
      = Real.exp (-r_dom * T) *
          (Real.exp (c * Z_S ω - c ^ 2 / 2) *
              max (bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T (Z_S ω - c) - K) 0 *
            Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * Z_perp ω
              - σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2)) := by
    rw [hdens_pt ω, hpay (Z_S ω)]
    ring
  calc ∫ ω, Real.exp (-r_dom * T) * max (bsTerminal S₀ r_dom σ_S T (Z_S ω) - K) 0 *
          Real.exp (-(σ_FX * Real.sqrt T) *
              (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2) ∂μ
    = Real.exp (-r_dom * T) * ∫ ω, (Real.exp (c * Z_S ω - c ^ 2 / 2) *
          max (bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T (Z_S ω - c) - K) 0) *
        Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * Z_perp ω
          - σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2) ∂μ := by
        simp_rw [hpt]
        rw [integral_const_mul]
    _ = Real.exp (-r_dom * T) * ((∫ ω, Real.exp (c * Z_S ω - c ^ 2 / 2) *
          max (bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T (Z_S ω - c) - K) 0 ∂μ) *
        (∫ ω, Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * Z_perp ω
          - σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2) ∂μ)) := by
        congr 2
        exact hindep.integral_fun_comp_mul_comp
          (f := fun w ↦ Real.exp (c * w - c ^ 2 / 2) *
            max (bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T (w - c) - K) 0)
          (g := fun v ↦ Real.exp (-(σ_FX * Real.sqrt (1 - ρ ^ 2)) * Real.sqrt T * v
            - σ_FX ^ 2 * (1 - ρ ^ 2) * T / 2))
          hZSm.aemeasurable hZperpm.aemeasurable
          (Continuous.aestronglyMeasurable (by unfold bsTerminal; fun_prop))
          (Continuous.aestronglyMeasurable (by fun_prop))
    _ = Real.exp (-r_dom * T) * ∫ ω, max (bsTerminal S₀ (r_dom - ρ * σ_S * σ_FX) σ_S T
          (Z_S ω - c) - K) 0 ∂Q := by
        rw [htilt, hres, mul_one]
    _ = Real.exp (-(r_dom * T)) * (quantoForward S₀ r_dom ρ σ_S σ_FX T *
          Phi (bsd1 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T)
          - K * Phi (bsd2 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T)) := by
        rw [← integral_const_mul, hd, hqf']
        ring

/-- **The `d`'s of the quanto call are Black's `d`'s on the quanto forward.** At the volatility
`σ_S` alone, `bsd1 S₀ K (r_dom − ρσ_Sσ_FX) σ_S T = bsd1 F_quanto K 0 σ_S T` and likewise for
`bsd2`, because `log(F_quanto/K) = log(S₀/K) + (r_dom − ρ σ_S σ_FX)·T`. -/
private theorem quantoBsds_eq_blackOnQuantoForward (S₀ r_dom K ρ σ_S σ_FX T : ℝ)
    (hS₀ : 0 < S₀) (hK : 0 < K) :
    bsd1 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T
      = bsd1 (quantoForward S₀ r_dom ρ σ_S σ_FX T) K 0 σ_S T
    ∧ bsd2 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T
      = bsd2 (quantoForward S₀ r_dom ρ σ_S σ_FX T) K 0 σ_S T := by
  have hlog : Real.log (quantoForward S₀ r_dom ρ σ_S σ_FX T / K)
      = Real.log (S₀ / K) + (r_dom - ρ * σ_S * σ_FX) * T := by
    have hF : quantoForward S₀ r_dom ρ σ_S σ_FX T
        = S₀ * Real.exp ((r_dom - ρ * σ_S * σ_FX) * T) := rfl
    rw [hF, Real.log_div (by positivity) (ne_of_gt hK),
      Real.log_mul (by positivity) (by positivity), Real.log_exp _,
      Real.log_div (by positivity) (ne_of_gt hK)]
    ring
  have h1 : bsd1 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T
      = bsd1 (quantoForward S₀ r_dom ρ σ_S σ_FX T) K 0 σ_S T := by
    unfold bsd1
    rw [hlog]
    ring
  exact ⟨h1, by rw [bsd2, bsd2, h1]⟩

omit [IsProbabilityMeasure μ] in
/-- **The quanto call is Black's formula on the quanto forward, at the unchanged volatility.**
Restating `quantoOption_of_gaussian`'s closed form with the `d`'s evaluated on the quanto
forward itself (`quantoBsds_eq_blackOnQuantoForward`): the FX-density-weighted discounted
expectation of the quanto call payoff equals `e^{−r_dom·T}·(F_quanto·Φ(d₁) − K·Φ(d₂))` with
`d₁ = (log(F_quanto/K) + σ_S²T/2)/(σ_S√T)` and `d₂ = d₁ − σ_S√T` — no FX volatility in the `d`'s. -/
theorem quantoOption_eq_blackOnQuantoForward
    (S₀ r_dom K σ_S σ_FX ρ T : ℝ) (hT : 0 < T) (hρ : ρ ^ 2 ≤ 1)
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ_S : 0 < σ_S)
    {Z_S Z_perp : Ω → ℝ}
    (hZS : HasLaw Z_S (gaussianReal 0 1) μ) (hZperp : HasLaw Z_perp (gaussianReal 0 1) μ)
    (hZSm : Measurable Z_S) (hZperpm : Measurable Z_perp)
    (hindep : IndepFun Z_S Z_perp μ) :
    ∫ ω, Real.exp (-r_dom * T) * max (bsTerminal S₀ r_dom σ_S T (Z_S ω) - K) 0 *
        Real.exp (-(σ_FX * Real.sqrt T) *
            (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2) ∂μ
      = Real.exp (-(r_dom * T)) *
        (quantoForward S₀ r_dom ρ σ_S σ_FX T *
            Phi (bsd1 (quantoForward S₀ r_dom ρ σ_S σ_FX T) K 0 σ_S T)
          - K * Phi (bsd2 (quantoForward S₀ r_dom ρ σ_S σ_FX T) K 0 σ_S T)) := by
  rw [quantoOption_of_gaussian S₀ r_dom K σ_S σ_FX ρ T hT hρ hS₀ hK hσ_S hZS hZperp hZSm
    hZperpm hindep,
    (quantoBsds_eq_blackOnQuantoForward S₀ r_dom K ρ σ_S σ_FX T hS₀ hK).1,
    (quantoBsds_eq_blackOnQuantoForward S₀ r_dom K ρ σ_S σ_FX T hS₀ hK).2]

omit [IsProbabilityMeasure μ] in
/-- **The FX tilt is the numéraire measure of the FX-converted account.** Take the account
`N_T = N₀ · exp(−σ_FX √T Z_FX − σ_FX² T/2)` (the unit-mean exponential of the FX log-driver
`Z_FX = ρ Z_S + √(1−ρ²) Z_⊥`) as numéraire against the constant account `B ≡ 1`. Its numéraire
measure `numeraireMeasure μ 1 N_T 1 N₀` is `μ` tilted by the FX density, so the quanto price of
`quantoOption_of_gaussian`, the FX-density-weighted discounted expectation, is the plain
discounted expectation of the quanto payoff under that numéraire measure:

  `𝔼^{numeraireMeasure}[e^{−r_dom T}·max(S_T − K, 0)] = e^{−r_dom T}·(F_quanto·Φ(d₁) − K·Φ(d₂))`.

The statement posits the account `N`; that it is a numéraire (`𝔼[N_T] = N₀`, so the measure is a
probability measure) is the mean-one computation of `quantoForward_of_gaussian` with
`σ_S = 0`, which is not restated here. -/
theorem quantoOption_eq_integral_numeraireMeasure
    (S₀ r_dom K σ_S σ_FX ρ T N₀ : ℝ) (hT : 0 < T) (hρ : ρ ^ 2 ≤ 1)
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ_S : 0 < σ_S) (hN₀ : 0 < N₀)
    {Z_S Z_perp : Ω → ℝ}
    (hZS : HasLaw Z_S (gaussianReal 0 1) μ) (hZperp : HasLaw Z_perp (gaussianReal 0 1) μ)
    (hZSm : Measurable Z_S) (hZperpm : Measurable Z_perp)
    (hindep : IndepFun Z_S Z_perp μ) :
    ∫ ω, Real.exp (-r_dom * T) * max (bsTerminal S₀ r_dom σ_S T (Z_S ω) - K) 0
        ∂(numeraireMeasure μ (fun _ ↦ (1 : ℝ))
          (fun ω ↦ N₀ * Real.exp (-(σ_FX * Real.sqrt T) *
            (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2)) 1 N₀)
      = Real.exp (-(r_dom * T)) *
        (quantoForward S₀ r_dom ρ σ_S σ_FX T * Phi (bsd1 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T)
          - K * Phi (bsd2 S₀ K (r_dom - ρ * σ_S * σ_FX) σ_S T)) := by
  rw [← quantoOption_of_gaussian S₀ r_dom K σ_S σ_FX ρ T hT hρ hS₀ hK hσ_S hZS hZperp hZSm
    hZperpm hindep]
  have hden : numeraireMeasure μ (fun _ ↦ (1 : ℝ))
        (fun ω ↦ N₀ * Real.exp (-(σ_FX * Real.sqrt T) *
          (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2)) 1 N₀
      = μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-(σ_FX * Real.sqrt T) *
          (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2)) := by
    simp only [numeraireMeasure]
    congr 1
    funext ω
    simp only [numeraireDensity, mul_one]
    rw [mul_div_cancel_left₀ _ hN₀.ne']
  have hdensM : Measurable fun ω ↦ Real.exp (-(σ_FX * Real.sqrt T) *
      (ρ * Z_S ω + Real.sqrt (1 - ρ ^ 2) * Z_perp ω) - σ_FX ^ 2 * T / 2) := by fun_prop
  rw [hden, integral_withDensity_eq_integral_toReal_smul hdensM.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  ring

end MathFin
