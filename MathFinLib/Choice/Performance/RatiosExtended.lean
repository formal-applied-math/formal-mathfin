/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Performance.Ratios
public import MathFinLib.Choice.Portfolio.CAPM
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import Mathlib.Probability.Moments.Variance

/-!
# Extended performance ratios: Sortino, Treynor, Information, gain-to-pain, upside capture

Standard quant performance metrics beyond the basic Sharpe ratio:

* **Sortino ratio** `S = (μ - target) / σ_down`, with `σ_down` the downside
  semi-deviation. Like Sharpe but penalises only downside variation.
* **Treynor ratio** `T = (μ - r_f) / β`, with `β = Cov(R, R_m) / Var(R_m)` the
  systematic risk. The market-model analogue of Sharpe.
* **Information ratio** `IR = (μ_p - μ_b) / σ_active`, with `σ_active` the
  tracking error (std-dev of `R_p − R_b`). Measures active management skill.
* **Tracking error squared** `trackingErrorSq := σ_p² − 2·cov + σ_b²` — the
  `Var(R_p − R_b)` expansion in terms of the input moments, tied to the variance of
  the active return by `trackingErrorSq_eq_variance_sub`.

Sortino, Treynor and information ratios are all of the form `(a − b)/d`, like the Sharpe
ratio. For random returns the Sharpe, Sortino and information ratios do not change under
leverage (`performanceRatios_leverage`), through `sharpeRatio_affine_invariant` of
`Choice.Performance.Ratios`.

The last two are *realised* ratios: they aggregate a return path over a finite
period set rather than combining summary moments.

* **Gain-to-pain ratio** `(∑ r⁺) / (∑ r⁻)`, total gains over total losses
  (Schwager). Written with Mathlib's positive/negative parts `r⁺ = max r 0`,
  `r⁻ = max (-r) 0`, so `posPart_sub_negPart` supplies the decomposition
  `∑ r⁺ − ∑ r⁻ = ∑ r` that turns "ratio ≥ 1" into "the period was profitable".
* **Upside-capture ratio** `(∑_{up} p) / (∑_{up} b)`, portfolio gains over
  benchmark gains on the up-market periods (Morningstar).

Both are quotients, and in Lean `x / 0 = 0`; the nonnegativity and homogeneity
statements below therefore need **no** nonvanishing side condition — the
degenerate no-loss / flat-benchmark case is covered by the same statement. The
one place a hypothesis is genuinely load-bearing is
`one_le_gainToPain_iff`, where `0 < ∑ r⁻` is what makes the quotient
comparable to `1` at all.

## Main definitions

* `sortinoRatio`: `(μ − target) / σ_down`, with `σ_down` the downside semi-deviation.
* `treynorRatio`: `(μ − r_f) / β`.
* `informationRatio`: `(μ_p − μ_b) / σ_active`, with `σ_active` the tracking error.
* `trackingErrorSq`: `σ_p² − 2·cov + σ_b²`.
* `gainToPain`: over a finite period set, the total of the positive parts of the returns over the
  total of the negative parts.
* `upCapture`: over the up-market periods, the portfolio gains `∑ p` over the benchmark gains
  `∑ b`.

## Main results

* `performanceRatios_leverage`: the Sharpe, Sortino and information ratios of a random return do
  not change under leverage, and the information ratio is the Sharpe ratio of the active return.
* `treynorRatio_scale_invariant`, `treynorRatio_eq_sharpeRatio_mul` (Treynor
  is Sharpe rescaled by `σ / β`) and `treynorRatio_eq_of_jensenAlpha_eq_zero` (on the security
  market line every asset has the market's Treynor ratio).
* `trackingErrorSq_eq_variance_sub`.
* `variance_sub_eq_zero_iff`: the variance of the active return vanishes exactly when the portfolio
  is the benchmark plus a constant.
* `trackingVariance_mem_bounds`: bounds on that variance from the two volatilities.
* `variance_sub_eq_beta_sub_one_sq_add`: it splits into a market part `(β − 1)² Var[R_b]` and
  the variance of the residual `R_p − β R_b`.
* `gainToPain_nonneg`, `one_le_gainToPain_iff`.
* `upCapture_smul`.

## References

* [Z. Bodie, A. Kane and A. J. Marcus, *Investments*][BodieKaneMarcus], Ch 10
* [Grinold and Kahn, *Active Portfolio Management*][GrinoldKahn1999]
* [Sortino and van der Meer (1991)][SortinoVanDerMeer1991]
* [Treynor (1965)][Treynor1965]

## Tags

Sortino ratio, Treynor ratio, information ratio, tracking error, gain-to-pain ratio, upside capture,
performance attribution, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Real MeasureTheory ProbabilityTheory

/-- **Sortino ratio** `(μ - target) / σ_down`. Inputs are the mean, the target
return, and the downside semi-deviation. -/
noncomputable def sortinoRatio (μ target σ_down : ℝ) : ℝ :=
  (μ - target) / σ_down

/-- **Treynor ratio** `(μ - r_f) / β`, with `β` the systematic-risk coefficient. -/
noncomputable def treynorRatio (μ r_f β : ℝ) : ℝ := (μ - r_f) / β

/-- Treynor is invariant under uniform rescaling. One-line consequence of
`diff_div_scale_invariant`. -/
lemma treynorRatio_scale_invariant {c : ℝ} (hc : c ≠ 0) (μ r_f β : ℝ) :
    treynorRatio (c * μ) (c * r_f) (c * β) = treynorRatio μ r_f β := by
  unfold treynorRatio
  exact diff_div_scale_invariant hc μ r_f β

/-- **Treynor is Sharpe rescaled**: for a nonzero beta and a nonzero volatility `σ`,
`T = S · σ / β`, with `S = sharpeRatio μ r_f σ`. With `β = Cov(R, R_m) / Var(R_m)`
(`MathFinLib.beta`) and `σ = √Var(R)` the factor `σ / β` is `σ_m / ρ`, the market volatility over
the correlation. -/
lemma treynorRatio_eq_sharpeRatio_mul {σ β : ℝ} (hσ : σ ≠ 0) (hβ : β ≠ 0) (μ r_f : ℝ) :
    treynorRatio μ r_f β = sharpeRatio μ r_f σ * (σ / β) := by
  unfold treynorRatio sharpeRatio
  field_simp

/-- **On the security market line every asset has the market's Treynor ratio**: if Jensen's alpha
vanishes (`MathFinLib.jensenAlpha`) and the beta is nonzero, the Treynor ratio of the asset is the
market risk premium `E[R_m] − r_f`. -/
lemma treynorRatio_eq_of_jensenAlpha_eq_zero {eR rf β eRm : ℝ}
    (h : jensenAlpha eR rf β eRm = 0) (hβ : β ≠ 0) : treynorRatio eR rf β = eRm - rf := by
  rw [jensenAlpha_eq_zero_iff] at h
  unfold treynorRatio
  rw [h, securityMarketLine]
  field_simp
  ring

/-- **Information ratio** `(μ_p - μ_b) / σ_active`, with `σ_active` the
tracking error. -/
noncomputable def informationRatio (μ_p μ_b σ_active : ℝ) : ℝ :=
  (μ_p - μ_b) / σ_active

/-- **Tracking error squared**, defined as `σ_p² − 2·cov + σ_b²` — the
familiar expansion of `Var(R_p − R_b)` in terms of the input moments. Its inputs are bare
reals; `trackingErrorSq_eq_variance_sub` ties it to the variance of the active return. -/
noncomputable def trackingErrorSq (σ_p σ_b cov : ℝ) : ℝ :=
  σ_p ^ 2 - 2 * cov + σ_b ^ 2

/-- **Tracking error squared is the variance of the active return**: for square-integrable
returns `R_p`, `R_b` of a portfolio and its benchmark, with `σ_p = √Var(R_p)`,
`σ_b = √Var(R_b)` and `cov = Cov(R_p, R_b)`, `trackingErrorSq σ_p σ_b cov = Var(R_p − R_b)`.
The tracking error `σ_active` of `informationRatio` is the square root of this. -/
theorem trackingErrorSq_eq_variance_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {R_p R_b : Ω → ℝ} (hp : MemLp R_p 2 P) (hb : MemLp R_b 2 P) :
    trackingErrorSq √(Var[R_p; P]) √(Var[R_b; P]) cov[R_p, R_b; P]
      = Var[fun ω ↦ R_p ω - R_b ω; P] := by
  have h := variance_fun_add hp (hb.const_mul (-1))
  rw [variance_const_mul, covariance_const_mul_right] at h
  rw [show (fun ω ↦ R_p ω - R_b ω) = fun ω ↦ R_p ω + -1 * R_b ω by ext; ring, h,
    trackingErrorSq, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
  ring

variable {ι : Type*}

/-- **Gain-to-pain ratio** over a finite period set `s` with returns `r`: total
gains `∑ r⁺` over total losses `∑ r⁻` (Schwager). -/
noncomputable def gainToPain (s : Finset ι) (r : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (r i)⁺) / (∑ i ∈ s, (r i)⁻)

/-- **Gain-to-pain is nonnegative**: both legs are sums of positive/negative
parts. Unconditionally — with no losses the denominator is `0` and the ratio is
`0`, which the statement already covers. -/
lemma gainToPain_nonneg (s : Finset ι) (r : ι → ℝ) : 0 ≤ gainToPain s r :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ negPart_nonneg _)

/-- **Gain-to-pain exceeds one exactly on a profitable period set**: since
`r⁺ - r⁻ = r` summand-wise, `∑ r⁺ ≥ ∑ r⁻` says precisely `∑ r ≥ 0`. Here the
positive-pain hypothesis is load-bearing — it is what makes the quotient
comparable to `1`. -/
lemma one_le_gainToPain_iff (s : Finset ι) (r : ι → ℝ)
    (h : 0 < ∑ i ∈ s, (r i)⁻) :
    1 ≤ gainToPain s r ↔ 0 ≤ ∑ i ∈ s, r i := by
  rw [gainToPain, one_le_div h, ← sub_nonneg, ← Finset.sum_sub_distrib]
  simp [posPart_sub_negPart]

/-- **Upside-capture ratio** over the up-market periods `up`: portfolio gains
`∑ p` over benchmark gains `∑ b` (Morningstar). -/
noncomputable def upCapture (up : Finset ι) (p b : ι → ℝ) : ℝ :=
  (∑ i ∈ up, p i) / (∑ i ∈ up, b i)

/-- **Upside capture is homogeneous of degree one in the portfolio leg**: the
scalar factors out of the numerator sum, and `mul_div_assoc` carries it past the
benchmark leg with no nonvanishing condition. -/
lemma upCapture_smul (up : Finset ι) (p b : ι → ℝ) (c : ℝ) :
    upCapture up (c • p) b = c * upCapture up p b := by
  simp [upCapture, ← Finset.mul_sum, mul_div_assoc]

/-- Tracking variance vanishes exactly when the portfolio is the benchmark plus a constant. -/
theorem variance_sub_eq_zero_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {R_p R_b : Ω → ℝ} (hp : MemLp R_p 2 P) (hb : MemLp R_b 2 P) :
    Var[fun ω ↦ R_p ω - R_b ω; P] = 0 ↔ ∃ c : ℝ, ∀ᵐ ω ∂P, R_p ω = R_b ω + c := by
  have h : MemLp (fun ω ↦ R_p ω - R_b ω) 2 P := hp.sub hb
  constructor
  · intro hv
    refine ⟨∫ ω, R_p ω - R_b ω ∂P, ?_⟩
    filter_upwards [ae_eq_integral_of_variance_eq_zero h hv] with ω hω
    have hω' : R_p ω - R_b ω = ∫ ω, R_p ω - R_b ω ∂P := hω
    linarith
  · rintro ⟨c, hc⟩
    have he : (fun ω ↦ R_p ω - R_b ω) =ᵐ[P] fun _ ↦ c := by
      filter_upwards [hc] with ω hω
      rw [hω]
      ring
    rw [variance_congr he, ← covariance_self aemeasurable_const, covariance_const_left]

/-- **Bounds on the tracking variance** from the two volatilities: it lies between the squares of
their difference and of their sum. -/
theorem trackingVariance_mem_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {R_p R_b : Ω → ℝ} (hp : MemLp R_p 2 P) (hb : MemLp R_b 2 P) :
    (Real.sqrt Var[R_p; P] - Real.sqrt Var[R_b; P]) ^ 2 ≤ Var[fun ω ↦ R_p ω - R_b ω; P] ∧
      Var[fun ω ↦ R_p ω - R_b ω; P]
        ≤ (Real.sqrt Var[R_p; P] + Real.sqrt Var[R_b; P]) ^ 2 := by
  have hc : |cov[R_p, R_b; P]| ≤ Real.sqrt Var[R_p; P] * Real.sqrt Var[R_b; P] := by
    rw [← Real.sqrt_mul (variance_nonneg _ _)]
    exact Real.abs_le_sqrt (covariance_sq_le_variance_mul hp hb)
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  rw [variance_fun_sub hp hb]
  have sp := Real.sq_sqrt (variance_nonneg R_p P)
  have sb := Real.sq_sqrt (variance_nonneg R_b P)
  constructor <;> nlinarith

/-- **The tracking variance splits along the benchmark**: with `β = Cov(R_p, R_b)/Var(R_b)`,
`Var(R_p − R_b) = (β − 1)² Var(R_b) + Var(R_p − β R_b)`. The first term is the tracking error
from holding a beta different from one, the second the part uncorrelated with the benchmark. -/
theorem variance_sub_eq_beta_sub_one_sq_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {R_p R_b : Ω → ℝ} (hp : MemLp R_p 2 P) (hb : MemLp R_b 2 P) :
    Var[fun ω ↦ R_p ω - R_b ω; P]
      = (beta cov[R_p, R_b; P] Var[R_b; P] - 1) ^ 2 * Var[R_b; P]
        + Var[fun ω ↦ R_p ω - beta cov[R_p, R_b; P] Var[R_b; P] * R_b ω; P] := by
  have hβ : beta cov[R_p, R_b; P] Var[R_b; P] * Var[R_b; P] = cov[R_p, R_b; P] := by
    by_cases h0 : Var[R_b; P] = 0
    · have h := covariance_sq_le_variance_mul hp hb
      rw [h0, mul_zero] at h
      rw [h0, mul_zero, sq_eq_zero_iff.1 (le_antisymm h (sq_nonneg _))]
    · rw [beta, div_mul_cancel₀ _ h0]
  obtain ⟨b, hbdef⟩ : ∃ b, b = beta cov[R_p, R_b; P] Var[R_b; P] := ⟨_, rfl⟩
  rw [← hbdef] at hβ ⊢
  have h1 := variance_fun_sub hp hb
  have h2 := variance_fun_sub hp (hb.const_mul b)
  rw [variance_const_mul, covariance_const_mul_right, ← hβ] at h2
  rw [← hβ] at h1
  rw [h1, h2]
  ring

/-- **Leverage does not change the Sharpe, Sortino or information ratio.** For square-integrable
returns `R`, `R_b` and a leverage `c > 0`, borrowing or lending at the reference return `h` turns a
return `X` into `h + c (X − h)`. This leaves unchanged the Sharpe ratio (`h` the risk-free rate),
the Sortino ratio with downside deviation `√E[((τ − R)⁺)²]` (`h` the target `τ`) and the information
ratio (`h` the benchmark return `R_b`). Shifting the return and the target together also leaves
the Sortino ratio unchanged, and the information ratio is the Sharpe ratio of the active return
`R − R_b` at rate zero. -/
theorem performanceRatios_leverage {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {R R_b : Ω → ℝ} (hR : MemLp R 2 P) (hb : MemLp R_b 2 P)
    {c : ℝ} (hc : 0 < c) (rf τ d σ : ℝ) :
    let sharpe (X : Ω → ℝ) := sharpeRatio (∫ ω, X ω ∂P) rf √(Var[X; P])
    let sortino (t : ℝ) (X : Ω → ℝ) :=
      sortinoRatio (∫ ω, X ω ∂P) t √(∫ ω, max (t - X ω) 0 ^ 2 ∂P)
    let info (X Y : Ω → ℝ) :=
      informationRatio (∫ ω, X ω ∂P) (∫ ω, Y ω ∂P) √(Var[fun ω ↦ X ω - Y ω; P])
    sharpe (fun ω ↦ rf + c * (R ω - rf)) = sharpe R ∧
    sortino τ (fun ω ↦ τ + c * (R ω - τ)) = sortino τ R ∧
    sortino (τ + d) (fun ω ↦ R ω + d) = sortino τ R ∧
    info (fun ω ↦ R_b ω + c * (R ω - R_b ω)) R_b = info R R_b ∧
    informationRatio (∫ ω, R ω ∂P) (∫ ω, R_b ω ∂P) σ
      = sharpeRatio (∫ ω, R ω - R_b ω ∂P) 0 σ := by
  intro sharpe sortino info
  replace hR := hR.integrable one_le_two
  replace hb := hb.integrable one_le_two
  have hmean (h : ℝ) : ∫ ω, h + c * (R ω - h) ∂P = c * ∫ ω, R ω ∂P + (h - c * h) := by
    have hi : Integrable (fun ω ↦ c * (R ω - h)) P := (hR.sub (integrable_const h)).const_mul c
    rw [integral_add (integrable_const _) hi, integral_const_mul,
      integral_sub hR (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hsd (v : ℝ) : √(c ^ 2 * v) = c * √v := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have haff (μ h σ : ℝ) : (c * μ + (h - c * h) - h) / (c * σ) = (μ - h) / σ := by
    have := sharpeRatio_affine_invariant hc.ne' μ h σ (h - c * h)
    rwa [show c * h + (h - c * h) = h by ring] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hv : Var[fun ω ↦ rf + c * (R ω - rf); P] = c ^ 2 * Var[R; P] := by
      have hm : AEStronglyMeasurable (fun ω ↦ c * (R ω - rf)) P :=
        (hR.sub (integrable_const rf)).aestronglyMeasurable.const_mul c
      rw [variance_const_add hm, variance_const_mul, variance_sub_const hR.aestronglyMeasurable]
    simp only [sharpe, sharpeRatio]
    rw [hmean, hv, hsd, haff]
  · have hdd : ∫ ω, max (τ - (τ + c * (R ω - τ))) 0 ^ 2 ∂P
        = c ^ 2 * ∫ ω, max (τ - R ω) 0 ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      change max (τ - (τ + c * (R ω - τ))) 0 ^ 2 = c ^ 2 * max (τ - R ω) 0 ^ 2
      rw [show τ - (τ + c * (R ω - τ)) = c * (τ - R ω) by ring, ← mul_pow,
        mul_max_of_nonneg _ _ hc.le, mul_zero]
    simp only [sortino, sortinoRatio]
    rw [hmean, hdd, hsd, haff]
  · have hm : ∫ ω, R ω + d ∂P = (∫ ω, R ω ∂P) + d := by
      rw [integral_add hR (integrable_const _), integral_const, probReal_univ, one_smul]
    have hdd : ∫ ω, max (τ + d - (R ω + d)) 0 ^ 2 ∂P = ∫ ω, max (τ - R ω) 0 ^ 2 ∂P := by
      simp only [add_sub_add_right_eq_sub]
    simp only [sortino, sortinoRatio]
    rw [hm, hdd, add_sub_add_right_eq_sub]
  · have hm : ∫ ω, R_b ω + c * (R ω - R_b ω) ∂P
        = c * ∫ ω, R ω ∂P + ((∫ ω, R_b ω ∂P) - c * ∫ ω, R_b ω ∂P) := by
      have hi : Integrable (fun ω ↦ c * (R ω - R_b ω)) P := (hR.sub hb).const_mul c
      rw [integral_add hb hi, integral_const_mul, integral_sub hR hb]
      ring
    have hv : Var[fun ω ↦ R_b ω + c * (R ω - R_b ω) - R_b ω; P]
        = c ^ 2 * Var[fun ω ↦ R ω - R_b ω; P] := by
      simp only [add_sub_cancel_left]
      rw [variance_const_mul]
    simp only [info, informationRatio]
    rw [hm, hv, hsd, haff]
  · rw [informationRatio, sharpeRatio, integral_sub hR hb, sub_zero]

end MathFinLib
