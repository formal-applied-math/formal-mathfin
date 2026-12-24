/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# What insurance against a crash costs

Between crashes a stock has the volatility `20%`. On average once in ten years it falls by `40%` at
a single jump. It earns `6%` a year more than the money account (`integral_price`). An insurer
offers a contract which pays `1` at the date `T` for each crash until then. What is a fair price?

The insurer would like to read the price from the stock. The excess return of `6%` is a reward for
two risks, the daily moves and the crashes, and a pricing measure splits it. It has a number `θ`,
the reward for one unit of volatility, and a number `c > -1`: under the pricing measure crashes come
`1 + c` times as often as they really do. The stock is priced correctly exactly if

`6% = 20% θ + 4% c`

(`isPricingMeasure_iff`), where `4%` is the average yearly loss through crashes. The insurance is
worth `e^{-r T} (1 + c) T / 10` (`integral_insurance`), its mean payment under the pricing measure.
For five years and without interest (`five_years`):

* If the whole reward is for the daily moves, then `θ = 0.3` and `c = 0`. The insurance costs `0.5`,
  the mean payment.
* If `4%` of the `6%` are for crashes, then `θ = 0.1` and `c = 1`. Crashes are priced as if they
  came once in five years, and the insurance costs `1`.
* If the whole reward is for crashes, then `θ = 0` and `c = 1.5`. The insurance costs `1.25`.

The stock cannot tell the three apart. In fact **every positive price of the insurance agrees with
the price of the stock** (`exists_isPricingMeasure_insurance`). A view on the crash premium has to
come from elsewhere, for example from the prices of options far out of the money.

## Scope

The numbers are illustrative. The measures considered have a constant `θ` and a constant `c`, and
the crashes have one size. The market consists of the stock and the money account; with traded
options fewer measures would remain. A pricing measure excludes arbitrage; this file does not say
which one the market uses.

## What the library supplies

* `MathFinLib.exists_jumpDiffusionDrivers`: the model exists.
* `MathFinLib.JumpDiffusionDrivers.isPricingMeasure_market_iff`: the excess return of the stock is
  the premium for the diffusion plus the premium for the jumps.
* `MathFinLib.JumpDiffusionDrivers.integral_compoundSum_withDensity`: the mean of a sum over the
  jumps under the new measure.
* `MathFinLib.JumpDiffusionDrivers.exists_isPricingMeasure`: every jump intensity belongs to a
  pricing measure.

## References

* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

crash risk, jump risk premium, crash insurance, market price of risk, change of measure,
incomplete market, jump-diffusion, JEL G12, JEL G13, MSC 91G20, MSC 60G51
-/

@[expose] public section

namespace MathFinLib.Examples.CrashInsurance

open MeasureTheory ProbabilityTheory Set MathFinLib
open scoped NNReal ENNReal Topology

/-- The law of a jump of the log-price: each crash takes `40%` off the price. -/
noncomputable def crash : Measure ℝ := Measure.dirac (Real.log 0.6)

instance : IsProbabilityMeasure crash := by unfold crash; infer_instance

lemma integrable_crash {f : ℝ → ℝ} (hf : Measurable f) : Integrable f crash :=
  integrable_dirac' hf.stronglyMeasurable (by simp)

lemma integral_crash {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂crash = f (Real.log 0.6) :=
  integral_dirac' f _ hf.stronglyMeasurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {S₀ r c θ : ℝ} {T : ℝ≥0}

/-- The price of the stock: volatility `20%`, and a drift of `10%` above the interest rate between
the crashes. -/
noncomputable def price (S₀ r : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  jumpDiffusionPrice S₀ r (1 / 5) (-(1 / 10)) W N J

/-- **The model exists**, with a complete filtration: a stock which crashes once in ten years. -/
theorem exists_model : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsComplete P ∧ JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash :=
  exists_jumpDiffusionDrivers (1 / 10) crash

/-- **The stock earns `6%` a year more than the money account**: `10%` between the crashes, minus
the average loss of `4%` through crashes. -/
theorem integral_price (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash) (S₀ r : ℝ) (t : ℝ≥0) :
    ∫ ω, price S₀ r W N J t ω ∂P = S₀ * Real.exp ((r + 6 / 100) * t) := by
  have h1 := (h.jumpDiffusionProcess (r - (1 / 5) ^ 2 / 2 + 1 / 10) (1 / 5)).integral_exp
    (integrable_crash Real.measurable_exp) t
  rw [integral_crash Real.measurable_exp, Real.exp_log (by norm_num)] at h1
  have h2 : price S₀ r W N J t = fun ω ↦ S₀ * Real.exp ((r - (1 / 5) ^ 2 / 2 + 1 / 10) * t
      + 1 / 5 * W t ω + compoundSum (N t) J ω) := by
    ext ω
    simp only [price, jumpDiffusionPrice]
    congr 2
    ring
  rw [h2, integral_const_mul, h1]
  congr 3
  push_cast
  ring

/-- The pricing measure up to `T` with the reward `θ` for one unit of volatility, under which
crashes come `1 + c` times as often. -/
noncomputable def pricingMeasure (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (J : ℕ → Ω → ℝ) (θ c : ℝ) (T : ℝ≥0) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (jumpDiffusionDensityProcess θ (fun _ ↦ c) (1 / 10) crash W N J T ω)

/-- **How the excess return splits**: the measure for `θ` and `c` prices the stock up to `T` exactly
if `6% = 20% θ + 4% c`. -/
theorem isPricingMeasure_iff [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hS₀ : S₀ ≠ 0) (hc : -1 < c) (hT : 0 < T) :
    (h.market S₀ r (1 / 5) (-(1 / 10))).IsPricingMeasure T (pricingMeasure P W N J θ c T) ↔
      6 / 100 = 20 / 100 * θ + 4 / 100 * c := by
  rw [pricingMeasure, h.isPricingMeasure_market_iff measurable_const (integrable_const c)
    (fun _ ↦ hc) rfl hT (integrable_crash Real.measurable_exp)
    ((integrable_crash Real.measurable_exp).mul_const c) hS₀,
    integral_crash (by fun_prop), integral_crash (by fun_prop), Real.exp_log (by norm_num)]
  push_cast
  constructor <;> intro h1 <;> linarith

/-- **The value of the insurance**: the mean of the discounted number of crashes until `T` is
`e^{-r T} (1 + c) T / 10`. -/
theorem integral_insurance [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hc : -1 < c) (hT : 0 < T) :
    ∫ ω, Real.exp (-r * T) * N T ω ∂(pricingMeasure P W N J θ c T)
      = Real.exp (-r * T) * ((1 + c) * T / 10) := by
  have h1 := h.integral_compoundSum_withDensity (θ := θ) (f := fun _ ↦ 1) measurable_const
    (integrable_const c) (fun _ ↦ hc) rfl hT measurable_const (integrable_const _)
  simp only [compoundSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
    integral_const, probReal_univ, smul_eq_mul] at h1
  rw [integral_const_mul]
  congr 1
  refine h1.trans ?_
  push_cast
  ring

/-- **Three splits of the same excess return.** Over five years and with the interest rate `0`, the
measures for `(θ, c) = (0.3, 0)`, `(0.1, 1)` and `(0, 1.5)` all price the stock. The insurance is
worth `0.5`, `1` and `1.25`. -/
theorem five_years [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hS₀ : S₀ ≠ 0) : ∀ p ∈ ({(0.3, 0, 0.5), (0.1, 1, 1), (0, 1.5, 1.25)} : Set (ℝ × ℝ × ℝ)),
      (h.market S₀ 0 (1 / 5) (-(1 / 10))).IsPricingMeasure 5 (pricingMeasure P W N J p.1 p.2.1 5) ∧
        ∫ ω, (N 5 ω : ℝ) ∂(pricingMeasure P W N J p.1 p.2.1 5) = p.2.2 := by
  have key (θ c v : ℝ) (hc : -1 < c) (h1 : 6 / 100 = 20 / 100 * θ + 4 / 100 * c)
      (h2 : (1 + c) * 5 / 10 = v) :
      (h.market S₀ 0 (1 / 5) (-(1 / 10))).IsPricingMeasure 5 (pricingMeasure P W N J θ c 5) ∧
        ∫ ω, (N 5 ω : ℝ) ∂(pricingMeasure P W N J θ c 5) = v :=
    ⟨(isPricingMeasure_iff h hS₀ hc (by norm_num)).2 h1, by
      simpa [← h2] using integral_insurance (r := 0) (θ := θ) h hc (T := 5) (by norm_num)⟩
  rintro p (rfl | rfl | rfl)
  · exact key _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · exact key _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · exact key _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- **The stock does not price the insurance**: for every `v > 0` some measure prices the stock up
to `T` and gives the insurance the value `v`. -/
theorem exists_isPricingMeasure_insurance [𝓕.IsComplete P]
    (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash) (hS₀ : S₀ ≠ 0) (hT : 0 < T) {v : ℝ}
    (hv : 0 < v) : ∃ Q, (h.market S₀ r (1 / 5) (-(1 / 10))).IsPricingMeasure T Q ∧
      ∫ ω, Real.exp (-r * T) * N T ω ∂Q = v := by
  have hT' : (0 : ℝ) < T := hT
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 10 * (Real.exp (r * T) * v) / T - 1 := ⟨_, rfl⟩
  have hc1 : -1 < c := by
    have : 0 < 10 * (Real.exp (r * T) * v) / T := by positivity
    linarith
  -- the pricing measure under which crashes come `1 + c` times as often
  obtain ⟨Q, hQ, h1⟩ := h.exists_isPricingMeasure (φ := fun _ ↦ c) measurable_const
    (integrable_const c) (fun _ ↦ hc1) hT ((integrable_crash Real.measurable_exp).mul_const _) hS₀
    (σ := 1 / 5) (by norm_num) r (-(1 / 10))
  have := hQ.isProb
  have h2 := (h1 (fun _ ↦ 1) measurable_const (integrable_const _)).2
  simp only [compoundSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
    integral_const, probReal_univ, smul_eq_mul] at h2
  refine ⟨Q, hQ, ?_⟩
  rw [integral_const_mul, h2, hc, neg_mul, Real.exp_neg]
  push_cast
  field_simp
  ring

end MathFinLib.Examples.CrashInsurance
