/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# How much leverage survives a crash

A fund holds a stock with constant leverage `ℓ`: at each moment the stock position is `ℓ` times the
equity, and the part beyond the equity is borrowed at the rate `r`. The stock follows a
jump-diffusion. Between crashes it moves continuously, and on average once in ten years it falls by
`40%` at a single jump. What is the probability that the equity is wiped out within five years?

If `X` are the returns of the stock, the equity `V` satisfies `dV = V₋ (r dt + ℓ (dX - r dt))`: the
return is earned on the equity before the jump. The library solves this equation. With `N_t` the
number of crashes up to `t`,

`V_t = v₀ exp ((r - ℓ k - (ℓ σ)² / 2) t + ℓ σ W_t) (1 - 0.4 ℓ) ^ N_t`

(`equity_eq`), where `k` is the drift correction of the model.

* Without a crash the equity stays positive for every leverage, since the fund sells while the price
  falls.
* At a crash there is no time to sell. A leverage below `2.5 = 1 / 0.4` survives every crash. From
  `2.5` on the first crash takes all the equity (`measure_solvent`, `measure_ruined`).
* With leverage `3` the equity is wiped out within five years with probability `1 - e^{-1/2}`,
  between `39%` and `40%` (`ruin_probability_leverage_three`). The crash turns the equity `V₋` into
  the debt `V₋ / 5`, which the lender bears (`equity_after_crash`).
* With leverage `2` it survives with probability `1` (`solvent_leverage_two`).

The volatility, the interest rate and the drift of the stock do not enter the answer. Only the rate
of the crashes and their size do.

## Scope

The numbers are illustrative. The probability is the one of the law under which crashes come once in
ten years; for a forecast this has to be the physical law and not a pricing law. The leverage is
held exactly constant, trading is free, and the lender neither calls margin nor closes the position
before a crash. After the ruin the formula goes on, but it no longer describes a fund.

## What the library supplies

* `MathFinLib.exists_jumpDiffusionDrivers`: the model exists.
* `MathFinLib.eq_add_integral_iff_eq_mul_stochasticExp`,
  `MathFinLib.stochasticExp_jumpDiffusion_ae_eq`: the equation has one solution, and what it is.
* `MathFinLib.JumpDiffusionDrivers.measure_forall_stochasticExp_pos`,
  `MathFinLib.JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos`: the probabilities that no
  jump ruins the position and that one does.

## References

* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

leverage, crash risk, ruin probability, constant-proportion position, gap risk, jump-diffusion,
stochastic exponential, JEL G11, JEL G32, MSC 91G10, MSC 60G51
-/

@[expose] public section

namespace MathFinLib.Examples.LeveragedCrash

open MeasureTheory ProbabilityTheory Set MathFinLib
open scoped NNReal ENNReal Topology

/-- The law of a jump of the log-price: each crash takes `40%` off the price. -/
noncomputable def crash : Measure ℝ := Measure.dirac (Real.log 0.6)

instance : IsProbabilityMeasure crash := by unfold crash; infer_instance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}

/-- The returns of a position with constant leverage `ℓ` in an asset with returns `X`, financed at
the rate `r`: `r t + ℓ (X_t - r t)`. -/
noncomputable def leveragedReturns (ℓ r : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  r * t + ℓ * (X t ω - r * t)

/-- In the jump-diffusion model leverage multiplies the volatility, the drift correction and each
relative jump by `ℓ`. -/
theorem leveragedReturns_eq (ℓ r σ k : ℝ) :
    leveragedReturns ℓ r (jumpDiffusionReturns r σ k W N J) = fun t ω ↦ (r - ℓ * k) * t
      + ℓ * σ * W t ω + compoundSum (N t) (fun i ω ↦ ℓ * (Real.exp (J i ω) - 1)) ω := by
  ext t ω
  simp only [leveragedReturns, jumpDiffusionReturns, compoundSum, ← Finset.mul_sum]
  ring

/-- **The equity of the fund**: an adapted process `V` with càdlàg paths which satisfies
`V_t = v₀ + ∫₀ᵗ V₋ (r dt + ℓ (dX - r dt))` for the returns `X` of the stock. The integral is
`I`. -/
structure IsEquity (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (ℓ r v₀ : ℝ)
    (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω → ℝ) : Prop where
  integral : IsIntegralOperator 𝓕 P (leveragedReturns ℓ r X) I
  adapted : StronglyAdapted 𝓕 V
  cadlag : ∀ ω, IsCadlag (V · ω)
  equation : ∀ᵐ ω ∂P, ∀ t, V t ω = v₀ + I (leftProcess V) t ω

/-- **The model exists**, for every leverage, rate, volatility, drift correction and initial equity:
there are a stock with crashes once in ten years and the equity of a fund which holds it. -/
theorem exists_equity (ℓ r σ k v₀ : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
      (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω → ℝ),
      𝓕.IsComplete P ∧ JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash ∧
        IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) ℓ r v₀ I V := by
  obtain ⟨Ω, mΩ, P, 𝓕, W, N, J, hP, hc, h⟩ := exists_jumpDiffusionDrivers (1 / 10) crash
  have hU := h.stronglyAdapted_compoundSum (f := fun x ↦ ℓ * (Real.exp x - 1)) (by fun_prop)
  obtain ⟨-, -, I, hI⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous h.poisson
    hU (leveragedReturns_eq ℓ r σ k)
  obtain ⟨h1, h2, h3⟩ := jumpDiffusion_ae_eq_add_integral (s₀ := v₀) h.brownian h.continuous
    h.poisson hU (leveragedReturns_eq ℓ r σ k) hI rfl
  exact ⟨Ω, mΩ, P, 𝓕, W, N, J, I, _, hc, h, hI, h1, h2, h3⟩

variable {ℓ r σ k v₀ : ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}

/-- The equity starts from `v₀`. -/
theorem IsEquity.start {X : ℝ≥0 → Ω → ℝ} (hV : IsEquity P 𝓕 X ℓ r v₀ I V) :
    ∀ᵐ ω ∂P, V 0 ω = v₀ := by
  filter_upwards [hV.equation, hV.integral.zero_ae_eq
    (stronglyMeasurable_leftProcess hV.adapted hV.cadlag)
    (isLocallyBounded_leftProcess hV.adapted hV.cadlag)] with ω h1 h2
  rw [h1, h2, add_zero]

/-- The equity is the initial equity times the stochastic exponential of the leveraged returns. -/
theorem IsEquity.eq_mul_stochasticExp [𝓕.IsComplete P]
    (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hV : IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) ℓ r v₀ I V) :
    ∀ᵐ ω ∂P, ∀ t, V t ω
      = v₀ * stochasticExp I (leveragedReturns ℓ r (jumpDiffusionReturns r σ k W N J)) t ω := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hU := h.stronglyAdapted_compoundSum (f := fun x ↦ ℓ * (Real.exp x - 1)) (by fun_prop)
  obtain ⟨h1, h2, -⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous h.poisson
    hU (leveragedReturns_eq ℓ r σ k)
  have h3 := (eq_add_integral_iff_eq_mul_stochasticExp hV.integral h1 h2 hV.adapted
    hV.cadlag).1 <| by
    filter_upwards [hV.start, hV.equation] with ω h4 h5 t
    rw [h4, h5 t]
  filter_upwards [h3, hV.start] with ω h4 h5 t
  rw [h4 t, h5]

/-- **The equity of the fund.** Each crash multiplies it by `1 - 0.4 ℓ`. -/
theorem equity_eq [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hV : IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) ℓ r v₀ I V) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      V t ω = v₀ * (Real.exp ((r - ℓ * k - (ℓ * σ) ^ 2 / 2) * t + ℓ * σ * W t ω)
        * (1 - 0.4 * ℓ) ^ N t ω) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hU := h.stronglyAdapted_compoundSum (f := fun x ↦ ℓ * (Real.exp x - 1)) (by fun_prop)
  have hJ (i : ℕ) : ∀ᵐ ω ∂P, J i ω = Real.log 0.6 := by
    obtain ⟨h1, h2⟩ := h.jumpDiffusionHyp one_pos
    have h3 : HasLaw (J i) crash P := ⟨h1.aemeasurable_J i, (h1.J_ident i).map_eq.trans h2.map_eq⟩
    exact (h3.ae_iff (p := (· = Real.log 0.6)) (measurableSet_singleton _).mem).2
      ((ae_dirac_iff (measurableSet_singleton _)).2 rfl)
  filter_upwards [hV.eq_mul_stochasticExp h, stochasticExp_jumpDiffusion_ae_eq h.brownian
    h.continuous h.poisson hU (leveragedReturns_eq ℓ r σ k) hV.integral, ae_all_iff.2 hJ]
    with ω h1 h2 h3 t
  rw [h1 t, h2 t]
  simp only [h3, Real.exp_log (show (0 : ℝ) < 0.6 by norm_num), Finset.prod_const,
    Finset.card_range]
  ring_nf

/-- A crash takes all the equity or more if and only if the leverage is at least `2.5`. -/
theorem crash_real_setOf_le (ℓ : ℝ) :
    crash.real {x | ℓ * (Real.exp x - 1) ≤ -1} = if ℓ < 2.5 then 0 else 1 := by
  rw [crash, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_le (by fun_prop) measurable_const), indicator]
  simp only [mem_ofPred_eq, Real.exp_log (show (0 : ℝ) < 0.6 by norm_num)]
  split_ifs with h2 h3 h3
  · norm_num at h2 h3
    linarith
  · simp
  · simp
  · norm_num at h2 h3
    linarith

/-- **The leverage which survives.** Let the initial equity be positive. The probability that the
equity stays positive up to `T` is `1` if the leverage is below `2.5`. From `2.5` on it is
`e^{-T/10}`, the probability that there is no crash. -/
theorem measure_solvent [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hV : IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) ℓ r v₀ I V) (hv₀ : 0 < v₀) (T : ℝ≥0) :
    P {ω | ∀ t ≤ T, 0 < V t ω}
      = if ℓ < 2.5 then 1 else ENNReal.ofReal (Real.exp (-(T / 10))) := by
  have h1 : P {ω | ∀ t ≤ T, 0 < V t ω} = P {ω | ∀ t ≤ T,
      0 < stochasticExp I (leveragedReturns ℓ r (jumpDiffusionReturns r σ k W N J)) t ω} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hV.eq_mul_stochasticExp h] with ω h2
    simp only [h2, mul_pos_iff_of_pos_left hv₀]
  rw [h1, h.measure_forall_stochasticExp_pos (f := fun x ↦ ℓ * (Real.exp x - 1)) (by fun_prop)
    (leveragedReturns_eq ℓ r σ k) hV.integral, crash_real_setOf_le]
  split_ifs
  · simp
  · norm_num
    ring_nf

/-- **The probability of ruin.** Let the initial equity be positive. The probability that the equity
is `0` or less at some time up to `T` is `0` if the leverage is below `2.5`. From `2.5` on it is
`1 - e^{-T/10}`, the probability of a crash. -/
theorem measure_ruined [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hV : IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) ℓ r v₀ I V) (hv₀ : 0 < v₀) (T : ℝ≥0) :
    P {ω | ∃ t ≤ T, V t ω ≤ 0}
      = if ℓ < 2.5 then 0 else ENNReal.ofReal (1 - Real.exp (-(T / 10))) := by
  have h1 : P {ω | ∃ t ≤ T, V t ω ≤ 0} = P {ω | ∃ t ≤ T,
      stochasticExp I (leveragedReturns ℓ r (jumpDiffusionReturns r σ k W N J)) t ω ≤ 0} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hV.eq_mul_stochasticExp h] with ω h2
    simp only [h2, ← not_lt, mul_pos_iff_of_pos_left hv₀]
  rw [h1, h.measure_exists_stochasticExp_nonpos (f := fun x ↦ ℓ * (Real.exp x - 1)) (by fun_prop)
    (leveragedReturns_eq ℓ r σ k) hV.integral, crash_real_setOf_le]
  split_ifs
  · simp
  · norm_num
    ring_nf

/-- **Leverage `3`**: the equity is wiped out within five years with probability `1 - e^{-1/2}`,
which is between `39%` and `40%`. -/
theorem ruin_probability_leverage_three [𝓕.IsComplete P]
    (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hV : IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) 3 r v₀ I V) (hv₀ : 0 < v₀) :
    (P {ω | ∃ t ≤ (5 : ℝ≥0), V t ω ≤ 0}).toReal = 1 - Real.exp (-(1 / 2)) ∧
      1 - Real.exp (-(1 / 2)) ∈ Ioo (0.39 : ℝ) 0.4 := by
  refine ⟨?_, ?_⟩
  · rw [measure_ruined h hV hv₀, ite_eq_right (by norm_num), ENNReal.toReal_ofReal
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))]
    norm_num
  · have h1 : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2 := Real.exp_neg_one_gt_d9
    have h3 := Real.exp_neg_one_lt_d9
    have h4 := Real.exp_pos (-(1 / 2))
    constructor <;> nlinarith

/-- **Leverage `2`** survives: the equity stays positive with probability `1`. -/
theorem solvent_leverage_two [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hV : IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) 2 r v₀ I V) (hv₀ : 0 < v₀) (T : ℝ≥0) :
    P {ω | ∀ t ≤ T, 0 < V t ω} = 1 := by
  rw [measure_solvent h hV hv₀, ite_eq_left (by norm_num)]

/-- **What the lender loses.** With leverage `3` the crash turns the equity just before it into a
debt of one fifth of it: `V_t = -V_{t-} / 5` whenever `N` jumps at `t`. -/
theorem equity_after_crash [𝓕.IsComplete P]
    (h : JumpDiffusionDrivers P 𝓕 W N J (1 / 10) crash)
    (hV : IsEquity P 𝓕 (jumpDiffusionReturns r σ k W N J) 3 r v₀ I V) : ∀ᵐ ω ∂P, ∀ t,
      Function.leftLim (N · ω) t < N t ω → V t ω = -(leftProcess V (t, ω) / 5) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  filter_upwards [equity_eq h hV, h.poisson.ae_le_leftLim_add_one] with ω h1 h2 t ht
  have h3 : N t ω = Function.leftLim (N · ω) t + 1 := le_antisymm (h2 t) ht
  have h4 : leftProcess V (t, ω) = v₀ * (Real.exp ((r - 3 * k - (3 * σ) ^ 2 / 2) * t
      + 3 * σ * W t ω) * (1 - 0.4 * 3) ^ Function.leftLim (N · ω) t) := by
    have h5 : (𝓝[<] t).NeBot := by
      refine ⟨fun h6 ↦ ht.ne ?_⟩
      rw [leftLim_eq_of_eq_bot _ h6]
    have h6 : Continuous fun u : ℝ≥0 ↦ Real.exp ((r - 3 * k - (3 * σ) ^ 2 / 2) * u
        + 3 * σ * W u ω) := by
      have := h.continuous ω
      fun_prop
    refine leftLim_eq_of_tendsto (Filter.Tendsto.congr (fun u ↦ (h1 u).symm)
      (((h6.tendsto t).mono_left nhdsWithin_le_nhds).mul
        (tendsto_const_nhds.congr' ?_) |>.const_mul v₀))
    filter_upwards [(h.poisson.mono ω).eventually_eq_leftLim_nat t] with u hu
    rw [hu]
  rw [h1 t, h4, h3, pow_succ]
  ring

end MathFinLib.Examples.LeveragedCrash
