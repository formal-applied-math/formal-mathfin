/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Binomial.AmericanMarket
public import MathFinLib.Models.Binomial.BinomialLimit
public import MathFinLib.Models.Binomial.CRRCharFun
public import MathFinLib.Models.BlackScholes.American.AmericanMarketPrice

/-!
# The American price of the binomial tree converges to the Black–Scholes American price

The American price is a supremum over stopping times, so it is not a continuous function of the path
of the spot, and the convergence of the paths in law does not give its limit at once. The proof
here uses no path. In the log price the tree is a random walk, its American price is a backward
recursion, and `tendstoUniformly_walkStoppingValue_of_grid` reduces the limit to the Bermudan prices
of the limit model on finer and finer grids.

* **The limit model.** The log price of the Black–Scholes model has stationary increments that are
  independent of the past. The values of stopping random walks converge to the value of stopping
  such a process, uniformly in the starting point, whenever the increments converge in the sense of
  characteristic functions (`tendstoUniformly_walkStoppingValue_stoppingValue`).
* **The tree.** For the risk-neutral log return of one step, with characteristic function `φ`,
  `(φ(ξ) - 1) / (T / n)` converges to `i (r - σ² / 2) ξ - σ² ξ² / 2`. This gives the limit of the
  Bellman prices, uniformly in the spot, for payoffs which are bounded and uniformly continuous in
  the log price.
* **The markets.** On both sides the American price is `Market.americanPrice`, and every pricing
  measure gives the same one, because pricing measures agree on what is known at the maturity.

Nothing is said about the rate of convergence, nor about payoffs which are not bounded or which
jump. For the call without dividends see `crr_americanCall_tendsto_bs`.

## Main results

* `exp_mul_americanPrice_crr_eq_walkStoppingValue`: the discounted Bellman price of the tree is the
  value of stopping a walk of the log price.
* `tendstoUniformlyOn_crr_americanPrice`, `tendstoUniformlyOn_crr_americanPut`: the Bellman prices
  of the tree converge, uniformly in the spot.
* `Contracts.tendsto_americanPrice_crrMarket`,
  `Contracts.tendsto_americanPrice_crrMarket_europeanPutPayoff`: the American price of the
  Cox–Ross–Rubinstein market converges to that of the Black–Scholes market; the put. The two prices
  themselves are in `Contracts.Binomial.americanPrice_eq_of_isPricingMeasure` and
  `Contracts.BlackScholes.americanPrice_eq_stoppingValue_of_isPricingMeasure`.
* `Contracts.tendsto_crr_price_europeanPut`,
  `Contracts.tendsto_americanPrice_sub_price_crrMarket_put`: the European put and the early-exercise
  premium converge.

## References

* [K. Amin and A. Khanna, *Convergence of American option values from discrete- to continuous-time
  financial models*][AminKhanna1994]
* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]
* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998], §2.5

## Tags

American put, binomial tree, Cox–Ross–Rubinstein, optimal stopping, Bermudan approximation,
early-exercise premium, convergence of the tree, law invariance, MSC 91G20, MSC 91G60, MSC 60G40,
JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

section CoxRossRubinstein

open BlackScholes.AmericanPut.Stopping

variable {r σ : ℝ}

/-- **The tree's American price is the value of stopping a walk.** Let the risk-neutral probability
of the `n`-step Cox–Ross–Rubinstein tree be in `[0, 1]`, and let `ρ` be the rate per step. The
Bellman price of the payoff `G` at the spot `exp x` with `m` steps left, discounted over `k` steps,
is the value of stopping the walk of the log price which is in the state `x` at the step `k`, has
`m` steps left, and pays `e^{-ρ k} G (exp x)` when it is stopped there. -/
theorem exp_mul_americanPrice_crr_eq_walkStoppingValue {T : ℝ} {n : ℕ}
    (hp0 : 0 ≤ crrProb r σ T n) (hp1 : crrProb r σ T n ≤ 1) (G : ℝ → ℝ) (m k : ℕ) (x : ℝ) :
    Real.exp (-crrPerStepRate r T n * k) *
        americanPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) G m (Real.exp x) =
      walkStoppingValue (fun _ ↦ crrStepMeasure r σ T n)
        (fun k x ↦ Real.exp (-crrPerStepRate r T n * k) * G (Real.exp x)) m k x := by
  induction m generalizing k x with
  | zero => simp [walkStoppingValue]
  | succ m ih =>
    have hu : Real.exp x * crrUp σ T n = Real.exp (x + σ * √(T / n)) := by
      rw [Real.exp_add, crrUp, crrStep]
    have hd : Real.exp x * crrDown σ T n = Real.exp (x + -(σ * √(T / n))) := by
      rw [Real.exp_add, crrDown, crrStep]
    have hk : Real.exp (-crrPerStepRate r T n * (k + 1 : ℕ)) =
        Real.exp (-crrPerStepRate r T n * k) * Real.exp (-crrPerStepRate r T n) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    simp only [walkStoppingValue]
    rw [americanPrice_succ, integral_crrStepMeasure hp0 hp1, ← ih, ← ih,
      binomialOptionPriceOnePeriod_eq_formula, mul_max_of_nonneg _ _ (Real.exp_pos _).le, hu, hd,
      hk]
    congr 1
    ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {G : ℝ → ℝ} {C : ℝ}

/-- **The American price of the tree converges, uniformly in the spot.** Let `W` be a Brownian
motion for the filtration `𝓕` with almost surely continuous paths, `σ > 0` and `T > 0`; the rate `r`
is any real number. Let the payoff `G` be bounded on `(0, ∞)` and uniformly continuous as a function
of the log price. The Bellman price of the `n`-step Cox–Ross–Rubinstein tree converges to the value
of stopping `e^{-rt} G (S exp ((r - σ² / 2) t + σ W_t))` before `T`, uniformly in the spot
`S > 0`. -/
theorem tendstoUniformlyOn_crr_americanPrice (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpath : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hσ : 0 < σ) (hT : 0 < T)
    (hG : UniformContinuous fun x ↦ G (Real.exp x)) (hC : ∀ S, 0 < S → |G S| ≤ C) :
    TendstoUniformlyOn (fun (n : ℕ) S ↦
        americanPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) G n S)
      (fun S ↦ stoppingValue P 𝓕 (fun t ω ↦
        Real.exp (-r * t) * G (gbmValue S r σ t (W t ω))) T) atTop (Ioi 0) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hT' : (0 : ℝ) < T := hT
  set F : ℝ≥0 → ℝ → ℝ := fun t x ↦ Real.exp (-r * t) * G (Real.exp x) with hFdef
  have hF : UniformContinuousOn (Function.uncurry F) (Iic T ×ˢ univ) := by
    have h1 : UniformContinuousOn (fun t : ℝ≥0 ↦ Real.exp (-r * t)) (Iic T) := by
      rw [← Icc_bot]
      exact isCompact_Icc.uniformContinuousOn_of_continuous
        (by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (-r * t)).continuousOn
    rw [Metric.uniformContinuousOn_iff] at h1 ⊢
    intro ε hε
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 one_pos)
    set E : ℝ := Real.exp (|r| * T) with hE
    obtain ⟨δ₁, hδ₁, h1⟩ := h1 (ε / 2 / (C + 1)) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuous_iff.1 hG (ε / 2 / E) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp q hq hpq ↦ ?_⟩
    have h3 := h1 p.1 hp.1 q.1 hq.1
      ((le_max_left _ _).trans_lt (hpq.trans_le (min_le_left _ _)))
    have h4 := h2 (a := p.2) (b := q.2)
      ((le_max_right _ _).trans_lt (hpq.trans_le (min_le_right _ _)))
    have h5 : Real.exp (-r * p.1) ≤ E := exp_neg_mul_le_exp_abs_mul r hp.1
    rw [Real.dist_eq] at h3 h4 ⊢
    rw [lt_div_iff₀ (by positivity)] at h3 h4
    calc |Function.uncurry F p - Function.uncurry F q|
        = |Real.exp (-r * p.1) * (G (Real.exp p.2) - G (Real.exp q.2)) +
            G (Real.exp q.2) * (Real.exp (-r * p.1) - Real.exp (-r * q.1))| := by
          congr 1
          simp only [hFdef, Function.uncurry]
          ring
      _ ≤ E * |G (Real.exp p.2) - G (Real.exp q.2)| +
            C * |Real.exp (-r * p.1) - Real.exp (-r * q.1)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          gcongr
          exact hC _ (Real.exp_pos _)
      _ < ε := by
          have := abs_nonneg (Real.exp (-r * p.1) - Real.exp (-r * q.1))
          nlinarith
  have hFC : ∀ t ≤ T, ∀ x, |F t x| ≤ Real.exp (|r| * T) * C := fun t ht x ↦ by
    rw [hFdef, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (exp_neg_mul_le_exp_abs_mul r ht) (hC _ (Real.exp_pos _)) (abs_nonneg _)
      (Real.exp_pos _).le
  -- before the probabilities of the tree are in `[0, 1]`, the law of the step does not matter
  set ν : ℕ → Measure ℝ := fun n ↦
    if crrCalibrationCutoff r σ T ≤ n then crrStepMeasure r σ T n else Measure.dirac 0 with hνdef
  have hprob {n : ℕ} (hn : crrCalibrationCutoff r σ T ≤ n) :
      0 ≤ crrProb r σ T n ∧ crrProb r σ T n ≤ 1 :=
    ⟨by linarith [(crr_calibration hσ hT' hn).prob_lower],
      by linarith [(crr_calibration hσ hT' hn).prob_upper]⟩
  have (n : ℕ) : IsProbabilityMeasure (ν n) := by
    simp only [hνdef]
    split_ifs with hn
    · exact isProbabilityMeasure_crrStepMeasure (hprob hn).1 (hprob hn).2
    · infer_instance
  have key := tendstoUniformly_walkStoppingValue_stoppingValue (P := P) (𝓕 := 𝓕)
    (X := logState W (r - σ ^ 2 / 2) σ 0)
    (μ := fun t ↦ gaussianReal ((r - σ ^ 2 / 2) * t) (σ ^ 2 * t).toNNReal)
    (F := F) (T := T) (l := atTop) (ν := ν) (h := fun n : ℕ ↦ T / n)
    (ψ := fun ξ ↦ ((r - σ ^ 2 / 2) * ξ : ℝ) * Complex.I - ((σ ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ))
    (fun t ξ ↦ by
      rw [charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
      congr 1
      push_cast
      ring)
    (by filter_upwards [eventually_gt_atTop 0] with n hn using by positivity)
    (NNReal.tendsto_coe.1 (by simpa using tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)))
    (fun ξ ↦ by
      refine (tendsto_crrStepCharFun_sub_one_div hσ hT' ξ).congr' ?_
      filter_upwards [eventually_ge_atTop (crrCalibrationCutoff r σ T)] with n hn
      rw [hνdef]
      simp only [ite_eq_left hn]
      rw [charFun_crrStepMeasure ξ (hprob hn).1 (hprob hn).2]
      push_cast
      rfl)
    (fun t ↦ ((hW.stronglyAdapted t).measurable.const_mul σ).const_add _)
    (by filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω; simp [logState, hω])
    (by
      filter_upwards [hpath] with ω hω t
      simp only [logState]
      exact Continuous.continuousWithinAt (by fun_prop))
    (fun _ _ ↦ indep_logState_sub hW _ σ 0)
    (fun _ _ ↦ hasLaw_logState_sub hW.toIsPreBrownianReal _ σ 0)
    hF hFC
  have h1 := (key.comp Real.log).tendstoUniformlyOn (s := Ioi 0)
  refine (h1.congr ?_).congr_right fun S hS ↦ ?_
  · filter_upwards [eventually_ge_atTop (crrCalibrationCutoff r σ T)] with n hn S hS
    have hfloor : ⌊T / (T / (n : ℝ≥0))⌋₊ = n := by
      rw [div_div_cancel₀ hT.ne', Nat.floor_natCast]
    have hrew : (fun (i : ℕ) ↦ F (i * (T / n))) = fun (k : ℕ) x ↦
        Real.exp (-crrPerStepRate r T n * k) * G (Real.exp x) := by
      ext k x
      simp only [hFdef, crrPerStepRate, crrStep]
      push_cast
      ring_nf
    simp only [Function.comp_apply, hνdef, ite_eq_left hn, hfloor, hrew]
    rw [← exp_mul_americanPrice_crr_eq_walkStoppingValue (hprob hn).1 (hprob hn).2,
      Real.exp_log hS]
    simp
  · simp only [Function.comp_apply, hFdef, logState, zero_add, gbmValue, Real.exp_add,
      Real.exp_log hS]

/-- **The American put of the tree converges, uniformly in the spot.** For `σ > 0`, `T > 0` and any
real strike `K` and rate `r`, the Bellman price of the put in the `n`-step Cox–Ross–Rubinstein tree
converges to the American put value `brownianAmericanPut K r 0 σ S T`, uniformly in `S > 0`. -/
theorem tendstoUniformlyOn_crr_americanPut (hσ : 0 < σ) (hT : 0 < T) (K r : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) S ↦ americanPrice (crrUp σ T n) (crrDown σ T n)
        (crrPerStepRate r T n) (fun S ↦ max (K - S) 0) n S)
      (fun S ↦ brownianAmericanPut K r 0 σ S T) atTop (Ioi 0) := by
  refine (tendstoUniformlyOn_crr_americanPrice (r := r) brownian_filtered
    (ae_of_all _ continuous_brownian) hσ hT (lipschitzWith_put_payoff_exp K).uniformContinuous
    fun S hS ↦ abs_put_payoff_le K hS.le).congr_right fun S _ ↦ ?_
  exact stoppingValue_congr fun t _ ω ↦ by simp only [putRewardAt, putReward, sub_zero]

end CoxRossRubinstein

namespace Contracts

variable {G : ℝ → ℝ} {g : ℝ≥0 → Payoff Unit} {T : ℝ≥0} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {S₀ m r σ : ℝ}

/-- **The American price of the Cox–Ross–Rubinstein market converges to the American price of the
Black–Scholes market.** Let `S₀, σ, T > 0`, let `W` be a Brownian motion with continuous paths, and
let the physical drift `m` and the rate `r` be any real numbers. Let exercise at a time `t ≤ T` pay
`G` of the spot at `t`, where `G` is bounded on `(0, ∞)` and uniformly continuous as a function of
the log price.
For each large `n` take any pricing measure of the tree with `n` steps, under any physical law of
the flips, and take any pricing measure of the Black–Scholes market. Then the American prices
converge. -/
theorem tendsto_americanPrice_crrMarket (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS₀ : 0 < S₀)
    (hσ : 0 < σ) (hT : 0 < T) (hg : ∀ t ≤ T, ∀ s : Scenario Unit, (g t).eval s = G (s () t))
    (hG : UniformContinuous fun x ↦ G (Real.exp x)) {C : ℝ} (hC : ∀ S, 0 < S → |G S| ≤ C)
    {P Q : ℕ → Measure (ℕ → Bool)} {Q' : Measure Ω}
    (hQ : ∀ᶠ n in atTop, (Binomial.crrMarket (P n) S₀ r σ T n).IsPricingMeasure T (Q n))
    (hQ' : (BlackScholes.market μ hWmeas S₀ m r σ).IsPricingMeasure T Q') :
    Tendsto (fun n ↦ (Binomial.crrMarket (P n) S₀ r σ T n).americanPrice (Q n) g T) atTop
      (𝓝 ((BlackScholes.market μ hWmeas S₀ m r σ).americanPrice Q' g T)) := by
  rw [BlackScholes.americanPrice_eq_stoppingValue_of_isPricingMeasure hWmeas hW hWcont hσ hS₀ hg
    hG.continuous hQ']
  refine ((tendstoUniformlyOn_crr_americanPrice
    (BlackScholes.isFilteredPreBrownian_girsanovDriver hW hWmeas ((m - r) / σ) T)
    (ae_of_all _ fun ω ↦ BlackScholes.continuous_girsanovDriver (hWcont ω) _ T) hσ hT hG
    hC).tendsto_at hS₀).congr' ?_
  have hT' : (0 : ℝ) < T := hT
  filter_upwards [hQ, eventually_ge_atTop (crrCalibrationCutoff r σ T)] with n hQn hn
  have hcal := crr_calibration hσ hT' hn
  exact (Binomial.americanPrice_eq_of_isPricingMeasure hS₀ hcal.noArb
    (div_pos hT' (Nat.cast_pos.2 hcal.steps_pos)) (div_div_cancel₀ hT'.ne') hg hQn).symm

/-- **The American put of the Cox–Ross–Rubinstein market converges to the American put of the
Black–Scholes market.** Let `S₀, σ, T > 0` and let `W` be a Brownian motion with continuous paths;
the strike `K`, the rate `r` and the physical drift `m` are any real numbers. The American prices of
the put under any pricing measures of the trees with `n` steps converge to its American price under
any pricing measure of the Black–Scholes market. For `K ≤ 0` the claim pays nothing and the
statement is `0 → 0`. -/
theorem tendsto_americanPrice_crrMarket_europeanPutPayoff (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS₀ : 0 < S₀)
    (hσ : 0 < σ) (hT : 0 < T) (K : ℝ) {P Q : ℕ → Measure (ℕ → Bool)} {Q' : Measure Ω}
    (hQ : ∀ᶠ n in atTop, (Binomial.crrMarket (P n) S₀ r σ T n).IsPricingMeasure T (Q n))
    (hQ' : (BlackScholes.market μ hWmeas S₀ m r σ).IsPricingMeasure T Q') :
    Tendsto (fun n ↦ (Binomial.crrMarket (P n) S₀ r σ T n).americanPrice (Q n)
        (europeanPutPayoff K) T) atTop
      (𝓝 ((BlackScholes.market μ hWmeas S₀ m r σ).americanPrice Q' (europeanPutPayoff K) T)) :=
  tendsto_americanPrice_crrMarket hW hWmeas hWcont hS₀ hσ hT (G := fun S ↦ max (K - S) 0)
    (fun _ _ _ ↦ rfl) (lipschitzWith_put_payoff_exp K).uniformContinuous
    (fun _ hS ↦ abs_put_payoff_le K hS.le) hQ hQ'

/-- **The European put of the Cox–Ross–Rubinstein market converges to the Black–Scholes put.** For
`S₀, σ, T, K > 0` and any real rate `r`, the prices of the put under any pricing measures of the
trees with `n` steps converge to `bsPutPrice K r σ S₀ T`: the limit of the call
(`Binomial.tendsto_crr_price_europeanCall`) and put–call parity on both sides. -/
theorem tendsto_crr_price_europeanPut {P Q : ℕ → Measure (ℕ → Bool)} {K : ℝ} (hS₀ : 0 < S₀)
    (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    (hQ : ∀ᶠ n in atTop, (Binomial.crrMarket (P n) S₀ r σ T n).IsPricingMeasure T (Q n)) :
    Tendsto (fun n ↦ (Binomial.crrMarket (P n) S₀ r σ T n).price (Q n) (europeanPut K T)) atTop
      (𝓝 (bsPutPrice K r σ S₀ T)) := by
  have hT' : (0 : ℝ) < T := hT
  have h1 := (Binomial.tendsto_crr_price_europeanCall hσ hT' hS₀ hK hQ).sub_const
    (S₀ - K * Real.exp (-r * T))
  have h2 := bsCallPrice_sub_bsPutPrice K r σ S₀ T
  rw [Real.toNNReal_coe] at h2
  rw [show bsPutPrice K r σ S₀ T = bsCallPrice K r σ S₀ T - (S₀ - K * Real.exp (-r * T)) by
    linarith]
  refine h1.congr' ?_
  filter_upwards [hQ, eventually_ge_atTop (crrCalibrationCutoff r σ T)] with n hQn hn
  have hcal := crr_calibration hσ hT' hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hcal.steps_pos.ne'
  have hh : 0 < crrStep T n := div_pos hT' (Nat.cast_pos.2 hcal.steps_pos)
  have hTN : (T : ℝ) / crrStep T n = n := div_div_cancel₀ hT'.ne'
  have hcall : (Binomial.crrMarket (P n) S₀ r σ T n).price (Q n) (europeanCall K T) = _ :=
    Binomial.price_pay_eq_binomialPrice_of_isPricingMeasure (a := europeanCallPayoff K T)
      (g := fun x ↦ max (x - K) 0) hS₀ hcal.noArb hh hTN (fun _ ↦ rfl) hQn
  have hput : (Binomial.crrMarket (P n) S₀ r σ T n).price (Q n) (europeanPut K T) = _ :=
    Binomial.price_pay_eq_binomialPrice_of_isPricingMeasure (a := europeanPutPayoff K T)
      (g := fun x ↦ max (K - x) 0) hS₀ hcal.noArb hh hTN (fun _ ↦ rfl) hQn
  rw [hcall, hput, binomialPrice_callPut_parity hcal.noArb,
    show -(n : ℝ) * crrPerStepRate r T n = -r * T by
      rw [crrPerStepRate, crrStep]
      field_simp]
  ring

/-- **The early-exercise premium of the put converges.** Let `S₀, σ, T, K > 0`, let `W` be a
Brownian motion with continuous paths, and let `r` and `m` be any real numbers. The American price
less the European price of the put in the trees with `n` steps, under any pricing measures,
converges to this difference in the Black–Scholes market, under any pricing measure. -/
theorem tendsto_americanPrice_sub_price_crrMarket_put (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS₀ : 0 < S₀)
    (hσ : 0 < σ) (hT : 0 < T) {K : ℝ} (hK : 0 < K) {P Q : ℕ → Measure (ℕ → Bool)} {Q' : Measure Ω}
    (hQ : ∀ᶠ n in atTop, (Binomial.crrMarket (P n) S₀ r σ T n).IsPricingMeasure T (Q n))
    (hQ' : (BlackScholes.market μ hWmeas S₀ m r σ).IsPricingMeasure T Q') :
    Tendsto (fun n ↦ (Binomial.crrMarket (P n) S₀ r σ T n).americanPrice (Q n)
        (europeanPutPayoff K) T - (Binomial.crrMarket (P n) S₀ r σ T n).price (Q n)
        (europeanPut K T)) atTop
      (𝓝 ((BlackScholes.market μ hWmeas S₀ m r σ).americanPrice Q' (europeanPutPayoff K) T -
        (BlackScholes.market μ hWmeas S₀ m r σ).price Q' (europeanPut K T))) := by
  rw [BlackScholes.price_europeanPut_eq_bsPutPrice_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ hT
    hQ']
  exact (tendsto_americanPrice_crrMarket_europeanPutPayoff hW hWmeas hWcont hS₀ hσ hT K hQ hQ').sub
    (tendsto_crr_price_europeanPut hS₀ hσ hT hK hQ)

end Contracts

end MathFinLib
