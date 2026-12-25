/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Binomial.CRRCalibration
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Cox-Ross-Rubinstein convergence to Black-Scholes

The CRR parameterization is defined in `CRRCalibration.lean`. With step size `Δt = T/n`,
up- and down-factors `u = exp(σ √Δt)` and `d = exp(-σ √Δt)`, the risk-neutral
up-probability is `p_n = (exp(r Δt) − d) / (u − d)`. Exponential difference quotients
give its limit as the step size tends to zero and hence the limiting log-return variance.
The finite-step estimate also bounds the variance error at individual tree sizes.

For convergence of the call price, see `binomialPrice_call_tendsto_bs` in `CRRCharFun.lean`.

## Main results

* `binomialNoArb_crr`: if `|r| · √T < σ` and `T > 0`, the CRR parameters satisfy
  `BinomialNoArb` for every `n > 0`.
* `crrProb_mem_Icc`: given no arbitrage at every positive step count, `p_n ∈ [0, 1]` for all `n`.
* `crrProb_tendsto_half`: for positive volatility and maturity, `p_n → 1/2`.
* `crr_variance_error_le`: from the calibration cutoff, the error in the row variance
  `4 σ² T p_n (1 − p_n)` is bounded by an explicit constant divided by `n`.
* `crr_variance_limit`: this row variance tends to `σ² T`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 21.1
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  1.2; 3.2

## Tags

Cox–Ross–Rubinstein, Black–Scholes limit, risk-neutral probability, up-down factors,
binomial convergence, variance limit, MSC 91G20, MSC 60F05, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter
open scoped Topology

/-! ### Positivity and basic facts -/

/-- The CRR up-factor `u = exp(σ√(T/n))` is positive. -/
lemma crrUp_pos (σ T : ℝ) (n : ℕ) : 0 < crrUp σ T n := Real.exp_pos _

/-- The CRR down-factor `d = exp(-σ√(T/n))` is positive. -/
lemma crrDown_pos (σ T : ℝ) (n : ℕ) : 0 < crrDown σ T n := Real.exp_pos _

/-- Under `σ > 0, T > 0, n ≥ 1`, the up-factor exceeds the down-factor. -/
lemma crrDown_lt_crrUp {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) :
    crrDown σ T n < crrUp σ T n := by
  have h_n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_step_pos : 0 < crrStep T n := div_pos hT h_n_pos
  have h_sqrt_pos : 0 < Real.sqrt (crrStep T n) := Real.sqrt_pos.mpr h_step_pos
  unfold crrDown crrUp
  rw [Real.exp_lt_exp]
  linarith [mul_pos hσ h_sqrt_pos]

/-- At `n = 0` the CRR step degenerates: `crrStep T 0 = T / 0 = 0`, so `u = d = 1`
and the risk-neutral probability is the junk value `0 / 0 = 0`.

This is why the no-arbitrage hypothesis of the convergence theorems is stated for
`0 < n`. `BinomialNoArb 1 1 0` is *false* — it demands `Real.exp 0 < 1` — so a
hypothesis quantified over every `n` is unsatisfiable and the theorem carrying it
says nothing. The `0 ≤ p ≤ 1` bound the limit actually consumes survives at
`n = 0` regardless, which is what makes the restricted hypothesis enough. -/
@[simp]
lemma crrProb_zero (r σ T : ℝ) : crrProb r σ T 0 = 0 := by
  simp [crrProb, crrUpProb, crrUp, crrDown, crrPerStepRate, crrStep]

/-- **The CRR no-arbitrage condition is satisfiable, and generically so.** If the
volatility dominates the drift over the horizon (`|r|·√T < σ`), then every CRR
step with `n ≥ 1` is arbitrage-free.

Some restriction is unavoidable in both directions: `n = 0` is degenerate
(`crrProb_zero`), and for a fixed `n` a large enough `|r|` pushes `e^{rΔt}`
outside `[d, u]`. Since `√(T/n) ≤ √T` for `n ≥ 1`, the single bound `|r|·√T < σ`
covers every step at once — so this discharges the hypothesis of
`binomialPrice_call_tendsto_bs_closed` on a nonempty set of parameters. -/
lemma binomialNoArb_crr {r σ T : ℝ} (hT : 0 < T) (hrT : |r| * Real.sqrt T < σ)
    {n : ℕ} (hn : 0 < n) :
    BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) := by
  have hn1 : (1 : ℕ) ≤ n := hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hstep : 0 < crrStep T n := div_pos hT (by linarith)
  have hsqrt : 0 < Real.sqrt (crrStep T n) := Real.sqrt_pos.mpr hstep
  -- `√Δt ≤ √T`, so the single bound `|r|·√T < σ` bounds every step.
  have hmono : Real.sqrt (crrStep T n) ≤ Real.sqrt T :=
    Real.sqrt_le_sqrt (by rw [crrStep]; exact div_le_self hT.le hnR)
  have hkey : |r| * Real.sqrt (crrStep T n) < σ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmono (abs_nonneg r)) hrT
  -- hence `|r·Δt| < σ·√Δt`, which is exactly `d < e^{rΔt} < u`.
  have hsq : crrStep T n = Real.sqrt (crrStep T n) * Real.sqrt (crrStep T n) :=
    (Real.mul_self_sqrt hstep.le).symm
  have hbound : |r * crrStep T n| < σ * Real.sqrt (crrStep T n) := by
    calc |r * crrStep T n| = |r| * crrStep T n := by rw [abs_mul, abs_of_pos hstep]
      _ = |r| * Real.sqrt (crrStep T n) * Real.sqrt (crrStep T n) := by
          rw [mul_assoc, ← hsq]
      _ < σ * Real.sqrt (crrStep T n) := mul_lt_mul_of_pos_right hkey hsqrt
  rw [abs_lt] at hbound
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · change Real.exp (-(σ * Real.sqrt (crrStep T n))) < Real.exp (r * crrStep T n)
    exact Real.exp_lt_exp.mpr hbound.1
  · change Real.exp (r * crrStep T n) < Real.exp (σ * Real.sqrt (crrStep T n))
    exact Real.exp_lt_exp.mpr hbound.2

/-- **The CRR up-probability is a probability at every `n`**: by no-arbitrage for `n ≥ 1`, and at
the degenerate `n = 0`, where no-arbitrage fails, because the up-probability is `0` there
(`crrProb_zero`). -/
lemma crrProb_mem_Icc {r σ T : ℝ}
    (hna : ∀ n, 0 < n → BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n))
    (n : ℕ) : crrProb r σ T n ∈ Set.Icc 0 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [crrProb_zero]
  · exact Set.Ioo_subset_Icc_self (crrUpProb_mem_Ioo (hna n hn))

/-! ### Step-size limits -/

/-- The CRR step `Δt = T/n` tends to 0 as `n → ∞`. -/
lemma tendsto_crrStep_zero (T : ℝ) : Tendsto (crrStep T) atTop (𝓝 0) := by
  unfold crrStep
  exact Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop (R := ℝ))

/-- `√(T/n) → 0` as `n → ∞`. -/
lemma tendsto_sqrt_crrStep_zero (T : ℝ) :
    Tendsto (fun n ↦ Real.sqrt (crrStep T n)) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = Real.sqrt 0 from Real.sqrt_zero.symm]
  exact (Real.continuous_sqrt.tendsto 0).comp (tendsto_crrStep_zero T)

/-! ### Exponential difference quotients (first-order Taylor at 0) -/

/-- **Difference quotient of `exp` at 0**: `(e^{c x} − 1) / x → c` as `x → 0` (`x ≠ 0`).
    Just `HasDerivAt (fun x ↦ e^{cx}) c 0` unpacked via `hasDerivAt_iff_tendsto_slope`. -/
lemma tendsto_exp_sub_one_div (c : ℝ) :
    Tendsto (fun x : ℝ ↦ (Real.exp (c * x) - 1) / x) (𝓝[≠] 0) (𝓝 c) := by
  have h_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) c 0 := by
    have h_lin : HasDerivAt (fun x : ℝ ↦ c * x) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have := h_lin.exp
    simpa using this
  have h_slope := h_deriv.tendsto_slope
  have h_eq : ∀ x : ℝ,
      slope (fun x : ℝ ↦ Real.exp (c * x)) 0 x = (Real.exp (c * x) - 1) / x := by
    intro x
    rw [slope_def_field]
    simp [Real.exp_zero]
  exact h_slope.congr' (Eventually.of_forall h_eq)

/-- Squaring maps punctured neighbourhoods of `0` into punctured neighbourhoods of `0`. -/
lemma tendsto_sq_nhdsNE_zero :
    Tendsto (fun h : ℝ ↦ h^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h_cont : Continuous (fun h : ℝ ↦ h^2) := by continuity
    have h_tendsto_nhds : Tendsto (fun h : ℝ ↦ h^2) (𝓝 0) (𝓝 0) := by
      have := h_cont.tendsto 0
      simpa using this
    exact h_tendsto_nhds.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact pow_ne_zero 2 hh

/-- `(e^{c · h²} − 1) / h² → c` as `h → 0` (`h ≠ 0`).
    Composition of `tendsto_exp_sub_one_div` with `h ↦ h²`. -/
lemma tendsto_exp_sq_sub_one_div_sq (c : ℝ) :
    Tendsto (fun h : ℝ ↦ (Real.exp (c * h^2) - 1) / h^2) (𝓝[≠] 0) (𝓝 c) :=
  (tendsto_exp_sub_one_div c).comp tendsto_sq_nhdsNE_zero

/-- `(e^{c · h²} − 1) / h → 0` as `h → 0` (`h ≠ 0`).
    Equals `h · ((e^{c·h²} − 1)/h²) → 0 · c = 0`. -/
lemma tendsto_exp_sq_sub_one_div_h (c : ℝ) :
    Tendsto (fun h : ℝ ↦ (Real.exp (c * h^2) - 1) / h) (𝓝[≠] 0) (𝓝 0) := by
  have h_id : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h_sq := tendsto_exp_sq_sub_one_div_sq c
  have h_mul := h_id.mul h_sq
  -- h_mul : Tendsto (fun h ↦ h * ((exp(c·h²)-1)/h²)) (𝓝[≠] 0) (𝓝 (0 * c))
  have h_target_eq : (0 : ℝ) * c = 0 := zero_mul c
  rw [h_target_eq] at h_mul
  refine h_mul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_ne : h ≠ 0 := hh
  have h_sq_ne : h^2 ≠ 0 := pow_ne_zero 2 hh_ne
  field_simp

/-- `(e^{σ h} − e^{-σ h}) / h → 2σ` as `h → 0` (`h ≠ 0`). -/
lemma tendsto_sinh_div (σ : ℝ) :
    Tendsto (fun h : ℝ ↦ (Real.exp (σ * h) - Real.exp (-(σ * h))) / h)
      (𝓝[≠] 0) (𝓝 (2 * σ)) := by
  have h_pos : Tendsto (fun h : ℝ ↦ (Real.exp (σ * h) - 1) / h) (𝓝[≠] 0) (𝓝 σ) :=
    tendsto_exp_sub_one_div σ
  have h_neg : Tendsto (fun h : ℝ ↦ (Real.exp (-(σ * h)) - 1) / h) (𝓝[≠] 0) (𝓝 (-σ)) := by
    refine (tendsto_exp_sub_one_div (-σ)).congr' ?_
    filter_upwards with h
    rw [show -σ * h = -(σ * h) from by ring]
  have h_diff := h_pos.sub h_neg
  have h_target : (σ - (-σ) : ℝ) = 2 * σ := by ring
  rw [h_target] at h_diff
  refine h_diff.congr' ?_
  filter_upwards with h
  ring

/-! ### CRR probability limit: `p_n → 1/2` -/

/-- **CRR probability limit**: `p_n → 1/2` as `n → ∞`.

The intuition: as `Δt = T/n → 0`, both `e^{rΔt} - e^{-σ√Δt}` and `e^{σ√Δt} - e^{-σ√Δt}`
tend to 0, but they share the leading `σ√Δt` term, so the ratio tends to `1/2`.

Formally: substitute `h_n = √(T/n)`. Then
  `p_n = (e^{r·h_n²} - e^{-σ·h_n}) / (e^{σ·h_n} - e^{-σ·h_n})`.

Multiply numerator and denominator by `1/h_n`:
  `p_n = N / D` with `N = (e^{r·h_n²} - 1)/h_n − (e^{-σ·h_n} − 1)/h_n` and
  `D = (e^{σ·h_n} − 1)/h_n − (e^{-σ·h_n} − 1)/h_n`.

As `h_n → 0`:
  - `(e^{r h_n²} − 1)/h_n → 0`
  - `(e^{σ h_n} − 1)/h_n → σ`
  - `(e^{-σ h_n} − 1)/h_n → −σ`

Hence `p_n → (0 − (−σ)) / (σ − (−σ)) = σ / (2σ) = 1/2`. -/
theorem crrProb_tendsto_half {σ T r : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ crrProb r σ T n) atTop (𝓝 (1/2)) := by
  -- Step 1: define the per-h probability function and prove p(h) → 1/2 as h → 0 (h ≠ 0).
  -- p(h) = (e^{r·h²} - e^{-σh}) / (e^{σh} - e^{-σh})
  --      = [(e^{r·h²}-1)/h - (e^{-σh}-1)/h] / [(e^{σh}-1)/h - (e^{-σh}-1)/h]  (for h ≠ 0)
  -- Numerator → σ, denominator → 2σ, so p(h) → σ/(2σ) = 1/2.
  -- Denominator is nonzero for h ≠ 0 (since σ > 0).
  have h_denom_ne : ∀ h : ℝ, h ≠ 0 → Real.exp (σ * h) - Real.exp (-(σ * h)) ≠ 0 := by
    intro h hh h_eq
    rw [sub_eq_zero, Real.exp_eq_exp] at h_eq
    have h_zero : σ * h = 0 := by linarith
    rcases mul_eq_zero.mp h_zero with hσ0 | hh0
    · exact absurd hσ0 hσ.ne'
    · exact absurd hh0 hh
  -- Limits of numerator and denominator (working with the difference-quotient form):
  have h_neg_div : Tendsto (fun h : ℝ ↦ (Real.exp (-(σ * h)) - 1) / h) (𝓝[≠] 0) (𝓝 (-σ)) := by
    refine (tendsto_exp_sub_one_div (-σ)).congr' ?_
    filter_upwards with h
    rw [show -σ * h = -(σ * h) from by ring]
  have h_num_tendsto : Tendsto
      (fun h : ℝ ↦ (Real.exp (r * h^2) - 1) / h - (Real.exp (-(σ * h)) - 1) / h)
      (𝓝[≠] 0) (𝓝 σ) := by
    have h_sub := (tendsto_exp_sq_sub_one_div_h r).sub h_neg_div
    have h_target : ((0 : ℝ) - (-σ)) = σ := by ring
    rwa [h_target] at h_sub
  have h_denom_tendsto : Tendsto
      (fun h : ℝ ↦ (Real.exp (σ * h) - 1) / h - (Real.exp (-(σ * h)) - 1) / h)
      (𝓝[≠] 0) (𝓝 (2 * σ)) := by
    have h_sub := (tendsto_exp_sub_one_div σ).sub h_neg_div
    have h_target : ((σ - (-σ)) : ℝ) = 2 * σ := by ring
    rwa [h_target] at h_sub
  -- Quotient: p_h → σ / (2σ) = 1/2
  have h_2σ_ne : (2 * σ : ℝ) ≠ 0 := by positivity
  have h_p_tendsto :
      Tendsto (fun h : ℝ ↦
          ((Real.exp (r * h^2) - 1) / h - (Real.exp (-(σ * h)) - 1) / h)
            / ((Real.exp (σ * h) - 1) / h - (Real.exp (-(σ * h)) - 1) / h))
        (𝓝[≠] 0) (𝓝 (σ / (2 * σ))) :=
    h_num_tendsto.div h_denom_tendsto h_2σ_ne
  have h_half : σ / (2 * σ) = 1/2 := by field_simp
  rw [h_half] at h_p_tendsto
  -- Step 2: equate p_h to the closed form p(h) for h ≠ 0
  have h_p_form : ∀ h : ℝ, h ≠ 0 →
      ((Real.exp (r * h^2) - 1) / h - (Real.exp (-(σ * h)) - 1) / h)
        / ((Real.exp (σ * h) - 1) / h - (Real.exp (-(σ * h)) - 1) / h)
      = (Real.exp (r * h^2) - Real.exp (-(σ * h))) /
        (Real.exp (σ * h) - Real.exp (-(σ * h))) := by
    intro h hh
    have hd_ne := h_denom_ne h hh
    have h_num_eq : (Real.exp (r * h^2) - 1) / h - (Real.exp (-(σ * h)) - 1) / h
                  = (Real.exp (r * h^2) - Real.exp (-(σ * h))) / h := by
      rw [← sub_div]
      congr 1; ring
    have h_den_eq : (Real.exp (σ * h) - 1) / h - (Real.exp (-(σ * h)) - 1) / h
                  = (Real.exp (σ * h) - Real.exp (-(σ * h))) / h := by ring
    rw [h_num_eq, h_den_eq]
    field_simp
  -- Step 3: compose with h_n = √(T/n) → 0+
  have h_h_n_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (crrStep T n)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_sqrt_crrStep_zero T, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h_n_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h_step_pos : 0 < crrStep T n := div_pos hT h_n_pos
    exact (Real.sqrt_pos.mpr h_step_pos).ne'
  have h_comp := h_p_tendsto.comp h_h_n_tendsto
  -- Step 4: Show crrProb r σ T n = (the composed expression at √(T/n)) for n ≥ 1
  refine h_comp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h_n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_step_pos : 0 < crrStep T n := div_pos hT h_n_pos
  have h_sqrt_pos : 0 < Real.sqrt (crrStep T n) := Real.sqrt_pos.mpr h_step_pos
  have h_sqrt_ne : Real.sqrt (crrStep T n) ≠ 0 := h_sqrt_pos.ne'
  have h_sqrt_sq : Real.sqrt (crrStep T n) ^ 2 = crrStep T n :=
    Real.sq_sqrt h_step_pos.le
  -- Show: crrProb r σ T n = [the composition output]
  -- Compose pulls back through `h_p_form` once we identify rT/n with r·(√(T/n))² etc.
  change ((fun h : ℝ ↦
          ((Real.exp (r * h^2) - 1) / h - (Real.exp (-(σ * h)) - 1) / h)
            / ((Real.exp (σ * h) - 1) / h - (Real.exp (-(σ * h)) - 1) / h))
          ∘ fun n : ℕ ↦ Real.sqrt (crrStep T n)) n = crrProb r σ T n
  simp only [Function.comp_apply]
  rw [h_p_form (Real.sqrt (crrStep T n)) h_sqrt_ne]
  unfold crrProb crrUpProb crrUp crrDown crrPerStepRate
  congr 2
  rw [h_sqrt_sq]

/-! ### Variance limit -/

/-- The variance of the CRR row differs from the limiting variance by at most the
displayed inverse-step bound from the calibration cutoff onward. -/
theorem crr_variance_error_le {r σ T : ℝ} {n : ℕ} (hσ : 0 < σ) (hT : 0 < T)
    (hn : crrCalibrationCutoff r σ T ≤ n) :
    |σ ^ 2 * T - 4 * σ ^ 2 * T * crrProb r σ T n * (1 - crrProb r σ T n)| ≤
      crrCalibrationScale r σ ^ 2 * (σ ^ 2 * T) ^ 2 / n := by
  let p := crrProb r σ T n
  have h := crr_calibration hσ hT hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr h.steps_pos
  have hp : 0 ≤ (n : ℝ) * p * (1 - p) :=
    mul_nonneg (mul_nonneg hnR.le (by dsimp [p]; linarith only [h.prob_lower]))
      (by dsimp [p]; linarith only [h.prob_upper])
  have hv : (2 * (σ * Real.sqrt (crrStep T n)) * Real.sqrt ((n : ℝ) * p * (1 - p))) ^ 2 =
      4 * σ ^ 2 * T * p * (1 - p) := by
    rw [mul_pow, Real.sq_sqrt hp, mul_pow, mul_pow, crrStep,
      Real.sq_sqrt (div_nonneg hT.le hnR.le)]
    field_simp
    ring
  change |σ ^ 2 * T - 4 * σ ^ 2 * T * p * (1 - p)| ≤ _
  rw [← hv, abs_of_nonneg h.variance_deficit_nonneg]
  exact h.variance_deficit_le

/-- **Variance limit**: `n · σ² · (T/n) · 4 p_n (1 − p_n) → σ² T` as `n → ∞`.

Equivalently, the per-step variance of the log-return matches the BS variance to
leading order. Follows directly from `crrProb_tendsto_half` and limit arithmetic.

The formula simplifies: `n · σ² · (T/n) · 4 p_n (1 − p_n) = 4 σ² T · p_n (1 − p_n)`. -/
theorem crr_variance_limit {σ T r : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ 4 * σ^2 * T * (crrProb r σ T n) * (1 - crrProb r σ T n))
      atTop (𝓝 (σ^2 * T)) := by
  have h_p := crrProb_tendsto_half (r := r) hσ hT
  have h_1_minus_p : Tendsto (fun n : ℕ ↦ 1 - crrProb r σ T n) atTop (𝓝 (1/2)) := by
    have h_const : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have := h_const.sub h_p
    have h_target : (1 - 1/2 : ℝ) = 1/2 := by norm_num
    rwa [h_target] at this
  have h_prod := h_p.mul h_1_minus_p
  -- h_prod : Tendsto (p_n * (1 - p_n)) atTop (𝓝 ((1/2) * (1/2))) = (𝓝 (1/4))
  have h_const_mul : Tendsto
      (fun n : ℕ ↦ 4 * σ^2 * T * (crrProb r σ T n * (1 - crrProb r σ T n)))
      atTop (𝓝 (4 * σ^2 * T * (1/2 * (1/2)))) := h_prod.const_mul _
  have h_target_eq : (4 * σ^2 * T * (1/2 * (1/2)) : ℝ) = σ^2 * T := by ring
  rw [h_target_eq] at h_const_mul
  refine h_const_mul.congr' ?_
  filter_upwards with n
  ring

/-! ### Full pricing convergence (done elsewhere)

The `binomialPrice → bs_call_price` convergence is **proved** in
`Models/Binomial/CRRCharFun.lean` (`binomialPrice_call_tendsto_bs`) via a
characteristic-function/Lévy route plus put-call parity, without a central limit
theorem for rows. The drift limit `n · (2 p_n − 1) · σ √Δt → (r − σ²/2) T` is proved
in `Models/Binomial/DriftLimit.lean` (`crr_drift_limit_n`); the variance limit
`crr_variance_limit` is above. Together they pin the matched BS log-return
moments feeding that convergence. The convergence in law of the whole path of the
log-price, by Donsker's invariance principle, is in `Models/Binomial/CRRInvariance.lean`. -/

end MathFinLib
