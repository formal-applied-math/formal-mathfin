/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFin.Models.BlackScholes.American.AmericanMarketPrice
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary
public import MathFin.Models.BlackScholes.American.Stopping.Regularity.ContinuationSlice
public import MathFin.Models.BlackScholes.American.Stopping.Verification.FirstContact
public import MathFin.Models.BlackScholes.American.Stopping.Canonical.ContactRule
public import MathFin.Models.BlackScholes.American.Stopping.Bermudan.PricePhysicalUnits
public import MathFin.Probability.Brownian.BrownianMartingale
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# The perpetual American put

The perpetual American put is the American put with no expiry. Its value `perpetualPutValue` is
the supremum of the expected discounted payoff over all stopping times, finite or not, a time
`τ = ∞` earning nothing. It equals the supremum over horizons of the finite-horizon value
`americanPutValue` (`perpetualPutValue_eq_iSup`): a bounded rule is a stopping time, and the reward
at `τ ∧ n` tends to the reward at `τ` by dominated convergence, the discount killing it on
`τ = ∞`. In the normalized units of the canonical price (strike `1`, volatility
`√2`, log-spot `x`, rate `k`, dividend yield `h`) that supremum over horizons is
`canonicalPerpetualPrice k h x`; for positive strike, rate, volatility and spot the physical value
is `K` times it (`brownianPerpetualPut_eq_canonical`).

For `0 < k` and `0 ≤ h` this value is the stationary cap `stationaryPutCap m d x`, where `m`
is the positive root of `m² + (h + 1 − k) m − k = 0` and `exp d = m / (1 + m)`: below the
exercise level `d` the value is the intrinsic value `1 − eˣ`, above it the value is
`(1 − e^d) e^{−m (x − d)}`.

* **Upper bound.** The finite-horizon value lies below the cap at every horizon
  (`canonicalPrice_le_stationaryPutCap`), so the supremum does too.
* **Lower bound.** Below `d`, exercising at once earns the cap. Above `d`, exercise at the first
  time `τ` the log-price reaches `d`, capped at the horizon `T`. The process
  `e^{−kt − m X_t}` is a martingale (a Wald exponential of the Brownian motion, since `m` solves
  the quadratic), so optional sampling at `τ ∧ T` gives
  `E[e^{−k (τ ∧ T)}; τ ≤ T] ≥ e^{−m (x − d)} − e^{−kT}`. The reward is at least `1 − e^d` times
  this, and the horizon is then let go to infinity.

Above `d` the value is strictly above the payoff (`putPayoff_lt_canonicalPerpetualPrice`), so
`d` is the exercise boundary: immediate exercise is optimal exactly at or below it.

In physical units (`brownianPerpetualPut`) the value is `K − S` at or below the exercise boundary
`S* = K m / (1 + m)` and `(K − S*) (S / S*)^{−m}` above it, with `k = 2r/σ²`, `h = 2q/σ²`. The
first time the price falls to `S*` attains it, by optional sampling at `τ ∧ n` and dominated
convergence. It satisfies the free-boundary conditions: value matching at `S*` (the closed form
is continuous), smooth pasting `V'(S*) = −1`, and the stationary Black–Scholes equation
`½ σ² S² V'' + (r − q) S V' − r V = 0` above `S*`.

## Main definitions

* `putRewardTop`: the discounted put reward at a possibly infinite time, `0` at `τ = ∞`.
* `perpetualPutValue`: the supremum of the expected `putRewardTop` over all stopping times.
* `canonicalPerpetualPrice k h x`: the supremum over horizons of `canonicalPrice k h x`.
* `brownianPerpetualPut K r q σ S`: `perpetualPutValue` on the usual Brownian space.

## Main results

* `perpetualPutValue_eq_iSup`: for measurable `W`, `0 ≤ K`, `0 < r` and `0 ≤ S`, the value over
  stopping times is the supremum over horizons of `americanPutValue`.
* `tendsto_canonicalPrice_atTop`: the finite-horizon value tends to the perpetual value.
* `firstContactBound_le_canonicalPrice`: above the join, the finite-horizon value is at least
  `(1 − e^d) (e^{−m (x − d)} − e^{−kT})`.
* `canonicalPerpetualPrice_eq`: for `0 < k` and `0 ≤ h`, the perpetual value is the
  stationary cap.
* `putPayoff_lt_canonicalPerpetualPrice`: above the join the value exceeds the payoff.
* `brownianPerpetualPut_eq`, `payoff_lt_brownianPerpetualPut`: the same in physical units, for
  `0 < r`, `0 ≤ q`, `0 < σ`, `0 < K` and `0 < S`.
* `brownianPerpetualPut_attained`: the first time the price falls to `S*` is a stopping time at
  which the expected discounted payoff is the perpetual value, so it is an optimal exercise time.
* `brownianPerpetualPut_hasDerivAt_boundary`: smooth pasting, `V'(S*) = −1`.
* `tendsto_americanPrice_market_brownianPerpetualPut`: in the Black–Scholes market without
  dividends, the American put price at horizon `T` under a pricing measure of horizon `T` tends to
  the perpetual value.
* `brownianPerpetualPut_contDiffAt`, `brownianPerpetualPut_ode`: above `S*` the value is smooth
  and solves `½ σ² S² V'' + (r − q) S V' − r V = 0`.

## References

* [R. C. Merton, *Theory of rational option pricing*][Merton1973]
* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998]
* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

perpetual American put, optimal stopping, infinite horizon, exercise boundary,
Wald exponential martingale, optional sampling, smooth pasting, free boundary, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology

variable {k h : ℝ}

/-! ### The perpetual value -/

/-- The perpetual canonical price: the supremum over horizons of `canonicalPrice k h x`. For
`0 ≤ k` the horizon values lie in `[0, 1]` (`canonicalPrice_bounds`); otherwise they need not be
bounded and the supremum is a junk value. -/
noncomputable def canonicalPerpetualPrice (k h x : ℝ) : ℝ :=
  ⨆ T : ℝ≥0, canonicalPrice k h x T

theorem canonicalPrice_le_canonicalPerpetualPrice (hk : 0 ≤ k) (x : ℝ) (T : ℝ≥0) :
    canonicalPrice k h x T ≤ canonicalPerpetualPrice k h x :=
  le_ciSup (f := fun T : ℝ≥0 ↦ canonicalPrice k h x T)
    ⟨1, by rintro _ ⟨T, rfl⟩; exact (canonicalPrice_bounds hk x T).2⟩ T

/-- **The perpetual value is the limit of the finite-horizon values**, which increase with the
horizon. -/
theorem tendsto_canonicalPrice_atTop (hk : 0 ≤ k) (x : ℝ) :
    Tendsto (fun T : ℝ≥0 ↦ canonicalPrice k h x T) atTop (𝓝 (canonicalPerpetualPrice k h x)) :=
  tendsto_atTop_ciSup (fun _ _ hST ↦ canonicalPrice_monotone_time hk x (NNReal.coe_le_coe.2 hST))
    ⟨1, by rintro _ ⟨T, rfl⟩; exact (canonicalPrice_bounds hk x T).2⟩

/-- **Upper bound.** The perpetual value is at most the stationary cap. -/
theorem canonicalPerpetualPrice_le_stationaryPutCap (hk : 0 < k) (hh : 0 ≤ h)
    (x : ℝ) :
    canonicalPerpetualPrice k h x ≤
      stationaryPutCap (perpetualExponent k h) (perpetualJoin k h) x :=
  ciSup_le fun T ↦ by
    simpa only [Real.toNNReal_coe] using canonicalPrice_le_stationaryPutCap hk hh
      (perpetualExponent_pos hk) (perpetualJoin_neg hk) (exp_perpetualJoin hk)
      (perpetualExponent_quadratic hk.le).ge x T.coe_nonneg

/-! ### The lower bound above the exercise level -/

/-- **Lower bound above the join.** Exercising at the first time the log-price reaches the join
`d`, capped at the horizon `T`, earns at least `(1 − e^d) (e^{−m (x − d)} − e^{−kT})`. The process
`e^{−kt − m X_t}` is `e^{−m x}` times a Wald exponential martingale, so optional sampling at the
capped first contact time gives its expectation there; on contact the reward is `1 − e^d` times
the discount, and without contact the time is `T`. -/
theorem firstContactBound_le_canonicalPrice (hk : 0 < k) {x : ℝ} (hx : perpetualJoin k h < x)
    (T : ℝ≥0) :
    (1 - Real.exp (perpetualJoin k h)) *
        (Real.exp (-perpetualExponent k h * (x - perpetualJoin k h)) - Real.exp (-k * T)) ≤
      canonicalPrice k h x T := by
  set m := perpetualExponent k h
  set d := perpetualJoin k h
  have hm : 0 < m := perpetualExponent_pos hk
  have hq : k + (k - h - 1) * m - m ^ 2 = 0 := perpetualExponent_quadratic hk.le
  have hd1 : 0 < 1 - Real.exp d := by
    have := (Real.exp_lt_exp.2 (perpetualJoin_neg (h := h) hk)).trans_eq Real.exp_zero
    linarith
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  -- the log-price and the contact process, which vanishes at the join and at the horizon
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ x + (k - h - 1) * t + Real.sqrt 2 * brownian t ω
  let Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ max (X t ω - d) 0 * max ((T : ℝ) - t) 0
  have hXc (ω : ℝ≥0 → ℝ) : Continuous fun t ↦ X t ω := by
    have := continuous_brownian ω
    fun_prop
  have hZc (ω : ℝ≥0 → ℝ) : Continuous fun t ↦ Z t ω := by
    have := hXc ω
    fun_prop
  have hZad : Adapted brownianUsualFiltration Z := fun t ↦ by
    have hB := brownianUsual_adapted t
    have hf : Continuous fun b : ℝ ↦
        max (x + (k - h - 1) * t + Real.sqrt 2 * b - d) 0 * max ((T : ℝ) - t) 0 := by fun_prop
    exact hf.measurable.comp hB
  have hZnn (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : 0 ≤ Z t ω := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hZT (ω : ℝ≥0 → ℝ) : Z T ω = 0 := by simp [Z]
  let θ := firstContactRule hZad hZc hZnn T hZT
  -- the Wald exponential and the identity `e^{−kt − m X_t} = e^{−m x} N_t`
  let α := -(m * Real.sqrt 2)
  let N : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ Real.exp (α * brownian t ω - α ^ 2 * (t : ℝ) / 2)
  have hN : Martingale N brownianUsualFiltration μ :=
    brownian_usual_filtered.waldExponential_isMartingale α
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hMN (t : ℝ≥0) (ω : ℝ≥0 → ℝ) :
      Real.exp (-k * t) * Real.exp (-m * X t ω) = Real.exp (-m * x) * N t ω := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [X, α]
    linear_combination (-(t : ℝ)) * hq + (m ^ 2 * (t : ℝ) / 2) * hs2
  -- optional sampling at the bounded time `θ`
  have hNc (ω : ℝ≥0 → ℝ) : Continuous fun t ↦ N t ω := by
    have := continuous_brownian ω
    fun_prop
  have hos := hN.stoppedValue_ae_eq_condExp_of_le_const'
    (fun ω a ↦ (hNc ω).continuousAt.continuousWithinAt) θ.stopping
    (n := T) (fun ω ↦ WithTop.coe_le_coe.2 (θ.le_horizon ω))
  have hstop : stoppedValue N (fun ω ↦ (θ.time ω : WithTop ℝ≥0)) = fun ω ↦ N (θ.time ω) ω := by
    funext ω
    change N (WithTop.untopA _) ω = _
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rw [hstop] at hos
  have hNint : Integrable (fun ω ↦ N (θ.time ω) ω) μ := integrable_condExp.congr hos.symm
  have h0 : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  have hN0 : ∫ ω, N 0 ω ∂μ = 1 := by
    rw [integral_congr_ae (h0.mono fun ω hω ↦ show N 0 ω = 1 by simp [N, hω])]
    simp
  have hNθ : ∫ ω, N (θ.time ω) ω ∂μ = 1 := by
    rw [integral_congr_ae hos, integral_condExp, ← hN0]
    simpa only [setIntegral_univ] using
      (hN.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm
  -- the pointwise bound on the reward, on the almost sure event `brownian 0 = 0`
  have hpt : ∀ᵐ ω ∂μ, (1 - Real.exp d) *
      (Real.exp (m * d) * Real.exp (-m * x) * N (θ.time ω) ω - Real.exp (-k * T)) ≤
        putReward brownian 1 k h (Real.sqrt 2) (Real.exp x) θ.time ω := by
    filter_upwards [h0] with ω hω
    set t := θ.time ω with ht_def
    obtain ⟨htT, hZ0⟩ := firstContactTime_mem hZc hZT ω
    change t ≤ T at htT
    change Z t ω = 0 at hZ0
    have hX0 : X 0 ω = x := by simp [X, hω]
    -- the log-price is still above the join at the contact time
    have hXge : d ≤ X t ω := by
      by_contra! hlt
      obtain ⟨s, hs, hsd⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t) (hXc ω).continuousOn
        ⟨hlt.le, hX0 ▸ hx.le⟩
      have hst : s < t := lt_of_le_of_ne hs.2 fun he ↦ by rw [he] at hsd; linarith
      have := firstContactTime_pos_before hZc hZnn hZT ω hst
      simp [Z, hsd] at this
    have hgbm : MathFin.gbmValue (Real.exp x) (k - h) (Real.sqrt 2) t (brownian t ω) =
        Real.exp (X t ω) := by
      simp only [MathFin.gbmValue, X, hs2, ← Real.exp_add]
      congr 1
      ring
    have hR : putReward brownian 1 k h (Real.sqrt 2) (Real.exp x) θ.time ω =
        Real.exp (-k * t) * max (1 - Real.exp (X t ω)) 0 := by
      simp only [putReward, ← ht_def, hgbm]
    have hEN : Real.exp (m * d) * Real.exp (-m * x) * N t ω =
        Real.exp (-k * t) * Real.exp (-m * (X t ω - d)) := by
      rw [mul_assoc, ← hMN, ← mul_assoc, mul_comm (Real.exp (m * d)), mul_assoc,
        ← Real.exp_add]
      congr 2
      ring
    rw [hR, hEN]
    have hle1 : Real.exp (-m * (X t ω - d)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have hek : 0 < Real.exp (-k * t) := Real.exp_pos _
    rcases mul_eq_zero.1 hZ0 with hc | hc
    · -- contact: the log-price is at most the join
      have hXd : X t ω ≤ d := by
        have := le_max_left (X t ω - d) 0; rw [hc] at this; linarith
      have hint : 1 - Real.exp d ≤ max (1 - Real.exp (X t ω)) 0 :=
        (by linarith [Real.exp_le_exp.2 hXd] : 1 - Real.exp d ≤ 1 - Real.exp (X t ω)).trans
          (le_max_left _ _)
      calc (1 - Real.exp d) * (Real.exp (-k * t) * Real.exp (-m * (X t ω - d)) -
              Real.exp (-k * T))
          ≤ (1 - Real.exp d) * Real.exp (-k * t) := by
            refine mul_le_mul_of_nonneg_left ?_ hd1.le
            nlinarith [Real.exp_pos (-k * (T : ℝ))]
        _ ≤ Real.exp (-k * t) * max (1 - Real.exp (X t ω)) 0 := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hint hek.le
    · -- no contact: the time is the horizon
      have htT' : t = T := by
        have := le_max_left ((T : ℝ) - t) 0; rw [hc] at this
        exact le_antisymm htT (by exact_mod_cast (by linarith : (T : ℝ) ≤ t))
      rw [htT']
      calc (1 - Real.exp d) * (Real.exp (-k * T) * Real.exp (-m * (X T ω - d)) -
              Real.exp (-k * T))
          ≤ 0 := by
            refine mul_nonpos_of_nonneg_of_nonpos hd1.le ?_
            rw [htT'] at hle1
            nlinarith [Real.exp_pos (-k * (T : ℝ))]
        _ ≤ Real.exp (-k * T) * max (1 - Real.exp (X T ω)) 0 :=
            mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  -- integrate
  have hrhs : ∫ ω, (1 - Real.exp d) *
      (Real.exp (m * d) * Real.exp (-m * x) * N (θ.time ω) ω - Real.exp (-k * T)) ∂μ =
        (1 - Real.exp d) * (Real.exp (-m * (x - d)) - Real.exp (-k * T)) := by
    rw [integral_const_mul, integral_sub (hNint.const_mul _) (integrable_const _),
      integral_const_mul, hNθ, integral_const]
    simp only [probReal_univ, one_smul, mul_one]
    rw [← Real.exp_add]
    congr 3
    ring
  calc (1 - Real.exp d) * (Real.exp (-m * (x - d)) - Real.exp (-k * T))
      = _ := hrhs.symm
    _ ≤ ∫ ω, putReward brownian 1 k h (Real.sqrt 2) (Real.exp x) θ.time ω ∂μ :=
        integral_mono_ae (((hNint.const_mul _).sub (integrable_const _)).const_mul _)
          (canonicalReward_integrable brownian_completed_measurable μ hk.le x θ.measurable_time)
          hpt
    _ ≤ canonicalPrice k h x T := expectedReward_le_canonicalPrice hk.le x T θ

/-! ### The closed form -/

/-- **The perpetual American put in normalized units.** For `0 < k` and `0 ≤ h`, the
supremum over horizons of the canonical American put value is the stationary cap: the intrinsic
value `1 − eˣ` at or below the exercise level `d = log (m / (1 + m))`, and
`(1 − e^d) e^{−m (x − d)}` above it, with `m` the positive root of
`m² + (h + 1 − k) m − k = 0`. -/
theorem canonicalPerpetualPrice_eq (hk : 0 < k) (hh : 0 ≤ h) (x : ℝ) :
    canonicalPerpetualPrice k h x =
      stationaryPutCap (perpetualExponent k h) (perpetualJoin k h) x := by
  refine le_antisymm (canonicalPerpetualPrice_le_stationaryPutCap hk hh x) ?_
  by_cases hx : x ≤ perpetualJoin k h
  · -- below the exercise level the cap is the payoff, earned by stopping at once
    simp only [stationaryPutCap, hx, ↓reduceIte]
    exact (le_max_left _ _).trans <| (canonicalPrice_bounds hk.le x _).1.trans
      (canonicalPrice_le_canonicalPerpetualPrice hk.le x 0)
  · -- above it, let the horizon go to infinity in `firstContactBound_le_canonicalPrice`
    simp only [stationaryPutCap, hx, ↓reduceIte, stationaryPutTail]
    replace hx := not_le.1 hx
    have hlim : Tendsto (fun T : ℝ≥0 ↦ (1 - Real.exp (perpetualJoin k h)) *
        (Real.exp (-perpetualExponent k h * (x - perpetualJoin k h)) - Real.exp (-k * T)))
        atTop (𝓝 ((1 - Real.exp (perpetualJoin k h)) *
          (Real.exp (-perpetualExponent k h * (x - perpetualJoin k h)) - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      exact Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.2 hk)
          (NNReal.tendsto_coe_atTop.2 tendsto_id))
    rw [sub_zero] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun T ↦
      (firstContactBound_le_canonicalPrice hk hx T).trans
        (canonicalPrice_le_canonicalPerpetualPrice hk.le x T))

/-- **Above the exercise level the perpetual value exceeds the payoff**, so waiting is strictly
better there: the join `d` is the exercise boundary. -/
theorem putPayoff_lt_canonicalPerpetualPrice (hk : 0 < k) (hh : 0 ≤ h) {x : ℝ}
    (hx : perpetualJoin k h < x) : putPayoff x < canonicalPerpetualPrice k h x := by
  simp only [canonicalPerpetualPrice_eq hk hh, stationaryPutCap, not_le.2 hx, ↓reduceIte]
  refine max_lt (stationaryPutTail_gt_intrinsic (perpetualExponent_pos hk) (exp_perpetualJoin hk)
    hx.ne') ?_
  exact mul_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (perpetualJoin_neg hk))) (Real.exp_pos _)

/-! ### The value over stopping times with no horizon -/

section StoppingTimes

variable {Ω : Type*}

/-- The discounted put reward at a time `τ ω` that may be infinite: `putReward` at `τ ω` when it
is finite, and `0` when `τ ω = ⊤`, the put never being exercised. -/
noncomputable def putRewardTop (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) : ℝ :=
  if τ ω = ⊤ then 0 else putReward W K r q σ S (fun _ ↦ (τ ω).untopA) ω

theorem putRewardTop_nonneg (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    0 ≤ putRewardTop W K r q σ S τ ω := by
  unfold putRewardTop
  split_ifs
  exacts [le_rfl, putReward_nonneg ..]

theorem putRewardTop_le_strike (W : ℝ≥0 → Ω → ℝ) {K r q σ S : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hS : 0 ≤ S) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : putRewardTop W K r q σ S τ ω ≤ K := by
  unfold putRewardTop
  split_ifs
  exacts [hK, putReward_le_strike W hK hr hS _ ω]

/-- At a finite time the reward is `putReward`. -/
theorem putRewardTop_coe (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) (θ : Ω → ℝ≥0) :
    putRewardTop W K r q σ S (fun ω ↦ θ ω) = putReward W K r q σ S θ := by
  ext ω
  simp only [putRewardTop, WithTop.coe_ne_top, ↓reduceIte,
    WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rfl

variable [MeasurableSpace Ω]

/-- **The perpetual American put value**: the supremum of the expected discounted reward
`putRewardTop` over all stopping times of `𝓕`, finite or not, with no horizon. For measurable `W`,
`0 ≤ K`, `0 ≤ r` and `0 ≤ S` the rewards lie in `[0, K]`; otherwise the supremum is a junk value.
-/
noncomputable def perpetualPutValue (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → ℝ) (K r q σ S : ℝ) : ℝ :=
  ⨆ τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ}, ∫ ω, putRewardTop W K r q σ S τ ω ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {W : ℝ≥0 → Ω → ℝ} {K r q σ S : ℝ}

theorem integral_putRewardTop_le_strike (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S)
    (τ : Ω → WithTop ℝ≥0) : ∫ ω, putRewardTop W K r q σ S τ ω ∂P ≤ K := by
  simpa using integral_mono_of_nonneg (ae_of_all _ (putRewardTop_nonneg W K r q σ S τ))
    (integrable_const (μ := P) K) (ae_of_all _ (putRewardTop_le_strike W hK hr hS τ))

/-- **The perpetual put value is the supremum over horizons.** With no horizon, the supremum over
all stopping times (a time `τ ω = ⊤` earning nothing) equals the supremum over horizons `T` of the
finite-horizon value: a bounded rule is a stopping time, and the reward at `min τ n` tends to the
reward at `τ`, by dominated convergence, since the discount `e^{−rn}` kills the reward on
`τ = ⊤`. -/
theorem perpetualPutValue_eq_iSup (hW : Measurable W.uncurry) (hK : 0 ≤ K) (hr : 0 < r)
    (hS : 0 ≤ S) :
    perpetualPutValue P 𝓕 W K r q σ S = ⨆ T : ℝ≥0, americanPutValue P 𝓕 W K r q σ S T := by
  have hbT : BddAbove (range fun T : ℝ≥0 ↦ americanPutValue P 𝓕 W K r q σ S T) :=
    ⟨K, by rintro _ ⟨T, rfl⟩; exact value_le_strike hW hK hr.le hS⟩
  have : Nonempty {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ} :=
    ⟨⟨fun _ ↦ (0 : ℝ≥0), isStoppingTime_const 𝓕 0⟩⟩
  refine le_antisymm (ciSup_le fun ⟨τ, hτ⟩ ↦ ?_) (ciSup_le fun T ↦ ?_)
  · -- truncate at `n` and let `n → ∞`
    let θ (n : ℝ≥0) : StoppingRule 𝓕 n :=
      .ofWithTop (fun ω ↦ min (τ ω) n) (hτ.min_const n) fun _ ↦ min_le_right _ _
    have htime {n t : ℝ≥0} {ω : Ω} (h : min (τ ω) n = t) : (θ n).time ω = t :=
      WithTop.coe_injective ((StoppingRule.ofWithTop_coe_time _ _ _ ω).trans h)
    have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, putReward W K r q σ S (θ n).time ω ∂P) atTop
        (𝓝 (∫ ω, putRewardTop W K r q σ S τ ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
        (fun n ↦ (putReward_measurable hW K r q σ S
          (θ _).measurable_time).aestronglyMeasurable)
        (integrable_const K) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (putReward_nonneg ..)]
        exact putReward_le_strike W hK hr.le hS _ ω
      · by_cases hω : τ ω = ⊤
        · simp only [putRewardTop, hω, ↓reduceIte, putReward,
            htime (by rw [hω, min_eq_right le_top])]
          have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-r * n) * K) atTop (𝓝 0) := by
            simpa using (Real.tendsto_exp_atBot.comp
              (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hr))).mul_const K
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun n ↦ mul_nonneg (Real.exp_pos _).le (le_max_right _ _)) (fun n ↦ ?_)
          have hg : 0 ≤ MathFin.gbmValue S (r - q) σ (n : ℝ≥0) (W n ω) :=
            mul_nonneg hS (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (max_le (by push_cast at hg ⊢; linarith) hK)
            (Real.exp_pos _).le
        · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
          obtain ⟨N, hN⟩ := exists_nat_ge t
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
          have hθ : (θ n).time ω = t := htime <| by
            rw [← ht]; exact min_eq_left (WithTop.coe_le_coe.2 (hN.trans (Nat.cast_le.2 hn)))
          simp only [putRewardTop, putReward, ← ht, WithTop.coe_ne_top, ↓reduceIte, hθ,
            WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    exact le_of_tendsto' hlim fun n ↦ (expectedReward_le_value hW hK hr.le hS _).trans
      (le_ciSup hbT _)
  · refine stoppingValue_le univ_nonempty fun θ _ ↦ ?_
    have hb : BddAbove (range fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ} ↦
        ∫ ω, putRewardTop W K r q σ S τ ω ∂P) :=
      ⟨K, by rintro _ ⟨τ, rfl⟩; exact integral_putRewardTop_le_strike hK hr.le hS τ.1⟩
    have := le_ciSup hb ⟨fun ω ↦ θ.time ω, θ.stopping⟩
    rwa [putRewardTop_coe] at this

end StoppingTimes

/-! ### Physical units -/

/-- The perpetual American put on the usual Brownian space: `perpetualPutValue` of `brownian` on
`brownianUsualFiltration` under the completed Gaussian limit measure, the supremum over all its
stopping times, finite or not. For `0 ≤ K`, `0 ≤ r` and `0 ≤ S` the rewards lie in `[0, K]`;
otherwise the supremum is a junk value. -/
noncomputable def brownianPerpetualPut (K r q σ S : ℝ) : ℝ :=
  @perpetualPutValue (ℝ≥0 → ℝ) (completedMeasurableSpace gaussianLimit)
    (completedMeasure gaussianLimit) brownianUsualFiltration brownian K r q σ S

/-- On the usual Brownian space the perpetual put value is the supremum over horizons of the
finite-horizon value `brownianUsualAmericanPut`. -/
theorem brownianPerpetualPut_eq_iSup {K r q σ S : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hS : 0 ≤ S) :
    brownianPerpetualPut K r q σ S = ⨆ T : ℝ≥0, brownianUsualAmericanPut K r q σ S T :=
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  perpetualPutValue_eq_iSup brownian_completed_measurable hK hr hS

/-- Rescaling the horizon by a positive factor does not change the supremum over horizons. -/
theorem iSup_canonicalPrice_scale (hk : 0 ≤ k) (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ⨆ T : ℝ≥0, canonicalPrice k h x ((c * (T : ℝ)).toNNReal) =
      canonicalPerpetualPrice k h x := by
  have hb : BddAbove (range fun T : ℝ≥0 ↦ canonicalPrice k h x ((c * (T : ℝ)).toNNReal)) :=
    ⟨1, by rintro _ ⟨T, rfl⟩; exact (canonicalPrice_bounds hk x _).2⟩
  refine le_antisymm (ciSup_le fun T ↦ ?_) (ciSup_le fun T ↦ ?_)
  · rw [Real.toNNReal_of_nonneg (by positivity : 0 ≤ c * (T : ℝ))]
    exact canonicalPrice_le_canonicalPerpetualPrice (h := h) hk x
      (NNReal.mk (c * (T : ℝ)) (by positivity))
  · refine le_ciSup_of_le hb ⟨T / c, by positivity⟩ ?_
    have hEq : canonicalPrice k h x T
        = canonicalPrice k h x ((c * (↑(⟨T / c, by positivity⟩ : ℝ≥0) : ℝ)).toNNReal) := by
      refine congrArg (canonicalPrice k h x) (NNReal.coe_injective ?_)
      rw [Real.coe_toNNReal _
        (by positivity : (0 : ℝ) ≤ c * (↑(⟨T / c, by positivity⟩ : ℝ≥0) : ℝ))]
      field_simp
    rw [hEq]
    exact le_rfl

/-- The perpetual put in physical units is `K` times the perpetual canonical price at log-moneyness
`log (S / K)`, with rates `2r/σ²` and `2q/σ²`: the horizons rescale by `σ²/2`. -/
theorem brownianPerpetualPut_eq_canonical {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hσ : 0 < σ) (hS : 0 < S) :
    brownianPerpetualPut K r q σ S =
      K * canonicalPerpetualPrice (normalizedRate r σ) (normalizedRate q σ) (Real.log (S / K)) := by
  rw [brownianPerpetualPut_eq_iSup hK.le hr hS.le]
  simp_rw [brownianUsualAmericanPut_normalization hK hr.le hσ hS]
  rw [← Real.mul_iSup_of_nonneg hK.le,
    iSup_canonicalPrice_scale (by unfold normalizedRate; positivity) _ (by positivity)]

/-- **The perpetual American put.** For `0 < r`, `0 ≤ q` and `0 < σ`, put `k = 2r/σ²`,
`h = 2q/σ²`, let `m` be the positive root of `m² + (h + 1 − k) m − k = 0` and
`S* = K m / (1 + m)`. The perpetual American put value, the supremum over all stopping times of
the expected discounted payoff, is `K − S` for `S ≤ S*` and `(K − S*) (S / S*)^{−m}` for
`S > S*`. -/
theorem brownianPerpetualPut_eq {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hσ : 0 < σ) (hS : 0 < S) :
    let m := perpetualExponent (normalizedRate r σ) (normalizedRate q σ)
    let Sstar := K * (m / (1 + m))
    brownianPerpetualPut K r q σ S =
      if S ≤ Sstar then K - S else (K - Sstar) * (S / Sstar) ^ (-m) := by
  intro m Sstar
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  set d := perpetualJoin (normalizedRate r σ) (normalizedRate q σ)
  have hSstar : Sstar = K * Real.exp d := by rw [exp_perpetualJoin hk]
  have hSs : 0 < Sstar := by rw [hSstar]; positivity
  rw [brownianPerpetualPut_eq_canonical hK hr hσ hS, canonicalPerpetualPrice_eq hk hh]
  change K * stationaryPutCap m d (Real.log (S / K)) = _
  have hiff : Real.log (S / K) ≤ d ↔ S ≤ Sstar := by
    rw [hSstar, Real.log_le_iff_le_exp (div_pos hS hK), div_le_iff₀ hK, mul_comm]
  unfold stationaryPutCap stationaryPutTail
  by_cases hle : S ≤ Sstar
  · simp only [hiff.2 hle, hle, ↓reduceIte, Real.exp_log (div_pos hS hK)]
    field_simp
  · simp only [mt hiff.1 hle, hle, ↓reduceIte]
    have hlog : Real.log (S / Sstar) = Real.log (S / K) - d := by
      rw [hSstar, ← div_div, Real.log_div (div_pos hS hK).ne' (Real.exp_pos d).ne', Real.log_exp]
    rw [Real.rpow_def_of_pos (div_pos hS hSs), hlog, hSstar]
    ring_nf

/-- **`S*` is the exercise boundary.** Above `S* = K m / (1 + m)` the perpetual put value is
strictly above the payoff `(K − S)⁺`; at or below it the two are equal (`brownianPerpetualPut_eq`).
-/
theorem payoff_lt_brownianPerpetualPut {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hσ : 0 < σ)
    (hSstar : K * (perpetualExponent (normalizedRate r σ) (normalizedRate q σ) /
      (1 + perpetualExponent (normalizedRate r σ) (normalizedRate q σ))) < S) :
    max (K - S) 0 < brownianPerpetualPut K r q σ S := by
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hS : 0 < S := lt_trans
    (by have := perpetualExponent_pos (h := normalizedRate q σ) hk; positivity) hSstar
  have hx : perpetualJoin (normalizedRate r σ) (normalizedRate q σ) < Real.log (S / K) := by
    rwa [Real.lt_log_iff_exp_lt (div_pos hS hK), exp_perpetualJoin hk, lt_div_iff₀ hK, mul_comm]
  have h := putPayoff_lt_canonicalPerpetualPrice hk (by unfold normalizedRate; positivity) hx
  rw [brownianPerpetualPut_eq_canonical hK hr hσ hS]
  calc max (K - S) 0 = K * putPayoff (Real.log (S / K)) := by
        rw [putPayoff, Real.exp_log (div_pos hS hK), mul_max_of_nonneg _ _ hK.le, mul_zero,
          mul_sub, mul_one, mul_div_cancel₀ _ hK.ne']
    _ < _ := mul_lt_mul_of_pos_left h hK

/-- **The first time the price falls to `S*` is an optimal exercise time.** On the usual Brownian
space, with `S* = K m / (1 + m)`, the first time `τ` the stock price reaches `(0, S*]` (`⊤` if it
never does) is a stopping time, and its expected discounted payoff is the perpetual put value: the
supremum over stopping times is attained at `τ`. At or below `S*`, `τ = 0`. Above it the path is
at `S*` at the finite time `τ`, so the reward is `(K − S*) e^{−rτ}`; optional sampling of the Wald
exponential at `τ ∧ n` gives `E[e^{−r (τ ∧ n)} (S_{τ ∧ n} / S*)^{−m}] = (S / S*)^{−m}`, and letting
`n → ∞` by dominated convergence, the discount kills the paths that never reach `S*`. -/
theorem brownianPerpetualPut_attained {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hσ : 0 < σ) (hS : 0 < S) :
    let m := perpetualExponent (normalizedRate r σ) (normalizedRate q σ)
    let τ := hittingAfter (fun (t : ℝ≥0) ω ↦ MathFin.gbmValue S (r - q) σ t (brownian t ω))
      (Iic (K * (m / (1 + m)))) 0
    IsStoppingTime brownianUsualFiltration τ ∧
      ∫ ω, putRewardTop brownian K r q σ S τ ω ∂completedMeasure gaussianLimit =
        brownianPerpetualPut K r q σ S := by
  intro m τ
  let μ := completedMeasure gaussianLimit
  let : MeasurableSpace (ℝ≥0 → ℝ) := completedMeasurableSpace gaussianLimit
  have hV := brownianPerpetualPut_eq hK hr hq hσ hS
  dsimp only at hV
  set Sstar := K * (m / (1 + m)) with hSstar_def
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hm : 0 < m := perpetualExponent_pos hk
  have hSs : 0 < Sstar := by positivity
  have hSK : Sstar < K :=
    mul_lt_of_lt_one_right hK ((div_lt_one (by positivity)).2 (by linarith))
  let P : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ MathFin.gbmValue S (r - q) σ t (brownian t ω)
  have hPc (ω : ℝ≥0 → ℝ) : Continuous fun t ↦ P t ω := by
    have := continuous_brownian ω
    simp only [P, MathFin.gbmValue]
    fun_prop
  have hPad : Adapted brownianUsualFiltration P := fun t ↦ by
    have hB := brownianUsual_adapted t
    have hf : Continuous fun b : ℝ ↦ MathFin.gbmValue S (r - q) σ t b := by
      unfold MathFin.gbmValue; fun_prop
    exact hf.measurable.comp hB
  have hτ : IsStoppingTime brownianUsualFiltration τ :=
    isStoppingTime_hittingAfter_of_isClosed hPad hPc isClosed_Iic
  refine ⟨hτ, ?_⟩
  have h0 : ∀ᵐ ω ∂μ, brownian 0 ω = 0 := isBrownianReal_brownian.eval_zero_ae_eq_zero
  have hP0 (ω : ℝ≥0 → ℝ) (hω : brownian 0 ω = 0) : P 0 ω = S := by
    simp [P, MathFin.gbmValue, hω]
  rw [hV]
  by_cases hle : S ≤ Sstar
  · -- the spot is in the exercise region: `τ = 0` and the reward is the payoff
    have hrew : ∀ᵐ ω ∂μ, putRewardTop brownian K r q σ S τ ω = K - S := by
      filter_upwards [h0] with ω hω
      have hτ0 : τ ω = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
        le_antisymm ((hittingAfter_le_iff_of_isClosed isClosed_Iic (hPc ω) 0 0).2
          ⟨0, ⟨le_rfl, le_rfl⟩, by simpa [hP0 ω hω] using hle⟩) (le_hittingAfter ω)
      simp only [putRewardTop, hτ0, WithTop.coe_ne_top, ↓reduceIte,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, putReward]
      rw [show MathFin.gbmValue S (r - q) σ ((0 : ℝ≥0) : ℝ) (brownian 0 ω) = S by
        simp [MathFin.gbmValue, hω]]
      simp [max_eq_left (by linarith : (0 : ℝ) ≤ K - S)]
    rw [integral_congr_ae hrew, integral_const]
    simp [hle]
  · -- above the boundary: optional sampling of the Wald exponential at `τ ∧ n`, then `n → ∞`
    replace hle := not_le.1 hle
    simp only [not_le.2 hle, ↓reduceIte]
    have hσ0 : σ ≠ 0 := hσ.ne'
    set A := Real.exp (-m * (Real.log S - Real.log Sstar)) with hA
    let α := -(m * σ)
    let N : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ Real.exp (α * brownian t ω - α ^ 2 * (t : ℝ) / 2)
    have hN : Martingale N brownianUsualFiltration μ :=
      brownian_usual_filtered.waldExponential_isMartingale α
    have hNc (ω : ℝ≥0 → ℝ) : Continuous fun t ↦ N t ω := by
      have := continuous_brownian ω
      fun_prop
    have hlogP (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : Real.log (P t ω) =
        Real.log S + (r - q - σ ^ 2 / 2) * t + σ * brownian t ω := by
      simp only [P, MathFin.gbmValue]
      rw [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hquad : normalizedRate r σ + (normalizedRate r σ - normalizedRate q σ - 1) * m - m ^ 2 =
        0 := perpetualExponent_quadratic hk.le
    simp only [normalizedRate] at hquad
    -- `e^{−rt} (P_t / S*)^{−m} = (S / S*)^{−m} N_t`
    have hMN (t : ℝ≥0) (ω : ℝ≥0 → ℝ) :
        Real.exp (-r * t) * Real.exp (-m * (Real.log (P t ω) - Real.log Sstar)) = A * N t ω := by
      rw [hA, ← Real.exp_add, ← Real.exp_add, hlogP]
      congr 1
      simp only [α]
      linear_combination (norm := (field_simp; ring)) (-(t : ℝ) * σ ^ 2 / 2) * hquad
    -- optional sampling at the bounded times `τ ∧ n`
    let s (n : ℝ≥0) (ω : ℝ≥0 → ℝ) : ℝ≥0 := (min (τ ω) n).untopA
    have hs (n : ℝ≥0) (ω : ℝ≥0 → ℝ) : ((s n ω : ℝ≥0) : WithTop ℝ≥0) = min (τ ω) n := by
      simp only [s]
      rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)),
        WithTop.coe_untop]
    have hN0 : ∫ ω, N 0 ω ∂μ = 1 := by
      rw [integral_congr_ae (h0.mono fun ω hω ↦ show N 0 ω = 1 by simp [N, hω])]
      simp
    have hNs (n : ℝ≥0) : Integrable (fun ω ↦ N (s n ω) ω) μ ∧ ∫ ω, N (s n ω) ω ∂μ = 1 := by
      have hos := hN.stoppedValue_ae_eq_condExp_of_le_const'
        (fun ω a ↦ (hNc ω).continuousAt.continuousWithinAt) (hτ.min_const n) (n := n)
        (fun ω ↦ min_le_right _ _)
      change (fun ω ↦ N (s n ω) ω) =ᵐ[μ] _ at hos
      refine ⟨integrable_condExp.congr hos.symm, ?_⟩
      rw [integral_congr_ae hos, integral_condExp, ← hN0]
      simpa only [setIntegral_univ] using
        (hN.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ).symm
    -- the path at and before the hitting time
    have hat (ω : ℝ≥0 → ℝ) (hω : brownian 0 ω = 0) {t : ℝ≥0} (ht : τ ω = t) : P t ω = Sstar := by
      refine le_antisymm (hittingAfter_mem_of_isClosed isClosed_Iic (hPc ω) ht) ?_
      by_contra! hlt
      obtain ⟨u, hu, hPu⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t)
        (hPc ω).continuousOn ⟨hlt.le, (hP0 ω hω).symm ▸ hle.le⟩
      have hut : u < t := lt_of_le_of_ne hu.2 (by rintro rfl; exact hlt.ne hPu)
      have hτu : τ ω ≤ u :=
        hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ u) (show P u ω ∈ Iic Sstar from hPu.le)
      rw [ht] at hτu
      exact (not_le.2 hut) (WithTop.coe_le_coe.1 hτu)
    have hge (ω : ℝ≥0 → ℝ) (hω : brownian 0 ω = 0) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
        Sstar ≤ P t ω := by
      rcases ht.lt_or_eq with hlt | heq
      · exact (not_le.1 (notMem_of_lt_hittingAfter hlt (zero_le : (0 : ℝ≥0) ≤ t))).le
      · exact (hat ω hω heq.symm).ge
    -- `G n = (S / S*)^{−m} N_{τ ∧ n}` lies in `[0, 1]` and tends to `e^{−rτ}; τ < ∞`
    let Ginf : (ℝ≥0 → ℝ) → ℝ := fun ω ↦ if τ ω = ⊤ then 0 else Real.exp (-r * (τ ω).untopA)
    have hGle (n : ℝ≥0) (ω : ℝ≥0 → ℝ) (hω : brownian 0 ω = 0) :
        Real.exp (-r * s n ω) * Real.exp (-m * (Real.log (P (s n ω) ω) - Real.log Sstar)) ≤
          Real.exp (-r * s n ω) := by
      refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      have := Real.log_le_log hSs (hge ω hω (s n ω) ((hs n ω).trans_le (min_le_left _ _)))
      nlinarith
    have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, A * N (s n ω) ω ∂μ) atTop (𝓝 (∫ ω, Ginf ω ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ ((hNs n).1.const_mul A).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ h0.mono fun ω hω ↦ ?_) (h0.mono fun ω hω ↦ ?_)
      · rw [← hMN, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
        exact (hGle n ω hω).trans (Real.exp_le_one_iff.2
          (by nlinarith [(s n ω).coe_nonneg]))
      · refine Tendsto.congr (fun n ↦ hMN (s n ω) ω) ?_
        by_cases hτω : τ ω = ⊤
        · have hsn (n : ℕ) : s n ω = n :=
            WithTop.coe_injective (by rw [hs, hτω, min_eq_right le_top])
          simp only [Ginf, hτω, ↓reduceIte]
          have h0' : Tendsto (fun n : ℕ ↦ Real.exp (-r * n)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hr))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0'
            (fun n ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun n ↦ ?_)
          refine (hGle n ω hω).trans_eq ?_
          rw [hsn, NNReal.coe_natCast]
        · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτω
          obtain ⟨N₀, hN₀⟩ := exists_nat_ge t
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩)
          have hsn : s n ω = t := WithTop.coe_injective <| by
            rw [hs, ← ht]
            exact min_eq_left (WithTop.coe_le_coe.2 (hN₀.trans (Nat.cast_le.2 hn)))
          simp only [Ginf, ↓reduceIte, hsn, hat ω hω ht.symm, sub_self, mul_zero,
            Real.exp_zero, mul_one, ← ht, WithTop.coe_ne_top,
            WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hGinf : ∫ ω, Ginf ω ∂μ = A := by
      have hconst (n : ℕ) : ∫ ω, A * N (s n ω) ω ∂μ = A := by
        rw [integral_const_mul, (hNs n).2, mul_one]
      simp only [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    -- the reward at `τ` is `(K − S*) e^{−rτ}` on `τ < ∞`
    have hrew : ∀ᵐ ω ∂μ, putRewardTop brownian K r q σ S τ ω = (K - Sstar) * Ginf ω := by
      filter_upwards [h0] with ω hω
      by_cases hτω : τ ω = ⊤
      · simp [putRewardTop, Ginf, hτω]
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτω
        have hPt := hat ω hω ht.symm
        simp only [P] at hPt
        simp only [putRewardTop, Ginf, putReward, ← ht, WithTop.coe_ne_top, ↓reduceIte,
          WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, hPt,
          max_eq_left (sub_pos.2 hSK).le]
        ring
    rw [integral_congr_ae hrew, integral_const_mul, hGinf, hA,
      Real.rpow_def_of_pos (div_pos hS hSs), Real.log_div hS.ne' hSs.ne']
    congr 2
    ring

/-! ### Smooth pasting and the stationary equation -/

/-- **Smooth pasting.** The perpetual put value is differentiable at the exercise boundary `S*`,
with derivative `−1`, the slope of the payoff `K − S`. -/
theorem brownianPerpetualPut_hasDerivAt_boundary {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) :
    let m := perpetualExponent (normalizedRate r σ) (normalizedRate q σ)
    HasDerivAt (brownianPerpetualPut K r q σ) (-1) (K * (m / (1 + m))) := by
  intro m
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  set d := perpetualJoin (normalizedRate r σ) (normalizedRate q σ)
  rw [← exp_perpetualJoin hk]
  have hpos : 0 < K * Real.exp d := by positivity
  have heq : brownianPerpetualPut K r q σ =ᶠ[𝓝 (K * Real.exp d)]
      fun S ↦ K * stationaryPutCap m d (Real.log (S / K)) :=
    eventually_of_mem (Ioi_mem_nhds hpos) fun S hS ↦ by
      rw [brownianPerpetualPut_eq_canonical hK hr hσ hS, canonicalPerpetualPrice_eq hk hh]
  have hc : HasDerivAt (stationaryPutCap m d) (-Real.exp d) d :=
    stationaryPutCap_hasDerivAt_join (exp_perpetualJoin hk) (perpetualExponent_pos hk)
  have hL : d = Real.log (K * Real.exp d / K) := by
    rw [mul_div_cancel_left₀ _ hK.ne', Real.log_exp]
  refine HasDerivAt.congr_of_eventuallyEq (((HasDerivAt.comp_of_eq (K * Real.exp d) hc
    (((hasDerivAt_id' _).div_const K).log (div_pos hpos hK).ne') hL).const_mul K).congr_deriv ?_)
    heq
  field_simp

/-- Above the exercise boundary the perpetual put value agrees near `S` with the exponential
branch `K (1 − e^d) e^{−m (log (y/K) − d)}`. -/
theorem brownianPerpetualPut_eventuallyEq_tail {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ)
    (hS : K * (perpetualExponent (normalizedRate r σ) (normalizedRate q σ) /
      (1 + perpetualExponent (normalizedRate r σ) (normalizedRate q σ))) < S) :
    brownianPerpetualPut K r q σ =ᶠ[𝓝 S] fun y ↦
      K * stationaryPutTail (perpetualExponent (normalizedRate r σ) (normalizedRate q σ))
        (perpetualJoin (normalizedRate r σ) (normalizedRate q σ)) (Real.log (y / K)) := by
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  rw [← exp_perpetualJoin hk] at hS
  refine eventually_of_mem (Ioi_mem_nhds hS) fun y hy ↦ ?_
  have hy0 : 0 < y := lt_trans (by positivity) (mem_Ioi.1 hy)
  have hlog : perpetualJoin (normalizedRate r σ) (normalizedRate q σ) < Real.log (y / K) := by
    rw [Real.lt_log_iff_exp_lt (div_pos hy0 hK), lt_div_iff₀ hK, mul_comm]
    exact mem_Ioi.1 hy
  rw [brownianPerpetualPut_eq_canonical hK hr hσ hy0, canonicalPerpetualPrice_eq hk hh]
  simp only [stationaryPutCap, not_le.2 hlog, ↓reduceIte]

/-- Above the exercise boundary the perpetual put value is smooth. -/
theorem brownianPerpetualPut_contDiffAt {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hσ : 0 < σ)
    (hS : K * (perpetualExponent (normalizedRate r σ) (normalizedRate q σ) /
      (1 + perpetualExponent (normalizedRate r σ) (normalizedRate q σ))) < S) :
    ContDiffAt ℝ ⊤ (brownianPerpetualPut K r q σ) S := by
  have hS0 : 0 < S := lt_trans (by
    have := perpetualExponent_pos (h := normalizedRate q σ) (normalizedRate_pos hr hσ)
    positivity) hS
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (brownianPerpetualPut_eventuallyEq_tail hK hr hq hσ hS)
  have : ContDiffAt ℝ ⊤ (fun y ↦ Real.log (y / K)) S :=
    (contDiffAt_id.div_const K).log (div_pos hS0 hK).ne'
  unfold stationaryPutTail
  fun_prop

/-- **The stationary Black–Scholes equation.** Above the exercise boundary the perpetual put
value, smooth there (`brownianPerpetualPut_contDiffAt`), solves
`½ σ² S² V'' + (r − q) S V' − r V = 0`. -/
theorem brownianPerpetualPut_ode {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hσ : 0 < σ)
    (hS : K * (perpetualExponent (normalizedRate r σ) (normalizedRate q σ) /
      (1 + perpetualExponent (normalizedRate r σ) (normalizedRate q σ))) < S) :
    σ ^ 2 / 2 * S ^ 2 * deriv (deriv (brownianPerpetualPut K r q σ)) S +
      (r - q) * S * deriv (brownianPerpetualPut K r q σ) S - r * brownianPerpetualPut K r q σ S =
      0 := by
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hV := brownianPerpetualPut_eventuallyEq_tail hK hr hq hσ hS
  set m := perpetualExponent (normalizedRate r σ) (normalizedRate q σ)
  set d := perpetualJoin (normalizedRate r σ) (normalizedRate q σ)
  have hm : 0 < m := perpetualExponent_pos hk
  have hS0 : 0 < S := lt_trans (by positivity) hS
  set F : ℝ → ℝ := fun y ↦ K * stationaryPutTail m d (Real.log (y / K)) with hFdef
  have hF {y : ℝ} (hy : 0 < y) : HasDerivAt F (-m * F y / y) y := by
    refine (((stationaryPutTail_hasDeriv m d _).comp y
      (((hasDerivAt_id' y).div_const K).log (div_pos hy hK).ne')).const_mul K
      ).congr_deriv ?_
    simp only [hFdef]
    field_simp
  have hDF : deriv F =ᶠ[𝓝 S] fun y ↦ -m * F y / y :=
    eventually_of_mem (Ioi_mem_nhds hS0) fun y hy ↦ (hF hy).deriv
  have hD2 : HasDerivAt (fun y ↦ -m * F y / y)
      ((-m * (-m * F S / S) * S - -m * F S * 1) / S ^ 2) S :=
    ((hF hS0).const_mul (-m)).div (hasDerivAt_id' S) hS0.ne'
  rw [hV.deriv.deriv_eq, hDF.deriv_eq, hD2.deriv, hV.deriv_eq, (hF hS0).deriv, hV.eq_of_nhds]
  have hquad : normalizedRate r σ + (normalizedRate r σ - normalizedRate q σ - 1) * m - m ^ 2 = 0 :=
    perpetualExponent_quadratic hk.le
  clear_value m
  unfold normalizedRate at hquad
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hS0' : S ≠ 0 := hS0.ne'
  linear_combination (norm := (field_simp; ring)) (-(σ ^ 2 / 2) * F S) * hquad

end MathFin.BlackScholes.AmericanPut.Stopping

/-! ### The perpetual put as a price of the Black–Scholes market -/

namespace MathFin.Contracts.BlackScholes

open Filter MeasureTheory ProbabilityTheory MathFin.BlackScholes.AmericanPut.Stopping
  MathFin.BlackScholes.AmericanPut.Boundary
open scoped NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] (hWmeas : ∀ t, Measurable (W t)) (hW : IsPreBrownianReal W μ)

/-- **The perpetual put is the limit of the market's American put prices.** In the Black–Scholes
market (`BlackScholes.market`, no dividends) over a Brownian motion `W` with continuous paths, for
`K, r, σ, S₀ > 0`: at every horizon `T` the Girsanov measure of horizon `T` is a pricing measure of
the market up to `T`, and the market's American put price at horizon `T` under it
(`Market.americanPrice`) tends, as `T → ∞`, to the perpetual put value
`brownianPerpetualPut K r 0 σ S₀`. -/
theorem tendsto_americanPrice_market_brownianPerpetualPut
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {S_0 m r σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (hr : 0 < r) (hS : 0 < S_0) :
    (∀ T : ℝ≥0, (market μ hWmeas S_0 m r σ).IsPricingMeasure T
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) T)) ∧
      Tendsto (fun T : ℝ≥0 ↦ (market μ hWmeas S_0 m r σ).americanPrice
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) T) (europeanPutPayoff K) T)
        atTop (𝓝 (brownianPerpetualPut K r 0 σ S_0)) := by
  refine ⟨fun T ↦ isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' le_rfl, ?_⟩
  let c : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
  have hc : Tendsto (fun T : ℝ≥0 ↦ c * T) atTop atTop :=
    tendsto_id.const_mul_atTop (NNReal.coe_pos.1 (by positivity : (0 : ℝ) < σ ^ 2 / 2))
  rw [brownianPerpetualPut_eq_canonical hK hr hσ hS]
  refine (((tendsto_canonicalPrice_atTop (normalizedRate_pos hr hσ).le _).comp hc).const_mul
    K).congr fun T ↦ ?_
  rw [(americanPrice_market_europeanPutPayoff_eq_canonicalPrice hWmeas hW hpaths hσ le_rfl hK
    hr.le hS).2]
  congr 1
  change canonicalPrice (normalizedRate r σ) (normalizedRate 0 σ) (Real.log (S_0 / K))
    (c * T) = canonicalPrice (normalizedRate r σ) (normalizedRate 0 σ)
    (Real.log (S_0 / K)) ((σ ^ 2 / 2 * (T : ℝ)).toNNReal)
  rw [show (c * T : ℝ≥0) = ((σ ^ 2 / 2 * (T : ℝ)).toNNReal) from by
    refine NNReal.coe_injective ?_
    have hc2 : (↑c : ℝ) = σ ^ 2 / 2 := rfl
    rw [NNReal.coe_mul, hc2, Real.coe_toNNReal _ (by positivity)]]

end MathFin.Contracts.BlackScholes
