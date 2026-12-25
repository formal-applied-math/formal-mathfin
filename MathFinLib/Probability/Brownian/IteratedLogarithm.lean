/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.BrownianStrongMarkov
public import MathFinLib.Probability.Brownian.ReflectionPrinciple
public import MathFinLib.Probability.Gaussian.NormalMillsRatio
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.BorelCantelli

/-!
# The law of the iterated logarithm for Brownian motion

For a Brownian motion `X`, almost surely

  `limsup_{t → ∞} X_t / √(2 t log log t) = 1`  and  `liminf_{t → ∞} X_t / √(2 t log log t) = −1`,

and every number in `[−1, 1]`, and no other, is a limit of the quotient along some times that tend
to infinity. The same holds as `t → 0` with `log log (1/t)`, by the time inversion `t X_{1/t}`, and
for the increments after an almost surely finite stopping time, by the strong Markov property.

The proof is the classical one along geometric times. Write `ψ(t) = √(2 t log log t)`.

* *Upper bound.* By the reflection principle and the Chernoff bound for the normal tail,
  `P(X_s ≥ a for some s ≤ t) ≤ 2 exp(−a² / (2t))`. For `c > 1`, `a = c ψ(cⁿ)` and `t = cⁿ⁺¹` this
  is `2 (n log c)^{−c}`, which is summable. So for large `n` the path stays below `c ψ(cⁿ)` up to
  time `cⁿ⁺¹`, hence below `c ψ(t)` for `t` in `[cⁿ, cⁿ⁺¹]`.
* *Lower bound.* The increments over `[qⁿ, qⁿ⁺¹]` are independent. For `γ² < 1 − 1/q` the lower
  Mills bound shows that the increment is at least `γ ψ(qⁿ⁺¹)` with probability at least
  `1 / ((n + 1) log q)` for large `n`. These sum to infinity, so it happens for infinitely many
  `n`. At time `qⁿ` the path is above `−2 ψ(qⁿ) ≥ −(2 / √q) ψ(qⁿ⁺¹)` by the upper bound for `−X`,
  so `X(qⁿ⁺¹) > c ψ(qⁿ⁺¹)` for infinitely many `n` if `c < γ − 2/√q`; every `c < 1` is reached
  with `γ` close to `1` and `q` large.
* *Cluster points.* Between a time above `c ψ` and a time below `−c ψ` the continuous path meets
  every continuous boundary that stays between them.

The limsup and the liminf are taken in `ℝ`, where Lean gives the value `0` to the limsup of a
function that is not eventually bounded above and to the liminf of one that is not eventually
bounded below. So the values `1` and `−1` also say that the quotient is bounded for large `t`;
`IsBrownianReal.ae_eventually_abs_div_sqrt_log_log_lt` states this with every bound `c > 1`.

## Main results

* `IsBrownianReal.measure_exists_le_le_two_mul_exp`: for `a ≥ 0`,
  `P(X_s ≥ a for some s ≤ t) ≤ 2 exp(−a² / (2t))`.
* `IsBrownianReal.ae_eventually_forall_le_lt_sqrt_log_log`: for every `c > 1` and all large `t`, the
  path up to time `t` stays below `c √(2 t log log t)`.
* `IsPreBrownianReal.ae_frequently_sqrt_log_log_le_increment`: the increments over `[qⁿ, qⁿ⁺¹]` are
  of the size of the envelope for infinitely many `n`.
* `IsBrownianReal.ae_frequently_sqrt_log_log_lt`: for every `c < 1` the path is above
  `c √(2 t log log t)` at arbitrarily large times.
* `IsBrownianReal.ae_limsup_div_sqrt_log_log`, `IsBrownianReal.ae_liminf_div_sqrt_log_log`: **the
  law of the iterated logarithm**.
* `IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log`: the set of cluster points is `[−1, 1]`.
* `IsBrownianReal.ae_frequently_eq_of_abs_le_sqrt_log_log`: the path meets every continuous boundary
  `g` with `|g(t)| ≤ c √(2 t log log t)`, `c < 1`, at arbitrarily large times. The boundary may
  depend on the path. `IsBrownianReal.ae_frequently_eq_mul_sqrt` is the boundary `c √t`.
* `IsBrownianReal.ae_limsup_div_sqrt_log_log_nhdsGT_zero`,
  `IsBrownianReal.ae_liminf_div_sqrt_log_log_nhdsGT_zero`,
  `IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log_nhdsGT_zero`,
  `IsBrownianReal.ae_frequently_eq_mul_sqrt_nhdsGT_zero`: the same limsup, liminf, cluster points
  and crossings of `c √t` as `t → 0`.
* `IsFilteredPreBrownian.ae_limsup_shift_div_sqrt_log_log`,
  `IsFilteredPreBrownian.ae_liminf_shift_div_sqrt_log_log`,
  `IsFilteredPreBrownian.ae_setOf_mapClusterPt_shift_div_sqrt_log_log`: the law as `t → 0` for
  the increments after an almost surely finite stopping time.

## Scope

Nothing is said about the boundary `√(2 t log log t)` itself, `c = 1`. The laws at small times hold
almost surely at `0`, at one fixed time (apply them to `IsBrownianReal.shift`) or at one stopping
time, not at all times of a path at once.

BrownianMotion's `Gaussian/IteratedLogarithm.lean` (Joris van Winden) states the limsup at infinity,
in `EReal`, and at the pinned commit leaves the reflection principle and the normal tail that it
needs unproved. No declaration of that file is used here. Both halves take the same classical route
as that file: for the lower bound, the second Borel–Cantelli lemma on the increments over geometric
times, and the upper bound for the reflected path at the earlier time. The upper bound also follows
it in taking the constant `c` as the ratio of the times.

## References

* [P. Mörters, Y. Peres, *Brownian Motion*][MortersPeres2010], Theorem 5.1, Remark 5.2 and
  Corollary 5.3
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 5.3.5

## Tags

law of the iterated logarithm, Brownian motion, Borel–Cantelli, reflection principle, Mills ratio,
time inversion, square-root boundary, MSC 60J65, MSC 60F15, MSC 60G17
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-! ### The normalising function -/

/-- The function `t ↦ √(2 t log log t)` grows at least like the square root: for `q ≥ 1` and
`t ≥ e`, `√q · √(2 t log log t) ≤ √(2 q t log log (q t))`. -/
theorem sqrt_mul_sqrt_log_log_le {q t : ℝ} (hq : 1 ≤ q) (ht : exp 1 ≤ t) :
    √q * √(2 * t * log (log t)) ≤ √(2 * (q * t) * log (log (q * t))) := by
  have ht0 : 0 < t := (exp_pos 1).trans_le ht
  have h1 : 1 ≤ log t := (le_log_iff_exp_le ht0).2 ht
  have h2 : log t ≤ log (q * t) := log_le_log ht0 (le_mul_of_one_le_left ht0.le hq)
  have h3 : log (log t) ≤ log (log (q * t)) := log_le_log (by linarith) h2
  rw [← sqrt_mul (by linarith)]
  refine sqrt_le_sqrt ?_
  calc q * (2 * t * log (log t)) = 2 * (q * t) * log (log t) := by ring
    _ ≤ 2 * (q * t) * log (log (q * t)) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The function `t ↦ √(2 t log log t)` is monotone on `[e, ∞)`. -/
theorem monotoneOn_sqrt_log_log :
    MonotoneOn (fun t : ℝ ↦ √(2 * t * log (log t))) (Ici (exp 1)) := by
  intro s hs t _ hst
  have hs0 : 0 < s := (exp_pos 1).trans_le hs
  have hq : 1 ≤ t / s := (one_le_div hs0).2 hst
  have h := sqrt_mul_sqrt_log_log_le hq hs
  rw [div_mul_cancel₀ _ hs0.ne'] at h
  exact (le_mul_of_one_le_left (sqrt_nonneg _) (one_le_sqrt.2 hq)).trans h

/-! ### The upper bound -/

/-- **The Gaussian bound for the running maximum** of a Brownian motion:
`P(X_s ≥ a for some s ≤ t) ≤ 2 exp(−a² / (2t))` for `a ≥ 0`. The constant `2` is not sharp. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.measure_exists_le_le_two_mul_exp
    (hB : IsBrownianReal X P) {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) :
    P {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ≤ ENNReal.ofReal (2 * exp (-a ^ 2 / (2 * t))) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- for `a = 0` or `t = 0` the right side is `2`
  have htriv (h : -a ^ 2 / (2 * t) = 0) :
      P {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ≤ ENNReal.ofReal (2 * exp (-a ^ 2 / (2 * t))) := by
    refine prob_le_one.trans ?_
    rw [h, exp_zero, mul_one, ENNReal.ofReal_ofNat]
    exact one_le_two
  obtain rfl | ha := ha.eq_or_lt
  · exact htriv (by simp)
  obtain rfl | ht := eq_or_ne t 0
  · exact htriv (by simp)
  have ht0 : (0 : ℝ) < t := mod_cast pos_iff_ne_zero.2 ht
  rw [hB.reflection_principle ha,
    (hB.hasLaw_eval t).measure_eq (p := fun x ↦ a ≤ x) measurableSet_Ici,
    show {x : ℝ | a ≤ x} = Ici a from rfl, gaussianReal_Ici_eq_ofReal_Phi ht, zero_sub, neg_div,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  gcongr
  refine (Phi_neg_le_exp (by positivity)).trans_eq ?_
  rw [div_pow, sq_sqrt ht0.le, ← neg_div, div_div, mul_comm (t : ℝ)]

/-- **The upper bound in the law of the iterated logarithm**, for the running maximum: almost
surely, for every `c > 1` and all large `t`, `X_s < c √(2 t log log t)` for every `s ≤ t`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_eventually_forall_le_lt_sqrt_log_log
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 1 < c → ∀ᶠ t : ℝ≥0 in atTop, ∀ s ≤ t,
      X s ω < c * √(2 * t * log (log t)) := by
  -- it is enough to treat one constant `c`
  suffices h : ∀ c : ℝ≥0, 1 < c → ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop, ∀ s ≤ t,
      X s ω < c * √(2 * t * log (log t)) by
    have h' := ae_all_iff.2 fun n : ℕ ↦ h (1 + 1 / ((n : ℝ≥0) + 1)) (lt_add_of_pos_right 1
      (by positivity))
    filter_upwards [h'] with ω hω c hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
    filter_upwards [hω n] with t ht s hs
    refine (ht s hs).trans_le (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    push_cast
    linarith
  intro c hc
  have hc' : (1 : ℝ) < c := mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hlc : 0 < log c := log_pos hc'
  let A : ℕ → Set Ω := fun n ↦
    {ω | ∃ s : ℝ≥0, s ≤ c ^ (n + 1) ∧ c * √(2 * (c : ℝ) ^ n * log (log ((c : ℝ) ^ n))) ≤ X s ω}
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, exp 1 < (c : ℝ) ^ n :=
    eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt hc').eventually_gt_atTop _)
  -- the probability that the maximum up to `cⁿ⁺¹` exceeds `c √(2 cⁿ log log cⁿ)`
  have hA (n : ℕ) (hn : N ≤ n) :
      P (A n) ≤ ENNReal.ofReal (2 * (log c) ^ (-(c : ℝ)) * (n : ℝ) ^ (-(c : ℝ))) := by
    have hl : 1 < log ((c : ℝ) ^ n) := (lt_log_iff_exp_lt (by positivity)).2 (hN n hn)
    have hll : 0 < log (log ((c : ℝ) ^ n)) := log_pos hl
    refine (hB.measure_exists_le_le_two_mul_exp (by positivity) _).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have he : -(c * √(2 * (c : ℝ) ^ n * log (log ((c : ℝ) ^ n)))) ^ 2
        / (2 * ((c ^ (n + 1) : ℝ≥0) : ℝ)) = log (log ((c : ℝ) ^ n)) * -(c : ℝ) := by
      rw [mul_pow, sq_sqrt (by positivity)]
      push_cast
      field_simp
      ring
    rw [he, ← rpow_def_of_pos (by linarith), log_pow, mul_rpow (by positivity) hlc.le]
    ring
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
    have hsum : Summable fun n : ℕ ↦ 2 * (log c) ^ (-(c : ℝ)) * (n : ℝ) ^ (-(c : ℝ)) :=
      (summable_nat_rpow.2 (neg_lt_neg hc')).mul_left _
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top
      ((summable_nat_add_iff N).2 hsum).tsum_ofReal_ne_top
      (tsum_le_tsum fun n ↦ hA (n + N) (Nat.le_add_left N n)))] with ω hω
    rwa [← map_add_atTop_eq_nat N]
  filter_upwards [hlim] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (c ^ max M N)] with t ht s hs
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_pow₀ hc.le).trans ht) hc
  have hMn : max M N ≤ n := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hc).1 (ht.trans_lt hn'))
  have hlt : X s ω < c * √(2 * (c : ℝ) ^ n * log (log ((c : ℝ) ^ n))) := by
    by_contra! hge
    exact hM n ((le_max_left _ _).trans hMn) ⟨s, hs.trans hn'.le, hge⟩
  have hnt : (c : ℝ) ^ n ≤ t := mod_cast hn
  have hen := (hN n ((le_max_right _ _).trans hMn)).le
  exact hlt.trans_le (mul_le_mul_of_nonneg_left
    (monotoneOn_sqrt_log_log hen (hen.trans hnt) hnt) hc0.le)

/-! ### The lower bound -/

/-- For large `n` the increment of a pre-Brownian motion over `[qⁿ, qⁿ⁺¹]` is at least
`|γ| √(2 t log log t)`, with `t = qⁿ⁺¹`, with probability at least `1 / ((n + 1) log q)`. -/
private lemma eventually_le_measure_sqrt_log_log_le_increment {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPreBrownianReal Y P) {q : ℝ≥0} (hq : 1 < q) {γ : ℝ} (hγ : γ ^ 2 < 1 - (q : ℝ)⁻¹) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * (log q)⁻¹) ≤
      P {ω | |γ| * √(2 * (q : ℝ) ^ (n + 1) * log (log ((q : ℝ) ^ (n + 1)))) ≤
        Y (q ^ (n + 1)) ω - Y (q ^ n) ω} := by
  have hq' : (1 : ℝ) < q := mod_cast hq
  have hv0 : 0 < 1 - (q : ℝ)⁻¹ := (sq_nonneg γ).trans_lt hγ
  set β : ℝ := γ ^ 2 / (1 - (q : ℝ)⁻¹) with hβ
  have hpow : Tendsto (fun n : ℕ ↦ (q : ℝ) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq').comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun n : ℕ ↦ log (log ((q : ℝ) ^ (n + 1)))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp hpow)
  filter_upwards [hlog.eventually (eventually_exp_neg_le_Phi_neg_sqrt ((div_lt_one hv0).2 hγ)),
    hlog.eventually_gt_atTop 0, hpow.eventually_gt_atTop (exp 1)] with n hn hll hen
  have hqn : q ^ n < q ^ (n + 1) := pow_lt_pow_right₀ hq n.lt_succ_self
  have hexp : exp (-log (log ((q : ℝ) ^ (n + 1)))) = ((n : ℝ) + 1)⁻¹ * (log q)⁻¹ := by
    rw [exp_neg, exp_log (one_pos.trans ((lt_log_iff_exp_lt (by positivity)).2 hen)), log_pow,
      mul_inv, Nat.cast_add_one]
  -- the threshold in units of the standard deviation of the increment
  have hz : |γ| * √(2 * (q : ℝ) ^ (n + 1) * log (log ((q : ℝ) ^ (n + 1))))
      / √((q ^ (n + 1) - q ^ n : ℝ≥0) : ℝ) = √(2 * β * log (log ((q : ℝ) ^ (n + 1)))) := by
    have hv : ((q ^ (n + 1) - q ^ n : ℝ≥0) : ℝ) = (q : ℝ) ^ (n + 1) * (1 - (q : ℝ)⁻¹) := by
      rw [NNReal.coe_sub hqn.le]
      push_cast
      field_simp
      ring
    rw [hv, ← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _), ← sqrt_div (by positivity), hβ]
    congr 1
    field_simp
  have hEn := (hasLaw_increment hY hqn.le).measure_eq
    (p := fun x ↦ |γ| * √(2 * (q : ℝ) ^ (n + 1) * log (log ((q : ℝ) ^ (n + 1)))) ≤ x)
    measurableSet_Ici
  refine le_of_le_of_eq ?_ hEn.symm
  change _ ≤ gaussianReal 0 _ (Ici _)
  rw [gaussianReal_Ici_eq_ofReal_Phi (tsub_pos_of_lt hqn).ne', zero_sub, neg_div, hz,
    ← hexp]
  exact ENNReal.ofReal_le_ofReal hn

/-- **Large increments along a geometric sequence of times.** For `q > 1` and `γ² < 1 − 1/q`, almost
surely the increment of a pre-Brownian motion over `[qⁿ, qⁿ⁺¹]` is at least `γ √(2 t log log t)`
with `t = qⁿ⁺¹`, for infinitely many `n`. The increments are independent, and for large `n` this
has probability at least `1 / ((n + 1) log q)`. Continuity of the paths is not needed. -/
theorem _root_.ProbabilityTheory.IsPreBrownianReal.ae_frequently_sqrt_log_log_le_increment
    (hX : IsPreBrownianReal X P) {q : ℝ≥0} (hq : 1 < q) {γ : ℝ} (hγ : γ ^ 2 < 1 - (q : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      γ * √(2 * (q : ℝ) ^ (n + 1) * log (log ((q : ℝ) ^ (n + 1)))) ≤
        X (q ^ (n + 1)) ω - X (q ^ n) ω := by
  -- pass to measurable sections and to `|γ|`
  let Y := hX.mk X
  have hY : IsPreBrownianReal Y P := hX.isBrownianReal_mk.toIsPreBrownianReal
  let E : ℕ → Set Ω := fun n ↦
    {ω | |γ| * √(2 * (q : ℝ) ^ (n + 1) * log (log ((q : ℝ) ^ (n + 1)))) ≤
      Y (q ^ (n + 1)) ω - Y (q ^ n) ω}
  suffices h : ∀ᵐ ω ∂P, ω ∈ limsup E atTop by
    filter_upwards [h, ae_all_iff.2 fun n : ℕ ↦ hX.mk_ae_eq (q ^ n)] with ω hω hYX
    refine (mem_limsup_iff_frequently_mem.1 hω).mono fun n hn ↦ ?_
    rw [← hYX, ← hYX]
    exact (mul_le_mul_of_nonneg_right (le_abs_self γ) (sqrt_nonneg _)).trans hn
  have hq' : (1 : ℝ) < q := mod_cast hq
  have hlq : 0 < log q := log_pos hq'
  have hv0 : 0 < 1 - (q : ℝ)⁻¹ := (sq_nonneg γ).trans_lt hγ
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le measurable_const ((hX.measurable_mk _).sub (hX.measurable_mk _))
  have hind : iIndepSet E P := (iIndepSet_iff_meas_biInter hEm).2 fun s ↦
    (hY.hasIndepIncrements.nat (pow_right_mono₀ hq.le)).measure_inter_preimage_eq_mul s
      fun _ _ ↦ measurableSet_Ici
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hprob : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * (log q)⁻¹) ≤ P (E n) :=
    eventually_le_measure_sqrt_log_log_le_increment hY hq hγ
  have hsum : ∑' n, P (E n) = ∞ := by
    by_contra h
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (log q)⁻¹ := by
      refine Summable.of_norm_bounded_eventually_nat (ENNReal.summable_toReal h) ?_
      filter_upwards [hprob] with n hn
      rw [norm_of_nonneg (by positivity)]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hn
    rw [summable_mul_right_iff (inv_pos.2 hlq).ne'] at h1
    exact not_summable_natCast_inv ((summable_nat_add_iff 1).1 (by simpa using h1))
  exact (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hEm)).2
    (measure_limsup_eq_one hEm hind hsum)

/-- **The lower bound in the law of the iterated logarithm**: almost surely, for every `c < 1`,
`X_t > c √(2 t log log t)` at arbitrarily large times `t`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_frequently_sqrt_log_log_lt
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, c < 1 → ∃ᶠ t : ℝ≥0 in atTop, c * √(2 * t * log (log t)) < X t ω := by
  -- it is enough to treat one constant `c`
  suffices h : ∀ c : ℝ, c < 1 → ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop,
      c * √(2 * t * log (log t)) < X t ω by
    have h' := ae_all_iff.2 fun n : ℕ ↦ h (1 - 1 / ((n : ℝ) + 1)) (sub_lt_self 1 (by positivity))
    filter_upwards [h'] with ω hω c hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
    exact (hω n).mono fun t ht ↦
      (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)).trans_lt ht
  intro c hc
  obtain ⟨γ, hγ, hγ1⟩ := exists_between (max_lt hc one_pos : max c 0 < 1)
  have hcγ : c < γ := (le_max_left _ _).trans_lt hγ
  have hγ0 : 0 < γ := (le_max_right _ _).trans_lt hγ
  -- a ratio `q` of consecutive times, large enough
  obtain ⟨q, hq1, hqγ, hqc⟩ : ∃ q : ℝ≥0, 1 < q ∧ γ ^ 2 < 1 - (q : ℝ)⁻¹ ∧ 2 / √q < γ - c := by
    have hcoe : Tendsto (fun q : ℝ≥0 ↦ (q : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
    have h1 : Tendsto (fun q : ℝ≥0 ↦ 1 - (q : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp hcoe).const_sub 1
    have h2 : Tendsto (fun q : ℝ≥0 ↦ 2 / √q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hcoe)
    exact ((eventually_gt_atTop 1).and ((h1.eventually (lt_mem_nhds (by nlinarith))).and
      (h2.eventually (gt_mem_nhds (sub_pos.2 hcγ))))).exists
  have hq1' : (1 : ℝ) < q := mod_cast hq1
  have hpow : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq1
  -- a large increment over `[qⁿ, qⁿ⁺¹]` starts above `-2 √(2 qⁿ log log qⁿ)`
  filter_upwards [hB.toIsPreBrownianReal.ae_frequently_sqrt_log_log_le_increment hq1 hqγ,
    hB.neg.ae_eventually_forall_le_lt_sqrt_log_log] with ω hω hneg
  refine Tendsto.frequently (hpow.comp (tendsto_add_atTop_nat 1)) ((hω.and_eventually
    ((hpow.eventually (hneg 2 one_lt_two)).and
      ((tendsto_pow_atTop_atTop_of_one_lt hq1').eventually_ge_atTop (exp 1)))).mono ?_)
  rintro n ⟨h1, h2, h3⟩
  have h2' := h2 (q ^ n) le_rfl
  have h4 := sqrt_mul_sqrt_log_log_le hq1'.le h3
  rw [← pow_succ'] at h4
  simp only [Function.comp_apply, Pi.neg_apply, NNReal.coe_pow] at h2' ⊢
  set L := √(2 * (q : ℝ) ^ n * log (log ((q : ℝ) ^ n)))
  set L' := √(2 * (q : ℝ) ^ (n + 1) * log (log ((q : ℝ) ^ (n + 1))))
  have h5 : 2 * L ≤ 2 / √q * L' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h6 : 2 / √q * L' ≤ (γ - c) * L' := mul_le_mul_of_nonneg_right hqc.le (sqrt_nonneg _)
  linarith

/-! ### Crossing a boundary and the cluster points -/

/-- **A Brownian path meets every boundary inside the envelope at arbitrarily large times.**
Almost surely, if `g` is continuous at all large times and `|g(t)| ≤ c √(2 t log log t)` for all
large `t`, with some `c < 1`, then `X_t = g(t)` for arbitrarily large `t`. The exceptional null set
does not depend on `g` and `c`, so `g` may depend on the path. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_frequently_eq_of_abs_le_sqrt_log_log
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ g : ℝ≥0 → ℝ, (∀ᶠ t in atTop, ContinuousAt g t) →
      ∀ c : ℝ, c < 1 → (∀ᶠ t : ℝ≥0 in atTop, |g t| ≤ c * √(2 * t * log (log t))) →
        ∃ᶠ t : ℝ≥0 in atTop, X t ω = g t := by
  filter_upwards [hB.cont, hB.ae_frequently_sqrt_log_log_lt, hB.neg.ae_frequently_sqrt_log_log_lt]
    with ω hω hup hdown g hg c hc hgc
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.and hgc)
  refine frequently_atTop.2 fun S ↦ ?_
  -- above the boundary at `t₁`, below it at `t₂`
  obtain ⟨t₁, ht₁, h₁⟩ := frequently_atTop.1 (hup c hc) (max S T)
  obtain ⟨t₂, ht₂, h₂⟩ := frequently_atTop.1 (hdown c hc) (max S T)
  have hb₁ := (abs_le.1 (hT t₁ ((le_max_right _ _).trans ht₁)).2).2
  have hb₂ := (abs_le.1 (hT t₂ ((le_max_right _ _).trans ht₂)).2).1
  rw [Pi.neg_apply, Pi.neg_apply] at h₂
  obtain ⟨t, ht, hXg⟩ := isPreconnected_Ici.intermediate_value₂ (mem_Ici.2 ht₂) (mem_Ici.2 ht₁)
    hω.continuousOn
    (fun t ht ↦ (hT t ((le_max_right _ _).trans ht)).1.continuousWithinAt)
    (by linarith : X t₂ ω ≤ g t₂) (by linarith : g t₁ ≤ X t₁ ω)
  exact ⟨t, (le_max_left _ _).trans ht, hXg⟩

/-- Almost surely, for every `c > 1`, `|X_t / √(2 t log log t)| < c` for all large `t`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_eventually_abs_div_sqrt_log_log_lt
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 1 < c → ∀ᶠ t : ℝ≥0 in atTop, |X t ω / √(2 * t * log (log t))| < c := by
  filter_upwards [hB.ae_eventually_forall_le_lt_sqrt_log_log,
    hB.neg.ae_eventually_forall_le_lt_sqrt_log_log] with ω hup hdown c hc
  filter_upwards [hup c hc, hdown c hc] with t h1 h2
  have h : |X t ω| < c * √(2 * t * log (log t)) := abs_lt.2 ⟨neg_lt.1 (h2 t le_rfl), h1 t le_rfl⟩
  have hpos : 0 < √(2 * t * log (log t)) :=
    pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) (by linarith)
  rwa [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]

/-- **The cluster points in the law of the iterated logarithm**: almost surely, the set of cluster
points of `X_t / √(2 t log log t)` as `t → ∞` is the interval `[−1, 1]`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, {x : ℝ | MapClusterPt x atTop
      fun t : ℝ≥0 ↦ X t ω / √(2 * t * log (log t))} = Icc (-1) 1 := by
  filter_upwards [hB.ae_eventually_abs_div_sqrt_log_log_lt,
    hB.ae_frequently_eq_of_abs_le_sqrt_log_log] with ω hbdd hcross
  have hlarge : ∀ᶠ t : ℝ≥0 in atTop, exp 1 < t :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_gt_atTop (exp 1)
  apply Subset.antisymm
  · intro x hx
    rw [mem_Icc, ← abs_le]
    by_contra! h
    obtain ⟨c, hc, hxc⟩ := exists_between h
    exact hx.frequently (continuous_abs.continuousAt.eventually (lt_mem_nhds hxc))
      ((hbdd c hc).mono fun t ht ↦ not_lt.2 ht.le)
  · rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    refine closure_minimal (fun x hx ↦ ?_) isClosed_setOfPred_clusterPt
    -- the path meets `x √(2 t log log t)` at arbitrarily large times
    have hfreq := hcross (fun t ↦ x * √(2 * t * log (log t))) ?_ |x| (abs_lt.2 hx)
      (.of_forall fun t ↦ by rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)])
    · refine mapClusterPt_iff_frequently.2 fun s hs ↦ (hfreq.and_eventually hlarge).mono ?_
      rintro t ⟨ht, hte⟩
      have ht0 : (0 : ℝ) < t := (exp_pos 1).trans hte
      have := log_pos ((lt_log_iff_exp_lt ht0).2 hte)
      rw [ht, mul_div_cancel_right₀ _ (by positivity)]
      exact mem_of_mem_nhds hs
    · filter_upwards [hlarge] with t hte
      have ht0 : (0 : ℝ) < t := (exp_pos 1).trans hte
      have h1 : (t : ℝ) ≠ 0 := ht0.ne'
      have h2 : log t ≠ 0 := (one_pos.trans ((lt_log_iff_exp_lt ht0).2 hte)).ne'
      fun_prop (disch := assumption)

/-- **The law of the iterated logarithm** (Khinchin; Mörters–Peres, Theorem 5.1): for a Brownian
motion `X`, almost surely `limsup_{t → ∞} X_t / √(2 t log log t) = 1`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ X t ω / √(2 * t * log (log t))) atTop = 1 := by
  filter_upwards [hB.ae_setOf_mapClusterPt_div_sqrt_log_log,
    hB.ae_eventually_abs_div_sqrt_log_log_lt] with ω hω hbdd
  obtain ⟨hle, hge⟩ := isBoundedUnder_le_abs.1
    (isBoundedUnder_of_eventually_le ((hbdd 2 one_lt_two).mono fun _ ↦ le_of_lt))
  have h := isGreatest_mapClusterPt_limsup hge.isCoboundedUnder_le hle
  rw [hω] at h
  exact h.unique (isGreatest_Icc (by norm_num))

/-- **The law of the iterated logarithm, lower half** (Mörters–Peres, Remark 5.2): for a Brownian
motion `X`, almost surely `liminf_{t → ∞} X_t / √(2 t log log t) = −1`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_liminf_div_sqrt_log_log
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, liminf (fun t : ℝ≥0 ↦ X t ω / √(2 * t * log (log t))) atTop = -1 := by
  filter_upwards [hB.ae_setOf_mapClusterPt_div_sqrt_log_log,
    hB.ae_eventually_abs_div_sqrt_log_log_lt] with ω hω hbdd
  obtain ⟨hle, hge⟩ := isBoundedUnder_le_abs.1
    (isBoundedUnder_of_eventually_le ((hbdd 2 one_lt_two).mono fun _ ↦ le_of_lt))
  have h := isLeast_mapClusterPt_liminf hle.isCoboundedUnder_ge hge
  rw [hω] at h
  exact h.unique (isLeast_Icc (by norm_num))

/-- **A Brownian path meets every square-root boundary at arbitrarily large times**: almost surely,
for every real `c`, `X_t = c √t` for arbitrarily large `t`. The case `c = 0` is the return to
zero. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_frequently_eq_mul_sqrt
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ t : ℝ≥0 in atTop, X t ω = c * √t := by
  filter_upwards [hB.ae_frequently_eq_of_abs_le_sqrt_log_log] with ω hω c
  refine hω (fun t ↦ c * √t) (.of_forall fun t ↦ by fun_prop) (1 / 2) (by norm_num) ?_
  -- `|c| √t ≤ √(2 t log log t) / 2` as soon as `2 c² ≤ log log t`
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp hcoe)).eventually_ge_atTop
    (2 * c ^ 2)] with t ht
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), ← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg c),
    ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  have := mul_le_mul_of_nonneg_right ht t.2
  simp only [Function.comp_apply, NNReal.val_eq_coe] at this
  linarith

/-! ### Small times -/

/-- **Time inversion exchanges the two normalisations.** For `f : ℝ≥0 → ℝ`, the quotient
`t f(1/t) / √(2 t log log t)` as `t → ∞` and the quotient `f(t) / √(2 t log log (1/t))` as `t → 0`,
`t > 0`, have the same image filter, hence the same limsup, liminf and cluster points. -/
theorem map_inversion_div_sqrt_log_log (f : ℝ≥0 → ℝ) :
    map (fun t : ℝ≥0 ↦ t * f (1 / t) / √(2 * t * log (log t))) atTop
      = map (fun t : ℝ≥0 ↦ f t / √(2 * t * log (log (1 / t)))) (𝓝[>] 0) := by
  rw [← inv_atTop₀, ← Filter.map_inv, map_map]
  refine Filter.map_congr ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := mod_cast ht
  have h : √(2 * (t : ℝ)⁻¹ * log (log t)) = √(2 * t * log (log t)) / t := by
    rw [show 2 * (t : ℝ)⁻¹ * log (log t) = 2 * t * log (log t) / (t : ℝ) ^ 2 by field_simp,
      sqrt_div' _ (sq_nonneg _), sqrt_sq ht'.le]
  simp only [Function.comp_apply, NNReal.coe_inv, one_div, inv_inv, h]
  rw [div_div_eq_mul_div, mul_comm]

/-- **The cluster points at small times**: almost surely, the set of cluster points of
`X_t / √(2 t log log (1/t))` as `t → 0`, `t > 0`, is the interval `[−1, 1]`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_setOf_mapClusterPt_div_sqrt_log_log_nhdsGT_zero
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, {x : ℝ | MapClusterPt x (𝓝[>] 0)
      fun t : ℝ≥0 ↦ X t ω / √(2 * t * log (log (1 / t)))} = Icc (-1) 1 := by
  filter_upwards [hB.inv.ae_setOf_mapClusterPt_div_sqrt_log_log] with ω hω
  simpa only [MapClusterPt, map_inversion_div_sqrt_log_log fun t ↦ X t ω] using hω

/-- **The law of the iterated logarithm at small times**: for a Brownian motion `X`, almost surely
`limsup_{t → 0, t > 0} X_t / √(2 t log log (1/t)) = 1`. Mörters–Peres, Corollary 5.3, states it
for `|X_t|`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_limsup_div_sqrt_log_log_nhdsGT_zero
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ X t ω / √(2 * t * log (log (1 / t)))) (𝓝[>] 0) = 1 := by
  filter_upwards [hB.inv.ae_limsup_div_sqrt_log_log] with ω hω
  rwa [limsup, map_inversion_div_sqrt_log_log fun t ↦ X t ω] at hω

/-- **The law of the iterated logarithm at small times, lower half**: for a Brownian motion `X`,
almost surely `liminf_{t → 0, t > 0} X_t / √(2 t log log (1/t)) = −1`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_liminf_div_sqrt_log_log_nhdsGT_zero
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, liminf (fun t : ℝ≥0 ↦ X t ω / √(2 * t * log (log (1 / t)))) (𝓝[>] 0) = -1 := by
  filter_upwards [hB.inv.ae_liminf_div_sqrt_log_log] with ω hω
  rwa [liminf, map_inversion_div_sqrt_log_log fun t ↦ X t ω] at hω

/-- **A Brownian path meets every square-root boundary at arbitrarily small times**: almost surely,
for every real `c`, `X_t = c √t` for arbitrarily small `t > 0`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_frequently_eq_mul_sqrt_nhdsGT_zero
    (hB : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ t : ℝ≥0 in 𝓝[>] 0, X t ω = c * √t := by
  filter_upwards [hB.inv.ae_frequently_eq_mul_sqrt] with ω hω c
  rw [← inv_atTop₀, ← Filter.map_inv, frequently_map]
  refine ((hω c).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro t ⟨h, ht⟩
  have ht' : (0 : ℝ) < t := mod_cast ht
  rw [one_div] at h
  rw [NNReal.coe_inv, sqrt_inv, eq_comm, ← mul_right_inj' ht'.ne', h]
  field_simp
  rw [sq_sqrt ht'.le, mul_comm]

/-- **The law of the iterated logarithm after a stopping time.** Let `X` be a Brownian motion for a
filtration `𝓕` (`IsFilteredPreBrownian`, with paths continuous almost surely) and `τ` an almost
surely finite `𝓕`-stopping time. Almost surely
`limsup_{t → 0, t > 0} (X_{τ + t} − X_τ) / √(2 t log log (1/t)) = 1`. The time `τ` is read as
`(τ ω).untopD 0`, its value where it is finite. -/
theorem _root_.ProbabilityTheory.IsFilteredPreBrownian.ae_limsup_shift_div_sqrt_log_log
    {𝓕 : Filtration ℝ≥0 mΩ} (h : IsFilteredPreBrownian X 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ (X ((τ ω).untopD 0 + t) ω - X ((τ ω).untopD 0) ω)
      / √(2 * t * log (log (1 / t)))) (𝓝[>] 0) = 1 :=
  (h.strong_markov hcont hτ hfin).1.ae_limsup_div_sqrt_log_log_nhdsGT_zero

/-- **The lower half after a stopping time**: under the hypotheses of
`IsFilteredPreBrownian.ae_limsup_shift_div_sqrt_log_log`, almost surely
`liminf_{t → 0, t > 0} (X_{τ + t} − X_τ) / √(2 t log log (1/t)) = −1`. -/
theorem _root_.ProbabilityTheory.IsFilteredPreBrownian.ae_liminf_shift_div_sqrt_log_log
    {𝓕 : Filtration ℝ≥0 mΩ} (h : IsFilteredPreBrownian X 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, liminf (fun t : ℝ≥0 ↦ (X ((τ ω).untopD 0 + t) ω - X ((τ ω).untopD 0) ω)
      / √(2 * t * log (log (1 / t)))) (𝓝[>] 0) = -1 :=
  (h.strong_markov hcont hτ hfin).1.ae_liminf_div_sqrt_log_log_nhdsGT_zero

/-- **The cluster points after a stopping time**: under the hypotheses of
`IsFilteredPreBrownian.ae_limsup_shift_div_sqrt_log_log`, almost surely the set of cluster
points of `(X_{τ + t} − X_τ) / √(2 t log log (1/t))` as `t → 0`, `t > 0`, is the interval
`[−1, 1]`. -/
theorem _root_.ProbabilityTheory.IsFilteredPreBrownian.ae_setOf_mapClusterPt_shift_div_sqrt_log_log
    {𝓕 : Filtration ℝ≥0 mΩ} (h : IsFilteredPreBrownian X 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, {x : ℝ | MapClusterPt x (𝓝[>] 0)
      fun t : ℝ≥0 ↦ (X ((τ ω).untopD 0 + t) ω - X ((τ ω).untopD 0) ω)
        / √(2 * t * log (log (1 / t)))} = Icc (-1) 1 :=
  (h.strong_markov hcont hτ hfin).1.ae_setOf_mapClusterPt_div_sqrt_log_log_nhdsGT_zero

end MathFinLib
