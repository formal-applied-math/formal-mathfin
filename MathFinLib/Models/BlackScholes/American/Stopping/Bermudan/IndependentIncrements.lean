/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.BrownianBellman
public import MathFinLib.Probability.Analysis.CallPayoff

/-!
# Stopping a process with stationary independent increments

Let the increments of a process `X` be independent of the past of a filtration, with laws `μ t` that
depend only on the length `t` of the time interval. Stopping it on a grid of dates is stopping a
walk, so its value is the recursion `walkStoppingValue`. The values on finer and finer grids
converge to the value of stopping at any time (`tendsto_stoppingValue_exerciseGrid`). Two
conclusions follow.

* **The value depends only on the laws `μ t`**, not on the probability space or the filtration. For
  Brownian motion with drift this gives the American put value of the Black–Scholes model, for every
  real strike and rate.
* **The values of random walks converge to the value for `X`**, uniformly in the starting point,
  whenever the increments converge in the sense of characteristic functions
  (`tendstoUniformly_walkStoppingValue_stoppingValue`).

## Main results

* `tendsto_walkStoppingValue_cappedGridTime`: the recursion over the dates of a grid converges to
  the value of stopping at any time, for positive meshes that tend to `0`.
* `tendstoUniformly_walkStoppingValue_stoppingValue`: the values of stopping random walks converge
  to the value of stopping a process with stationary independent increments.
* `indep_logState_sub`, `hasLaw_logState_sub`: the increments of the log state `x + β t + σ W_t` of
  a filtered pre-Brownian motion are independent of the past, with the laws `N(β t, σ² t)`.
* `tendsto_walkStoppingValue_logState`: so the value of stopping the log state is the limit of
  recursions with Gaussian increments.
* `stoppingValue_logState_eq`: the value of stopping a bounded continuous reward of the log state is
  the same for any two filtered pre-Brownian motions with continuous paths.
* `americanPutValue_eq_brownianAmericanPut`: so the American put value is the same for every
  filtered pre-Brownian motion with continuous paths.

## References

* [K. Amin and A. Khanna, *Convergence of American option values from discrete- to continuous-time
  financial models*][AminKhanna1994]
* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

optimal stopping, independent increments, Lévy process, random walk, Bermudan approximation,
law invariance, American put, MSC 60G40, MSC 60G51, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace MathFinLib

section Process

open BlackScholes.AmericanPut.Stopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {μ : ℝ≥0 → Measure ℝ}
  [∀ t, IsProbabilityMeasure (μ t)] {F : ℝ≥0 → ℝ → ℝ} {T : ℝ≥0} {C : ℝ}

/-- **The values on a grid converge to the value.** Let `X` be adapted to `𝓕`, zero at the time `0`,
with paths which are right-continuous, both almost surely. For `s ≤ t` let `X t - X s` be
independent of `𝓕 s` with the law `μ (t - s)`. Let the reward `F t x` for stopping at the time `t`
in the state `x` be bounded and continuous on `[0, T] × ℝ`. For positive meshes `δ n → 0`, the
recursion over the dates `min (i * δ n) T` with increments of the laws `μ` converges to the value of
stopping `F t (x + X t)` at a stopping time of `𝓕` bounded by `T`. In finance: the Bermudan prices
converge to the American price. The recursions see `X` only through the laws `μ`, so the value
depends neither on the probability space nor on the filtration. -/
theorem tendsto_walkStoppingValue_cappedGridTime (hX : Adapted 𝓕 X) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hpath : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ X s ω) (Ici t) t)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    (hlaw : ∀ s t, s ≤ t → HasLaw (X t - X s) (μ (t - s)) P)
    (hF : ContinuousOn (Function.uncurry F) (Iic T ×ˢ univ)) (hC : ∀ t ≤ T, ∀ x, |F t x| ≤ C)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n ↦ walkStoppingValue
      (fun i ↦ μ (cappedGridTime T (δ n) (i + 1) - cappedGridTime T (δ n) i))
      (fun i ↦ F (cappedGridTime T (δ n) i)) ⌈T / δ n⌉₊ 0 x) atTop
      (𝓝 (stoppingValue P 𝓕 (fun t ω ↦ F t (x + X t ω)) T)) := by
  have hFm {t : ℝ≥0} (ht : t ≤ T) : Measurable (F t) :=
    (hF.comp_continuous (Continuous.prodMk_right t) fun x ↦ ⟨ht, mem_univ _⟩).measurable
  refine (tendsto_stoppingValue_exerciseGrid (P := P) (𝓕 := 𝓕) (T := T)
    (Z := fun t ω ↦ F t (x + X t ω)) (C := C)
    (fun t ht ↦ (hFm ht).comp (((hX t).mono (𝓕.le t) le_rfl).const_add x))
    (fun t ht ω ↦ hC t ht _) ?_ hδ hlim).congr fun n ↦ ?_
  · filter_upwards [hpath] with ω hω t ht
    exact ContinuousWithinAt.comp (g := Function.uncurry F) (f := fun s ↦ (s, x + X s ω))
      (hF (t, x + X t ω) ⟨ht, mem_univ _⟩)
      (continuousWithinAt_id.prodMk
        (continuousWithinAt_const.add ((hω t).mono Icc_subset_Ici_self)))
      fun s hs ↦ ⟨hs.2, mem_univ _⟩
  · have hsT (i : ℕ) : cappedGridTime T (δ n) i ≤ T := min_le_right _ _
    have hs := cappedGridTime_mono T (δ n)
    have hsub (i : ℕ) : (fun ω ↦ x + X (cappedGridTime T (δ n) (i + 1)) ω) -
        (fun ω ↦ x + X (cappedGridTime T (δ n) i) ω) =
        X (cappedGridTime T (δ n) (i + 1)) - X (cappedGridTime T (δ n) i) := by
      ext ω
      simp
    rw [stoppingValue_valuedIn_exerciseGrid P _ (hδ n)]
    refine stoppingValue_eq_walkStoppingValue
      (Y := fun i ω ↦ x + X (cappedGridTime T (δ n) i) ω)
      (fun i ↦ (hX _).const_add x) ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ hFm (hsT i))
      (fun i ↦ hC _ (hsT i)) _
    · filter_upwards [h0] with ω hω
      simp [cappedGridTime, hω]
    · rw [hsub]
      exact hind _ _ (hs i.le_succ)
    · rw [hsub]
      exact hlaw _ _ (hs i.le_succ)

/-- **Random walks and processes with stationary independent increments.** Let `X` be adapted to
`𝓕`, zero at the time `0`, with paths which are right-continuous, both almost surely. For `s ≤ t`
let `X t - X s` be independent of `𝓕 s` with the law `μ (t - s)`, where `μ t` has the
characteristic function `exp (t ψ ξ)`. Let the steps of the `n`-th walk have the law `ν n` and last
the time `h n`, with `h n > 0` in the end, `h n → 0` and `(φ_{ν n}(ξ) - 1) / h n → ψ ξ` for each
`ξ`. Then for a reward `F t x` which is bounded and uniformly continuous on `[0, T] × ℝ`, the values
of stopping the walks before `T` converge to the value of stopping `X` before `T`, uniformly in the
starting point. The formula for the characteristic functions determines the laws `μ t`, which form a
convolution semigroup (`IsConvolutionSemigroup`), and the jumps of `X`, if there are any, are
allowed. -/
theorem tendstoUniformly_walkStoppingValue_stoppingValue {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {ν : ι → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)] {ψ : ℝ → ℂ}
    {h : ι → ℝ≥0} (hμ : ∀ t ξ, charFun (μ t) ξ = Complex.exp (t * ψ ξ))
    (hpos : ∀ᶠ n in l, 0 < h n) (hh : Tendsto h l (𝓝 0))
    (hν : ∀ ξ, Tendsto (fun n ↦ (charFun (ν n) ξ - 1) / (h n : ℂ)) l (𝓝 (ψ ξ)))
    (hX : Adapted 𝓕 X) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hpath : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ X s ω) (Ici t) t)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    (hlaw : ∀ s t, s ≤ t → HasLaw (X t - X s) (μ (t - s)) P)
    (hF : UniformContinuousOn (Function.uncurry F) (Iic T ×ˢ univ))
    (hC : ∀ t ≤ T, ∀ x, |F t x| ≤ C) :
    TendstoUniformly
      (fun n ↦ walkStoppingValue (fun _ ↦ ν n) (fun i ↦ F (i * h n)) ⌊T / h n⌋₊ 0)
      (fun x ↦ stoppingValue P 𝓕 (fun t ω ↦ F t (x + X t ω)) T) l := by
  refine tendstoUniformly_walkStoppingValue_of_grid hμ hpos hh hν hF hC
    (s := fun p ↦ cappedGridTime T (gridStep p)) (m := fun p ↦ ⌈T / gridStep p⌉₊) (l' := atTop)
    (fun p ↦ cappedGridTime_mono _ _) (fun p ↦ by simp [cappedGridTime])
    (fun p ↦ cappedGridTime_ceil T (gridStep_pos p)) (fun δ hδ ↦ ?_)
    (tendsto_walkStoppingValue_cappedGridTime hX h0 hpath hind hlaw hF.continuousOn hC
      gridStep_pos gridStep_tendsto_zero)
  filter_upwards [gridStep_tendsto_zero.eventually_le_const hδ] with p hp i
  refine (tsub_le_iff_left.2 ?_).trans hp
  simp only [cappedGridTime, Nat.cast_succ, add_mul, one_mul]
  rw [← min_add_add_right]
  exact min_le_min le_rfl le_self_add

end Process

/-- A discount factor before the horizon is at most `exp (|r| T)`, whatever the sign of the rate. -/
theorem exp_neg_mul_le_exp_abs_mul (r : ℝ) {t T : ℝ≥0} (ht : t ≤ T) :
    Real.exp (-r * t) ≤ Real.exp (|r| * T) :=
  Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (neg_le_abs r) t.coe_nonneg).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg r)))

/-- A payoff bounded by `C` on the positive spots, read at the log spot and discounted from a time
before the horizon, is at most `exp (|r| T) C` in absolute value. -/
theorem abs_exp_neg_mul_mul_le (r : ℝ) {G : ℝ → ℝ} {C : ℝ} (hC : ∀ S, 0 < S → |G S| ≤ C)
    {t T : ℝ≥0} (ht : t ≤ T) (x : ℝ) :
    |Real.exp (-r * t) * G (Real.exp x)| ≤ Real.exp (|r| * T) * C := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (exp_neg_mul_le_exp_abs_mul r ht) (hC _ (Real.exp_pos _)) (abs_nonneg _)
    (Real.exp_pos _).le

end MathFinLib

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma logState_sub (W : ℝ≥0 → Ω → ℝ) (β σ x : ℝ) (s t : ℝ≥0) :
    logState W β σ x t - logState W β σ x s =
      fun ω ↦ β * ((t : ℝ) - s) + σ * (W t ω - W s ω) := by
  ext ω
  simp only [logState, Pi.sub_apply]
  ring

/-- The increments of the log state of a filtered pre-Brownian motion are independent of the
past. -/
theorem indep_logState_sub (hW : IsFilteredPreBrownian W 𝓕 P) (β σ x : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (logState W β σ x t - logState W β σ x s) inferInstance)
      (𝓕 s) P := by
  refine indep_of_indep_of_le_left (hW.indep s t hst) ?_
  rw [logState_sub, ← measurable_iff_comap_le]
  exact ((comap_measurable (W t - W s)).const_mul σ).const_add _

/-- The increment of the log state of a pre-Brownian motion over a time `t` has the law
`N(β t, σ² t)`. -/
theorem hasLaw_logState_sub (hW : IsPreBrownianReal W P) (β σ x : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (logState W β σ x t - logState W β σ x s)
      (gaussianReal (β * (t - s : ℝ≥0)) (σ ^ 2 * (t - s : ℝ≥0)).toNNReal) P := by
  rw [logState_sub]
  convert gaussianReal_const_add (gaussianReal_const_mul (hasLaw_increment hW hst) σ)
    (β * ((t : ℝ) - s)) using 2
  · rw [mul_zero, zero_add, NNReal.coe_sub hst]
  · ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul]
    rfl

/-- **Stopping Brownian motion with drift is the limit of Gaussian recursions.** Let `W` be a
filtered pre-Brownian motion with almost surely continuous paths, and let the reward `F t x` be
bounded and continuous on `[0, T] × ℝ`. For positive meshes `δ n → 0` the recursions over the dates
`min (i * δ n) T` with increments `N(β t, σ² t)` converge to the value of stopping the reward of the
log state `x + β t + σ W_t`. The recursions do not depend on `W`, so the value does not either. -/
theorem tendsto_walkStoppingValue_logState (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpath : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (β σ x : ℝ) {F : ℝ≥0 → ℝ → ℝ} {T : ℝ≥0} {C : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Iic T ×ˢ univ)) (hC : ∀ t ≤ T, ∀ x, |F t x| ≤ C)
    {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ walkStoppingValue
      (fun i ↦ gaussianReal
        (β * (cappedGridTime T (δ n) (i + 1) - cappedGridTime T (δ n) i : ℝ≥0))
        (σ ^ 2 * (cappedGridTime T (δ n) (i + 1) - cappedGridTime T (δ n) i : ℝ≥0)).toNNReal)
      (fun i ↦ F (cappedGridTime T (δ n) i)) ⌈T / δ n⌉₊ 0 x) atTop
      (𝓝 (stoppingValue P 𝓕 (fun t ω ↦ F t (logState W β σ x t ω)) T)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := tendsto_walkStoppingValue_cappedGridTime (P := P) (𝓕 := 𝓕) (X := logState W β σ 0)
    (μ := fun t ↦ gaussianReal (β * t) (σ ^ 2 * t).toNNReal)
    (fun t ↦ ((hW.stronglyAdapted t).measurable.const_mul σ).const_add _)
    (by filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω; simp [logState, hω])
    (by
      filter_upwards [hpath] with ω hω t
      simp only [logState]
      exact Continuous.continuousWithinAt (by fun_prop))
    (fun _ _ ↦ indep_logState_sub hW β σ 0)
    (fun _ _ ↦ hasLaw_logState_sub hW.toIsPreBrownianReal β σ 0) hF hC hδ hlim x
  simpa only [logState, zero_add, ← add_assoc] using h

/-- **Law invariance of the value of stopping Brownian motion with drift.** Let `W` and `W'` be
filtered pre-Brownian motions with almost surely continuous paths, each on its own probability
space, and let the reward `F t x` be bounded and continuous on `[0, T] × ℝ`. Stopping the reward of
the log state `x + β t + σ W_t` before `T` is worth the same for both: the two values are the limit
of the same Gaussian recursions (`tendsto_walkStoppingValue_logState`). -/
theorem stoppingValue_logState_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {𝓕' : Filtration ℝ≥0 mΩ'} {W' : ℝ≥0 → Ω' → ℝ} (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpath : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hW' : IsFilteredPreBrownian W' 𝓕' P')
    (hpath' : ∀ᵐ ω ∂P', Continuous fun t ↦ W' t ω) (β σ x : ℝ) {F : ℝ≥0 → ℝ → ℝ} {T : ℝ≥0} {C : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Iic T ×ˢ univ)) (hC : ∀ t ≤ T, ∀ x, |F t x| ≤ C) :
    stoppingValue P 𝓕 (fun t ω ↦ F t (logState W β σ x t ω)) T =
      stoppingValue P' 𝓕' (fun t ω ↦ F t (logState W' β σ x t ω)) T :=
  tendsto_nhds_unique
    (tendsto_walkStoppingValue_logState hW hpath β σ x hF hC gridStep_pos gridStep_tendsto_zero)
    (tendsto_walkStoppingValue_logState hW' hpath' β σ x hF hC gridStep_pos gridStep_tendsto_zero)

/-- **Law invariance of the American put value.** In any filtered probability space carrying a
filtered pre-Brownian motion `W` with continuous paths, the American put value is the one computed
on path space, `brownianAmericanPut`, for every positive spot and every real strike, rate, dividend
yield and volatility. This is `stoppingValue_logState_eq` for the discounted payoff of the put. -/
theorem americanPutValue_eq_brownianAmericanPut (hW : IsFilteredPreBrownian W 𝓕 P)
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {K r q σ S : ℝ} (hS : 0 < S) (T : ℝ≥0) :
    americanPutValue P 𝓕 W K r q σ S T = brownianAmericanPut K r q σ S T := by
  obtain ⟨x, rfl⟩ : ∃ x, Real.exp x = S := ⟨Real.log S, Real.exp_log hS⟩
  have hc : Continuous (Function.uncurry (discountedLogPayoff K r)) := by
    simp only [Function.uncurry_def, discountedLogPayoff]
    fun_prop
  have hb : ∀ t ≤ T, ∀ x, |discountedLogPayoff K r t x| ≤ Real.exp (|r| * T) * |K| :=
    fun t ht x ↦ abs_exp_neg_mul_mul_le r (G := fun S ↦ max (K - S) 0)
      (fun _ hS ↦ abs_put_payoff_le K hS.le) ht x
  have h := stoppingValue_logState_eq hW (ae_of_all _ hpaths) brownian_filtered
    (ae_of_all _ continuous_brownian) (r - q - σ ^ 2 / 2) σ x hc.continuousOn hb
  rw [brownianAmericanPut, americanPutValue, americanPutValue]
  refine (stoppingValue_congr fun t _ ω ↦ ?_).trans (h.trans (stoppingValue_congr fun t _ ω ↦ ?_))
  · rw [putRewardAt_eq_discountedLogPayoff]
  · rw [putRewardAt_eq_discountedLogPayoff]

end MathFinLib.BlackScholes.AmericanPut.Stopping
