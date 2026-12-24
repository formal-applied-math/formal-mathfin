/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.PricingMeasureUnique
public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Brownian.TiltedBrownianMaximum
public import MathFinLib.Probability.Gaussian.NormalQuantile

/-!
# The running minimum of a Brownian motion with drift

For a Brownian motion `B`, a drift `m` and a volatility `σ > 0`, the process `X_s = m s + σ B_s`
reaches the level `−b < 0` before time `T` with probability

  `Φ((−b − mT)/(σ√T)) + e^{−2mb/σ²} · Φ((−b + mT)/(σ√T))`

(`measure_exists_drift_le`). This is the law of the running minimum of a drifted Brownian motion,
`P(min_{s ≤ T} X_s ≤ −b)`.

The route is Girsanov's theorem for the constant market price of risk: under the Girsanov measure
`Q` of the drift `ν`, the driver `W_u + ν min(u, T)` is a Brownian motion
(`isBrownianReal_girsanovDriver`), and `μ` is `Q` tilted by `exp(ν Y_T − ν²T/2)`
(`withDensity_exp_constGirsanovMeasure`). The probability that a tilted Brownian motion reaches a
level is `ProbabilityTheory.IsBrownianReal.withDensity_exp_exists_ge`, a consequence of the joint
reflection identity. The strict-inequality version (`measure_exists_drift_lt`) follows by
continuity of the closed form in the level.

The joint law of the running extremum and later values follows from the same identity and the
independence of the increment after `t` (`map_restrict_exists_ge_add_drift`). On the event that a
level is reached by time `t`, the pair `(X_t, X_T)` has its own law where `X_t` is beyond the level,
plus an exponential weight times the law of the image, the same motion started at the reflected
point. `map_restrict_exists_drift_le` states it for `X_s = m s + σ B_s` and for the minimum or the
maximum, in one statement with a sign `η`.

## Main results

* `isBrownianReal_girsanovDriver`: the Girsanov driver is a Brownian motion with continuous
  paths under the Girsanov measure.
* `withDensity_exp_constGirsanovMeasure`: the original measure is the tilt of the Girsanov measure.
* `integral_on_crossing_add_drift`: the reflected terminal integral for functions vanishing at
  and above the crossing level.
* `map_restrict_exists_ge_add_drift_self`: the law of `W_T + ν T` on the event that `W_s + ν s`
  reaches `β ≥ 0` by time `T`.
* `map_restrict_exists_ge_add_drift`: the law of `(X_t, X_T)` on the event that `W_s + ν s` reaches
  `β ≥ 0` by time `t ≤ T`.
* `map_restrict_exists_drift_le`: the same for `m s + σ B_s`, with `σ ≠ 0`, and a level on either
  side of the start.
* `measure_exists_ge_add_drift`: `P(∃ s ≤ T, β ≤ W_s + ν s)` in closed form.
* `measure_exists_drift_le`, `measure_exists_drift_lt`: `P(∃ s ≤ T, m s + σ B_s ≤ −b)` and the
  strict version, in closed form.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.5.C
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §7.2.2

## Tags

running minimum, Brownian motion with drift, first passage, Girsanov theorem, barrier,
MSC 60J65, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open MathFinLib

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **The Girsanov driver is a Brownian motion.** Under the Girsanov measure of the constant
price of risk `θ` at the horizon `H`, the driver `W_u + θ min(u, H)` has Brownian finite-dimensional
laws (`isPreBrownianReal_girsanovDriver`) and continuous paths, the continuity passing from `μ` to
the absolutely continuous `Q`. -/
theorem isBrownianReal_girsanovDriver (hB : IsBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (θ : ℝ) (H : ℝ≥0) :
    IsBrownianReal (girsanovDriver W θ H)
      (constGirsanovMeasure hB.toIsPreBrownianReal hWmeas θ H) where
  toIsPreBrownianReal := isPreBrownianReal_girsanovDriver hB.toIsPreBrownianReal hWmeas θ H
  cont := (withDensity_absolutelyContinuous _ _).ae_le (by
    filter_upwards [hB.cont] with ω hω
    exact hω.add
      (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const))))

/-- **The original measure is the tilt of the Girsanov measure.** With `Y = W + θ min(·, T)` the
driver, `Q = μ.withDensity (exp(−θ W_T − θ²T/2))` and `exp(θ Y_T − θ²T/2) = exp(θ W_T + θ²T/2)`
are inverse densities, so `Q.withDensity (exp(θ Y_T − θ²T/2)) = μ`. -/
theorem withDensity_exp_constGirsanovMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ) (T : ℝ≥0) :
    (constGirsanovMeasure hW hWmeas θ T).withDensity
        (fun ω ↦ ENNReal.ofReal (Real.exp (θ * girsanovDriver W θ T T ω - θ ^ 2 * T / 2)))
      = μ := by
  have hf : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (-θ * W T ω - θ ^ 2 * (T : ℝ) / 2)) :=
    (Real.measurable_exp.comp ((measurable_const.mul (hWmeas T)).sub_const _)).ennreal_ofReal
  have hg : Measurable fun ω ↦
      ENNReal.ofReal (Real.exp (θ * girsanovDriver W θ T T ω - θ ^ 2 * T / 2)) :=
    (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_girsanovDriver hWmeas θ T T)).sub_const _)).ennreal_ofReal
  rw [constGirsanovMeasure_eq_withDensity_wald hW hWmeas θ T, ← withDensity_mul _ hf hg]
  have h1 : (fun ω ↦ ENNReal.ofReal (Real.exp (-θ * W T ω - θ ^ 2 * (T : ℝ) / 2)))
      * (fun ω ↦ ENNReal.ofReal
          (Real.exp (θ * girsanovDriver W θ T T ω - θ ^ 2 * T / 2))) = 1 := by
    funext ω
    simp only [Pi.mul_apply, Pi.one_apply, girsanovDriver, min_self]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have : -θ * W T ω - θ ^ 2 * (T : ℝ) / 2 + (θ * (W T ω + θ * (T : ℝ)) - θ ^ 2 * (T : ℝ) / 2)
        = 0 := by ring
    rw [this, Real.exp_zero, ENNReal.ofReal_one]
  rw [h1, withDensity_one]

/-- The terminal integral on the crossing event for a drifted Brownian motion. A terminal
function supported below the barrier is reflected and integrated against a Gaussian with
opposite drift, with weight `exp (2 * ν * β)`. -/
theorem integral_on_crossing_add_drift (hB : IsBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {T : ℝ≥0} (hT : T ≠ 0) (ν : ℝ) {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : Measurable f) (hzero : ∀ x, β ≤ x → f x = 0) :
    ∫ ω in {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ W s ω + ν * s}, f (W T ω + ν * T) ∂μ =
      Real.exp (2 * ν * β) * ∫ z, f (2 * β - z) ∂(gaussianReal (-ν * T) T) := by
  have h := (isBrownianReal_girsanovDriver hB hWmeas ν T).integral_on_crossing_withDensity_exp
    (measurable_girsanovDriver hWmeas ν T) hT ν hβ hf hzero
  rw [withDensity_exp_constGirsanovMeasure hB.toIsPreBrownianReal hWmeas ν T] at h
  have hset : {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ girsanovDriver W ν T s ω} =
      {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ W s ω + ν * s} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [girsanovDriver, min_eq_left hs]
  rw [hset] at h
  simpa only [girsanovDriver, min_self] using h

/-! ### The joint law of the running extremum and later values -/

/-- **The endpoint of a drifted Brownian motion on the crossing event.** Let `X_s = W_s + ν s` and
`β ≥ 0`. On the event that `X` reaches `β` by time `T`, the law of `X_T` is its law on `{X_T ≥ β}`
plus `e^{2νβ}` times the law of the image `2β + X_T` on `{2β + X_T < β}`. This is the step from the
reflection principle to `map_restrict_exists_ge_add_drift`, which adds a later date. -/
theorem map_restrict_exists_ge_add_drift_self (hB : IsBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (T : ℝ≥0) (ν : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (μ.restrict {ω | ∃ s ≤ T, β ≤ W s ω + ν * s}).map (fun ω ↦ W T ω + ν * T) =
      (μ.restrict {ω | β ≤ W T ω + ν * T}).map (fun ω ↦ W T ω + ν * T) +
        ENNReal.ofReal (Real.exp (2 * ν * β)) •
          (μ.restrict {ω | 2 * β + (W T ω + ν * T) < β}).map
            (fun ω ↦ 2 * β + (W T ω + ν * T)) := by
  have hX : Measurable fun ω ↦ W T ω + ν * T := (hWmeas T).add_const _
  have h0 : ∀ᵐ ω ∂μ, W 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hA : MeasurableSet {ω | β ≤ W T ω + ν * T} := measurableSet_le measurable_const hX
  have hA' : MeasurableSet {ω | 2 * β + (W T ω + ν * T) < β} :=
    measurableSet_lt (hX.const_add _) measurable_const
  refine Measure.ext fun B hBm ↦ ?_
  rw [add_apply, smul_apply, smul_eq_mul, Measure.map_apply hX hBm,
    Measure.map_apply hX hBm, Measure.map_apply (hX.const_add _) hBm,
    Measure.restrict_apply (hX hBm), Measure.restrict_apply (hX hBm),
    Measure.restrict_apply ((hX.const_add _) hBm)]
  rcases hβ.eq_or_lt with rfl | hβ
  · -- the barrier is the starting point: it is touched at once
    have hC : {ω | ∃ s ≤ T, (0 : ℝ) ≤ W s ω + ν * s} =ᵐ[μ] Set.univ := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [h0] with ω hω
      exact iff_of_true ⟨0, zero_le, by simp [hω]⟩ trivial
    rw [measure_congr ((Filter.EventuallyEqSet.refl _ _).inter hC), Set.inter_univ]
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, zero_add]
    rw [← measure_inter_add_sdiff _ hA]
    congr 2
    ext ω
    simp
  rcases eq_or_ne T 0 with rfl | hT
  · -- no time to cross
    have hnull {E : Set Ω} (h : ∀ ω ∈ E, W 0 ω ≠ 0) : μ E = 0 :=
      measure_mono_null (t := {ω | ¬ W 0 ω = 0}) h (ae_iff.1 h0)
    rw [hnull, hnull, hnull, mul_zero, add_zero]
    · rintro ω ⟨-, h⟩ h0
      simp only [Set.mem_ofPred_eq, h0, NNReal.coe_zero, mul_zero] at h
      linarith
    · rintro ω ⟨-, h⟩ h0
      simp only [Set.mem_ofPred_eq, h0, NNReal.coe_zero, mul_zero] at h
      linarith
    · rintro ω ⟨-, s, hs, h⟩ h0
      obtain rfl : s = 0 := le_antisymm hs zero_le
      simp only [h0, NNReal.coe_zero, mul_zero] at h
      linarith
  set C : Set Ω := {ω | ∃ s ≤ T, β ≤ W s ω + ν * s} with hCdef
  set D : Set ℝ := B ∩ Set.Iio β with hD
  have hDm : MeasurableSet D := hBm.inter measurableSet_Iio
  have h := integral_on_crossing_add_drift hB hWmeas hT ν hβ (f := D.indicator 1)
    (measurable_one.indicator hDm)
    fun x hx ↦ Set.indicator_of_notMem (fun h : x ∈ D ↦ (not_lt.2 hx) h.2) _
  -- the reflected law is that of the shifted endpoint
  have hlaw : HasLaw (fun ω ↦ W T ω + ν * T) (gaussianReal (ν * T) T) μ := by
    simpa only [zero_add] using gaussianReal_add_const (hB.hasLaw_eval T) (ν * T)
  have hneg : HasLaw (fun ω ↦ -(W T ω + ν * T)) (gaussianReal (-ν * T) T) μ := by
    rw [neg_mul]
    exact gaussianReal_neg hlaw
  have hfm : Measurable fun z : ℝ ↦ D.indicator (1 : ℝ → ℝ) (2 * β - z) :=
    (measurable_one.indicator hDm).comp (by fun_prop)
  rw [← hneg.integral_comp hfm.aestronglyMeasurable] at h
  have hL : ∫ ω in C, D.indicator (1 : ℝ → ℝ) (W T ω + ν * T) ∂μ
      = μ.real ((fun ω ↦ W T ω + ν * T) ⁻¹' D ∩ C) := by
    rw [← measureReal_restrict_apply (hX hDm), ← integral_indicator_one (hX hDm)]
    rfl
  have hR : ∫ ω, ((fun z : ℝ ↦ D.indicator (1 : ℝ → ℝ) (2 * β - z)) ∘
        fun ω ↦ -(W T ω + ν * T)) ω ∂μ
      = μ.real ((fun ω ↦ 2 * β + (W T ω + ν * T)) ⁻¹' D) := by
    rw [← integral_indicator_one ((hX.const_add _) hDm)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Function.comp, sub_neg_eq_add]
    rfl
  rw [hL, hR] at h
  have h' : μ ((fun ω ↦ W T ω + ν * T) ⁻¹' D ∩ C) = ENNReal.ofReal (Real.exp (2 * ν * β)) *
      μ ((fun ω ↦ 2 * β + (W T ω + ν * T)) ⁻¹' D) := by
    rw [← ofReal_measureReal, h, ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal]
  have e1 : (fun ω ↦ W T ω + ν * T) ⁻¹' B ∩ C ∩ {ω | β ≤ W T ω + ν * T}
      = (fun ω ↦ W T ω + ν * T) ⁻¹' B ∩ {ω | β ≤ W T ω + ν * T} := by
    ext ω
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, T, le_rfl, h.2⟩, h.2⟩⟩
  have e2 : ((fun ω ↦ W T ω + ν * T) ⁻¹' B ∩ C) \ {ω | β ≤ W T ω + ν * T}
      = (fun ω ↦ W T ω + ν * T) ⁻¹' D ∩ C := by
    ext ω
    simp only [hD, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le,
      Set.mem_Iio]
    tauto
  rw [← measure_inter_add_sdiff _ hA, e1, e2, h']
  rfl

/-- **The joint law of the running maximum and two values of a Brownian motion with drift.** Let
`X_s = W_s + ν s`, `β ≥ 0` and `t ≤ T`. On the event that `X` reaches `β` by time `t`, the law of
`(X_t, X_T)` is the sum of

* the law of `(X_t, X_T)` on `{X_t ≥ β}`, where the level has been reached for certain, and
* `e^{2νβ}` times the law of `(2β + X_t, 2β + X_T)` on `{2β + X_t < β}`: the **image**, the same
  motion started at the reflection `2β` of its starting point in the level.

As `β` and the set of values vary this determines the joint law of `max_{s ≤ t} X_s`, `X_t` and
`X_T`. At `T = t` it is the law of the terminal value and the running maximum. The level may be the
starting point (`β = 0`), and `t` may be `0`. -/
theorem map_restrict_exists_ge_add_drift (hB : IsBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) {t T : ℝ≥0} (htT : t ≤ T) (ν : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (μ.restrict {ω | ∃ s ≤ t, β ≤ W s ω + ν * s}).map
        (fun ω ↦ (W t ω + ν * t, W T ω + ν * T)) =
      (μ.restrict {ω | β ≤ W t ω + ν * t}).map (fun ω ↦ (W t ω + ν * t, W T ω + ν * T)) +
        ENNReal.ofReal (Real.exp (2 * ν * β)) •
          (μ.restrict {ω | 2 * β + (W t ω + ν * t) < β}).map
            (fun ω ↦ (2 * β + (W t ω + ν * t), 2 * β + (W T ω + ν * T))) := by
  let 𝓕 := Filtration.natural W fun t ↦ (hWmeas t).stronglyMeasurable
  have hW (s : ℝ≥0) : Measurable[𝓕 s] (W s) :=
    ((Filtration.stronglyAdapted_natural fun t ↦ (hWmeas t).stronglyMeasurable) s).measurable
  have hX (s : ℝ≥0) : Measurable[𝓕 s] fun ω ↦ W s ω + ν * s := (hW s).add_const _
  -- the increment after `t` is independent of the path up to `t`
  let Y (ω : Ω) := W T ω - W t ω + ν * (T - t)
  have hY : Measurable Y := ((hWmeas T).sub (hWmeas t)).add_const _
  have hind : Indep (MeasurableSpace.comap Y inferInstance) (𝓕 t) μ := by
    refine indep_of_indep_of_le_left (shift_indep_natural hB.toIsPreBrownianReal hWmeas t) ?_
    have hYc : Y = (fun w : ℝ≥0 → ℝ ↦ w (T - t) + ν * (T - t)) ∘
        fun ω (s : ℝ≥0) ↦ W (t + s) ω - W t ω := by
      ext ω
      simp only [Y, Function.comp, add_tsub_cancel_of_le htT]
    rw [hYc, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((measurable_pi_apply (T - t)).add_const _).comap_le
  obtain ⟨A, hA, hCA⟩ := exists_measurableSet_ae_eq_exists_le_mem (μ := μ) hX
    (by filter_upwards [hB.cont] with ω hω; fun_prop) (s := Set.Ici β) isClosed_Ici t
  have hG : Measurable fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2) := by fun_prop
  -- on an event of the past the pair is the image of a product law
  have key {E A : Set Ω} {c : ℝ} (hA : MeasurableSet[𝓕 t] A) (hEA : E =ᵐ[μ] A) :
      (μ.restrict E).map (fun ω ↦ (c + (W t ω + ν * t), c + (W T ω + ν * T))) =
        (((μ.restrict E).map fun ω ↦ c + (W t ω + ν * t)).prod (μ.map Y)).map
          fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2) := by
    have hZ : Measurable[𝓕 t] fun ω ↦ c + (W t ω + ν * t) := (hX t).const_add c
    rw [Measure.restrict_congr_set hEA,
      ← map_restrict_prodMk_of_indep (𝓕.le t) hZ hY.aemeasurable hind hA,
      Measure.map_map hG ((hZ.mono (𝓕.le t) le_rfl).prodMk hY)]
    congr 1
    ext ω <;> simp only [Function.comp, Y]
    ring
  have hself := map_restrict_exists_ge_add_drift_self hB hWmeas t ν hβ
  have k1 := key (c := 0) hA hCA
  have k2 := key (c := 0) (measurableSet_le measurable_const (hX t))
    (Filter.EventuallyEqSet.refl _ {ω | β ≤ W t ω + ν * t})
  have k3 := key (c := 2 * β)
    (measurableSet_lt ((hX t).const_add (2 * β)) (measurable_const (a := β)))
    (Filter.EventuallyEqSet.refl _ {ω | 2 * β + (W t ω + ν * t) < β})
  simp only [zero_add] at k1 k2
  rw [k2, k3, ← Measure.map_smul _ hG.aemeasurable, ← Measure.prod_smul_left,
    ← Measure.map_add _ _ hG, ← Measure.add_prod, ← hself]
  exact k1

/-- **The joint law for the running maximum and for the running minimum.** Let
`X_s = m s + σ W_s` with `σ ≠ 0`, `t ≤ T`, and let `a` be a level at or below the starting point `0`
(`η = 1`, the running minimum) or at or above it (`η = -1`, the running maximum). On the event that
`X` reaches `a` by time `t`, the law of `(X_t, X_T)` is the sum of its law on the event that `X_t`
is at or beyond `a`, and of `e^{2ma/σ²}` times the law of the image `(2a + X_t, 2a + X_T)` on the
event that `2a + X_t` is strictly on the side of `a` where `X` started. This is
`map_restrict_exists_ge_add_drift` for the Brownian motion `∓W` and the drift `∓m/|σ|`. -/
theorem map_restrict_exists_drift_le (hB : IsBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {t T : ℝ≥0} (htT : t ≤ T) {η m σ a : ℝ} (hη : η = 1 ∨ η = -1) (hσ : σ ≠ 0) (ha : η * a ≤ 0) :
    (μ.restrict {ω | ∃ s ≤ t, η * (m * s + σ * W s ω) ≤ η * a}).map
        (fun ω ↦ (m * t + σ * W t ω, m * T + σ * W T ω)) =
      (μ.restrict {ω | η * (m * t + σ * W t ω) ≤ η * a}).map
          (fun ω ↦ (m * t + σ * W t ω, m * T + σ * W T ω)) +
        ENNReal.ofReal (Real.exp (2 * m * a / σ ^ 2)) •
          (μ.restrict {ω | η * a < η * (2 * a + (m * t + σ * W t ω))}).map
            (fun ω ↦ (2 * a + (m * t + σ * W t ω), 2 * a + (m * T + σ * W T ω))) := by
  have hs : 0 < |σ| := abs_pos.2 hσ
  have hηη : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  -- `X = k (V + ν s)` for the Brownian motion `V = c W`, `c = ±1`, and a negative multiple of `η`
  set c : ℝ := -(η * (σ / |σ|)) with hc
  have hc1 : c = 1 ∨ c = -1 := by
    rcases hη with rfl | rfl <;> rcases abs_choice σ with h | h <;> rw [hc, h] <;>
      simp [hσ]
  set V : ℝ≥0 → Ω → ℝ := fun s ω ↦ c * W s ω with hVdef
  have hV : IsBrownianReal V μ := by
    rcases hc1 with h | h
    · simpa [V, h] using hB
    · simpa [V, h, Pi.neg_def] using hB.neg
  have hVm (s : ℝ≥0) : Measurable (V s) := (hWmeas s).const_mul c
  set ν : ℝ := -(η * m / |σ|) with hν
  set β : ℝ := -(η * a / |σ|) with hβ
  have hβ0 : 0 ≤ β := by
    rw [hβ, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg ha hs.le
  set k : ℝ := -(η * |σ|) with hk
  have hX (s : ℝ≥0) (ω : Ω) : k * (V s ω + ν * s) = m * s + σ * W s ω := by
    simp only [hVdef, hc, hν, hk]
    field_simp
    linear_combination (m * s + σ * W s ω) * hηη
  have ha' : k * β = a := by
    simp only [hβ, hk]
    field_simp
    linear_combination a * hηη
  have hηk : η * k = -|σ| := by
    simp only [hk]
    linear_combination -|σ| * hηη
  have hle (x y : ℝ) : η * (k * x) ≤ η * (k * y) ↔ y ≤ x := by
    rw [← mul_assoc, ← mul_assoc, hηk, neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hs]
  have hexp : 2 * ν * β = 2 * m * a / σ ^ 2 := by
    simp only [hν, hβ]
    rw [← sq_abs σ]
    field_simp
    linear_combination m * a * hηη
  have h := congrArg (Measure.map fun p : ℝ × ℝ ↦ (k * p.1, k * p.2))
    (map_restrict_exists_ge_add_drift hV hVm htT ν hβ0)
  have hF : Measurable fun p : ℝ × ℝ ↦ (k * p.1, k * p.2) := by fun_prop
  have hp (d : ℝ) : Measurable fun ω ↦ (d + (V t ω + ν * t), d + (V T ω + ν * T)) :=
    (((hVm t).add_const _).const_add d).prodMk (((hVm T).add_const _).const_add d)
  have hp0 := hp 0
  simp only [zero_add] at hp0
  rw [Measure.map_add _ _ hF, Measure.map_smul _ hF.aemeasurable, Measure.map_map hF hp0,
    Measure.map_map hF hp0, Measure.map_map hF (hp (2 * β))] at h
  have himg (s : ℝ≥0) (ω : Ω) :
      k * (2 * β + (V s ω + ν * s)) = 2 * a + (m * s + σ * W s ω) := by
    rw [mul_add, hX, ← ha']
    ring
  simp only [Function.comp_def, hX, himg, hexp] at h
  have e1 : {ω | ∃ s ≤ t, β ≤ V s ω + ν * s}
      = {ω | ∃ s ≤ t, η * (m * s + σ * W s ω) ≤ η * a} := by
    ext ω
    exact exists_congr fun s ↦ and_congr_right fun _ ↦ by rw [← hX, ← ha', hle]
  have e2 : {ω | β ≤ V t ω + ν * t} = {ω | η * (m * t + σ * W t ω) ≤ η * a} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← hX, ← ha', hle]
  have e3 : {ω | 2 * β + (V t ω + ν * t) < β}
      = {ω | η * a < η * (2 * a + (m * t + σ * W t ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have h := hle (2 * β + (V t ω + ν * t)) β
    rw [himg, ha'] at h
    rw [← not_le, ← not_le, h]
  rwa [e1, e2, e3] at h

/-- **The running maximum of a Brownian motion with drift.** For a Brownian motion `W` with
measurable sections, a drift `ν`, `T > 0` and a level `β > 0`,

  `P(∃ s ≤ T, β ≤ W_s + ν s) = Φ((νT − β)/√T) + e^{2νβ} · Φ((−νT − β)/√T)`.

Girsanov removes the drift (`isBrownianReal_girsanovDriver`), and the probability that the
resulting Brownian motion, tilted back by `exp(ν Y_T − ν²T/2)`, reaches `β` is
`IsBrownianReal.withDensity_exp_exists_ge`. -/
theorem measure_exists_ge_add_drift (hB : IsBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {T : ℝ≥0} (hT : T ≠ 0) (ν : ℝ) {β : ℝ} (hβ : 0 < β) :
    μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ W s ω + ν * s}
      = ENNReal.ofReal (Phi ((ν * T - β) / Real.sqrt T)
          + Real.exp (2 * ν * β) * Phi ((-ν * T - β) / Real.sqrt T)) := by
  have h := (isBrownianReal_girsanovDriver hB hWmeas ν T).withDensity_exp_exists_ge
    (measurable_girsanovDriver hWmeas ν T) hT ν hβ
  rw [withDensity_exp_constGirsanovMeasure hB.toIsPreBrownianReal hWmeas ν T] at h
  have hset : {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ W s ω + ν * s}
      = {ω | ∃ s : ℝ≥0, s ≤ T ∧ β ≤ girsanovDriver W ν T s ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
    rw [girsanovDriver, min_eq_left hs]
  rw [hset]
  exact h

/-- **The strict version of `measure_exists_ge_add_drift`.** The events `{∃ s ≤ T, β + 1/(n+1) ≤
W_s + ν s}` increase to `{∃ s ≤ T, β < W_s + ν s}`, and the closed form is continuous in the
level. -/
theorem measure_exists_gt_add_drift (hB : IsBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {T : ℝ≥0} (hT : T ≠ 0) (ν : ℝ) {β : ℝ} (hβ : 0 < β) :
    μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ β < W s ω + ν * s}
      = ENNReal.ofReal (Phi ((ν * T - β) / Real.sqrt T)
          + Real.exp (2 * ν * β) * Phi ((-ν * T - β) / Real.sqrt T)) := by
  let F : ℝ → ℝ := fun b ↦ Phi ((ν * T - b) / Real.sqrt T)
    + Real.exp (2 * ν * b) * Phi ((-ν * T - b) / Real.sqrt T)
  have hF : Continuous F := by fun_prop
  let A : ℕ → Set Ω := fun n ↦
    {ω | ∃ s : ℝ≥0, s ≤ T ∧ β + 1 / ((n : ℝ) + 1) ≤ W s ω + ν * s}
  have hAmono : Monotone A := by
    intro i j hij ω hω
    obtain ⟨s, hs, h⟩ := (show ∃ s : ℝ≥0, s ≤ T ∧ β + 1 / ((i : ℝ) + 1) ≤ W s ω + ν * s from hω)
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact ⟨s, hs, by linarith⟩
  have hAunion : (⋃ n, A n) = {ω | ∃ s : ℝ≥0, s ≤ T ∧ β < W s ω + ν * s} := by
    ext ω
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, s, hs, h⟩
      refine ⟨s, hs, ?_⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨s, hs, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, s, hs, by linarith⟩
  have hAval : ∀ n, μ (A n) = ENNReal.ofReal (F (β + 1 / ((n : ℝ) + 1))) := fun n ↦
    measure_exists_ge_add_drift hB hWmeas hT ν (by positivity)
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hAmono
  rw [hAunion] at h1
  have h2 : Tendsto (fun n : ℕ ↦ μ (A n)) atTop (𝓝 (ENNReal.ofReal (F β))) := by
    simp_rw [hAval]
    refine ENNReal.tendsto_ofReal ((hF.tendsto β).comp ?_)
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_nhds_unique h1 h2

/-- **The running minimum of a Brownian motion with drift.** For a Brownian motion `B` with
measurable sections, `σ > 0`, `b > 0` and `T > 0`, the process `m s + σ B_s` reaches `−b` by
time `T` with probability

  `Φ((−b − mT)/(σ√T)) + e^{−2mb/σ²} · Φ((−b + mT)/(σ√T))`.

This is `measure_exists_ge_add_drift` for the Brownian motion `−B` and the drift `−m/σ`, at the
level `b/σ`. -/
theorem measure_exists_drift_le (hB : IsBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {σ m b : ℝ} (hσ : 0 < σ) (hb : 0 < b) {T : ℝ≥0} (hT : T ≠ 0) :
    μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ m * s + σ * W s ω ≤ -b}
      = ENNReal.ofReal (Phi ((-b - m * T) / (σ * Real.sqrt T))
          + Real.exp (-2 * m * b / σ ^ 2) * Phi ((-b + m * T) / (σ * Real.sqrt T))) := by
  have hsq : Real.sqrt T ≠ 0 :=
    (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT))).ne'
  have hσ' : σ ≠ 0 := hσ.ne'
  have h := measure_exists_ge_add_drift hB.neg (fun t ↦ (hWmeas t).neg) hT (-m / σ)
    (show 0 < b / σ from div_pos hb hσ)
  have hset : {ω | ∃ s : ℝ≥0, s ≤ T ∧ m * s + σ * W s ω ≤ -b}
      = {ω | ∃ s : ℝ≥0, s ≤ T ∧ b / σ ≤ (-W) s ω + (-m / σ) * s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [div_le_iff₀ hσ]
    have hν : -m / σ * σ = -m := by field_simp
    have : (-W s ω + -m / σ * s) * σ = -(σ * W s ω) - m * s := by
      linear_combination (s : ℝ) * hν
    rw [this]
    constructor <;> intro h <;> linarith
  rw [hset, h]
  have e1 : (-m / σ * T - b / σ) / Real.sqrt T = (-b - m * T) / (σ * Real.sqrt T) := by
    field_simp
    ring
  have e2 : (-(-m / σ) * T - b / σ) / Real.sqrt T = (-b + m * T) / (σ * Real.sqrt T) := by
    field_simp
    ring
  have e3 : 2 * (-m / σ) * (b / σ) = -2 * m * b / σ ^ 2 := by
    field_simp
  rw [e1, e2, e3]

/-- **The strict version of `measure_exists_drift_le`**: the probability that `m s + σ B_s` goes
strictly below `−b` before `T` is the same closed form. -/
theorem measure_exists_drift_lt (hB : IsBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {σ m b : ℝ} (hσ : 0 < σ) (hb : 0 < b) {T : ℝ≥0} (hT : T ≠ 0) :
    μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ m * s + σ * W s ω < -b}
      = ENNReal.ofReal (Phi ((-b - m * T) / (σ * Real.sqrt T))
          + Real.exp (-2 * m * b / σ ^ 2) * Phi ((-b + m * T) / (σ * Real.sqrt T))) := by
  have hsq : Real.sqrt T ≠ 0 :=
    (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT))).ne'
  have hσ' : σ ≠ 0 := hσ.ne'
  have h := measure_exists_gt_add_drift hB.neg (fun t ↦ (hWmeas t).neg) hT (-m / σ)
    (show 0 < b / σ from div_pos hb hσ)
  have hset : {ω | ∃ s : ℝ≥0, s ≤ T ∧ m * s + σ * W s ω < -b}
      = {ω | ∃ s : ℝ≥0, s ≤ T ∧ b / σ < (-W) s ω + (-m / σ) * s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [div_lt_iff₀ hσ]
    have hν : -m / σ * σ = -m := by field_simp
    have : (-W s ω + -m / σ * s) * σ = -(σ * W s ω) - m * s := by
      linear_combination (s : ℝ) * hν
    rw [this]
    constructor <;> intro h <;> linarith
  rw [hset, h]
  have e1 : (-m / σ * T - b / σ) / Real.sqrt T = (-b - m * T) / (σ * Real.sqrt T) := by
    field_simp
    ring
  have e2 : (-(-m / σ) * T - b / σ) / Real.sqrt T = (-b + m * T) / (σ * Real.sqrt T) := by
    field_simp
    ring
  have e3 : 2 * (-m / σ) * (b / σ) = -2 * m * b / σ ^ 2 := by
    field_simp
  rw [e1, e2, e3]

end MathFinLib.Contracts.BlackScholes
