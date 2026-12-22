/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PricingMeasureUnique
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

## Main results

* `isBrownianReal_girsanovDriver`: the Girsanov driver is a Brownian motion with continuous
  paths under the Girsanov measure.
* `withDensity_exp_constGirsanovMeasure`: the original measure is the tilt of the Girsanov measure.
* `integral_on_crossing_add_drift`: the reflected terminal integral for functions vanishing at
  and above the crossing level.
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
    simp only [Set.mem_setOf_eq]
    exact exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [girsanovDriver, min_eq_left hs]
  rw [hset] at h
  simpa only [girsanovDriver, min_self] using h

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
    simp only [Set.mem_setOf_eq]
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
    simp only [A, Set.mem_iUnion, Set.mem_setOf_eq]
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
    simp only [Set.mem_setOf_eq, Pi.neg_apply]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [div_le_iff₀ hσ]
    have hν : -m / σ * σ = -m := by field_simp
    have : (-W s ω + -m / σ * s) * σ = -(σ * W s ω) - m * s := by
      linear_combination (s : ℝ) * hν
    rw [this]
    constructor <;> intro h <;> linarith
  rw [hset, h]
  have e1 : (-m / σ * T - b / σ) / Real.sqrt T = (-b - m * T) / (σ * Real.sqrt T) := by
    field_simp <;> ring
  have e2 : (-(-m / σ) * T - b / σ) / Real.sqrt T = (-b + m * T) / (σ * Real.sqrt T) := by
    field_simp <;> ring
  have e3 : 2 * (-m / σ) * (b / σ) = -2 * m * b / σ ^ 2 := by
    field_simp <;> ring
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
    simp only [Set.mem_setOf_eq, Pi.neg_apply]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [div_lt_iff₀ hσ]
    have hν : -m / σ * σ = -m := by field_simp
    have : (-W s ω + -m / σ * s) * σ = -(σ * W s ω) - m * s := by
      linear_combination (s : ℝ) * hν
    rw [this]
    constructor <;> intro h <;> linarith
  rw [hset, h]
  have e1 : (-m / σ * T - b / σ) / Real.sqrt T = (-b - m * T) / (σ * Real.sqrt T) := by
    field_simp <;> ring
  have e2 : (-(-m / σ) * T - b / σ) / Real.sqrt T = (-b + m * T) / (σ * Real.sqrt T) := by
    field_simp <;> ring
  have e3 : 2 * (-m / σ) * (b / σ) = -2 * m * b / σ ^ 2 := by
    field_simp <;> ring
  rw [e1, e2, e3]

end MathFinLib.Contracts.BlackScholes
