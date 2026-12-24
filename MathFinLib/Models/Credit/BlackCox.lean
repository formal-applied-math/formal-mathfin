/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.BarrierReflection
public import MathFinLib.Models.BlackScholes.RunningMinimumDrift
public import MathFinLib.Models.Credit.KMVMerton
public import MathFinLib.Probability.Brownian.ExitTime

/-!
# Black–Cox first-passage default

Merton's (1974) structural model (`Models/Credit/KMVMerton.lean`) lets the firm default only at
maturity, when the asset value `V_T` is below the debt `K`. Black and Cox (1976) let it default the
first time the asset value falls to a barrier `K e^{γ s}`. For a geometric Brownian motion
`V_s = V_0 exp((m − σ²/2)s + σ B_s)` the default probability before `T` is the Merton default
probability plus a reflection term:

  `P(∃ s ≤ T, V_s ≤ K e^{γ s}) = Φ(−d₂) + (K/V_0)^{2μ}· Φ(d₂′)`,

with `r = m − γ`, `μ = (r − σ²/2)/σ²`, `d₂ = d₂(V_0, K, r, σ, T)` and `d₂′ = d₂(K, V_0, r, σ, T)`
(the `d₂` of the reflected image). The first term is `kmvPD V_0 K r σ T`, the second is the barrier
reflection factor `barrierReflection V_0 K μ` (`Models/BlackScholes/BarrierReflection.lean`) times
`Φ(d₂′)`. The formula is the law of the running minimum of a Brownian motion with drift
(`MathFinLib.Contracts.BlackScholes.measure_exists_drift_le`), read through the logarithm.

## Main definitions

* `blackCoxPD`: the closed form `kmvPD + barrierReflection · Φ(d₂′)`.
* `blackCoxDefaultTime`: the infimum of the times when the asset value is at or below the barrier,
  attained for continuous paths that hit the barrier, and `⊤` if the hit set is empty.

## Main results

* `prob_exists_pathAssets_le_eq_blackCoxPD`: the probability that the geometric Brownian motion
  `pathAssets V_0 m σ B` reaches the barrier `K e^{γ s}` before `T` is
  `blackCoxPD V_0 K (m − γ) σ T`.
* `prob_exists_pathAssets_lt_eq_blackCoxPD`: the same for the strict inequality.
* `kmvPD_le_blackCoxPD`: first passage is at least as likely as default at maturity.
* `isStoppingTime_blackCoxDefaultTime`: the default time is a stopping time for any filtration to
  which `B` is adapted, when every path of `B` is continuous.
* `prob_blackCoxDefaultTime_le_eq_blackCoxPD`: the default time is at most `T` with probability
  `blackCoxPD V_0 K (m − γ) σ T`.
* `prob_lt_blackCoxDefaultTime_eq_one_sub_blackCoxPD`: the firm survives past `T` with probability
  `1 − blackCoxPD V_0 K (m − γ) σ T`.

## Scope

The barrier lies below the initial value (`K < V_0`) and the Brownian motion is the one the
asset is driven by, under the measure of the statement; its drift `m` is a parameter, so the
statement holds under the physical measure (`m` the real-world drift) and under the pricing measure
(`m = r`, the interest rate). Default is the event that the path reaches the barrier by `T`,
which for the default time `τ` is the event `τ ≤ T`; the law of `τ` is given through `P(τ ≤ T)`
at each `T > 0` (no density is derived), and no recovery or bond value is computed. The
stopping-time property asks for every path of `B` to be continuous; the probabilities need it
only almost surely.

## References

* [F. Black and J. C. Cox, *Valuing corporate securities: some effects of bond indenture
  provisions*][BlackCox1976]
* [R. C. Merton, *On the pricing of corporate debt: the risk structure of interest
  rates*][Merton1974]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §7.3

## Tags

Black–Cox model, first-passage default, structural credit model, barrier, running minimum,
geometric Brownian motion, MSC 91G40, MSC 60J65, JEL G33
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Contracts.BlackScholes

/-- **The Black–Cox default probability** of a firm with asset value `V_0`, barrier `K` below it
and net drift `r` (the asset drift less the growth rate of the barrier), volatility `σ` and
horizon `T`: the Merton default probability `kmvPD V_0 K r σ T = Φ(−d₂)` plus the reflection term
`barrierReflection V_0 K ((r − σ²/2)/σ²) · Φ(d₂(K, V_0, r, σ, T))`. -/
noncomputable def blackCoxPD (V_0 K r σ T : ℝ) : ℝ :=
  kmvPD V_0 K r σ T
    + barrierReflection V_0 K ((r - σ ^ 2 / 2) / σ ^ 2) * Phi (bsd2 K V_0 r σ T)

lemma blackCoxPD_nonneg (V_0 K r σ T : ℝ) : 0 ≤ blackCoxPD V_0 K r σ T :=
  add_nonneg (kmvPD_nonneg _ _ _ _ _) (mul_nonneg (Real.exp_pos _).le (Phi_nonneg _))

/-- **First passage is at least as likely as default at maturity.** -/
lemma kmvPD_le_blackCoxPD (V_0 K r σ T : ℝ) : kmvPD V_0 K r σ T ≤ blackCoxPD V_0 K r σ T :=
  le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Phi_nonneg _))

/-- The closed form of `blackCoxPD` in terms of the log-distance `log (V_0/K)` to the barrier. -/
lemma blackCoxPD_eq {V_0 K r σ T : ℝ} (hV : 0 < V_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    blackCoxPD V_0 K r σ T
      = Phi ((-Real.log (V_0 / K) - (r - σ ^ 2 / 2) * T) / (σ * Real.sqrt T))
        + Real.exp (-2 * (r - σ ^ 2 / 2) * Real.log (V_0 / K) / σ ^ 2)
          * Phi ((-Real.log (V_0 / K) + (r - σ ^ 2 / 2) * T) / (σ * Real.sqrt T)) := by
  have hlog : Real.log (K / V_0) = -Real.log (V_0 / K) := by
    rw [Real.log_div hK.ne' hV.ne', Real.log_div hV.ne' hK.ne']
    ring
  rw [blackCoxPD, kmvPD, kmvDistanceToDefault_eq_bsd2 _ _ _ _ _ hV hK, bsd2_eq hσ hT,
    bsd2_eq hσ hT, barrierReflection, hlog]
  have e1 : -((Real.log (V_0 / K) + (r - σ ^ 2 / 2) * T) / (σ * Real.sqrt T))
      = (-Real.log (V_0 / K) - (r - σ ^ 2 / 2) * T) / (σ * Real.sqrt T) := by ring
  have e2 : 2 * ((r - σ ^ 2 / 2) / σ ^ 2) * -Real.log (V_0 / K)
      = -2 * (r - σ ^ 2 / 2) * Real.log (V_0 / K) / σ ^ 2 := by ring
  rw [e1, e2]

/-- The geometric Brownian motion `S_0 exp((m − σ²/2)s + σx)` is at most the barrier `H e^{γ s}`
exactly when the Brownian part `(m − γ − σ²/2)s + σx` is at most `log (H/S_0)`. -/
lemma pathAssets_le_barrier_iff {S_0 H : ℝ} (hS : 0 < S_0) (hH : 0 < H) (m γ σ : ℝ) (s : ℝ≥0)
    (x : ℝ) :
    S_0 * Real.exp ((m - σ ^ 2 / 2) * s + σ * x) ≤ H * Real.exp (γ * s)
      ↔ (m - γ - σ ^ 2 / 2) * s + σ * x ≤ Real.log (H / S_0) := by
  rw [show (m - γ - σ ^ 2 / 2) * s + σ * x = ((m - σ ^ 2 / 2) * s + σ * x) - γ * s by ring,
    Real.le_log_iff_exp_le (div_pos hH hS), Real.exp_sub,
    div_le_div_iff₀ (Real.exp_pos _) hS]
  constructor <;> intro h <;> linarith

/-- The strict version of `pathAssets_le_barrier_iff`. -/
lemma pathAssets_lt_barrier_iff {S_0 H : ℝ} (hS : 0 < S_0) (hH : 0 < H) (m γ σ : ℝ) (s : ℝ≥0)
    (x : ℝ) :
    S_0 * Real.exp ((m - σ ^ 2 / 2) * s + σ * x) < H * Real.exp (γ * s)
      ↔ (m - γ - σ ^ 2 / 2) * s + σ * x < Real.log (H / S_0) := by
  rw [show (m - γ - σ ^ 2 / 2) * s + σ * x = ((m - σ ^ 2 / 2) * s + σ * x) - γ * s by ring,
    Real.lt_log_iff_exp_lt (div_pos hH hS), Real.exp_sub,
    div_lt_div_iff₀ (Real.exp_pos _) hS]
  constructor <;> intro h <;> linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The barrier rewrite shared by the non-strict and strict Black–Cox theorems: for a comparison
`R` (`≤` or `<`) that the geometric Brownian motion and the Brownian part with drift
`m − γ − σ²/2` satisfy together (`hiff`), the first-passage probability of the geometric
Brownian motion is `blackCoxPD`, once the drifted Brownian motion reaches `−log (V_0/K)` with the
closed-form probability (`hdrift`). -/
lemma toReal_measure_exists_pathAssets_eq_blackCoxPD {R : ℝ → ℝ → Prop} {V_0 K m γ σ : ℝ}
    {T : ℝ≥0} (hT : T ≠ 0) (hσ : 0 < σ) (hK : 0 < K) (hKV : K < V_0)
    (hiff : ∀ (s : ℝ≥0) (x : ℝ), R (V_0 * Real.exp ((m - σ ^ 2 / 2) * s + σ * x))
        (K * Real.exp (γ * s)) ↔ R ((m - γ - σ ^ 2 / 2) * s + σ * x) (Real.log (K / V_0)))
    (hdrift : μ {ω | ∃ s : ℝ≥0, s ≤ T ∧
        R ((m - γ - σ ^ 2 / 2) * s + σ * B s ω) (-Real.log (V_0 / K))}
      = ENNReal.ofReal (Phi ((-Real.log (V_0 / K) - (m - γ - σ ^ 2 / 2) * T) / (σ * Real.sqrt T))
          + Real.exp (-2 * (m - γ - σ ^ 2 / 2) * Real.log (V_0 / K) / σ ^ 2)
            * Phi ((-Real.log (V_0 / K) + (m - γ - σ ^ 2 / 2) * T) / (σ * Real.sqrt T)))) :
    (μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ R (pathAssets V_0 m σ B () s ω) (K * Real.exp (γ * s))}).toReal
      = blackCoxPD V_0 K (m - γ) σ T := by
  have hV : 0 < V_0 := hK.trans hKV
  have hTpos : (0 : ℝ) < T := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT)
  have hlog : Real.log (K / V_0) = -Real.log (V_0 / K) := by
    rw [Real.log_div hK.ne' hV.ne', Real.log_div hV.ne' hK.ne']
    ring
  have hset : {ω | ∃ s : ℝ≥0, s ≤ T ∧ R (pathAssets V_0 m σ B () s ω) (K * Real.exp (γ * s))}
      = {ω | ∃ s : ℝ≥0, s ≤ T ∧
          R ((m - γ - σ ^ 2 / 2) * s + σ * B s ω) (-Real.log (V_0 / K))} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [← hlog]
    exact hiff s (B s ω)
  rw [hset, hdrift, ENNReal.toReal_ofReal
    (add_nonneg (Phi_nonneg _) (mul_nonneg (Real.exp_pos _).le (Phi_nonneg _))),
    blackCoxPD_eq hV hK hσ hTpos]

/-- **Black–Cox first-passage default** (Black and Cox 1976). For a Brownian motion `B`, the
geometric Brownian motion `V_s = V_0 exp((m − σ²/2)s + σ B_s)` (`pathAssets V_0 m σ B`) and a
barrier `K e^{γ s}` below the starting value, the probability that `V` reaches the barrier by time
`T > 0` is `blackCoxPD V_0 K (m − γ) σ T`: the Merton default probability plus the reflection
term. -/
theorem prob_exists_pathAssets_le_eq_blackCoxPD (hB : IsBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {V_0 K m γ σ : ℝ} {T : ℝ≥0} (hT : T ≠ 0) (hσ : 0 < σ)
    (hK : 0 < K) (hKV : K < V_0) :
    (μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ pathAssets V_0 m σ B () s ω ≤ K * Real.exp (γ * s)}).toReal
      = blackCoxPD V_0 K (m - γ) σ T := by
  have hV : 0 < V_0 := hK.trans hKV
  have hb : 0 < Real.log (V_0 / K) := Real.log_pos ((one_lt_div hK).2 hKV)
  exact toReal_measure_exists_pathAssets_eq_blackCoxPD (R := (· ≤ ·)) hT hσ hK hKV
    (fun s x ↦ pathAssets_le_barrier_iff hV hK m γ σ s x)
    (measure_exists_drift_le hB hBmeas hσ hb hT)

/-- **Black–Cox first-passage default, strict barrier**: the probability that `V` goes strictly
below the barrier `K e^{γ s}` before `T` is the same `blackCoxPD V_0 K (m − γ) σ T`. -/
theorem prob_exists_pathAssets_lt_eq_blackCoxPD (hB : IsBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {V_0 K m γ σ : ℝ} {T : ℝ≥0} (hT : T ≠ 0) (hσ : 0 < σ)
    (hK : 0 < K) (hKV : K < V_0) :
    (μ {ω | ∃ s : ℝ≥0, s ≤ T ∧ pathAssets V_0 m σ B () s ω < K * Real.exp (γ * s)}).toReal
      = blackCoxPD V_0 K (m - γ) σ T := by
  have hV : 0 < V_0 := hK.trans hKV
  have hb : 0 < Real.log (V_0 / K) := Real.log_pos ((one_lt_div hK).2 hKV)
  exact toReal_measure_exists_pathAssets_eq_blackCoxPD (R := (· < ·)) hT hσ hK hKV
    (fun s x ↦ pathAssets_lt_barrier_iff hV hK m γ σ s x)
    (measure_exists_drift_lt hB hBmeas hσ hb hT)

/-! ### The default time -/

/-- **The Black–Cox default time** is the infimum of the times when the asset value
`V_s = V_0 exp((m − σ²/2)s + σ B_s)` (`pathAssets V_0 m σ B`) is at or below the barrier
`K e^{γ s}`. It is `⊤` if the hit set is empty, and the first hit is attained on continuous paths
with a nonempty hit set. -/
noncomputable def blackCoxDefaultTime (V_0 K m γ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun s ω ↦ pathAssets V_0 m σ B () s ω - K * Real.exp (γ * s)) (Set.Iic 0) 0

/-- On a continuous path, the asset value minus the barrier is continuous. -/
lemma continuous_pathAssets_sub_barrier {V_0 m σ K γ : ℝ} {ω : Ω}
    (hB : Continuous fun s ↦ B s ω) :
    Continuous fun s : ℝ≥0 ↦ pathAssets V_0 m σ B () s ω - K * Real.exp (γ * s) := by
  simp only [pathAssets]
  fun_prop

/-- At a time where `B` is measurable, so is the asset value minus the barrier. -/
lemma measurable_pathAssets_sub_barrier {m₀ : MeasurableSpace Ω} {V_0 m σ K γ : ℝ} {t : ℝ≥0}
    (hB : Measurable[m₀] (B t)) :
    Measurable[m₀] fun ω ↦ pathAssets V_0 m σ B () t ω - K * Real.exp (γ * t) := by
  simp only [pathAssets]
  fun_prop

/-- **Default by `T` is a path event.** On a continuous path the default time is at most `T`
exactly when the asset value is at or below the barrier at some time `s ≤ T`: the hit set is
closed, so the first hitting time is attained (`hittingAfter_le_iff_of_isClosed`). -/
lemma blackCoxDefaultTime_le_iff {V_0 m σ K γ : ℝ} {ω : Ω} (hB : Continuous fun s ↦ B s ω)
    (T : ℝ≥0) :
    blackCoxDefaultTime V_0 K m γ σ B ω ≤ (T : WithTop ℝ≥0)
      ↔ ∃ s : ℝ≥0, s ≤ T ∧ pathAssets V_0 m σ B () s ω ≤ K * Real.exp (γ * s) := by
  rw [blackCoxDefaultTime,
    hittingAfter_le_iff_of_isClosed isClosed_Iic (continuous_pathAssets_sub_barrier hB)]
  simp

/-- **The Black–Cox default time is a stopping time** for any filtration to which `B` is adapted,
when every path of `B` is continuous (`isStoppingTime_hittingAfter_of_isClosed`). -/
theorem isStoppingTime_blackCoxDefaultTime {𝓕 : Filtration ℝ≥0 mΩ} {V_0 K m γ σ : ℝ}
    (hBmeas : Adapted 𝓕 B) (hBcont : ∀ ω, Continuous fun s ↦ B s ω) :
    IsStoppingTime 𝓕 (blackCoxDefaultTime V_0 K m γ σ B) :=
  isStoppingTime_hittingAfter_of_isClosed
    (fun t ↦ measurable_pathAssets_sub_barrier (hBmeas t))
    (fun ω ↦ continuous_pathAssets_sub_barrier (hBcont ω)) isClosed_Iic

/-- **The law of the Black–Cox default time.** For a Brownian motion `B` and a barrier `K e^{γ s}`
below the starting value, the default time `τ` (`blackCoxDefaultTime`) satisfies
`P(τ ≤ T) = blackCoxPD V_0 K (m − γ) σ T` for `T > 0`. The paths of `B` are continuous almost
surely, and on those paths `{τ ≤ T}` is the first-passage event of
`prob_exists_pathAssets_le_eq_blackCoxPD`. -/
theorem prob_blackCoxDefaultTime_le_eq_blackCoxPD (hB : IsBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {V_0 K m γ σ : ℝ} {T : ℝ≥0} (hT : T ≠ 0) (hσ : 0 < σ)
    (hK : 0 < K) (hKV : K < V_0) :
    (μ {ω | blackCoxDefaultTime V_0 K m γ σ B ω ≤ (T : WithTop ℝ≥0)}).toReal
      = blackCoxPD V_0 K (m - γ) σ T := by
  rw [← prob_exists_pathAssets_le_eq_blackCoxPD hB hBmeas hT hσ hK hKV]
  congr 1
  refine measure_congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hB.cont] with ω hω
  exact blackCoxDefaultTime_le_iff hω T

/-- **The Black–Cox survival probability**: under the hypotheses of
`prob_blackCoxDefaultTime_le_eq_blackCoxPD`, the firm survives past `T` (`T < τ`, the paths that
never default, `τ = ⊤`, included) with probability `1 − blackCoxPD V_0 K (m − γ) σ T`. -/
theorem prob_lt_blackCoxDefaultTime_eq_one_sub_blackCoxPD (hB : IsBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {V_0 K m γ σ : ℝ} {T : ℝ≥0} (hT : T ≠ 0) (hσ : 0 < σ)
    (hK : 0 < K) (hKV : K < V_0) :
    (μ {ω | (T : WithTop ℝ≥0) < blackCoxDefaultTime V_0 K m γ σ B ω}).toReal
      = 1 - blackCoxPD V_0 K (m - γ) σ T := by
  have hnull : NullMeasurableSet {ω | blackCoxDefaultTime V_0 K m γ σ B ω ≤ (T : WithTop ℝ≥0)} μ :=
    nullMeasurableSet_hittingAfter_le
      (X := fun s ω ↦ pathAssets V_0 m σ B () s ω - K * Real.exp (γ * s))
      (fun t ↦ measurable_pathAssets_sub_barrier (hBmeas t))
      (hB.cont.mono fun _ ↦ continuous_pathAssets_sub_barrier) isClosed_Iic 0 T
  have hcompl : {ω | (T : WithTop ℝ≥0) < blackCoxDefaultTime V_0 K m γ σ B ω}
      = {ω | blackCoxDefaultTime V_0 K m γ σ B ω ≤ (T : WithTop ℝ≥0)}ᶜ := by
    ext ω
    exact (not_le (α := WithTop ℝ≥0)).symm
  rw [hcompl, ← measureReal_def, probReal_compl_eq_one_sub₀ hnull, measureReal_def,
    prob_blackCoxDefaultTime_le_eq_blackCoxPD hB hBmeas hT hσ hK hKV]

end MathFinLib
