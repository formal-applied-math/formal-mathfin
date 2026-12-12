/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFin.Probability.Brownian.BrownianStrongMarkov
public import MathFin.Probability.Brownian.ExitTime
public import MathFin.Probability.Brownian.ReflectionPrinciple
public import MathFin.Probability.Gaussian.NormalQuantile

/-!
# First-passage times of Brownian motion

The first-passage time of a Brownian motion `X` to a level `a` is the hitting time
`τ_a = hittingAfter X (Set.Ici a) 0`: the infimum of the times when `X ≥ a`, and `⊤` if there are
none. On a continuous path that reaches `a` it is the first such time, and the path equals `a`
there when it starts below `a`. This file proves two classical facts about it.

A Brownian motion reaches every level: by the reflection principle
`P(τ_a ≤ t) = 2 · P(X_t ≥ a) = 2 Φ(−a/√t)`, which tends to `2 Φ(0) = 1`.

The first-passage times have independent, stationary increments. For levels `a > 0` and `b ≥ 0`,
the extra time `τ_{a+b} − τ_a` needed to climb from `a` to `a + b` is independent of the
stopping-time σ-algebra `𝓕_{τ_a}` and has the law of `τ_b`. This is an application of the strong
Markov property (`strong_markov_natural`): after `τ_a` the path is `a` plus a new Brownian motion
independent of the past, and it climbs `b` more in the time a Brownian motion takes to reach `b`.

## Main definitions

* `reachSet b t`: the paths that reach `[b, ∞)` by time `t`, written through rational times so that
  the set is measurable on the product σ-algebra of the path space.

## Main results

* `IsBrownianReal.ae_hittingAfter_Ici_ne_top`: a Brownian motion reaches every level `a > 0`
  almost surely, `τ_a < ∞` a.s.
* `measure_hittingAfter_Ici_le_eq`: `P(τ_a ≤ t) = 2 Φ(−a/√t)` for `t > 0`.
* `measure_inter_hittingAfter_Ici_add_le`: **independent, stationary increments of the
  first-passage times**: for `A ∈ 𝓕_{τ_a}` and every `t`,
  `P(A ∩ {τ_{a+b} ≤ τ_a + t}) = P(A) · P(τ_b ≤ t)`.

## Scope

Reaching a level and its law need only `IsBrownianReal` (paths continuous almost surely). The
increments theorem uses the natural filtration of `X` and asks for paths continuous everywhere,
so that `τ_a` is a stopping time; `X 0 = 0` is still only almost sure. The increment is stated as
`τ_{a+b} ≤ τ_a + t` in `WithTop ℝ≥0`, which avoids subtraction there; the event `A = Ω` gives the
law alone.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.6
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor]

## Tags

first-passage time, hitting time, strong Markov property, Brownian motion, recurrence,
independent increments, MSC 60J65, MSC 60G40
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-! ### Reaching a level -/

/-- A continuous path reaches `[a, ∞)` by time `t` exactly when it is at least `a` somewhere in
`[0, t]`. -/
lemma hittingAfter_Ici_le_iff {ω : Ω} (hX : Continuous fun t ↦ X t ω) (a : ℝ) (t : ℝ≥0) :
    hittingAfter X (Set.Ici a) 0 ω ≤ (t : WithTop ℝ≥0) ↔ ∃ s ≤ t, a ≤ X s ω := by
  rw [hittingAfter_le_iff_of_isClosed isClosed_Ici hX]
  simp

/-- **The law of the first-passage time.** `P(τ_a ≤ t) = 2 Φ(−a/√t)` for a level `a > 0` and a
time `t > 0`, by the reflection principle. -/
theorem measure_hittingAfter_Ici_le_eq (hB : IsBrownianReal X P) {a : ℝ} (ha : 0 < a)
    {t : ℝ≥0} (ht : t ≠ 0) :
    P {ω | hittingAfter X (Set.Ici a) 0 ω ≤ (t : WithTop ℝ≥0)}
      = 2 * ENNReal.ofReal (Phi (-a / Real.sqrt t)) := by
  have hset : {ω | hittingAfter X (Set.Ici a) 0 ω ≤ (t : WithTop ℝ≥0)}
      =ᵐ[P] {ω | ∃ s ≤ t, a ≤ X s ω} := by
    filter_upwards [hB.cont] with ω hω
    exact hittingAfter_Ici_le_iff hω a t
  rw [measure_congr hset, hB.reflection_principle ha,
    (hB.hasLaw_eval t).measure_eq (p := fun x ↦ a ≤ x) measurableSet_Ici,
    show {x : ℝ | a ≤ x} = Set.Ici a from rfl, gaussianReal_Ici_eq_ofReal_Phi ht, zero_sub]

/-- **A Brownian motion reaches every level.** For `a > 0` the first-passage time
`τ_a = hittingAfter X (Set.Ici a) 0` is finite almost surely: `P(τ_a ≤ t) = 2 Φ(−a/√t)` tends to
`2 Φ(0) = 1` as `t → ∞`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.ae_hittingAfter_Ici_ne_top
    (hB : IsBrownianReal X P) (hX : ∀ t, Measurable (X t)) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, hittingAfter X (Set.Ici a) 0 ω ≠ ⊤ := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- `P(τ_a = ⊤) ≤ 1 − P(τ_a ≤ n + 1) = ofReal (1 − 2 Φ(−a/√(n+1)))`
  have hle (n : ℕ) : P {ω | hittingAfter X (Set.Ici a) 0 ω = ⊤}
      ≤ ENNReal.ofReal (1 - 2 * Phi (-a / Real.sqrt (n + 1))) := by
    set t : ℝ≥0 := n + 1
    have hsub : {ω | hittingAfter X (Set.Ici a) 0 ω = ⊤}
        ⊆ {ω | hittingAfter X (Set.Ici a) 0 ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
      intro ω hω h
      simp only [Set.mem_ofPred_eq] at hω h
      rw [hω] at h
      exact absurd h (not_le.2 (WithTop.coe_lt_top t))
    refine (measure_mono hsub).trans_eq ?_
    rw [prob_compl_eq_one_sub₀
        (nullMeasurableSet_hittingAfter_le hX hB.cont isClosed_Ici t),
      measure_hittingAfter_Ici_le_eq hB ha (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_sub _ (by have := Phi_nonneg (-a / Real.sqrt t); positivity)]
    simp [t]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 2 * Phi (-a / Real.sqrt (n + 1))))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h0 : Tendsto (fun n : ℕ ↦ -a / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have := ((continuous_Phi.tendsto 0).comp h0).const_mul 2 |>.const_sub 1
      |> ENNReal.tendsto_ofReal
    simpa [Phi_zero] using this
  rw [ae_iff]
  simpa using le_antisymm (ge_of_tendsto' hlim hle) bot_le

/-! ### Independent, stationary increments -/

/-- The first-passage time of a continuous process to `[a, ∞)` is a stopping time of its natural
filtration. -/
lemma isStoppingTime_hittingAfter_Ici (hX : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) (a : ℝ) :
    IsStoppingTime (Filtration.natural X fun t ↦ (hX t).stronglyMeasurable)
      (hittingAfter X (Set.Ici a) 0) :=
  isStoppingTime_hittingAfter_of_isClosed
    (fun t ↦ (Filtration.stronglyAdapted_natural (fun t ↦ (hX t).stronglyMeasurable) t).measurable)
    hcont isClosed_Ici

/-- The paths of `ℝ≥0 → ℝ` that reach `[b, ∞)` by time `t`, written through rational times so that
the set is measurable on the product σ-algebra. On a continuous path it is the event
`∃ s ≤ t, b ≤ w s` (`mem_reachSet_iff`). -/
def reachSet (b : ℝ) (t : ℝ≥0) : Set (ℝ≥0 → ℝ) :=
  {w | ∀ m : ℕ, ∃ q : ℚ, Real.toNNReal q ≤ t ∧
    Metric.infDist (w (Real.toNNReal q)) (Set.Ici b) < 1 / (m + 1)}

/-- `reachSet b t` is measurable on the product σ-algebra of the path space. -/
lemma measurableSet_reachSet (b : ℝ) (t : ℝ≥0) : MeasurableSet (reachSet b t) :=
  measurableSet_forall_infDist_lt (X := fun s (w : ℝ≥0 → ℝ) ↦ w s) _ t
    fun s _ ↦ measurable_pi_apply s

/-- A continuous path is in `reachSet b t` exactly when it is at least `b` somewhere in `[0, t]`. -/
lemma mem_reachSet_iff {w : ℝ≥0 → ℝ} (hw : Continuous w) (b : ℝ) (t : ℝ≥0) :
    w ∈ reachSet b t ↔ ∃ s ≤ t, b ≤ w s :=
  (hittingAfter_le_iff_forall_infDist_lt (X := fun s (w : ℝ≥0 → ℝ) ↦ w s) isClosed_Ici
    Set.nonempty_Ici hw t).symm.trans
      (hittingAfter_Ici_le_iff (X := fun s (w : ℝ≥0 → ℝ) ↦ w s) hw b t)

/-- At a finite first-passage time to a closed set, a continuous path is in the set. -/
lemma mem_of_hittingAfter_eq {s : Set ℝ} (hs : IsClosed s) {ω : Ω}
    (hX : Continuous fun t ↦ X t ω) {σ : ℝ≥0} (hσ : hittingAfter X s 0 ω = σ) : X σ ω ∈ s := by
  obtain ⟨u, ⟨-, huσ⟩, hu⟩ := (hittingAfter_le_iff_of_isClosed hs hX 0 σ).1 hσ.le
  obtain rfl : u = σ := huσ.antisymm <| not_lt.1 fun h ↦
    notMem_of_lt_hittingAfter (hσ ▸ WithTop.coe_lt_coe.2 h) zero_le hu
  exact hu

/-- **The path after the first passage.** On a continuous path with `X 0 < a`, the time to reach
`a + b` is at most `τ_a + t` exactly when the path restarted at `τ_a` reaches `b` by time `t`. -/
lemma hittingAfter_Ici_add_le_iff {ω : Ω} (hX : Continuous fun t ↦ X t ω) {a b : ℝ}
    (hb : 0 ≤ b) (h0 : X 0 ω < a) {σ : ℝ≥0} (hσ : hittingAfter X (Set.Ici a) 0 ω = σ)
    (t : ℝ≥0) :
    hittingAfter X (Set.Ici (a + b)) 0 ω ≤ ((σ + t : ℝ≥0) : WithTop ℝ≥0) ↔
      ∃ s ≤ t, b ≤ randomShift X (fun _ ↦ σ) ω s := by
  -- before `τ_a` the path is below `a`; at `τ_a` it equals `a`
  have hbelow (u : ℝ≥0) (hu : u < σ) : X u ω < a :=
    not_le.1 (notMem_of_lt_hittingAfter (hσ ▸ WithTop.coe_lt_coe.2 hu) zero_le)
  have hXσ : X σ ω = a := by
    refine le_antisymm ?_ (mem_of_hittingAfter_eq isClosed_Ici hX hσ)
    rcases (zero_le : (0 : ℝ≥0) ≤ σ).eq_or_lt with h | h
    · exact h ▸ h0.le
    · have hcl : closure (Set.Iio σ) ⊆ {u | X u ω ≤ a} :=
        (isClosed_le hX continuous_const).closure_subset_iff.2 fun u hu ↦ (hbelow u hu).le
      exact hcl (by rw [closure_Iio' (a := σ) ⟨0, h⟩]; exact Set.mem_Iic.2 le_rfl)
  rw [hittingAfter_Ici_le_iff hX]
  simp only [randomShift, hXσ, le_sub_iff_add_le']
  constructor
  · rintro ⟨u, hu, hau⟩
    have hσu : σ ≤ u := not_lt.1 fun h ↦ by linarith [hbelow u h]
    exact ⟨u - σ, tsub_le_iff_left.2 hu, by rw [add_tsub_cancel_of_le hσu]; linarith⟩
  · rintro ⟨s, hs, hab⟩
    exact ⟨σ + s, by gcongr, by linarith⟩

/-- **Independent, stationary increments of the first-passage times.** For a Brownian motion with
continuous paths, levels `a > 0` and `b ≥ 0`, an event `A` of the stopping-time σ-algebra of
`τ_a = hittingAfter X (Set.Ici a) 0` (natural filtration), and a time `t`,
`P(A ∩ {τ_{a+b} ≤ τ_a + t}) = P(A) · P(τ_b ≤ t)`.

So the extra time `τ_{a+b} − τ_a` is independent of `𝓕_{τ_a}` and has the law of `τ_b`. The proof
restarts the path at `τ_a` (`strong_markov_natural`, with `τ_a < ∞` a.s. by
`ae_hittingAfter_Ici_ne_top`) and reads both events through the measurable set of paths
`reachSet b t`. -/
theorem measure_inter_hittingAfter_Ici_add_le (hB : IsBrownianReal X P)
    (hX : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous fun t ↦ X t ω) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b)
    {A : Set Ω} (hA : MeasurableSet[(isStoppingTime_hittingAfter_Ici hX hcont a).measurableSpace] A)
    (t : ℝ≥0) :
    P (A ∩ {ω | hittingAfter X (Set.Ici (a + b)) 0 ω ≤ hittingAfter X (Set.Ici a) 0 ω + t})
      = P A * P {ω | hittingAfter X (Set.Ici b) 0 ω ≤ (t : WithTop ℝ≥0)} := by
  have hτ := isStoppingTime_hittingAfter_Ici hX hcont a
  set W := randomShift X fun ω ↦ (hittingAfter X (Set.Ici a) 0 ω).untopD 0
  obtain ⟨hW, hind⟩ := strong_markov_natural hB hX hτ (hB.ae_hittingAfter_Ici_ne_top hX ha)
  have hWm : Measurable W := measurable_randomShift hX hcont hτ
  have hpath : Measurable fun ω (s : ℝ≥0) ↦ X s ω := .of_eval hX
  have hC := measurableSet_reachSet b t
  -- the increment event is the restarted path reaching `b` by time `t`, almost surely
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    have := (hB.hasLaw_eval 0).ae_iff (p := fun x ↦ x = 0)
      (measurableSet_setOfPred.1 (measurableSet_singleton 0))
    simpa using this
  have hevent : {ω | hittingAfter X (Set.Ici (a + b)) 0 ω ≤ hittingAfter X (Set.Ici a) 0 ω + t}
      =ᵐ[P] W ⁻¹' reachSet b t := by
    filter_upwards [hX0, hB.ae_hittingAfter_Ici_ne_top hX ha] with ω h0 hfin
    obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1 hfin
    have hcW : Continuous (W ω) :=
      ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
    simp only [Set.mem_preimage, mem_reachSet_iff hcW, ← hσ, ← WithTop.coe_add]
    rw [hittingAfter_Ici_add_le_iff (hcont ω) hb (h0 ▸ ha) hσ.symm]
    simp only [W, randomShift, ← hσ]
    exact Iff.rfl
  -- the law of `τ_b` is the Wiener measure of the same set of paths
  have hlaw : P {ω | hittingAfter X (Set.Ici b) 0 ω ≤ (t : WithTop ℝ≥0)}
      = P (W ⁻¹' reachSet b t) := by
    have hX' : {ω | hittingAfter X (Set.Ici b) 0 ω ≤ (t : WithTop ℝ≥0)}
        = (fun ω (s : ℝ≥0) ↦ X s ω) ⁻¹' reachSet b t := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [hittingAfter_Ici_le_iff (hcont ω), mem_reachSet_iff (w := fun s ↦ X s ω) (hcont ω)]
    rw [hX', ← Measure.map_apply hpath hC, ← Measure.map_apply hWm hC,
      (hB.toIsPreBrownianReal.hasLaw_gaussianLimit hpath.aemeasurable).map_eq,
      (hW.hasLaw_gaussianLimit hWm.aemeasurable).map_eq]
  rw [measure_congr (EventuallyEqSet.rfl.inter hevent), hlaw, Set.inter_comm, mul_comm]
  exact (Indep_iff _ _ P).1 hind _ _ ⟨_, hC, rfl⟩ hA

end MathFin
