/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.LocalIntegral
public import MathFinLib.Probability.Martingales.LowerBoundedLimit

/-!
# The integral of a locally bounded predictable process against a local martingale

Let `M` be a continuous local martingale started at `0` with bracket `A`, and `H` predictable and
locally bounded: bounded on `(0, ρₙ]` along stopping times `ρₙ` increasing to `∞`. If `τ` is a
bounded stopping time for which `M` stopped at `τ` is bounded and `H` is bounded on `(0, τ]`, the
`L²` integral of `H` against the stopped martingale is defined. These integrals are consistent
under further stopping, so there is a continuous local martingale which, stopped at any such `τ`,
is that integral: the stochastic integral `∫ H dM`. It is unique up to indistinguishability,
linear in `H`, equal to the elementary integral on simple integrands, and continuous under
dominated convergence, uniformly on `[0, T]` in probability.

## Main definitions

* `IsLocallyBounded`: a process bounded on `(0, ρₙ]` along a localising sequence.
* `IsIntegrandFor`: the data of an integral, `M`, its bracket and a predictable locally bounded
  integrand.
* `IsLocalMartingaleIntegral`: `N` is the stochastic integral of `H` against `M`.

## Main results

* `IsIntegrandFor.exists_isLocalMartingaleIntegral`, `IsLocalMartingaleIntegral.ae_eq`:
  existence and uniqueness.
* `IsLocalMartingaleIntegral.isLocalMartingale`.
* `IsLocalMartingaleIntegral.add`, `IsLocalMartingaleIntegral.smul`: linearity.
* `IsLocalMartingaleIntegral.of_simple`: on simple integrands it is the elementary integral.
* `IsLocalMartingaleIntegral.tendsto_measure_sub`: dominated convergence.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.2

## Tags

stochastic integral, local martingale, localisation, dominated convergence, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A N : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ}

/-- `H` is **locally bounded**: bounded on `(0, ρₙ]` for a localising sequence `ρₙ`. -/
def IsLocallyBounded (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (H : ℝ≥0 × Ω → ℝ) : Prop :=
  ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (c : ℕ → ℝ), IsLocalizingSequence 𝓕 ρ P ∧
    ∀ n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |H (t, ω)| ≤ c n

/-- A bounded integrand is locally bounded. -/
theorem isLocallyBounded_of_bounded {c : ℝ} (h : ∀ z, |H z| ≤ c) : IsLocallyBounded 𝓕 P H :=
  ⟨fun _ _ ↦ ⊤, fun _ ↦ c, isLocalizingSequence_const_top 𝓕 P, fun _ _ _ _ _ ↦ h _⟩

/-- A simple process is locally bounded. -/
theorem isLocallyBounded_simpleProcess (V : SimpleProcess ℝ 𝓕) :
    IsLocallyBounded 𝓕 P (Function.uncurry ⇑V) :=
  have ⟨_, hC⟩ := V.coe_bounded
  isLocallyBounded_of_bounded fun z ↦ hC z.1 z.2

theorem IsLocallyBounded.add (hH : IsLocallyBounded 𝓕 P H) (hG : IsLocallyBounded 𝓕 P G) :
    IsLocallyBounded 𝓕 P (H + G) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hH
  obtain ⟨ρ', c', hρ', hb'⟩ := hG
  refine ⟨min ρ ρ', fun n ↦ c n + c' n, hρ.min hρ', fun n ω t ht hle ↦ ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hb n ω t ht (hle.trans (min_le_left _ _)))
    (hb' n ω t ht (hle.trans (min_le_right _ _))))

theorem IsLocallyBounded.const_mul (hH : IsLocallyBounded 𝓕 P H) (a : ℝ) :
    IsLocallyBounded 𝓕 P (a • H) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hH
  refine ⟨ρ, fun n ↦ |a| * c n, hρ, fun n ω t ht hle ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb n ω t ht hle) (abs_nonneg a)

/-- A locally bounded process known at time `0` is bounded on `[0, ρₙ]`, on the event `ρₙ > 0`,
along a localising sequence. -/
theorem IsLocallyBounded.exists_bound_of_pos {h : ℝ≥0 → Ω → ℝ}
    (hh : IsLocallyBounded 𝓕 P (Function.uncurry h)) (h0 : StronglyMeasurable[𝓕 0] (h 0)) :
    ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (c : ℕ → ℝ), IsLocalizingSequence 𝓕 ρ P ∧
      ∀ n ω (t : ℝ≥0), 0 < ρ n ω → (t : WithTop ℝ≥0) ≤ ρ n ω → |h t ω| ≤ c n := by
  classical
  obtain ⟨ρ, c, hρ, hb⟩ := hh
  set S : ℕ → Set Ω := fun n ↦ {ω | |h 0 ω| ≤ n} with hS
  have hSm (n : ℕ) : MeasurableSet[𝓕 0] (S n) :=
    (continuous_abs.measurable.comp h0.measurable) measurableSet_Iic
  refine ⟨fun n ↦ (S n).piecewise (ρ n) fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0), fun n ↦ max (c n) n,
    { isStoppingTime := fun n ↦ (hρ.isStoppingTime n).piecewise_of_le (i := 0)
        (isStoppingTime_const 𝓕 0) (fun _ ↦ zero_le) (fun _ ↦ le_rfl) (hSm n)
      tendsto_top := ?_
      mono := ?_ }, fun n ω t hpos ht ↦ ?_⟩
  · filter_upwards [hρ.tendsto_top] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge |h 0 ω|
    refine hω.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    exact (Set.piecewise_eq_of_mem _ _ _ (hN.trans (Nat.cast_le.2 hn))).symm
  · filter_upwards [hρ.mono] with ω hω n m hnm
    by_cases hn : ω ∈ S n
    · have hm : ω ∈ S m := le_trans (show |h 0 ω| ≤ n from hn) (Nat.cast_le.2 hnm)
      simpa only [Set.piecewise_eq_of_mem _ _ _ hn, Set.piecewise_eq_of_mem _ _ _ hm] using hω hnm
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hn]
      exact zero_le
  · beta_reduce at hpos ht
    by_cases hn : ω ∈ S n
    · rw [Set.piecewise_eq_of_mem _ _ _ hn] at ht
      rcases eq_or_ne t 0 with rfl | h
      · exact le_trans (show |_| ≤ (n : ℝ) from hn) (le_max_right _ _)
      · exact (hb n ω t (pos_iff_ne_zero.2 h) ht).trans (le_max_left _ _)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hn] at hpos
      exact absurd hpos (lt_irrefl _)

/-- A continuous local martingale started at `0` and bounded below is a supermartingale. -/
theorem supermartingale_of_isLocalMartingale_of_le [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalMartingale X 𝓕 P) (had : StronglyAdapted 𝓕 X)
    (h0 : ∀ ω, X 0 ω = 0) {b : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ t, b ≤ X t ω) : Supermartingale X 𝓕 P := by
  obtain ⟨σ, hσ, hσX⟩ := hX
  refine supermartingale_of_lower_bounded_limits (Y := fun n ↦ stoppedProcess X (σ n)) had
    (fun n ↦ ?_) (fun n ↦ funext fun ω ↦ ?_) (b := b) (fun n t ↦ ?_) fun t ↦ ?_
  · have h := (hσX n).1
    rwa [stoppedProcess_indicator_of_zero h0] at h
  · change stoppedProcess X (σ n) 0 ω = 0
    simp only [stoppedProcess, untopA_min_zero, h0]
  · filter_upwards [hb] with ω hω
    exact hω _
  · filter_upwards [hσ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n hn
    exact (stoppedProcess_eq_of_le hn.le).symm

/-- **A nonnegative process cannot have a negative rate.** If `Z ≥ 0` starts at `0` and
`Z t - c (t ∧ T)` is a local martingale with `0 < T`, then `0 ≤ c`: for `c < 0` it would be a
supermartingale from `0` whose value at `T` is at least `-c T > 0`. -/
theorem nonneg_of_isLocalMartingale_sub_mul [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZa : StronglyAdapted 𝓕 Z) (hZ : ∀ t ω, 0 ≤ Z t ω) (h0 : ∀ ω, Z 0 ω = 0) {c : ℝ} {T : ℝ≥0}
    (hT : 0 < T) (h : IsLocalMartingale (fun t ω ↦ Z t ω - (min t T : ℝ≥0) * c) 𝓕 P) :
    0 ≤ c := by
  by_contra! hc
  have hle (t : ℝ≥0) (ω : Ω) : -((min t T : ℝ≥0) * c) ≤ Z t ω - (min t T : ℝ≥0) * c := by
    linarith [hZ t ω]
  have hX := supermartingale_of_isLocalMartingale_of_le h
    (fun t ↦ (hZa t).sub stronglyMeasurable_const) (fun ω ↦ by simp [h0]) (b := 0)
    (ae_of_all _ fun ω t ↦ (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
      (NNReal.coe_nonneg _) hc.le)).trans (hle t ω))
  have h1 := hX.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
  have h2 := integral_mono (integrable_const _) (hX.integrable T) (hle T)
  simp only [setIntegral_univ, h0, min_eq_left (zero_le : 0 ≤ T), NNReal.coe_zero, zero_mul,
    sub_zero, integral_zero, min_self, integral_const, probReal_univ, one_smul] at h1 h2
  exact absurd (h2.trans h1) (not_le.2 (neg_pos.2 (mul_neg_of_pos_of_neg (NNReal.coe_pos.2 hT) hc)))

/-- The data of a stochastic integral: a continuous local martingale `M` started at `0`, its
bracket `A` and a predictable locally bounded integrand `H`. -/
structure IsIntegrandFor (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M A : ℝ≥0 → Ω → ℝ)
    (H : ℝ≥0 × Ω → ℝ) : Prop where
  localMartingale : IsLocalMartingale M 𝓕 P
  adapted : StronglyAdapted 𝓕 M
  continuous : ∀ ω, Continuous fun t ↦ M t ω
  zero : ∀ ω, M 0 ω = 0
  bracket : IsLocalBracket 𝓕 P M A
  predictable : StronglyMeasurable[𝓕.predictable] H
  locallyBounded : IsLocallyBounded 𝓕 P H

/-- A bounded stopping time `τ ≤ T` up to which `M` is bounded by `K` and `H` by `c`. -/
structure IsLocalisedAt (𝓕 : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 × Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (K c : ℝ) : Prop where
  stopping : IsStoppingTime 𝓕 τ
  le : ∀ ω, τ ω ≤ T
  bound_integrator : ∀ t ω, |stoppedProcess M τ t ω| ≤ K
  bound_integrand : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → |H (t, ω)| ≤ c

namespace IsLocalisedAt

variable {τ τ' : Ω → WithTop ℝ≥0} {T T' : ℝ≥0} {K K' c c' : ℝ}
  [IsProbabilityMeasure P] [𝓕.IsComplete P]
  (d : IsLocalisedAt 𝓕 M H τ T K c) (hI : IsIntegrandFor 𝓕 P M A H)

include d hI

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- For `n` large the `n`-th exit time of `M` lies beyond `τ`. -/
theorem stoppedProcess_exitTime :
    ∃ n : ℕ, ∀ X : ℝ≥0 → Ω → ℝ,
      stoppedProcess (stoppedProcess X (exitTime M (n + 1))) τ = stoppedProcess X τ := by
  obtain ⟨n, hn⟩ := exists_nat_gt K
  refine ⟨n, fun X ↦ stoppedProcess_stoppedProcess_of_le_right fun ω ↦ le_of_not_ge fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (d.le ω))
  rw [← hv] at h
  obtain ⟨s, hs, hm⟩ := (exitTime_le_iff hI.continuous (n + 1) v ω).1 h
  have hb := d.bound_integrator s ω
  rw [stoppedProcess_eq_of_le (hv ▸ WithTop.coe_le_coe.2 hs.2)] at hb
  push_cast at hm
  linarith

omit [𝓕.IsComplete P] in
theorem martingale : Martingale (stoppedProcess M τ) 𝓕 P := by
  obtain ⟨n, hn⟩ := d.stoppedProcess_exitTime hI
  rw [← hn M]
  exact martingale_stoppedProcess_of_zero
    (martingale_stoppedProcess_exitTime hI.localMartingale hI.adapted hI.continuous hI.zero n)
    (continuous_stoppedProcess hI.continuous _)
    (fun ω ↦ by simp only [stoppedProcess, untopA_min_zero, hI.zero]) d.stopping

theorem isBracket : IsBracket 𝓕 P (stoppedProcess M τ) (stoppedProcess A τ) := by
  obtain ⟨n, hn⟩ := d.stoppedProcess_exitTime hI
  rw [← hn M, ← hn A]
  exact (hI.bracket.isBracket_exitTime hI.localMartingale hI.adapted hI.continuous hI.zero
    n).stoppedProcess (continuous_stoppedProcess hI.continuous _)
    (fun ω ↦ by simp only [MeasureTheory.stoppedProcess, untopA_min_zero, hI.zero])
    d.stopping

omit [𝓕.IsComplete P] in
theorem memLp_integrator (t : ℝ≥0) : MemLp (stoppedProcess M τ t) 2 P :=
  MemLp.of_bound (((d.martingale hI).stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable K
    (.of_forall fun ω ↦ d.bound_integrator t ω)

theorem ae_abs_le : ∀ᵐ z ∂(d.isBracket hI).doleans T, |H z| ≤ c :=
  (d.isBracket hI).ae_abs_le_doleans_of_stopped T
    (fun t ω ↦ by rw [stoppedProcess_stoppedProcess_of_le_left le_rfl]) hI.predictable
    d.bound_integrand

theorem memLp : MemLp H 2 ((d.isBracket hI).doleans T) :=
  (d.isBracket hI).memLp_doleans_of_stopped T
    (fun t ω ↦ by rw [stoppedProcess_stoppedProcess_of_le_left le_rfl])
    ((d.isBracket hI).integrable (d.memLp_integrator hI T).integrable_sq) hI.predictable
    d.bound_integrand

/-- The integral of `H` against `M` stopped at `τ`. -/
noncomputable def integral : ℝ≥0 → Ω → ℝ :=
  (d.isBracket hI).integralProcess (d.martingale hI) (d.memLp_integrator hI) T
    (continuous_stoppedProcess hI.continuous _) ((d.memLp hI).toLp H)

theorem martingale_integral : Martingale (d.integral hI) 𝓕 P :=
  (d.isBracket hI).martingale_integralProcess _ _ _ _ _

theorem continuous_integral (ω : Ω) : Continuous fun t ↦ d.integral hI t ω :=
  (d.isBracket hI).continuous_integralProcess _ _ _ _ _ ω

theorem integral_zero (ω : Ω) : d.integral hI 0 ω = 0 :=
  (d.isBracket hI).integralProcess_zero _ _ _ _ _ ω

/-- The integral up to `τ` is stopped at `τ`. -/
theorem stoppedProcess_integral :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess (d.integral hI) τ t ω = d.integral hI t ω :=
  (d.isBracket hI).integralProcess_stopped (d.martingale hI) (d.memLp_integrator hI) T
    (continuous_stoppedProcess hI.continuous _) d.stopping (d.isBracket hI) (d.martingale hI)
    (d.memLp_integrator hI) (continuous_stoppedProcess hI.continuous _)
    (stoppedProcess_stoppedProcess_of_le_left le_rfl).symm
    (stoppedProcess_stoppedProcess_of_le_left le_rfl).symm (d.memLp hI) (d.memLp hI)

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] hI in
/-- A stopping time earlier than a localising time is a localising time. -/
theorem of_le {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (h : ∀ ω, σ ω ≤ τ ω) :
    IsLocalisedAt 𝓕 M H σ T K c := by
  refine ⟨hσ, fun ω ↦ (h ω).trans (d.le ω), fun t ω ↦ ?_,
    fun ω t ht hle ↦ d.bound_integrand ω t ht (hle.trans (h ω))⟩
  have e : stoppedProcess M σ = stoppedProcess (stoppedProcess M τ) σ := by
    rw [stoppedProcess_stoppedProcess']
    simp only [min_eq_left (h _)]
  rw [e]
  exact d.bound_integrator _ ω

/-- The integral does not depend on the horizon. -/
theorem integral_horizon (hTT' : T ≤ T') (d' : IsLocalisedAt 𝓕 M H τ T' K c) :
    ∀ᵐ ω ∂P, ∀ t, d.integral hI t ω = d'.integral hI t ω := by
  refine (d.isBracket hI).integralProcess_horizon (d.martingale hI) (d.memLp_integrator hI) T
    (continuous_stoppedProcess hI.continuous _) hTT' (fun t ω ↦ ?_) (d.memLp hI) (d'.memLp hI)
  simp only [stoppedProcess, WithTop.coe_min]
  rw [min_assoc, min_eq_right (d.le ω)]

/-- **Compatibility**: the integrals up to two localising times agree up to the earlier one. -/
theorem stoppedProcess_integral_comm (d' : IsLocalisedAt 𝓕 M H τ' T' K' c') :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess (d.integral hI) τ' t ω
      = stoppedProcess (d'.integral hI) τ t ω := by
  set σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ' ω) (τ ω) with hσ
  have hσs : IsStoppingTime 𝓕 σ := d'.stopping.min d.stopping
  have hσ' : (fun ω ↦ min (τ ω) (τ' ω)) = σ := funext fun ω ↦ min_comm _ _
  have e1 (X : ℝ≥0 → Ω → ℝ) : stoppedProcess (stoppedProcess X τ) τ' = stoppedProcess X σ :=
    stoppedProcess_stoppedProcess'
  have e2 (X : ℝ≥0 → Ω → ℝ) : stoppedProcess (stoppedProcess X τ') τ = stoppedProcess X σ := by
    rw [stoppedProcess_stoppedProcess', hσ']
  have d1 : IsLocalisedAt 𝓕 M H σ T K c :=
    ⟨hσs, fun ω ↦ (min_le_right _ _).trans (d.le ω), fun t ω ↦ by
      rw [← e1]
      exact d.bound_integrator _ ω,
      fun ω t ht hle ↦ d.bound_integrand ω t ht (hle.trans (min_le_right _ _))⟩
  have d2 : IsLocalisedAt 𝓕 M H σ T' K' c' :=
    ⟨hσs, fun ω ↦ (min_le_left _ _).trans (d'.le ω), fun t ω ↦ by
      rw [← e2]
      exact d'.bound_integrator _ ω,
      fun ω t ht hle ↦ d'.bound_integrand ω t ht (hle.trans (min_le_left _ _))⟩
  have h1 := (d.isBracket hI).integralProcess_stopped (d.martingale hI) (d.memLp_integrator hI)
    T (continuous_stoppedProcess hI.continuous _) d'.stopping (d1.isBracket hI) (d1.martingale hI)
    (d1.memLp_integrator hI) (continuous_stoppedProcess hI.continuous _) (e1 M).symm (e1 A).symm
    (d.memLp hI) (d1.memLp hI)
  have h2 := (d'.isBracket hI).integralProcess_stopped (d'.martingale hI)
    (d'.memLp_integrator hI) T' (continuous_stoppedProcess hI.continuous _) d.stopping
    (d2.isBracket hI)
    (d2.martingale hI) (d2.memLp_integrator hI) (continuous_stoppedProcess hI.continuous _)
    (e2 M).symm
    (e2 A).symm (d'.memLp hI) (d2.memLp hI)
  -- the two horizons
  have dm1 : IsLocalisedAt 𝓕 M H σ (max T T') K c :=
    ⟨hσs, fun ω ↦ (d1.le ω).trans (WithTop.coe_le_coe.2 (le_max_left _ _)),
      d1.bound_integrator, d1.bound_integrand⟩
  have dm2 : IsLocalisedAt 𝓕 M H σ (max T T') K' c' :=
    ⟨hσs, fun ω ↦ (d2.le ω).trans (WithTop.coe_le_coe.2 (le_max_right _ _)),
      d2.bound_integrator, d2.bound_integrand⟩
  have h3 := d1.integral_horizon hI (le_max_left T T') dm1
  have h4 := d2.integral_horizon hI (le_max_right T T') dm2
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4 t
  exact (h1 t).trans ((h3 t).trans ((h4 t).symm.trans (h2 t).symm))

end IsLocalisedAt

/-- `N` is the **stochastic integral** of `H` against `M`: a continuous adapted process which,
stopped at any localising time, is the `L²` integral against the stopped martingale. -/
structure IsLocalMartingaleIntegral [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegrandFor 𝓕 P M A H) (N : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 N
  continuous : ∀ ω, Continuous fun t ↦ N t ω
  zero : ∀ ω, N 0 ω = 0
  stopped : ∀ {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {K c : ℝ} (d : IsLocalisedAt 𝓕 M H τ T K c),
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess N τ t ω = d.integral hI t ω

/-- The times `min (exit n of M) (ρₙ) n`. -/
noncomputable def localisingTimes (M : ℝ≥0 → Ω → ℝ) (ρ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ)
    (ω : Ω) : WithTop ℝ≥0 :=
  min (min (exitTime M (n + 1) ω) (ρ n ω)) ((n : ℝ≥0) : WithTop ℝ≥0)

namespace IsIntegrandFor

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] (hI : IsIntegrandFor 𝓕 P M A H)

include hI

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- The times `min (exit n of M) (ρₙ) n` localise `M` and every integrand bounded on
`(0, ρₙ]`. -/
theorem isLocalizingSequence_localisingTimes {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : IsLocalizingSequence 𝓕 ρ P) :
    IsLocalizingSequence 𝓕 (localisingTimes M ρ) P :=
  ((isLocalizingSequence_exitTime_succ (fun t ↦ (hI.adapted t).measurable)
    hI.continuous).min hρ).min (isLocalizingSequence_natCast 𝓕 P)

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
theorem isLocalisedAt_localisingTimes {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : IsLocalizingSequence 𝓕 ρ P) {G : ℝ≥0 × Ω → ℝ} {c : ℕ → ℝ}
    (hb : ∀ n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |G (t, ω)| ≤ c n) (n : ℕ) :
    IsLocalisedAt 𝓕 M G (localisingTimes M ρ n) n (n + 1 : ℕ) (c n) := by
  refine ⟨(hI.isLocalizingSequence_localisingTimes hρ).isStoppingTime n,
    fun ω ↦ min_le_right _ _, fun t ω ↦ ?_,
    fun ω t ht hle ↦ hb n ω t ht (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have hle : localisingTimes M ρ n ≤ exitTime M (n + 1) := fun ω ↦
    (min_le_left _ _).trans (min_le_left _ _)
  rw [← stoppedProcess_stoppedProcess_of_le_right hle]
  exact abs_stoppedProcess_exitTime_le hI.continuous hI.zero n _ ω

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- A localising sequence for the integrator and a locally bounded integrand. -/
theorem exists_localising :
    ∃ (σ : ℕ → Ω → WithTop ℝ≥0) (c : ℕ → ℝ), IsLocalizingSequence 𝓕 σ P ∧
      ∀ n, IsLocalisedAt 𝓕 M H (σ n) n (n + 1 : ℕ) (c n) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hI.locallyBounded
  exact ⟨_, c, hI.isLocalizingSequence_localisingTimes hρ,
    hI.isLocalisedAt_localisingTimes hρ hb⟩

/-- **Existence of the stochastic integral.** -/
theorem exists_isLocalMartingaleIntegral : ∃ N, IsLocalMartingaleIntegral hI N := by
  obtain ⟨σ, c, hσ, d⟩ := hI.exists_localising
  have hself := ae_all_iff.2 fun n ↦ (d n).stoppedProcess_integral hI
  have hcomm (n m : ℕ) := (d n).stoppedProcess_integral_comm hI (d m)
  have hcons (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      stoppedProcess ((d (n + 1)).integral hI) (σ n) t ω = (d n).integral hI t ω := by
    filter_upwards [hcomm (n + 1) n, hself, hσ.mono] with ω h1 h2 hm t
    rw [h1 t]
    have h3 : stoppedProcess (stoppedProcess ((d n).integral hI) (σ n)) (σ (n + 1)) t ω
        = stoppedProcess ((d n).integral hI) (σ n) t ω := by
      rw [stoppedProcess_stoppedProcess']
      simp only [stoppedProcess, min_eq_right (hm n.le_succ)]
    have h4 : stoppedProcess (stoppedProcess ((d n).integral hI) (σ n)) (σ (n + 1)) t ω
        = stoppedProcess ((d n).integral hI) (σ (n + 1)) t ω :=
      h2 n _
    rw [← h4, h3, h2 n t]
  obtain ⟨N, hNad, hNc, hNpath, hNstop⟩ := exists_glue hσ
    (X := fun n ↦ (d n).integral hI) (fun n ↦ ((d n).martingale_integral hI).stronglyAdapted)
    (fun n ↦ (d n).continuous_integral hI) hcons
  have hN0 (ω : Ω) : N 0 ω = 0 := by
    rcases hNpath ω with h | h
    · exact h 0
    · obtain ⟨n, hn⟩ := h 0
      rw [hn 0 le_rfl, (d n).integral_zero]
  refine ⟨N, hNad, hNc, hN0, fun {τ T K c'} d' ↦ ?_⟩
  filter_upwards [ae_all_iff.2 hNstop, ae_all_iff.2 fun n ↦ d'.stoppedProcess_integral_comm hI
    (d n), d'.stoppedProcess_integral hI, hσ.tendsto_top] with ω h1 h2 h3 h4 t
  obtain ⟨n, hn⟩ := (h4.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  set u := (min (t : WithTop ℝ≥0) (τ ω)).untopA with hu
  have huc : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ ω) := coe_untopA_min _ _
  have hun : (u : WithTop ℝ≥0) ≤ σ n ω := huc.trans_le ((min_le_left _ _).trans hn.le)
  have h5 : N u ω = (d n).integral hI u ω := by
    rw [← h1 n u, stoppedProcess_eq_of_le hun]
  have h6 : stoppedProcess (d'.integral hI) (σ n) t ω = d'.integral hI t ω :=
    stoppedProcess_eq_of_le hn.le
  calc stoppedProcess N τ t ω = (d n).integral hI u ω := h5
    _ = stoppedProcess ((d n).integral hI) τ t ω := rfl
    _ = d'.integral hI t ω := by rw [← h2 n t, h6]

end IsIntegrandFor

namespace IsLocalMartingaleIntegral

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] {N' : ℝ≥0 → Ω → ℝ}
  {hI : IsIntegrandFor 𝓕 P M A H} (hN : IsLocalMartingaleIntegral hI N)

include hN

/-- **The stochastic integral is unique** up to indistinguishability. -/
theorem ae_eq (hN' : IsLocalMartingaleIntegral hI N') :
    ∀ᵐ ω ∂P, ∀ t, N t ω = N' t ω := by
  obtain ⟨σ, c, hσ, d⟩ := hI.exists_localising
  filter_upwards [ae_all_iff.2 fun n ↦ hN.stopped (d n), ae_all_iff.2 fun n ↦ hN'.stopped (d n),
    hσ.tendsto_top] with ω h1 h2 h3 t
  obtain ⟨n, hn⟩ := (h3.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have h := (h1 n t).trans (h2 n t).symm
  rwa [stoppedProcess_eq_of_le hn.le, stoppedProcess_eq_of_le hn.le] at h

/-- **The stochastic integral is a local martingale.** -/
theorem isLocalMartingale : IsLocalMartingale N 𝓕 P := by
  obtain ⟨σ, c, hσ, d⟩ := hI.exists_localising
  refine ⟨σ, hσ, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_of_zero hN.zero]
  have had := stronglyAdapted_stoppedProcess_of_zero hN.adapted hN.continuous hN.zero
    (hσ.isStoppingTime n)
  have h (u : ℝ≥0) : stoppedProcess N (σ n) u =ᵐ[P] (d n).integral hI u :=
    (hN.stopped (d n)).mono fun ω hω ↦ hω u
  refine ⟨⟨had, fun s t hst ↦ ?_⟩, fun ω ↦
    (continuous_stoppedProcess hN.continuous _ ω).isCadlag⟩
  exact (condExp_congr_ae (h t)).trans
    ((((d n).martingale_integral hI).condExp_ae_eq hst).trans (h s).symm)

/-- **Linearity**: the integral of a sum. -/
theorem add {G : ℝ≥0 × Ω → ℝ} {hG : IsIntegrandFor 𝓕 P M A G}
    (hN' : IsLocalMartingaleIntegral hG N')
    (hS : IsIntegrandFor 𝓕 P M A (H + G)) : IsLocalMartingaleIntegral hS (N + N') := by
  obtain ⟨N'', h''⟩ := hS.exists_isLocalMartingaleIntegral
  have key : ∀ᵐ ω ∂P, ∀ t, N'' t ω = (N + N') t ω := by
    obtain ⟨σ, c, hσ, d⟩ := hI.exists_localising
    obtain ⟨σ', c', hσ', d'⟩ := hG.exists_localising
    set τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σ n ω) (σ' n ω) with hτ
    have hτs (n : ℕ) : IsStoppingTime 𝓕 (τ n) := (d n).stopping.min (d' n).stopping
    have d1 (n : ℕ) := (d n).of_le (hτs n) fun ω ↦ min_le_left _ _
    have d2 (n : ℕ) := (d' n).of_le (hτs n) fun ω ↦ min_le_right _ _
    have d3 (n : ℕ) : IsLocalisedAt 𝓕 M (H + G) (τ n) n (n + 1 : ℕ) (c n + c' n) :=
      ⟨hτs n, (d1 n).le, (d1 n).bound_integrator, fun ω t ht hle ↦ (abs_add_le _ _).trans
        (add_le_add ((d1 n).bound_integrand ω t ht hle) ((d2 n).bound_integrand ω t ht hle))⟩
    have hadd (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
        (d3 n).integral hS t ω = (d1 n).integral hI t ω + (d2 n).integral hG t ω := by
      have h := ((d1 n).isBracket hI).integralProcess_add ((d1 n).martingale hI)
        ((d1 n).memLp_integrator hI) n (continuous_stoppedProcess hI.continuous _)
        (((d1 n).memLp hI).toLp H) (((d2 n).memLp hG).toLp G)
      rw [← MemLp.toLp_add] at h
      exact h
    filter_upwards [ae_all_iff.2 fun n ↦ h''.stopped (d3 n),
      ae_all_iff.2 fun n ↦ hN.stopped (d1 n), ae_all_iff.2 fun n ↦ hN'.stopped (d2 n),
      ae_all_iff.2 hadd, hσ.tendsto_top, hσ'.tendsto_top] with ω h1 h2 h3 h4 h5 h6 t
    obtain ⟨n, hn, hn'⟩ := ((h5.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).and
      (h6.eventually (eventually_gt_nhds (WithTop.coe_lt_top t)))).exists
    have ht : (t : WithTop ℝ≥0) ≤ τ n ω := le_min hn.le hn'.le
    have e1 := h1 n t
    have e2 := h2 n t
    have e3 := h3 n t
    rw [stoppedProcess_eq_of_le ht] at e1 e2 e3
    change N'' t ω = N t ω + N' t ω
    rw [e1, e2, e3, h4 n t]
  refine ⟨hN.adapted.add hN'.adapted, fun ω ↦ (hN.continuous ω).add (hN'.continuous ω),
    fun ω ↦ by simp [hN.zero, hN'.zero], fun d ↦ ?_⟩
  filter_upwards [key, h''.stopped d] with ω h1 h2 t
  rw [← h2 t]
  exact (h1 _).symm

/-- **Linearity**: the integral of a multiple. -/
theorem smul (a : ℝ) (hS : IsIntegrandFor 𝓕 P M A (a • H)) :
    IsLocalMartingaleIntegral hS (a • N) := by
  obtain ⟨N'', h''⟩ := hS.exists_isLocalMartingaleIntegral
  have key : ∀ᵐ ω ∂P, ∀ t, N'' t ω = (a • N) t ω := by
    obtain ⟨σ, c, hσ, d⟩ := hI.exists_localising
    have d' (n : ℕ) : IsLocalisedAt 𝓕 M (a • H) (σ n) n (n + 1 : ℕ) (|a| * c n) :=
      ⟨(d n).stopping, (d n).le, (d n).bound_integrator, fun ω t ht hle ↦ by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left ((d n).bound_integrand ω t ht hle) (abs_nonneg a)⟩
    have hsm (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, (d' n).integral hS t ω = a * (d n).integral hI t ω := by
      have h := ((d n).isBracket hI).integralProcess_smul ((d n).martingale hI)
        ((d n).memLp_integrator hI) n (continuous_stoppedProcess hI.continuous _) a
        (((d n).memLp hI).toLp H)
      rw [← MemLp.toLp_const_smul] at h
      exact h
    filter_upwards [ae_all_iff.2 fun n ↦ h''.stopped (d' n),
      ae_all_iff.2 fun n ↦ hN.stopped (d n), ae_all_iff.2 hsm, hσ.tendsto_top]
      with ω h1 h2 h3 h4 t
    obtain ⟨n, hn⟩ := (h4.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    have e1 := h1 n t
    have e2 := h2 n t
    rw [stoppedProcess_eq_of_le hn.le] at e1 e2
    change N'' t ω = a * N t ω
    rw [e1, e2, h3 n t]
  refine ⟨fun t ↦ (hN.adapted t).const_smul a, fun ω ↦ (hN.continuous ω).const_smul a,
    fun ω ↦ by simp [hN.zero], fun d ↦ ?_⟩
  filter_upwards [key, h''.stopped d] with ω h1 h2 t
  rw [← h2 t]
  exact (h1 _).symm

omit hN

/-- **On a simple integrand it is the elementary integral.** -/
theorem of_simple (V : SimpleProcess ℝ 𝓕)
    (hS : IsIntegrandFor 𝓕 P M A (Function.uncurry ⇑V)) :
    IsLocalMartingaleIntegral hS (SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M) := by
  refine ⟨fun t ↦ ?_, fun ω ↦ continuous_simpleIntegral V (hS.continuous ω),
    fun ω ↦ by simp [simpleIntegral_apply], fun {τ T K c} d ↦ ?_⟩
  · have e : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V M t
        = fun ω ↦ ∑ p ∈ V.value.support, V.value p ω * (M (min p.2 t) ω - M (min p.1 t) ω) :=
      funext (simpleIntegral_apply V M t)
    rw [e]
    refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
    rcases le_total p.1 t with h | h
    · exact ((V.measurable_value p).stronglyMeasurable.mono (𝓕.mono h)).mul
        (((hS.adapted _).mono (𝓕.mono (min_le_right _ _))).sub
          ((hS.adapted _).mono (𝓕.mono (min_le_right _ _))))
    · have h0 : (fun ω ↦ V.value p ω * (M (min p.2 t) ω - M (min p.1 t) ω)) = fun _ ↦ 0 := by
        funext ω
        rw [min_eq_right h, min_eq_right (h.trans (V.le_of_mem_support_value p hp)), sub_self,
          mul_zero]
      rw [h0]
      exact stronglyMeasurable_const
  set T' : ℝ≥0 := max T (V.value.support.sup Prod.snd) with hT'
  set W : TBoundedSP T' 𝓕 :=
    ⟨V, fun p hp ↦ (Finset.le_sup (f := Prod.snd) hp).trans (le_max_right _ _)⟩ with hW
  have d' : IsLocalisedAt 𝓕 M (Function.uncurry ⇑V) τ T' K c :=
    ⟨d.stopping, fun ω ↦ (d.le ω).trans (WithTop.coe_le_coe.2 (le_max_left _ _)),
      d.bound_integrator, d.bound_integrand⟩
  have h1 := d.integral_horizon hS (le_max_left _ _) d'
  have h2 := (d'.isBracket hS).integralProcess_simple (d'.martingale hS) (d'.memLp_integrator hS)
    T' (continuous_stoppedProcess hS.continuous _) W rfl (d'.memLp hS)
  filter_upwards [h1, h2] with ω h1 h2 t
  rw [h1 t]
  refine Eq.trans ?_ (h2 t).symm
  rw [SimpleProcess.stoppedProcess_integral]

omit hN

/-- **Dominated convergence**: if `Hₖ → H` pointwise on `t > 0` and all are bounded by the same
local bounds, then `∫ Hₖ dM → ∫ H dM` uniformly on `[0, T]` in probability. -/
theorem tendsto_measure_sub {Hk : ℕ → ℝ≥0 × Ω → ℝ} {Nk : ℕ → ℝ≥0 → Ω → ℝ}
    {hk : ∀ k, IsIntegrandFor 𝓕 P M A (Hk k)} (hNk : ∀ k, IsLocalMartingaleIntegral (hk k) (Nk k))
    (hN : IsLocalMartingaleIntegral hI N) {ρ : ℕ → Ω → WithTop ℝ≥0} {c : ℕ → ℝ}
    (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hbk : ∀ k n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |Hk k (t, ω)| ≤ c n)
    (hb : ∀ n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |H (t, ω)| ≤ c n)
    (hlim : ∀ ω (t : ℝ≥0), 0 < t → Tendsto (fun k ↦ Hk k (t, ω)) atTop (𝓝 (H (t, ω))))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ∃ t ≤ T, ε ≤ |Nk k t ω - N t ω|}) atTop (𝓝 0) := by
  have hσ := hI.isLocalizingSequence_localisingTimes hρ
  set σ := localisingTimes M ρ with hσdef
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ2 : (0 : ℝ≥0∞) < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 (hσ.tendsto_measure_le T) _ hδ2).exists
  have d := hI.isLocalisedAt_localisingTimes hρ hb n
  have dk (k : ℕ) := (hk k).isLocalisedAt_localisingTimes hρ (hbk k) n
  set Z : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ⨆ t, ‖(dk k).integral (hk k) t ω - d.integral hI t ω‖ₑ with hZ
  have hZm (k : ℕ) : Measurable (Z k) :=
    measurable_iSup_enorm_sub ((dk k).martingale_integral (hk k)).stronglyAdapted
      (d.martingale_integral hI).stronglyAdapted ((dk k).continuous_integral (hk k))
      (d.continuous_integral hI)
  have hν := (d.isBracket hI).isFiniteMeasure_doleans_of_memLp (n : ℝ≥0) (d.memLp_integrator hI)
  have hnorm : Tendsto (fun k ↦ ‖((dk k).memLp (hk k)).toLp (Hk k) - (d.memLp hI).toLp H‖ ^ 2)
      atTop (𝓝 0) := by
    have e (k : ℕ) : ‖((dk k).memLp (hk k)).toLp (Hk k) - (d.memLp hI).toLp H‖ ^ 2
        = ∫ z, (Hk k z - H z) ^ 2 ∂(d.isBracket hI).doleans n := by
      rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(((dk k).memLp (hk k)).sub (d.memLp hI)).coeFn_toLp] with z hz
      rw [hz]
      simp [sq]
    simp only [e]
    have h := tendsto_integral_of_dominated_convergence
      (μ := (d.isBracket hI).doleans n) (F := fun k z ↦ (Hk k z - H z) ^ 2) (f := fun _ ↦ 0)
      (fun _ ↦ (c n + c n) ^ 2)
      (fun k ↦ (((hk k).predictable.sub hI.predictable).pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ by
        filter_upwards [(dk k).ae_abs_le (hk k), d.ae_abs_le hI] with z h1 h2
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h1 h2)) 2)
      (by
        filter_upwards [(d.isBracket hI).ae_fst_mem_Ioc_doleans n] with z hz
        have h := ((hlim z.2 z.1 hz.1).sub_const (H z)).pow 2
        rwa [sub_self, zero_pow two_ne_zero] at h)
    simpa using h
  have hZ2 : Tendsto (fun k ↦ ∫⁻ ω, Z k ω ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal hnorm
    rw [ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := 4) h1 (.inr (by norm_num))
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun k ↦ (d.isBracket hI).lintegral_iSup_sq_integralProcess_sub (d.martingale hI)
        (d.memLp_integrator hI) n (continuous_stoppedProcess hI.continuous _) _ _
  have hcheb : Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ^ 2 ≤ Z k ω ^ 2}) atTop (𝓝 0) := by
    have hε0 : ENNReal.ofReal ε ^ 2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hε).ne'
    have h := ENNReal.Tendsto.div_const (b := ENNReal.ofReal ε ^ 2) hZ2 (.inr hε0)
    rw [ENNReal.zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun k ↦ meas_ge_le_lintegral_div ((hZm k).pow_const 2).aemeasurable hε0 (by finiteness)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hcheb _ hδ2] with k hk'
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ t ≤ T, ε ≤ |Nk k t ω - N t ω|}
      → ω ∈ {ω | σ n ω ≤ T} ∪ {ω | ENNReal.ofReal ε ^ 2 ≤ Z k ω ^ 2} := by
    filter_upwards [(hNk k).stopped (dk k), hN.stopped d] with ω h1 h2
    rintro ⟨t, ht, hle⟩
    refine (le_or_gt (σ n ω) T).imp id fun hgt ↦ ?_
    have htσ : (t : WithTop ℝ≥0) ≤ σ n ω := (WithTop.coe_le_coe.2 ht).trans hgt.le
    have e1 := h1 t
    have e2 := h2 t
    rw [stoppedProcess_eq_of_le htσ] at e1 e2
    change ENNReal.ofReal ε ^ 2 ≤ Z k ω ^ 2
    refine pow_le_pow_left' (le_trans ?_ (le_iSup _ t)) 2
    rw [← e1, ← e2, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hle
  calc P _ ≤ P ({ω | σ n ω ≤ T} ∪ {ω | ENNReal.ofReal ε ^ 2 ≤ Z k ω ^ 2}) :=
        measure_mono_ae hsub
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hn hk')
    _ = δ := ENNReal.add_halves δ

end IsLocalMartingaleIntegral

end MathFinLib
