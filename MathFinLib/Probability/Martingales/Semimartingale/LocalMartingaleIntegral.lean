/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Martingales.DoobLp
public import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation
public import MathFinLib.Probability.Martingales.Semimartingale.SubmartingaleDoleans

/-!
# The integral against a local martingale is a local martingale

Let `M` be a càdlàg local martingale for a finite measure, and `H` a predictable, locally bounded
process. Then `∫ H dM` is a local martingale. The paths of `M` may have jumps, and `M` need not be
locally square integrable. The filtration is any: it need be neither right-continuous nor complete.
For continuous `M` and the integral built from the bracket this is
`IsLocalMartingaleIntegral.isLocalMartingale`, on which the integral against a continuous
semimartingale rests.

**A limit theorem.** Let càdlàg local martingales converge to an adapted càdlàg process, uniformly
on bounded time intervals in probability. The limit is a local martingale if, up to each time of a
localising sequence and on each bounded time interval, one integrable random variable bounds the
jumps of all members of the sequence. The proof stops the limit `Y` when the running supremum of
`|Y|` reaches the level `n`, and the `k`-th member also when that of its distance from `Y` reaches
`1`. These are stopping times for every filtration (`supReachTime`). Before that time the member is
bounded by `n + 1`, and at that time by `n + 1` plus its jump. So the stopped members are
martingales with a common integrable bound.

**The integral.** The monotone class theorem reduces the claim to limits. The jump of `∫ Hₙ dM` at
the time `t` is `Hₙ t` times the jump of `M`. Up to a localising time this is at most a constant
times an integrable random variable which does not depend on `n`, so the limit theorem applies.

**The isometry.** If `M` is a square integrable martingale and `H` is bounded, `∫ H dM` is a square
integrable martingale, and `E[(∫₀ᵀ H dM)²] = ∫ H² dν` with the Doléans measure `ν` of `M²`. There is
no assumption on the filtration. For each such `H` there are simple `V` close to `H` in `Lᵖ(ν)`
whose integrals are close to `∫ H dM` in `Lᵖ(P)`.

**The maximal inequality.** For a local martingale `N` from `0` Doob's inequality holds with the
quadratic variation in the place of the terminal value. The process `N² - [N, N] = 2 ∫ N₋ dN` is a
local martingale, and if `[N, N]_T` is integrable it is a supermartingale up to `T`.

## Main results

* `IsLocalMartingale.locally_abs_le`: a càdlàg local martingale is locally bounded by integrable
  random variables.
* `isLocalMartingale_of_tendstoUcp`: the limit theorem.
* `isLocalMartingale_simpleInt`: the elementary integral against a càdlàg local martingale.
* `IsIntegralOperator.isLocalMartingale`: the integral of a locally bounded predictable process
  against a local martingale is a local martingale.
* `IsIntegralOperator.exists_simpleProcess_eLpNorm_sub_le`: the approximation in `Lᵖ`, `1 ≤ p < ∞`.
* `IsIntegralOperator.eLpNorm_two_eq`: the isometry for bounded predictable integrands.
* `IsIntegralOperator.martingale`: the integral of a bounded predictable process against a square
  integrable martingale is a square integrable martingale.
* `lintegral_sq_supUpTo_le_covariation`: `E sup_{t ≤ T} Nₜ² ≤ 4 E [N, N]_T` for a local martingale
  from `0`, finite or not.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapters II and IV

## Tags

stochastic integral, local martingale, jumps, càdlàg process, localization, Itô isometry, square
integrable martingale, Doléans measure, monotone class, maximal inequality, dominated convergence,
MSC 60H05, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M Y : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : ℝ≥0∞}

/-! ### Bounds for local martingales -/

/-- **A càdlàg local martingale is locally bounded by integrable random variables**, for a finite
measure: along a localising sequence each stopped process has, on each time interval `[0, T]`, an
integrable random variable as a bound. The filtration is any. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.locally_abs_le [IsFiniteMeasure P]
    (hM : IsLocalMartingale M 𝓕 P) :
    Locally (fun X ↦ ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ ω, ∀ t ≤ T, |X t ω| ≤ B ω)
      𝓕 M P := by
  obtain ⟨τ, hτ, hN⟩ := hM
  -- the `n`-th stopped martingale is stopped again when its running supremum reaches `n`
  let N (n : ℕ) : ℝ≥0 → Ω → ℝ :=
    stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (M i)) (τ n)
  have hNM {n : ℕ} {s : ℝ≥0} {ω : Ω} (h : (s : WithTop ℝ≥0) < τ n ω) : N n s ω = M s ω :=
    (stoppedProcess_eq_of_le h.le).trans
      (indicator_of_mem (s := {ω | ⊥ < τ n ω}) (bot_le.trans_lt h) _)
  have hsup {m n : ℕ} {t : ℝ≥0} {ω : Ω} (hm : (t : WithTop ℝ≥0) < τ m ω)
      (hn : (t : WithTop ℝ≥0) < τ n ω) : supUpTo t (N m) ω = supUpTo t (N n) ω :=
    iSup_congr fun s ↦ by
      have hs := WithTop.coe_le_coe.2 (mem_Iic.1 s.2)
      rw [hNM (hs.trans_lt hm), hNM (hs.trans_lt hn)]
  have hr (n : ℕ) (ω : Ω) : IsRightContinuous (N n · ω) := ((hN n).2 ω).isRightContinuous
  have hσ (n : ℕ) : IsStoppingTime 𝓕 (supReachTime (N n) n) :=
    isStoppingTime_supReachTime (hN n).1.stronglyAdapted (hr n) n
  refine ⟨fun n ↦ min (τ n) (supReachTime (N n) n), ⟨⟨fun n ↦ (hτ.isStoppingTime n).min (hσ n),
    ?_⟩, ?_⟩, fun n T ↦ ?_⟩
  · filter_upwards [hτ.mono, hτ.tendsto_top] with ω hω hω'
    refine (WithTop.tendsto_nhds_top_iff _).2 fun a ↦ ?_
    obtain ⟨m, hm⟩ := ((WithTop.tendsto_nhds_top_iff _).1 hω' a).exists
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (supUpTo_lt_top ((hN m).2 ω) a).ne
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop K] with n hn hKn
    have h1 := hm.trans_le (hω hn)
    refine lt_min h1 (not_le.1 fun h ↦ ?_)
    have h2 := (supReachTime_le_iff (hr n ω)).1 h
    rw [← hsup hm h1] at h2
    exact (h2.trans_lt hK).not_ge (Nat.cast_le.2 hKn)
  · filter_upwards [hτ.mono] with ω hω m n hmn
    refine le_min ((min_le_left _ _).trans (hω hmn)) (le_of_not_gt fun h ↦ ?_)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    rw [← hs] at h
    have h1 := h.trans_le (min_le_left _ _)
    have h2 := (supReachTime_le_iff (hr n ω)).1 hs.ge
    rw [← hsup h1 (h1.trans_le (hω hmn))] at h2
    exact (h.trans_le (min_le_right _ _)).not_ge
      ((supReachTime_le_iff (hr m ω)).2 ((Nat.cast_le.2 hmn).trans h2))
  let ρ : Ω → WithTop ℝ≥0 := supReachTime (N n) n
  let Z := stoppedProcess (fun i ↦ {ω | ⊥ < ρ ω}.indicator (N n i)) ρ
  have hZ : Martingale Z 𝓕 P := (isStable_martingale _ (hN n) _ (hσ n)).1
  have e : stoppedProcess (fun i ↦ {ω | ⊥ < (τ n ⊓ ρ) ω}.indicator (M i)) (τ n ⊓ ρ) = Z := by
    have h : {ω | ⊥ < (ρ ⊓ τ n) ω} = {ω | ⊥ < ρ ω} ∩ {ω | ⊥ < τ n ω} :=
      ext fun ω ↦ show ⊥ < min (ρ ω) (τ n ω) ↔ _ from lt_min_iff
    simp only [Z, N, stoppedProcess_indicator_comm', stoppedProcess_stoppedProcess,
      indicator_indicator, inf_comm (τ n), h]
  refine ⟨fun ω ↦ n + |Z T ω|, (integrable_const (n : ℝ)).add (hZ.integrable T).abs,
    fun ω t ht ↦ ?_⟩
  refine (congrArg abs (congrFun (congrFun e t) ω)).trans_le ?_
  rcases lt_or_ge (t : WithTop ℝ≥0) (ρ ω) with h1 | h1
  · have e : Z t ω = {ω | ⊥ < ρ ω}.indicator (N n t) ω := stoppedProcess_eq_of_le h1.le
    rw [e]
    exact ((norm_indicator_le_norm_self (N n t) ω).trans
      (abs_le_of_lt_supReachTime (hr n ω) h1)).trans (le_add_of_nonneg_right (abs_nonneg _))
  · have e (s : ℝ≥0) (hs : ρ ω ≤ s) : Z s ω = {ω | ⊥ < ρ ω}.indicator (N n (ρ ω).untopA) ω :=
      stoppedProcess_eq_of_ge hs
    rw [e t h1, ← e T (h1.trans (WithTop.coe_le_coe.2 ht))]
    exact le_add_of_nonneg_left n.cast_nonneg

/-! ### The limit theorem -/

/-- **Limits of local martingales.** For a finite measure, let adapted càdlàg local martingales `Yₖ`
converge to an adapted càdlàg process `Y`, uniformly on bounded time intervals in probability. If
for each `n` and each `T` the jumps of all `Yₖ` on `[0, T]` up to the time `τₙ` of a localising
sequence are bounded by one integrable random variable, then `Y` is a local martingale. -/
theorem isLocalMartingale_of_tendstoUcp [IsFiniteMeasure P]
    {Yn : ℕ → ℝ≥0 → Ω → ℝ} (hm : ∀ k, IsLocalMartingale (Yn k) 𝓕 P)
    (ha : ∀ k, StronglyAdapted 𝓕 (Yn k)) (hc : ∀ k ω, IsCadlag (Yn k · ω))
    (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) (h : TendstoUcp P Yn atTop Y)
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (hJ : ∀ (n : ℕ) (T : ℝ≥0), ∃ B : Ω → ℝ, Integrable B P ∧ ∀ k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      (t : WithTop ℝ≥0) ≤ τ n ω → |Yn k t ω - leftLim (Yn k · ω) t| ≤ B ω) :
    IsLocalMartingale Y 𝓕 P := by
  obtain ⟨φ, -, hlim⟩ := h.exists_subseq
  have hρ := hτ.min (isLocalizingSequence_supReachTime (P := P) hYa hYc)
  refine ⟨_, hρ, fun n ↦ ⟨?_, isStable_isCadlag Y hYc _ (hρ.isStoppingTime n)⟩⟩
  set ρ : Ω → WithTop ℝ≥0 := (min τ fun n : ℕ ↦ supReachTime Y n) n with hρdef
  -- the times at which `Yₖ` is at distance `1` from the limit
  let κ (k : ℕ) : Ω → WithTop ℝ≥0 := supReachTime (Yn (φ k) - Y) (1 : ℕ)
  have hκc (k : ℕ) (ω : Ω) : IsRightContinuous ((Yn (φ k) - Y) · ω) :=
    ((hc _ ω).sub (hYc ω)).isRightContinuous
  have hκ (k : ℕ) : IsStoppingTime 𝓕 (κ k) :=
    isStoppingTime_supReachTime ((ha _).sub hYa) (hκc k) _
  let σ (k : ℕ) : Ω → WithTop ℝ≥0 := min ρ (κ k)
  have hσ (k : ℕ) : IsStoppingTime 𝓕 (σ k) := (hρ.isStoppingTime n).min (hκ k)
  let Z (k : ℕ) := stoppedProcess (fun i ↦ {ω | ⊥ < σ k ω}.indicator (Yn (φ k) i)) (σ k)
  have hlt {k : ℕ} {s : ℝ≥0} {ω : Ω} (hs : (s : WithTop ℝ≥0) < σ k ω) :
      |Yn (φ k) s ω| ≤ n + 1 := by
    have h1 := abs_le_of_lt_supReachTime (hYc ω).isRightContinuous
      (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 := abs_le_of_lt_supReachTime (hκc k ω) (hs.trans_le (min_le_right _ _))
    have h3 := abs_add_le (Y s ω) ((Yn (φ k) - Y) s ω)
    rw [Pi.sub_apply, Pi.sub_apply, add_sub_cancel] at h3
    exact h3.trans (add_le_add h1 (h2.trans_eq Nat.cast_one))
  have hbound (T : ℝ≥0) : ∃ B : Ω → ℝ, Integrable B P ∧
      ∀ k, ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Z k t ω‖ ≤ B ω := by
    obtain ⟨B, hB, hBJ⟩ := hJ n T
    refine ⟨fun ω ↦ n + 1 + |B ω|, (integrable_const _).add hB.abs, fun k ↦ ?_⟩
    filter_upwards [hBJ (φ k)] with ω hω t ht
    by_cases h0 : ⊥ < σ k ω
    · set u := (min (t : WithTop ℝ≥0) (σ k ω)).untopA with hu
      have huc : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ k ω) := coe_untopA_min _ _
      have e : Z k t ω = Yn (φ k) u ω := indicator_of_mem (s := {ω | ⊥ < σ k ω}) h0 _
      rw [e, Real.norm_eq_abs]
      have huσ : (u : WithTop ℝ≥0) ≤ σ k ω := huc.trans_le (min_le_right _ _)
      rcases huσ.lt_or_eq with h1 | h1
      · exact (hlt h1).trans (le_add_of_nonneg_right (abs_nonneg _))
      · have hu0 : 0 < u := WithTop.coe_lt_coe.1 (h0.trans_eq h1.symm)
        have h2 := abs_leftLim_le_of_forall_lt (hc (φ k) ω) hu0 (a := n + 1) fun s hs ↦
          hlt ((WithTop.coe_lt_coe.2 hs).trans_eq h1)
        have h3 := hω u (WithTop.coe_le_coe.1 (huc.trans_le
          ((min_le_left _ _).trans (WithTop.coe_le_coe.2 ht))))
          (huσ.trans ((min_le_left _ _).trans (min_le_left _ _)))
        have h4 := abs_add_le (leftLim (Yn (φ k) · ω) u)
          (Yn (φ k) u ω - leftLim (Yn (φ k) · ω) u)
        rw [add_sub_cancel] at h4
        exact h4.trans (add_le_add h2 (h3.trans (le_abs_self _)))
    · have e : Z k t ω = 0 := indicator_of_notMem (s := {ω | ⊥ < σ k ω}) h0 _
      rw [e, norm_zero]
      positivity
  refine Martingale.of_dominated_limits (Y := Z)
    (hYa.stoppedProcess_indicator (fun ω ↦ (hYc ω).isRightContinuous) (hρ.isStoppingTime n))
    (fun k ↦ Locally.martingale_of_dominated ((isStable_martingale.locally _ (hm (φ k)) _
        (hσ k)).mono fun _ h ↦ h.1)
      ((ha _).stoppedProcess_indicator (fun ω ↦ (hc _ ω).isRightContinuous) (hσ k))
      fun T ↦ (hbound T).imp fun _ hB ↦ ⟨hB.1, hB.2 k⟩)
    (fun T ↦ (hbound T).imp fun _ hB ↦ ⟨hB.1, fun k ↦ (hB.2 k).mono fun _ h ↦ h T le_rfl⟩)
    fun t ↦ ?_
  filter_upwards [hlim] with ω hω
  -- late members have not left the strip of width `1` around the limit by the time `t`
  have hev : ∀ᶠ k in atTop, (t : WithTop ℝ≥0) < κ k ω := by
    filter_upwards [(hω t).eventually (gt_mem_nhds one_pos)] with k hk
    exact not_le.1 (mt (supReachTime_le_iff (hκc k ω)).1 (not_le.2 (hk.trans_eq Nat.cast_one.symm)))
  set u := (min (t : WithTop ℝ≥0) (ρ ω)).untopA with hu
  have h1 : Tendsto (fun k ↦ {ω | ⊥ < ρ ω}.indicator (Yn (φ k) u) ω) atTop
      (𝓝 ({ω | ⊥ < ρ ω}.indicator (Y u) ω)) := by
    by_cases h0 : ω ∈ {ω | ⊥ < ρ ω}
    · simp only [indicator_of_mem h0]
      exact tendsto_of_supUpTo le_rfl (hω u)
    · simp only [indicator_of_notMem h0]
      exact tendsto_const_nhds
  refine h1.congr' ?_
  filter_upwards [hev] with k hk
  have h2 : min (t : WithTop ℝ≥0) (σ k ω) = min (t : WithTop ℝ≥0) (ρ ω) := by
    change min (t : WithTop ℝ≥0) (min (ρ ω) (κ k ω)) = _
    rw [← min_assoc, min_eq_left ((min_le_left _ _).trans hk.le)]
  have h3 : ⊥ < σ k ω ↔ ⊥ < ρ ω :=
    ⟨fun h ↦ h.trans_le (min_le_left _ _), fun h ↦ lt_min h (bot_le.trans_lt hk)⟩
  simp only [Z, stoppedProcess, indicator_apply, mem_ofPred_eq, h2, h3, hu]

/-! ### The integral against a local martingale -/

/-- **The elementary integral against a càdlàg local martingale is a local martingale**, for a
finite measure. -/
theorem isLocalMartingale_simpleInt [IsFiniteMeasure P] (hM : IsLocalMartingale M 𝓕 P)
    (V : SimpleProcess ℝ 𝓕) : IsLocalMartingale (simpleInt V M) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hM
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  set N := stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (M i)) (τ n)
  have e : stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (simpleInt V M i)) (τ n)
      = simpleInt V N := by
    rw [simpleInt, simpleInt, ← SimpleProcess.stoppedProcess_integral]
    congr 1
    funext t ω
    by_cases hω : ω ∈ {ω | ⊥ < τ n ω}
    · simp only [indicator_of_mem hω, simpleIntegral_apply]
    · simp only [indicator_of_notMem hω, simpleIntegral_apply, sub_self, mul_zero,
        Finset.sum_const_zero]
  rw [e]
  exact ⟨martingale_simpleIntegral (h n).1 V, fun ω ↦ isCadlag_simpleInt V ((h n).2 ω)⟩

/-- **The integral against a local martingale is a local martingale**: if `M` is a càdlàg local
martingale, jumps allowed, and `H` is predictable and locally bounded, then `∫ H dM` is a local
martingale. The measure is finite. The filtration need be neither right-continuous nor complete. -/
theorem IsIntegralOperator.isLocalMartingale [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P M I) (hM : IsLocalMartingale M 𝓕 P)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    IsLocalMartingale (I H) 𝓕 P := by
  refine predictable_induction (C := fun H ↦ IsLocalMartingale (I H) 𝓕 P) (fun V ↦ ?_)
    (fun a H G hH hHb hG hGb h h' ↦ ?_) (fun Hn H K hHn hH hK hle hlim h ↦ ?_) hH hb
  · have hV := V.isStronglyPredictable
    have hVb := isLocallyBounded_simpleProcess (P := P) V
    refine isLocalMartingale_congr_ae (isLocalMartingale_simpleInt hM V) (hI.adapted _ hV hVb)
      (hI.cadlag _ hV hVb) ?_
    filter_upwards [hI.simple V] with ω h t using (h t).symm
  · have hS : StronglyMeasurable[𝓕.predictable] (H + a • G) := hH.add (hG.const_smul a)
    have hSb := hHb.add (hGb.const_mul a)
    refine isLocalMartingale_congr_ae (isLocalMartingale_add h
      (h'.mul_of_measurable_bot (g := fun _ ↦ a) measurable_const)) (hI.adapted _ hS hSb)
      (hI.cadlag _ hS hSb) ?_
    filter_upwards [hI.add_smul a H G hH hHb hG hGb] with ω h t using (h t).symm
  -- the jumps of `∫ Hₙ dM` are at most `|K|` times the jumps of `M`
  have hnb (n : ℕ) := hK.of_abs_le fun z ↦ (hle n z).trans (le_abs_self _)
  have hb := hK.of_tendsto hle hlim
  obtain ⟨τ, hτ, hB⟩ := hM.locally_abs_le
  have hlimI := hI.tendsto Hn H K hHn hH hK hle hlim
  obtain ⟨ρ, c, hρ, hc⟩ := hK
  refine isLocalMartingale_of_tendstoUcp h (fun n ↦ hI.adapted _ (hHn n) (hnb n))
    (fun n ↦ hI.cadlag _ (hHn n) (hnb n)) (hI.adapted _ hH hb) (hI.cadlag _ hH hb) hlimI
    (hρ.min hτ) fun n T ↦ ?_
  obtain ⟨B, hBi, hB⟩ := hB n T
  refine ⟨fun ω ↦ |c n| * (B ω + B ω), (hBi.add hBi).const_mul _, fun k ↦ ?_⟩
  filter_upwards [hI.jump_ae_eq (hHn k) (hnb k), hI.ae_isCadlag] with ω hω hMc t ht htτ
  have hB0 : 0 ≤ B ω := (abs_nonneg _).trans (hB ω 0 zero_le)
  rcases eq_zero_or_pos t with rfl | h0
  · rw [leftLim_eq_of_eq_bot _ (by simp), sub_self, abs_zero]
    positivity
  have h1 : (t : WithTop ℝ≥0) ≤ τ n ω := htτ.trans (min_le_right _ _)
  have h2 (s : ℝ≥0) (hs : s ≤ t) : |M s ω| ≤ B ω := by
    have h := hB ω s (hs.trans ht)
    rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hs).trans h1),
      indicator_of_mem (s := {ω | ⊥ < τ n ω}) ((WithTop.coe_pos.2 h0).trans_le h1)] at h
  rw [hω t, abs_mul]
  exact mul_le_mul (((hle k _).trans (le_abs_self _)).trans (abs_le_abs_of_nonneg
      ((abs_nonneg _).trans (hle k _)) ((le_abs_self _).trans
        (hc n ω t h0 (htτ.trans (min_le_left _ _))))))
    ((abs_sub _ _).trans (add_le_add (h2 t le_rfl)
      (abs_leftLim_le_of_forall_lt hMc h0 fun s hs ↦ h2 s hs.le)))
    (abs_nonneg _) (abs_nonneg _)

/-! ### The isometry -/

/-- **Approximation in `Lᵖ`.** Let `ν` be a finite measure on the predictable sets with
`‖∫₀ˢ V dM‖ₚ ≤ ‖V‖ₚ`, the right side taken for `ν`, for all simple `V` and all times `s` of a set
`S`. Then for each bounded predictable `H` there are simple `V` such that `V` is close to `H` in
`Lᵖ(ν)` and `∫₀ˢ V dM` is close to `∫₀ˢ H dM` in `Lᵖ(P)`, for all `s` of `S` at once. -/
theorem IsIntegralOperator.exists_simpleProcess_eLpNorm_sub_le
    (hI : IsIntegralOperator 𝓕 P M I) (hp1 : 1 ≤ p) (hp : p ≠ ∞) {S : Set ℝ≥0}
    {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} [IsFiniteMeasure ν]
    (hν : ∀ V : SimpleProcess ℝ 𝓕, ∀ s ∈ S,
      eLpNorm (simpleInt V M s) p P ≤ eLpNorm (uncurry ⇑V) p ν)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ V : SimpleProcess ℝ 𝓕, eLpNorm (uncurry ⇑V - H) p ν ≤ ε ∧
      ∀ s ∈ S, eLpNorm (simpleInt V M s - I H s) p P ≤ ε := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hIm {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable H) (hb : ∃ c, ∀ z, |H z| ≤ c) (s : ℝ≥0) :
      AEStronglyMeasurable (I H s) P :=
    ((hI.adapted H hH (isLocallyBounded_of_bounded hb.choose_spec) s).mono
      (𝓕.le s)).aestronglyMeasurable
  have hsimple (V : SimpleProcess ℝ 𝓕) (s : ℝ≥0) : I (uncurry ⇑V) s =ᵐ[P] simpleInt V M s :=
    (hI.simple V).mono fun ω h ↦ h s
  have hVm (V : SimpleProcess ℝ 𝓕) (s : ℝ≥0) : AEStronglyMeasurable (simpleInt V M s) P :=
    have ⟨c, hc⟩ := V.coe_bounded
    (hIm V.isStronglyPredictable ⟨c, fun z ↦ hc z.1 z.2⟩ s).congr (hsimple V s)
  have hsm {α : Type _} {m : MeasurableSpace α} {μ : Measure α} (f f' g g' : α → ℝ) (a : ℝ) :
      eLpNorm (f + a • g - (f' + a • g')) p μ
        ≤ eLpNorm (f - f') p μ + ‖a‖ₑ * eLpNorm (g - g') p μ := by
    rw [← eLpNorm_const_smul, show f + a • g - (f' + a • g') = (f - f') + a • (g - g') by
      rw [smul_sub]; abel]
    exact eLpNorm_add_le hp1
  revert ε
  refine predictable_induction_of_bounded (C := fun H ↦ ∀ {ε : ℝ≥0∞}, 0 < ε →
    ∃ V : SimpleProcess ℝ 𝓕, eLpNorm (uncurry ⇑V - H) p ν ≤ ε ∧
      ∀ s ∈ S, eLpNorm (simpleInt V M s - I H s) p P ≤ ε) (fun V ε _ ↦ ⟨V, ?_, fun s _ ↦ ?_⟩)
    (fun a H G hH hHb hG hGb h h' ε hε ↦ ?_) (fun Hn H c hHn hH hc hlim h ε hε ↦ ?_) hH hb
  · simp
  · rw [eLpNorm_congr_ae (g := 0) ((hsimple V s).mono fun ω h ↦ by simp [h]), eLpNorm_zero]
    exact zero_le
  · have hε2 := ENNReal.half_pos hε.ne'
    have ha : ‖a‖ₑ + 1 ≠ ∞ := by finiteness
    obtain ⟨V, hV, hV'⟩ := h hε2
    obtain ⟨W, hW, hW'⟩ := h' (ENNReal.div_pos hε2.ne' ha)
    have hsum {x y : ℝ≥0∞} (hx : x ≤ ε / 2) (hy : y ≤ ε / 2 / (‖a‖ₑ + 1)) :
        x + ‖a‖ₑ * y ≤ ε :=
      (add_le_add hx ((mul_le_mul' le_self_add hy).trans ENNReal.mul_div_le)).trans_eq
        (ENNReal.add_halves ε)
    refine ⟨V + a • W, ?_, fun s hs ↦ ?_⟩
    · rw [SimpleProcess.coe_add, SimpleProcess.coe_smul]
      exact (hsm (uncurry ⇑V) H (uncurry ⇑W) G a).trans (hsum hV hW)
    · have e : simpleInt (V + a • W) M s - I (H + a • G) s
          =ᵐ[P] simpleInt V M s + a • simpleInt W M s - (I H s + a • I G s) := by
        filter_upwards [hI.add_smul a H G hH (isLocallyBounded_of_bounded hHb.choose_spec) hG
          (isLocallyBounded_of_bounded hGb.choose_spec)] with ω h
        simp only [simpleInt, SimpleProcess.integral_add_left, SimpleProcess.integral_smul_left,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h s]
      rw [eLpNorm_congr_ae e]
      exact (hsm _ _ _ _ a).trans (hsum (hV' s hs) (hW' s hs))
  -- a bounded pointwise limit: one approximation with accuracy `ε / 6` for each `Hₙ`
  have hHb (z : ℝ≥0 × Ω) : |H z| ≤ c := le_of_tendsto' (hlim z).abs fun n ↦ hc n z
  set δ := ε / 6 with hδdef
  have hδ : 0 < δ := ENNReal.div_pos hε.ne' (by simp)
  choose V hV hV' using fun n ↦ h n hδ
  have h1 := tendsto_eLpNorm_sub_of_dominated_convergence (ν := ν) hp (F := Hn) (f := H)
    (fun _ ↦ c) (fun n ↦ (hHn n).aestronglyMeasurable) (memLp_const c)
    (fun n ↦ .of_forall (hc n)) (.of_forall hlim)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h1 δ hδ)
  have h2 (n : ℕ) (hn : N ≤ n) : eLpNorm (uncurry ⇑(V n) - H) p ν ≤ 2 * δ := by
    rw [two_mul, ← sub_add_sub_cancel _ (Hn n) H]
    exact (eLpNorm_add_le hp1).trans (add_le_add (hV n) (hN n hn))
  have h6 : 5 * δ ≤ ε := by
    calc 5 * δ ≤ 6 * δ := by gcongr; norm_num
      _ ≤ ε := ENNReal.mul_div_le
  refine ⟨V N, (h2 N le_rfl).trans ((mul_le_mul_left (by norm_num) δ).trans h6), fun s hs ↦ ?_⟩
  obtain ⟨φ, hφ, hφlim⟩ := (hI.tendsto Hn H (fun _ ↦ |c|) hHn hH
    (isLocallyBounded_of_bounded (c := |c|) fun _ ↦ (abs_abs c).le)
    (fun n z ↦ (hc n z).trans (le_abs_self c)) hlim).exists_subseq
  refine (Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun k ↦ simpleInt (V N) M s - I (Hn (φ k)) s) (C := 5 * δ) ?_
    (fun k ↦ (hVm _ s).sub (hIm (hHn _) ⟨c, hc _⟩ s)) ((hVm _ s).sub (hIm hH ⟨c, hHb⟩ s))
    (hφlim.mono fun ω h ↦ (tendsto_of_supUpTo le_rfl (h s)).const_sub _)).trans h6
  filter_upwards [eventually_ge_atTop N] with k hk
  have hkN : N ≤ φ k := hk.trans (hφ.id_le k)
  have h3 : eLpNorm (uncurry ⇑(V N - V (φ k))) p ν ≤ 2 * δ + 2 * δ := by
    have e : uncurry ⇑(V N - V (φ k)) = (uncurry ⇑(V N) - H) - (uncurry ⇑(V (φ k)) - H) := by
      rw [SimpleProcess.coe_sub, sub_sub_sub_cancel_right]
      rfl
    rw [e]
    exact (eLpNorm_sub_le hp1).trans (add_le_add (h2 N le_rfl) (h2 _ hkN))
  have e : simpleInt (V N) M s - I (Hn (φ k)) s
      = simpleInt (V N - V (φ k)) M s + (simpleInt (V (φ k)) M s - I (Hn (φ k)) s) := by
    simp only [simpleInt, SimpleProcess.integral_sub_left, Pi.sub_apply]
    abel
  rw [e]
  exact (eLpNorm_add_le hp1).trans
    ((add_le_add ((hν _ s hs).trans h3) (hV' _ s hs)).trans_eq (by ring))

/-- **The Itô isometry for bounded integrands.** Let `ν` be a finite measure on the predictable sets
with `E[(∫₀ᵀ V dM)²] = ∫ V² dν` for all simple `V` and one time `T`. Then
`E[(∫₀ᵀ H dM)²] = ∫ H² dν` for all bounded predictable `H`. Both are stated for the `L²` norms. A
square integrable martingale has such a measure (`exists_isometry_measure`). -/
theorem IsIntegralOperator.eLpNorm_two_eq (hI : IsIntegralOperator 𝓕 P M I)
    {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} [IsFiniteMeasure ν]
    (hν : ∀ V : SimpleProcess ℝ 𝓕, eLpNorm (simpleInt V M T) 2 P = eLpNorm (uncurry ⇑V) 2 ν)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c) :
    eLpNorm (I H T) 2 P = eLpNorm H 2 ν := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hsub {α : Type _} {m : MeasurableSpace α} {μ : Measure α} (f g : α → ℝ) :
      eLpNorm f 2 μ ≤ eLpNorm g 2 μ + eLpNorm (g - f) 2 μ := by
    have h := eLpNorm_sub_le (f := g) (g := g - f) (μ := μ) one_le_two
    rwa [sub_sub_cancel] at h
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  all_goals
    obtain ⟨V, hV, hV'⟩ := hI.exists_simpleProcess_eLpNorm_sub_le one_le_two ENNReal.ofNat_ne_top
      (S := {T}) (ν := ν) (fun V s hs ↦ by rw [hs, hν V]) hH hb
      (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne'))
    have hV' := hV' T rfl
    rw [← ENNReal.add_halves (ε : ℝ≥0∞), ← add_assoc]
  · refine (hsub (I H T) (simpleInt V M T)).trans (add_le_add ?_ hV')
    rw [hν V, ← sub_add_cancel (uncurry ⇑V) H, add_comm]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_right hV _)
  · have h1 := hsub (μ := ν) H (uncurry ⇑V)
    rw [← hν V] at h1
    refine h1.trans (add_le_add ?_ hV)
    rw [← sub_add_cancel (simpleInt V M T) (I H T), add_comm]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_right hV' _)

/-- **The integral of a bounded integrand against a square integrable martingale is a square
integrable martingale.** Here `P` is finite, `H` is bounded and predictable, and `M` is a martingale
with right-continuous paths and `M_t` in `L²` for each `t`. -/
theorem IsIntegralOperator.martingale [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P M I)
    (hM : Martingale M 𝓕 P) (hc : ∀ ω, IsRightContinuous (M · ω)) (hL2 : ∀ t, MemLp (M t) 2 P)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c) :
    Martingale (I H) 𝓕 P ∧ ∀ t, MemLp (I H t) 2 P := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have ha := hI.adapted H hH (isLocallyBounded_of_bounded hb.choose_spec)
  have hIL2 (t : ℝ≥0) : MemLp (I H t) 2 P := by
    obtain ⟨ν, hνf, hν⟩ := exists_isometry_measure hM hc (hL2 t)
    obtain ⟨c, hc⟩ := hb
    have h1 := (MemLp.of_bound (p := 2) (μ := ν) hH.aestronglyMeasurable c
      (.of_forall hc)).eLpNorm_lt_top
    exact (hI.eLpNorm_two_eq hν hH ⟨c, hc⟩).trans_lt h1
  refine ⟨⟨ha, fun s t hst ↦ ?_⟩, hIL2⟩
  obtain ⟨ν, hνf, hν⟩ := exists_isometry_measure hM hc (hL2 t)
  have hmart (V : SimpleProcess ℝ 𝓕) := martingale_simpleIntegral hM V
  have hle (V : SimpleProcess ℝ 𝓕) (r : ℝ≥0) (hr : r ∈ Iic t) :
      eLpNorm (simpleInt V M r) 2 P ≤ eLpNorm (uncurry ⇑V) 2 ν :=
    (eLpNorm_congr_ae ((hmart V).condExp_ae_eq hr)).symm.trans_le
      ((eLpNorm_condExp_le_eLpNorm _ one_le_two).trans_eq (hν V))
  have h0 : eLpNorm (P[I H t|𝓕 s] - I H s) 2 P ≤ 0 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨V, -, hV⟩ := hI.exists_simpleProcess_eLpNorm_sub_le one_le_two ENNReal.ofNat_ne_top
      hle hH hb (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne'))
    have e : P[I H t|𝓕 s] - I H s
        =ᵐ[P] (simpleInt V M s - I H s) - P[simpleInt V M t - I H t|𝓕 s] := by
      filter_upwards [condExp_sub ((hmart V).integrable t) ((hIL2 t).integrable one_le_two) (𝓕 s),
        (hmart V).condExp_ae_eq hst] with ω h1 h2
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h1, Pi.sub_apply, h2]
      ring
    rw [eLpNorm_congr_ae e, zero_add, ← ENNReal.add_halves (ε : ℝ≥0∞)]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hV s hst)
      ((eLpNorm_condExp_le_eLpNorm _ one_le_two).trans (hV t self_mem_Iic)))
  exact (sub_ae_eq_zero _ _).1 ((eLpNorm_eq_zero_iff two_ne_zero).1 (le_antisymm h0 zero_le))

/-! ### The maximal inequality -/

/-- The maximal inequality for a local martingale with all paths from `0`. -/
private lemma lintegral_sq_supUpTo_le_covariation_aux [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ}
    {J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hN : IsLocalMartingale N 𝓕 P) (ha : StronglyAdapted 𝓕 N)
    (hc : ∀ ω, IsCadlag (N · ω)) (h0 : ∀ ω, N 0 ω = 0) (hJ : IsIntegralOperator 𝓕 P N J)
    (T : ℝ≥0) :
    ∫⁻ ω, supUpTo T N ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (covariation J J N N T ω) ∂P := by
  set V := covariation J J N N with hV
  have hr (ω : Ω) : IsRightContinuous (N · ω) := (hc ω).isRightContinuous
  have hVa : StronglyAdapted 𝓕 V := stronglyAdapted_covariation hJ hJ ha hc ha hc
  have hV0 : ∀ᵐ ω ∂P, 0 ≤ V T ω ∧ ∀ t ≤ T, V t ω ≤ V T ω := by
    filter_upwards [ae_monotone_covariation_self hJ ha hc, ae_covariation_zero hJ hJ ha hc ha hc]
      with ω hω h
    exact ⟨h.symm.trans_le (hω zero_le), fun t ht ↦ hω ht⟩
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (V T ω) ∂P = ∞
  · rw [hfin, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hVi : Integrable (V T) P := by
    refine ⟨((hVa T).mono (𝓕.le T)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hV0.mono fun _ h ↦ h.1)]
    exact lt_top_iff_ne_top.2 hfin
  set L := J (leftProcess N) with hL
  have hLm : StronglyMeasurable[𝓕.predictable] (leftProcess N) :=
    stronglyMeasurable_leftProcess ha hc
  have hLb : IsLocallyBounded 𝓕 P (leftProcess N) := isLocallyBounded_leftProcess ha hc
  have hLl : IsLocalMartingale L 𝓕 P := hJ.isLocalMartingale hN hLm hLb
  have hLa : StronglyAdapted 𝓕 L := hJ.adapted _ hLm hLb
  have hLc (ω : Ω) : IsCadlag (L · ω) := hJ.cadlag _ hLm hLb ω
  have hid (t : ℝ≥0) (ω : Ω) : N t ω ^ 2 = V t ω + 2 * L t ω := by
    simp only [hV, covariation, h0, hL]
    ring
  obtain ⟨τ, hτ, hm⟩ := hN
  -- the bound for the martingale stopped at `τ n`
  have key (n : ℕ) : ∫⁻ ω, supUpTo T (stoppedProcess N (τ n)) ω ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ENNReal.ofReal (V T ω) ∂P := by
    have hmn := hm n
    rw [stoppedProcess_indicator_of_zero h0] at hmn
    have hD := hmn.1.lintegral_iSup_le_enorm_rpow_le T
      (fun ω ↦ (hmn.2 ω).isRightContinuous) one_lt_two
    have e4 : ENNReal.ofReal (((2 : ℝ) / (2 - 1)) ^ (2 : ℝ)) = 4 := by norm_num
    rw [e4] at hD
    have e1 (ω : Ω) : (⨆ t ≤ T, ‖stoppedProcess N (τ n) t ω‖ₑ) ^ (2 : ℝ)
        = supUpTo T (stoppedProcess N (τ n)) ω ^ 2 := by
      rw [ENNReal.rpow_two, supUpTo, iSup_subtype]
      rfl
    simp_rw [e1] at hD
    refine hD.trans (mul_le_mul_right ?_ _)
    -- the supermartingale `∫ N₋ dN`, stopped
    set ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (T : WithTop ℝ≥0) (τ n ω) with hρ
    have hρs : IsStoppingTime 𝓕 ρ := (isStoppingTime_const 𝓕 T).min (hτ.isStoppingTime n)
    set X := stoppedProcess (fun i ↦ {ω | ⊥ < ρ ω}.indicator (L i)) ρ with hX
    have hXl : IsLocalMartingale X 𝓕 P := isStable_martingale.locally _ hLl ρ hρs
    have hXt (t : ℝ≥0) (ω : Ω) (h : ⊥ < ρ ω) : ∃ u ≤ T, X t ω = L u ω :=
      ⟨(min (t : WithTop ℝ≥0) (ρ ω)).untopA, WithTop.coe_le_coe.1 ((coe_untopA_min _ _).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))),
        indicator_of_mem (s := {ω | ⊥ < ρ ω}) h _⟩
    have hXn (t : ℝ≥0) (ω : Ω) (h : ¬ ⊥ < ρ ω) : X t ω = 0 :=
      indicator_of_notMem (s := {ω | ⊥ < ρ ω}) h _
    have hX0 : X 0 =ᵐ[P] 0 := by
      filter_upwards [hJ.zero_ae_eq hLm hLb] with ω hω
      by_cases h : ⊥ < ρ ω
      · refine (indicator_of_mem (s := {ω | ⊥ < ρ ω}) h _).trans ?_
        simpa [untopA_min_zero] using hω
      · exact hXn 0 ω h
    have hXs : Supermartingale X 𝓕 P := by
      refine supermartingale_of_isLocalMartingale_of_integrable_le hXl
        (hLa.stoppedProcess_indicator (fun ω ↦ (hLc ω).isRightContinuous) hρs)
        ((integrable_congr hX0).2 (integrable_zero _ _ _)) fun S ↦ ⟨fun ω ↦ -V T ω, hVi.neg, ?_⟩
      filter_upwards [hV0] with ω hω t _
      by_cases h : ⊥ < ρ ω
      · obtain ⟨u, hu, e⟩ := hXt t ω h
        rw [e]
        linarith [hω.2 u hu, sq_nonneg (N u ω), hid u ω, hω.1]
      · rw [hXn t ω h]
        linarith [hω.1]
    have hXT : ∫ ω, X T ω ∂P ≤ 0 := by
      have h1 := hXs.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
      rwa [setIntegral_univ, setIntegral_univ, integral_congr_ae hX0, integral_zero'] at h1
    have hle : ∀ᵐ ω ∂P, stoppedProcess N (τ n) T ω ^ 2 ≤ V T ω + 2 * X T ω := by
      filter_upwards [hV0] with ω hω
      by_cases h : ⊥ < ρ ω
      · have e1 : X T ω = L (ρ ω).untopA ω := by
          refine (indicator_of_mem (s := {ω | ⊥ < ρ ω}) h _).trans ?_
          rw [min_eq_right (min_le_left _ _)]
        have hu : (ρ ω).untopA ≤ T := WithTop.coe_le_coe.1
          ((coe_untopA_min _ _).trans_le (min_le_left _ _))
        have e2 := hid (ρ ω).untopA ω
        rw [e1]
        exact e2.trans_le (add_le_add_left (hω.2 _ hu) _)
      · have e : stoppedProcess N (τ n) T ω = 0 := by
          have h1 : ρ ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := not_bot_lt_iff.1 h
          change N (ρ ω).untopA ω = 0
          rw [h1]
          exact h0 ω
        rw [e, hXn T ω h]
        linarith [hω.1]
    have hint : Integrable (fun ω ↦ V T ω + 2 * X T ω) P :=
      hVi.add ((hXs.integrable T).const_mul 2)
    calc ∫⁻ ω, ‖stoppedProcess N (τ n) T ω‖ₑ ^ (2 : ℝ) ∂P
        = ∫⁻ ω, ENNReal.ofReal (stoppedProcess N (τ n) T ω ^ 2) ∂P := lintegral_congr fun ω ↦ by
          rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
            sq_abs]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (V T ω + 2 * X T ω) ∂P :=
          lintegral_mono_ae (hle.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)
      _ = ENNReal.ofReal (∫ ω, (V T ω + 2 * X T ω) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (hle.mono fun ω h ↦ (sq_nonneg _).trans h)).symm
      _ ≤ ENNReal.ofReal (∫ ω, V T ω ∂P) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add hVi ((hXs.integrable T).const_mul 2), integral_const_mul]
          linarith
      _ = ∫⁻ ω, ENNReal.ofReal (V T ω) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hVi (hV0.mono fun _ h ↦ h.1)
  -- the times `τ n` tend to infinity
  have hms (n : ℕ) : Measurable fun ω ↦ supUpTo T (stoppedProcess N (τ n)) ω ^ 2 :=
    ((measurable_supUpTo (stronglyAdapted_stoppedProcess ha hr (hτ.isStoppingTime n)) (fun ω ↦ by
      have := (hm n).2 ω
      rw [stoppedProcess_indicator_of_zero h0] at this
      exact this.isRightContinuous) T).mono (𝓕.le T) le_rfl).pow_const 2
  calc ∫⁻ ω, supUpTo T N ω ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ supUpTo T (stoppedProcess N (τ n)) ω ^ 2) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hτ.tendsto_top] with ω hω
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))] with n hn
        refine pow_le_pow_left' (iSup_mono fun t ↦ ?_) 2
        have e : stoppedProcess N (τ n) t ω = N t ω :=
          stoppedProcess_eq_of_le
            ((WithTop.coe_le_coe.2 (show (t : ℝ≥0) ≤ T from t.2)).trans (le_of_lt hn))
        exact (congrArg _ e).ge
    _ ≤ liminf (fun n ↦ ∫⁻ ω, supUpTo T (stoppedProcess N (τ n)) ω ^ 2 ∂P) atTop :=
        lintegral_liminf_le hms
    _ ≤ 4 * ∫⁻ ω, ENNReal.ofReal (V T ω) ∂P :=
        liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (key n)

/-- **The maximal inequality for the quadratic variation**: `E sup_{t ≤ T} Nₜ² ≤ 4 E [N, N]_T` for a
càdlàg local martingale `N` with `N₀ = 0` almost surely and a finite measure. The right side may be
infinite. -/
theorem lintegral_sq_supUpTo_le_covariation [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ}
    {J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hN : IsLocalMartingale N 𝓕 P) (ha : StronglyAdapted 𝓕 N)
    (hc : ∀ ω, IsCadlag (N · ω)) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hJ : IsIntegralOperator 𝓕 P N J)
    (T : ℝ≥0) :
    ∫⁻ ω, supUpTo T N ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (covariation J J N N T ω) ∂P := by
  let N' : ℝ≥0 → Ω → ℝ := fun t ω ↦ N t ω - N 0 ω
  have ha' : StronglyAdapted 𝓕 N' := fun t ↦ (ha t).sub ((ha 0).mono (𝓕.mono zero_le))
  have hc' (ω : Ω) : IsCadlag (N' · ω) := (hc ω).sub .const
  have he : ∀ᵐ ω ∂P, ∀ t, N t ω = N' t ω := h0.mono fun ω h t ↦ by simp only [N', h, sub_zero]
  have hJ' : IsIntegralOperator 𝓕 P N' J := hJ.iff_of_sub_zero.2 (h0.mono fun ω h t ↦ by
    simp only [N', sub_self, sub_zero])
  have h1 := lintegral_sq_supUpTo_le_covariation_aux
    (isLocalMartingale_congr_ae hN ha' hc' he) ha' hc'
    (fun ω ↦ sub_self _) hJ' T
  refine (lintegral_congr_ae ?_).trans_le (h1.trans_eq (congrArg _ (lintegral_congr_ae ?_)))
  · filter_upwards [he] with ω h
    simp only [supUpTo, h]
  · filter_upwards [covariation_ae_eq hJ' hJ hJ' hJ ha' hc' ha hc ha' hc' ha hc
      (he.mono fun ω h t ↦ (h t).symm) (he.mono fun ω h t ↦ (h t).symm)] with ω h
    rw [h]

end MathFinLib
