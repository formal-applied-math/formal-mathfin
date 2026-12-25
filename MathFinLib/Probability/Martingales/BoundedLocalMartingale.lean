/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin, Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.DominatedLimit
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Martingales.StoppedProcessPaths
public import MathFinLib.Probability.Brownian.ExitTime
public import BrownianMotion.StochasticIntegral.LocalMartingale

/-!
# Bounded local martingales and smaller filtrations

Promotion is proved by dominated convergence of localized set integrals. The file lives in
`Probability/` because the promotion is general: the American-put stopping development and the
localisation of Lévy's characterisation (`LevyCharacterization`) both use it.
No unproved upstream optional-sampling or uniform-integrability result is used.
Adaptation to the target filtration is explicit; a local property alone is
not silently treated as pointwise adaptation on exceptional null outcomes.

## Main results

* `Locally.martingale_of_dominated` promotes a local martingale with integrable envelopes
  over initial intervals of any linearly ordered clock.
* `martingale_smaller_filtration`: a martingale for `𝓖` that is adapted to a smaller filtration
  `𝓕 ≤ 𝓖` is a martingale for `𝓕`.
* `locally_bounded_localMartingale_is_martingale`: an adapted local martingale that is bounded on
  `[0,T]` for each `T` is a martingale.
* `bounded_localMartingale_is_martingale`: an adapted local martingale bounded by a constant is a
  martingale.
* `martingale_stoppedProcess_of_locally_bounded`: an adapted continuous-path local martingale
  stopped at a stopping time `ρ` with `⊥ < ρ` everywhere, whose stopped process is bounded on
  `[0,T]` for each `T`, is a martingale.
* `exists_martingale_eqOn`: a continuous-path local martingale with `X 0 = 0` almost surely has a
  localising sequence `σ` such that each `N` has a continuous-path martingale `Y` agreeing almost
  surely with `X` at each time `t ≤ σ N`.
* `Martingale.mul_of_stronglyMeasurable_bot`, `IsLocalMartingale.mul_of_measurable_bot`: a
  factor known at the initial time keeps a martingale or a local martingale one.
* `isLocalMartingale_min_const`: a continuous local martingale frozen at a fixed time.
* `isLocalMartingale_of_forall_min`: the converse for all integer times: a continuous adapted
  process from `0` that is a local martingale when frozen at each `n` is a local martingale.
* `isLocalMartingale_of_le_filtration`: a continuous local martingale from `0` is one for every
  smaller filtration to which it is adapted.
* `isLocalMartingale_congr_ae`: a process `Y` adapted with càdlàg paths and almost surely equal
  to a local martingale `X` (`X ≡ᵐ[P] Y`) is a local martingale.

## Tags

local martingale, localization, dominated convergence, martingale property, smaller filtration,
MSC 60G44, MSC 60G48
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {𝓕 : Filtration ι m}

omit [IsFiniteMeasure P] in
/-- At each fixed date, localization with the initial indicator agrees with
the original path eventually, almost surely. -/
lemma IsLocalizingSequence.eventuallyEq_stoppedProcess_indicator {E : Type*} [Zero E]
    {σ : ℕ → Ω → WithTop ι} (hσ : IsLocalizingSequence 𝓕 σ P) (S : ι → Ω → E) (t : ι) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (S i)) (σ n) t ω = S t ω := by
  filter_upwards [hσ.tendsto_top] with ω hω
  filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
  change (↑t : WithTop ι) < σ n ω at hn
  rw [stoppedProcess_eq_of_le hn.le, Set.indicator_of_mem
    (s := {ω | ⊥ < σ n ω}) (bot_le.trans_lt hn)]

/-- A local martingale is a martingale if its paths up to each deterministic date have
an integrable envelope. The envelope and localizing sequence may both depend on the law.
One almost sure bound per time interval is needed, covering all dates in that interval. -/
theorem Locally.martingale_of_dominated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {S : ι → Ω → E}
    (hl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 S P)
    (ha : StronglyAdapted 𝓕 S)
    (hb : ∀ t, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ i ≤ t, ‖S i ω‖ ≤ B ω) :
    Martingale S 𝓕 P := by
  obtain ⟨σ, hσ, hm⟩ := hl
  let Y := fun n : ℕ ↦ stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (S i)) (σ n)
  refine Martingale.of_dominated_limits ha (Y := Y) hm ?_ ?_
  · intro t
    obtain ⟨B, hB, hu⟩ := hb t
    refine ⟨B, hB, fun n ↦ ?_⟩
    filter_upwards [hu] with ω hω
    have hle := WithTop.untopA_le (min_le_left (↑t : WithTop ι) (σ n ω))
    exact (norm_indicator_le_norm_self _ _).trans (hω _ hle)
  · intro t
    filter_upwards [hσ.eventuallyEq_stoppedProcess_indicator S t] with ω hω
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hω)

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- **A bounded factor known at the initial time keeps a martingale a martingale.** -/
theorem _root_.MeasureTheory.Martingale.mul_of_stronglyMeasurable_bot {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 ⊥] g) {C : ℝ}
    (hC : ∀ ω, ‖g ω‖ ≤ C) : Martingale (fun t ω ↦ g ω * M t ω) 𝓕 P := by
  have hgm (s : ι) : StronglyMeasurable[𝓕 s] g := hg.mono (𝓕.mono bot_le)
  refine ⟨fun t ↦ (hgm t).mul (hM.stronglyAdapted t), fun s t hst ↦ ?_⟩
  filter_upwards [condExp_stronglyMeasurable_mul_of_bound (𝓕.le s) (hgm s) (hM.integrable t) C
    (ae_of_all _ hC), hM.condExp_ae_eq hst] with ω h1 h2
  exact h1.trans (congrArg (g ω * ·) h2)

/-- **A factor known at the initial time keeps a local martingale a local martingale.** No
bound or integrability is asked of the factor: localise further on the events `|g| ≤ n`. -/
theorem IsLocalMartingale.mul_of_measurable_bot {M : ι → Ω → ℝ} (hM : IsLocalMartingale M 𝓕 P)
    {g : Ω → ℝ} (hg : Measurable[𝓕 ⊥] g) : IsLocalMartingale (fun t ω ↦ g ω * M t ω) 𝓕 P := by
  obtain ⟨σ, hσ, hloc⟩ := hM
  classical
  let G (n : ℕ) : Set Ω := {ω | ‖g ω‖ ≤ n}
  have hG (n : ℕ) : MeasurableSet[𝓕 ⊥] (G n) :=
    measurableSet_le (continuous_norm.measurable.comp hg) measurable_const
  let θ (n : ℕ) (ω : Ω) : WithTop ι := if ω ∈ G n then ⊤ else ⊥
  have hθ (n : ℕ) : IsStoppingTime 𝓕 (θ n) := fun t ↦ by
    have he : {ω | θ n ω ≤ (t : WithTop ι)} = (G n)ᶜ := by
      ext ω
      by_cases hω : ω ∈ G n
      · simp [θ, hω]
      · simp [θ, hω]
    exact he ▸ 𝓕.mono bot_le _ (hG n).compl
  have hθloc : IsLocalizingSequence 𝓕 θ P := by
    refine ⟨⟨hθ, ae_of_all _ fun ω ↦ ?_⟩, ae_of_all _ fun ω m n hmn ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖g ω‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      exact (ite_eq_left (show ω ∈ G n from hN.trans (Nat.cast_le.mpr hn))).symm
    · by_cases hω : ω ∈ G m
      · have hω' : ω ∈ G n :=
          show ‖g ω‖ ≤ n from (show ‖g ω‖ ≤ m from hω).trans (Nat.cast_le.mpr hmn)
        simp [θ, hω, hω']
      · simp [θ, hω]
  refine ⟨σ ⊓ θ, hσ.min hθloc, fun n ↦ ?_⟩
  have he : stoppedProcess (fun t ↦ {ω | ⊥ < (σ ⊓ θ) n ω}.indicator fun ω ↦ g ω * M t ω)
        ((σ ⊓ θ) n) = fun t ω ↦ (G n).indicator g ω
          * stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (M i)) (σ n) t ω := by
    funext t ω
    by_cases hω : ω ∈ G n
    · have h : (σ ⊓ θ) n ω = σ n ω := by simp [θ, hω]
      simp only [stoppedProcess, Set.indicator_apply, Set.mem_ofPred_eq, h, ite_eq_left hω]
      split_ifs <;> simp
    · have h' : θ n ω = ⊥ := ite_eq_right hω
      have h : (σ ⊓ θ) n ω = ⊥ := by simp [h']
      simp [stoppedProcess, h, h', hω]
  rw [he]
  refine ⟨(hloc n).1.mul_of_stronglyMeasurable_bot (hg.indicator (hG n)).stronglyMeasurable
    (C := n) fun ω ↦ ?_, fun ω ↦ ((hloc n).2 ω).const_smul ((G n).indicator g ω)⟩
  by_cases hω : ω ∈ G n
  · rw [Set.indicator_of_mem hω]
    exact hω
  · rw [Set.indicator_of_notMem hω, norm_zero]
    exact n.cast_nonneg

end ProbabilityTheory

namespace MathFinLib

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}

theorem martingale_smaller_filtration (hFG : 𝓕 ≤ 𝓖) (hX : Martingale X 𝓖 P)
    (hadapt : StronglyAdapted 𝓕 X) : Martingale X 𝓕 P :=
  martingale_iff_setIntegral_eq.2 ⟨hadapt, hX.integrable,
    fun _ _ hij _ hs => hX.setIntegral_eq hij (hFG _ _ hs)⟩

theorem locally_bounded_localMartingale_is_martingale (hX : IsLocalMartingale X 𝓕 P)
    (hadapt : StronglyAdapted 𝓕 X)
    (hbound : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t, t ≤ T → ∀ ω, ‖X t ω‖ ≤ C) :
    Martingale X 𝓕 P := by
  refine Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1) hX) hadapt ?_
  intro t
  obtain ⟨C, hC⟩ := hbound t
  exact ⟨fun _ ↦ C, integrable_const _, ae_of_all _ fun ω u hu ↦ hC u hu ω⟩

theorem bounded_localMartingale_is_martingale (hX : IsLocalMartingale X 𝓕 P)
    (hadapt : StronglyAdapted 𝓕 X) {C : ℝ}
    (hbound : ∀ t ω, ‖X t ω‖ ≤ C) : Martingale X 𝓕 P :=
  locally_bounded_localMartingale_is_martingale hX hadapt
    (fun _ => ⟨C,fun t _ ω => hbound t ω⟩)

/-- **A continuous adapted local martingale stopped at a positive stopping time where it is
locally bounded is a martingale.** Stopping a local martingale keeps it a local martingale
(`IsStable.locally`); at a positive `ρ` the stopping indicator is inert
(`stoppedProcess_indicator_eq`), so this is `locally_bounded_localMartingale_is_martingale`. -/
theorem martingale_stoppedProcess_of_locally_bounded {ρ : Ω → WithTop ℝ≥0}
    (hX : IsLocalMartingale X 𝓕 P) (hXad : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hρ : IsStoppingTime 𝓕 ρ) (hpos : ∀ ω, ⊥ < ρ ω)
    (hbound : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t, t ≤ T → ∀ ω, ‖stoppedProcess X ρ t ω‖ ≤ C) :
    Martingale (stoppedProcess X ρ) 𝓕 P := by
  have hloc := (isStable_martingale (𝓕 := 𝓕) (P := P)).locally X hX _ hρ
  rw [stoppedProcess_indicator_eq hpos] at hloc
  have had := hXad.stoppedProcess_indicator (fun ω ↦ (hXc ω).isCadlag.isRightContinuous) hρ
  rw [stoppedProcess_indicator_eq hpos] at had
  exact locally_bounded_localMartingale_is_martingale hloc had hbound

omit [IsFiniteMeasure P] in
/-- **A continuous local martingale is, along its localising sequence, a continuous martingale.**
For `σ` the localising sequence of `X`, each `N` has a continuous martingale `Y` (`X` stopped at
`σ N`, zeroed where `σ N = 0`) with `X t = Y t` almost surely on `{t ≤ σ N}`. The zeroing is
invisible because `X 0 = 0` almost surely. -/
theorem exists_martingale_eqOn (hX : IsLocalMartingale X 𝓕 P)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 σ P ∧ ∀ N, ∃ Y : ℝ≥0 → Ω → ℝ,
      Martingale Y 𝓕 P ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ σ N ω → X t ω = Y t ω := by
  obtain ⟨σ, hσ, hloc⟩ := hX
  refine ⟨σ, hσ, fun N ↦ ⟨_, (hloc N).1, fun ω ↦ ?_, fun t ↦ hX0.mono fun ω h0 hle ↦ ?_⟩⟩
  · by_cases hpos : ⊥ < σ N ω
    · simp only [stoppedProcess, Set.indicator_of_mem (show ω ∈ {ω | ⊥ < σ N ω} from hpos)]
      exact (hXc ω).comp (continuous_untopA_min _)
    · simp only [stoppedProcess, Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < σ N ω} from hpos)]
      exact continuous_const
  · by_cases hpos : ⊥ < σ N ω
    · rw [stoppedProcess_eq_of_le hle, Set.indicator_of_mem (show ω ∈ {ω | ⊥ < σ N ω} from hpos)]
    · obtain rfl : t = 0 := le_antisymm (WithTop.coe_le_coe.1 (hle.trans (not_lt.1 hpos))) zero_le
      rw [h0]
      simp only [stoppedProcess]
      rw [Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < σ N ω} from hpos)]

/-- A continuous local martingale frozen at a fixed time is a local martingale. -/
theorem isLocalMartingale_min_const {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale M 𝓕 P)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (S : ℝ≥0) :
    IsLocalMartingale (fun t ↦ M (min t S)) 𝓕 P := by
  obtain ⟨τ, hτ, hloc⟩ := hM
  refine ⟨τ, hτ, fun n ↦ ⟨?_, isStable_isCadlag (fun t ↦ M (min t S))
    (fun ω ↦ ((hMc ω).comp (continuous_id.min continuous_const)).isCadlag) _
    (hτ.isStoppingTime n)⟩⟩
  have h : stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (M (min i S))) (τ n)
      = fun t ↦ stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (M i)) (τ n) (min t S) := by
    funext t ω
    have e : min (min (t : WithTop ℝ≥0) (τ n ω)).untopA S
        = (min ((min t S : ℝ≥0) : WithTop ℝ≥0) (τ n ω)).untopA := by
      cases τ n ω using WithTop.recTopCoe with
      | top =>
        rw [min_eq_left (le_top : ((min t S : ℝ≥0) : WithTop ℝ≥0) ≤ ⊤)]
        rfl
      | coe u =>
        simp only [← WithTop.coe_min]
        exact min_right_comm t u S
    exact congrArg (fun s ↦ {ω | ⊥ < τ n ω}.indicator (M s) ω) e
  rw [h]
  exact martingale_min_of_martingale (hloc n).1 S

omit [IsFiniteMeasure P] in
/-- **A process indistinguishable from a local martingale is one**, provided it is adapted with
cadlag paths: the stopped processes are almost surely equal at each time, hence have the same
conditional expectations, and the stopped `Y` is adapted. -/
theorem isLocalMartingale_congr_ae {Y : ℝ≥0 → Ω → ℝ} (hX : IsLocalMartingale X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω)
    (hXY : X ≡ᵐ[P] Y) : IsLocalMartingale Y 𝓕 P := by
  obtain ⟨τ, hτ, hloc⟩ := hX
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  obtain ⟨hmart, -⟩ := hloc n
  have ht (t : ℝ≥0) : (fun ω ↦ stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) t ω)
      =ᵐ[P] fun ω ↦ stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (Y i)) (τ n) t ω := by
    filter_upwards [hXY] with ω h
    simp only [stoppedProcess, Set.indicator_apply, h]
  exact ⟨⟨hY.stoppedProcess_indicator (fun ω ↦ (hYc ω).isRightContinuous) (hτ.isStoppingTime n),
    fun i j hij ↦ (condExp_congr_ae (ht j).symm).trans ((hmart.2 i j hij).trans (ht i))⟩,
    isStable_isCadlag Y hYc _ (hτ.isStoppingTime n)⟩

/-- **A local martingale on every horizon is a local martingale.** Let `Y` be adapted with every
path continuous and `Y 0 = 0`, and let `t ↦ Y (min t n)` be a local martingale for every `n`. Then
`Y` is a local martingale: stopped when it leaves `(−n−1, n+1)`, and at time `n + 1` at the latest,
it is bounded. The filtration need not be right-continuous. -/
theorem isLocalMartingale_of_forall_min {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, Continuous fun t ↦ Y t ω) (h0 : ∀ ω, Y 0 ω = 0)
    (h : ∀ n : ℕ, IsLocalMartingale (fun t ω ↦ Y (min t n) ω) 𝓕 P) : IsLocalMartingale Y 𝓕 P := by
  have hm (t : ℝ≥0) : Measurable[𝓕 t] (Y t) := (hY t).measurable
  let σ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    min (exitTime Y (n + 1) ω) (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0)
  have hpos (n : ℕ) (ω : Ω) : ⊥ < σ n ω :=
    lt_min (bot_lt_exitTime_succ hc h0 n ω)
      (WithTop.coe_lt_coe.2 (show (0 : ℝ≥0) < (n + 1 : ℕ) by positivity))
  have hσ : IsLocalizingSequence 𝓕 σ P :=
    { isStoppingTime := fun n ↦
        (isStoppingTime_exitTime_of_measurable hm hc _).min (isStoppingTime_const 𝓕 _)
      mono := .of_forall fun ω _ _ hle ↦ min_le_min (exitTime_mono Y ω (Nat.add_le_add_right hle 1))
        (WithTop.coe_le_coe.2 (Nat.cast_le.2 (Nat.add_le_add_right hle 1)))
      tendsto_top := .of_forall fun ω ↦ by
        have h := ((exitTime_tendsto_top hc ω).comp (tendsto_add_atTop_nat 1)).min
          (WithTop.tendsto_coe_atTop.comp (tendsto_natCast_atTop_atTop.comp
            (tendsto_add_atTop_nat 1)))
        rw [min_self] at h
        exact h }
  refine ⟨σ, hσ, fun n ↦ ⟨?_, isStable_isCadlag Y (fun ω ↦ (hc ω).isCadlag) _
    (hσ.isStoppingTime n)⟩⟩
  have he : stoppedProcess Y (σ n)
      = stoppedProcess (fun t ω ↦ Y (min t (n + 1 : ℕ)) ω) (σ n) := by
    funext t ω
    have hle : (min (t : WithTop ℝ≥0) (σ n ω)).untopA ≤ ((n + 1 : ℕ) : ℝ≥0) :=
      WithTop.coe_le_coe.1 <| (coe_untopA_min t _).le.trans <|
        (min_le_right _ _).trans (min_le_right _ _)
    exact congrArg (fun s ↦ Y s ω) (min_eq_left hle).symm
  rw [stoppedProcess_indicator_eq (hpos n), he]
  refine martingale_stoppedProcess_of_locally_bounded (h (n + 1))
    (fun t ↦ (hY _).mono (𝓕.mono (min_le_left _ _)))
    (fun ω ↦ (hc ω).comp (continuous_id.min continuous_const)) (hσ.isStoppingTime n) (hpos n)
    fun _ ↦ ⟨(n + 1 : ℕ), fun t _ ω ↦ ?_⟩
  rw [← he]
  exact abs_le_of_le_exitTime hc (lt_min_iff.1 (hpos n ω)).1
    ((coe_untopA_min t _).le.trans <| (min_le_right _ _).trans (min_le_left _ _))

/-- **A continuous local martingale is one for every smaller filtration to which it is adapted.**
Let `M` be a local martingale for `𝓖` with every path continuous and `M 0 = 0`, adapted to `𝓕 ≤ 𝓖`.
Then `M` is a local martingale for `𝓕`: it leaves `(−n−1, n+1)` at a stopping time of `𝓕`, and
stopped there it is a bounded martingale. The localizing times of `𝓖` itself need not be stopping
times of `𝓕`, so continuity is used. -/
theorem isLocalMartingale_of_le_filtration {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale M 𝓖 P)
    (hFG : 𝓕 ≤ 𝓖) (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, Continuous fun t ↦ M t ω)
    (h0 : ∀ ω, M 0 ω = 0) : IsLocalMartingale M 𝓕 P := by
  have hm (t : ℝ≥0) : Measurable[𝓕 t] (M t) := (ha t).measurable
  have hσ : IsLocalizingSequence 𝓕 (fun n ↦ exitTime M (n + 1)) P :=
    isLocalizingSequence_exitTime_succ hm hc
  refine ⟨fun n ↦ exitTime M (n + 1), hσ, fun n ↦ ⟨?_, isStable_isCadlag M
    (fun ω ↦ (hc ω).isCadlag) _ (hσ.isStoppingTime n)⟩⟩
  have hpos (ω : Ω) : ⊥ < exitTime M (n + 1) ω := bot_lt_exitTime_succ hc h0 n ω
  have had := ha.stoppedProcess_indicator (fun ω ↦ (hc ω).isCadlag.isRightContinuous)
    (hσ.isStoppingTime n)
  rw [stoppedProcess_indicator_eq hpos] at had ⊢
  exact martingale_smaller_filtration hFG (martingale_stoppedProcess_of_locally_bounded hM
    (fun t ↦ (ha t).mono (hFG t)) hc
    (fun t ↦ hFG t _ (hσ.isStoppingTime n t)) hpos
    fun _ ↦ ⟨(n + 1 : ℕ), fun t _ ω ↦ abs_stoppedProcess_exitTime_le hc h0 n t ω⟩) had

end MathFinLib
