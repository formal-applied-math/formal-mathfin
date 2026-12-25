/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.IntegrableCombinations
public import MathFinLib.Probability.Analysis.MarginalIntegrals
public import MathFinLib.Probability.Martingales.FiniteVariationIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegrator
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegral
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# σ-martingales and the lemma of Ansel and Stricker

An integrator `X` is a **σ-martingale** if `∫ φ dX` is a local martingale for some bounded
predictable `φ > 0` (`IsSigmaMartingale`). The integral `∫ H dM` of an unbounded `H` against a local
martingale `M` need not be a local martingale (Émery), but it is a σ-martingale. In a market whose
prices are σ-martingales the gains of all integrable strategies are σ-martingales, and a gain which
is bounded below is a supermartingale.

The probability is replaced by a finite measure `P`, and the filtration is complete for `P`. It need
not be right-continuous. The integrals are `stochInt` for a locally bounded integrand and
`IsVectorIntegral` for a vector of integrators and a vector of general predictable integrands.

* **Sums and integrals.** If `∫ φ dX` is a local martingale, then so is `∫ K dX` for each
  predictable `K` with `|K| ≤ c φ`. So finitely many σ-martingales have one `φ` in common, and
  `∫ H dS` is a σ-martingale by the associativity of the integral.
* **One integrand from countably many.** If countably many `∫ g j dX` are local martingales, stop
  each of them at times up to which it has an integrable bound. A sum with small weights is an
  integrand whose integral is a martingale with an integrable bound. This gives the definition by
  countably many predictable sets, and shows that being a σ-martingale is a local property.
* **The lemma of Ansel and Stricker.** Let `D n` be increasing predictable sets with the union
  `[0, ∞) × Ω` for which `Yₙ = ∫ 1_{D n} dX` is a local martingale. Then `Yₙ → X - X 0`, and each
  jump of `Yₙ` is `0` or the jump of `X`. If the jumps of `X` have an integrable lower bound, then
  the `Yₙ`, stopped when `X` is large, are supermartingales with a common integrable lower bound. By
  Fatou's lemma the limit is integrable at the stopping time. So the jumps of `X` have an integrable
  bound in absolute value there, and the limit theorem for local martingales applies.
* **The example.** Nothing is known before the time `|U|`, where `U` is uniform on `[-1/2, 1/2]`,
  and `X` jumps at this time from `0` to `1 / U`. The integrals `∫ 1_{(1/n, ∞)} dX` keep the jump
  only if it comes after `1/n`. Such a jump is bounded, and its sign does not depend on its time, so
  these integrals are martingales. But `X` is no local martingale, because `1 / U` is not integrable
  on the event `|U| ≤ a` for any `a > 0`.

## Main definitions

* `IsSigmaMartingale`: σ-martingales.

## Main results

* `isSigmaMartingale_iff_exists_martingale`, `isSigmaMartingale_iff_exists_iUnion`,
  `isSigmaMartingale_iff_exists_isVectorIntegral`: equivalent definitions, by a `φ` for which
  `∫ φ dX` is a martingale with an integrable bound, by predictable sets, and as an integral
  `X = X 0 + ∫ K dM` against a local martingale.
* `IsSigmaMartingale.add`, `IsSigmaMartingale.stoppedProcess`,
  `isSigmaMartingale_iff_forall_stoppedProcess`: sums, stopping and localisation.
* `IsVectorIntegral.isSigmaMartingale`: integrals against σ-martingales are σ-martingales.
* `IsSigmaMartingale.isLocalMartingale_iff`: a σ-martingale is a local martingale exactly if its
  negative jumps are locally bounded by integrable random variables.
* `IsSigmaMartingale.isLocalMartingale_of_le`, `IsSigmaMartingale.supermartingale_of_le`: a
  σ-martingale with integrable lower bounds is a local martingale and, if its starting value is
  integrable, a supermartingale.
* `IsVectorIntegral.isLocalMartingale_of_le`, `IsVectorIntegral.supermartingale_of_le`,
  `IsVectorIntegral.integrable_and_integral_nonpos`: the same for the gain `∫ H dS`.
* `IsSigmaMartingale.isLocalMartingale_of_isLocallyBounded`,
  `IsSigmaMartingale.isLocalMartingale_of_ae_continuous`: locally bounded σ-martingales and
  σ-martingales with continuous paths are local martingales.
* `IsSigmaMartingale.smul_add_measure`: a σ-martingale under two laws with the same null sets is one
  under their mixtures.
* `exists_isSigmaMartingale_not_isLocalMartingale`: some σ-martingale is not a local martingale.

## References

* [M. Émery, *Compensation de processus à variation finie non localement
  intégrables*][Emery1980], proposition 2
* [J.-P. Ansel and C. Stricker, *Couverture des actifs contingents et prix
  maximum*][AnselStricker1994], proposition 3.3 and corollary 3.5
* [C.-S. Chou, P.-A. Meyer and C. Stricker, *Sur les intégrales stochastiques de processus
  prévisibles non bornés*][ChouMeyerStricker1980], the vector integral
* [J. Jacod, *Intégrales stochastiques par rapport à une semi-martingale vectorielle et changements
  de filtration*][Jacod1980], the vector integral
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter IV
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  III.6.33, for the definition by predictable sets

## Tags

σ-martingale, sigma-martingale, local martingale, stochastic integral, integrable lower bound,
admissible strategy, supermartingale, Fatou's lemma, MSC 60G44, MSC 60G48, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X Y M : ℝ≥0 → Ω → ℝ} {S : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ}
  {φ K : ℝ≥0 × Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-! ### Local martingales with an integrable lower bound -/

/-- **Integrable bounds for a limit of local martingales whose negative jumps are controlled.** Let
adapted càdlàg local martingales `Yₖ` from `0` converge to an adapted càdlàg process `Y`, uniformly
on bounded time intervals in probability, for a finite measure. If for one stopping time `τ` and
each `T` the jumps of all `Yₖ` on `[0, T]` up to `τ` are at least `-B` for one integrable `B`, then,
up to `τ` and the time at which `|Y|` reaches the level `n`, the process `|Y|` is bounded on
`[0, T]` by an integrable random variable. -/
theorem TendstoUcp.exists_integrable_bound [IsFiniteMeasure P]
    {Yn : ℕ → ℝ≥0 → Ω → ℝ} (h : TendstoUcp P Yn atTop Y) (hm : ∀ k, IsLocalMartingale (Yn k) 𝓕 P)
    (ha : ∀ k, StronglyAdapted 𝓕 (Yn k)) (hc : ∀ k ω, IsCadlag (Yn k · ω))
    (h0 : ∀ k, ∀ᵐ ω ∂P, Yn k 0 ω = 0) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hτ : IsStoppingTime 𝓕 τ)
    (hJ : ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      (t : WithTop ℝ≥0) ≤ τ ω → -B ω ≤ Yn k t ω - leftLim (Yn k · ω) t) (n : ℕ) (T : ℝ≥0) :
    ∃ B : Ω → ℝ, Integrable B P ∧ ∀ ω, ∀ t : ℝ≥0, t ≤ T →
      (t : WithTop ℝ≥0) ≤ min (τ ω) (supReachTime Y n ω) → |Y t ω| ≤ B ω := by
  obtain ⟨θ, -, hlim⟩ := h.exists_subseq
  set ρ : Ω → WithTop ℝ≥0 := min τ (supReachTime Y n) with hρdef
  have hρ : IsStoppingTime 𝓕 ρ :=
    hτ.min (isStoppingTime_supReachTime hYa (fun ω ↦ (hYc ω).isRightContinuous) n)
  -- the value at the end is integrable by Fatou's lemma; before the end the level `n` is a bound
  suffices hi : Integrable (MeasureTheory.stoppedProcess Y ρ T) P by
    refine ⟨fun ω ↦ n + |MeasureTheory.stoppedProcess Y ρ T ω|, (integrable_const _).add hi.abs,
      fun ω t ht htρ ↦ ?_⟩
    change (t : WithTop ℝ≥0) ≤ ρ ω at htρ
    rcases htρ.lt_or_eq with h1 | h1
    · exact (abs_le_of_lt_supReachTime (hYc ω).isRightContinuous
        (h1.trans_le (min_le_right _ _))).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have e : MeasureTheory.stoppedProcess Y ρ T ω = Y t ω := by
        rw [stoppedProcess_eq_of_ge (h1.symm.trans_le (WithTop.coe_le_coe.2 ht)), ← h1, coe_untopA]
      exact (congrArg abs e).symm.trans_le (le_add_of_nonneg_left n.cast_nonneg)
  -- the times at which `Yₖ` is at distance `1` from the limit
  let κ (k : ℕ) : Ω → WithTop ℝ≥0 := supReachTime (Yn (θ k) - Y) (1 : ℕ)
  have hκc (k : ℕ) (ω : Ω) : IsRightContinuous ((Yn (θ k) - Y) · ω) :=
    ((hc _ ω).sub (hYc ω)).isRightContinuous
  let σ (k : ℕ) : Ω → WithTop ℝ≥0 := min ρ (κ k)
  have hσ (k : ℕ) : IsStoppingTime 𝓕 (σ k) :=
    hρ.min (isStoppingTime_supReachTime ((ha _).sub hYa) (hκc k) _)
  let Z (k : ℕ) := MeasureTheory.stoppedProcess (Yn (θ k)) (σ k)
  have hlt {k : ℕ} {s : ℝ≥0} {ω : Ω} (hs : (s : WithTop ℝ≥0) < σ k ω) :
      |Yn (θ k) s ω| ≤ n + 1 := by
    have h1 := abs_le_of_lt_supReachTime (hYc ω).isRightContinuous
      (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 := abs_le_of_lt_supReachTime (hκc k ω) (hs.trans_le (min_le_right _ _))
    have h3 := abs_add_le (Y s ω) ((Yn (θ k) - Y) s ω)
    rw [Pi.sub_apply, Pi.sub_apply, add_sub_cancel] at h3
    exact h3.trans (add_le_add h1 (h2.trans_eq Nat.cast_one))
  have hZa (k : ℕ) : StronglyAdapted 𝓕 (Z k) :=
    stronglyAdapted_stoppedProcess (ha _) (fun ω ↦ (hc _ ω).isRightContinuous) (hσ k)
  have hZ0 (k : ℕ) : ∀ᵐ ω ∂P, Z k 0 ω = 0 := by
    filter_upwards [h0 (θ k)] with ω hω
    simpa only [Z, MeasureTheory.stoppedProcess, untopA_min_zero] using hω
  have hZm (k : ℕ) : IsLocalMartingale (Z k) 𝓕 P := by
    refine isLocalMartingale_congr_ae (isStable_martingale.locally _ (hm (θ k)) _ (hσ k)) (hZa k)
      (fun ω ↦ (hc _ ω).stoppedProcess _) ?_
    filter_upwards [h0 (θ k)] with ω hω t
    by_cases h1 : ω ∈ {ω | ⊥ < σ k ω}
    · exact indicator_of_mem h1 _
    · have h2 : (min (t : WithTop ℝ≥0) (σ k ω)).untopA = 0 := by
        rw [not_bot_lt_iff.1 (show ¬⊥ < σ k ω from h1), min_bot_right]
        rfl
      simp only [Z, MeasureTheory.stoppedProcess, h2, hω]
      exact indicator_of_notMem h1 _
  have hZb (S : ℝ≥0) : ∃ B : Ω → ℝ, Integrable B P ∧ ∀ k, ∀ᵐ ω ∂P, ∀ t ≤ S, B ω ≤ Z k t ω := by
    obtain ⟨B, hB, hBJ⟩ := hJ S
    refine ⟨fun ω ↦ -(n + 1 + |B ω|), ((integrable_const _).add hB.abs).neg, fun k ↦ ?_⟩
    filter_upwards [hBJ (θ k), h0 (θ k)] with ω hω hω0 t ht
    set u := (min (t : WithTop ℝ≥0) (σ k ω)).untopA with hu
    have huc : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ k ω) := coe_untopA_min _ _
    change _ ≤ Yn (θ k) u ω
    have huσ : (u : WithTop ℝ≥0) ≤ σ k ω := huc.trans_le (min_le_right _ _)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases eq_zero_or_pos u with h1 | h1
    · rw [h1, hω0]
      linarith [abs_nonneg (B ω)]
    rcases huσ.lt_or_eq with h2 | h2
    · linarith [neg_abs_le (Yn (θ k) u ω), hlt h2, abs_nonneg (B ω)]
    · have h3 := abs_leftLim_le_of_forall_lt (hc (θ k) ω) h1 (a := n + 1) fun s hs ↦
        hlt ((WithTop.coe_lt_coe.2 hs).trans_eq h2)
      have h4 := hω u (WithTop.coe_le_coe.1 (huc.trans_le
        ((min_le_left _ _).trans (WithTop.coe_le_coe.2 ht))))
        (huσ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      linarith [neg_abs_le (leftLim (Yn (θ k) · ω) u), le_abs_self (B ω)]
  have hZs (k : ℕ) : Supermartingale (Z k) 𝓕 P :=
    supermartingale_of_isLocalMartingale_of_integrable_le (hZm k) (hZa k)
      ((integrable_congr (hZ0 k)).2 (integrable_zero _ _ _))
      fun S ↦ (hZb S).imp fun _ hB ↦ ⟨hB.1, hB.2 k⟩
  obtain ⟨B, hB, hBZ⟩ := hZb T
  refine (integrable_and_integral_le_of_tendsto (fun k ↦ (hZs k).integrable T) hB
    (fun k ↦ (hBZ k).mono fun ω h ↦ h T le_rfl)
    (.of_forall fun k ↦ (hZs k).integral_nonpos_of_bot (hZ0 k) T) tendsto_const_nhds ?_).1
  filter_upwards [hlim] with ω hω
  -- late members have not left the strip of width `1` around the limit by the time `T`
  have hev : ∀ᶠ k in atTop, (T : WithTop ℝ≥0) < κ k ω := by
    filter_upwards [(hω T).eventually (gt_mem_nhds one_pos)] with k hk
    exact not_le.1 (mt (supReachTime_le_iff (hκc k ω)).1 (not_le.2 (hk.trans_eq Nat.cast_one.symm)))
  refine (tendsto_of_supUpTo (T := (min (T : WithTop ℝ≥0) (ρ ω)).untopA) le_rfl (hω _)).congr' ?_
  filter_upwards [hev] with k hk
  have h2 : min (T : WithTop ℝ≥0) (σ k ω) = min (T : WithTop ℝ≥0) (ρ ω) := by
    change min (T : WithTop ℝ≥0) (min (ρ ω) (κ k ω)) = _
    rw [← min_assoc, min_eq_left ((min_le_left _ _).trans hk.le)]
  simp only [Z, MeasureTheory.stoppedProcess, h2]

/-- **Limits of local martingales whose negative jumps are controlled.** For a finite measure, let
adapted càdlàg local martingales `Yₖ` from `0` converge to an adapted càdlàg process `Y`, uniformly
on bounded time intervals in probability. Assume that for each `n` and each `T` one integrable
random variable `B` satisfies `-B ≤ ΔYₖ` and `|ΔYₖ| ≤ |ΔY| + B` on `[0, T]` up to the time `τₙ` of a
localising sequence, for all `k`. Then `Y` is a local martingale. -/
theorem isLocalMartingale_of_tendstoUcp_of_neg_jump [IsFiniteMeasure P]
    {Yn : ℕ → ℝ≥0 → Ω → ℝ} (hm : ∀ k, IsLocalMartingale (Yn k) 𝓕 P)
    (ha : ∀ k, StronglyAdapted 𝓕 (Yn k)) (hc : ∀ k ω, IsCadlag (Yn k · ω))
    (h0 : ∀ k, ∀ᵐ ω ∂P, Yn k 0 ω = 0) (hYa : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (h : TendstoUcp P Yn atTop Y) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (hJ : ∀ (n : ℕ) (T : ℝ≥0), ∃ B : Ω → ℝ, Integrable B P ∧ ∀ k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      (t : WithTop ℝ≥0) ≤ τ n ω → -B ω ≤ Yn k t ω - leftLim (Yn k · ω) t ∧
        |Yn k t ω - leftLim (Yn k · ω) t| ≤ |Y t ω - leftLim (Y · ω) t| + B ω) :
    IsLocalMartingale Y 𝓕 P := by
  refine isLocalMartingale_of_tendstoUcp hm ha hc hYa hYc h
    (hτ.min (isLocalizingSequence_supReachTime (P := P) hYa hYc)) fun n T ↦ ?_
  obtain ⟨B, hB, hBJ⟩ := hJ n T
  obtain ⟨C, hC, hCY⟩ := h.exists_integrable_bound hm ha hc h0 hYa hYc (hτ.isStoppingTime n)
    (fun T ↦ (hJ n T).imp fun _ h ↦ ⟨h.1, fun k ↦ (h.2 k).mono fun _ h t ht htτ ↦ (h t ht htτ).1⟩)
    n T
  refine ⟨fun ω ↦ C ω + C ω + B ω, (hC.add hC).add hB, fun k ↦ ?_⟩
  filter_upwards [hBJ k] with ω hω t ht htρ
  refine (hω t ht (htρ.trans (min_le_left _ _))).2.trans (add_le_add_left ?_ _)
  have h1 (s : ℝ≥0) (hs : s ≤ t) : |Y s ω| ≤ C ω :=
    hCY ω s (hs.trans ht) ((WithTop.coe_le_coe.2 hs).trans htρ)
  refine (abs_sub _ _).trans (add_le_add (h1 t le_rfl) ?_)
  rcases eq_zero_or_pos t with rfl | h2
  · rw [leftLim_eq_of_eq_bot _ (by simp)]
    exact h1 0 le_rfl
  · exact abs_leftLim_le_of_forall_lt (hYc ω) h2 fun s hs ↦ h1 s hs.le

/-- **A stopped local martingale is a local martingale**, also if it does not start at zero. -/
theorem isLocalMartingale_stoppedProcess [IsFiniteMeasure P] (hM : IsLocalMartingale M 𝓕 P)
    (h0 : StronglyMeasurable[𝓕 0] (M 0)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) :
    IsLocalMartingale (stoppedProcess M σ) 𝓕 P := by
  have h1 := (isStable_martingale (𝓕 := 𝓕) (P := P)).locally M hM σ hσ
  have hS : MeasurableSet[𝓕 0] {ω | ⊥ < σ ω} := hσ.measurableSet_gt 0
  convert isLocalMartingale_add h1 (isLocalMartingale_const (h0.indicator hS.compl)) using 1
  ext t ω
  by_cases h : ω ∈ {ω | ⊥ < σ ω}
  · rw [indicator_of_notMem (notMem_compl_iff.2 h), add_zero]
    simp only [stoppedProcess]
    exact (indicator_of_mem h _).symm
  · have h2 : σ ω = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
    rw [indicator_of_mem (mem_compl h)]
    simp only [stoppedProcess]
    rw [indicator_of_notMem h, zero_add, h2,
      min_eq_right (zero_le : (0 : WithTop ℝ≥0) ≤ t)]
    rfl

/-- If a process `X` stopped at `σ` is a local martingale and the adapted càdlàg process `Y` agrees
with `X` up to `σ`, almost surely, then `Y` stopped at `σ` is a local martingale. -/
theorem isLocalMartingale_stoppedProcess_congr {X Y : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ)
    (h : IsLocalMartingale (stoppedProcess X σ) 𝓕 P) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω))
    (hXY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → X t ω = Y t ω) :
    IsLocalMartingale (stoppedProcess Y σ) 𝓕 P :=
  isLocalMartingale_congr_ae h
    (stronglyAdapted_stoppedProcess hY (fun ω ↦ (hYc ω).isRightContinuous) hσ)
    (fun ω ↦ (hYc ω).stoppedProcess σ)
    (hXY.mono fun ω h t ↦ h _ ((coe_untopA_min t (σ ω)).trans_le (min_le_right _ _)))

/-! ### σ-martingales -/

/-- `X` is a **σ-martingale**: an integrator with an integral operator `I`, such that `∫ φ dX = I φ`
is a local martingale for some bounded predictable `φ` which is positive everywhere. The starting
value `X 0` is free.

The integral is part of the definition: on a filtration that is not complete an integrator need not
have one, and the function `stochInt` is then the process `0`, which is a local martingale.

The sources take `X 0 = 0` and a martingale or local martingale `M` with `X = ∫ K dM`
(`isSigmaMartingale_iff_exists_isVectorIntegral`), or predictable sets on which `X` is a uniformly
integrable martingale (Jacod and Shiryaev, III.6.33); the form with sets is proved with local
martingales (`isSigmaMartingale_iff_exists_iUnion`). The equivalences need a finite measure and a
complete filtration. -/
structure IsSigmaMartingale (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  isIntegrator : IsIntegrator 𝓕 P X
  exists_integrand : ∃ (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 × Ω → ℝ),
    IsIntegralOperator 𝓕 P X I ∧ StronglyMeasurable[𝓕.predictable] φ ∧ (∀ z, 0 < φ z) ∧
      (∃ c, ∀ z, φ z ≤ c) ∧ IsLocalMartingale (I φ) 𝓕 P

section Complete

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **Integrands below a good one are good**: if `∫ φ dX` is a local martingale and `|K| ≤ c |φ|`,
then `∫ K dX` is a local martingale. Here `φ` is predictable and locally bounded and `K` is
predictable. -/
theorem isLocalMartingale_stochInt_of_abs_le (hX : IsIntegrator 𝓕 P X)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφb : IsLocallyBounded 𝓕 P φ)
    (hM : IsLocalMartingale (stochInt 𝓕 P X φ) 𝓕 P) (hK : StronglyMeasurable[𝓕.predictable] K)
    {c : ℝ} (hle : ∀ z, |K z| ≤ c * |φ z|) : IsLocalMartingale (stochInt 𝓕 P X K) 𝓕 P := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have e : K / φ * φ = K := funext fun z ↦ div_mul_cancel_of_imp fun h ↦ by
    simpa [h] using hle z
  have h := (hX.isIntegralOperator_stochInt.assoc hφ hφb).isLocalMartingale hM (H := K / φ)
    (hK.measurable.div hφ.measurable).stronglyMeasurable
    (isLocallyBounded_of_bounded (c := |c|) fun z ↦ by
      rw [Pi.div_apply, abs_div]
      exact div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _)
        ((hle z).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _))))
  rwa [e] at h

/-- Integrators with the same increments from the time `0` have the same integrals. -/
private lemma stochInt_congr_of_sub_eq (hX : IsIntegrator 𝓕 P X) (hY : IsIntegrator 𝓕 P Y)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω - X 0 ω = Y t ω - Y 0 ω) (hK : StronglyMeasurable[𝓕.predictable] K)
    (hb : IsLocallyBounded 𝓕 P K) : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P X K t ω = stochInt 𝓕 P Y K t ω :=
  (hX.isIntegralOperator_stochInt.iff_of_sub_zero.2 h).ae_eq hY.isIntegralOperator_stochInt hK hb

/-- **One integrand without zeros is enough**: an integrator `X` is a σ-martingale if `∫ φ dX` is a
local martingale for one predictable, locally bounded `φ` which is nowhere `0`. -/
theorem isSigmaMartingale_of_ne_zero (hX : IsIntegrator 𝓕 P X)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφ0 : ∀ z, φ z ≠ 0) (hφb : IsLocallyBounded 𝓕 P φ)
    (hM : IsLocalMartingale (stochInt 𝓕 P X φ) 𝓕 P) : IsSigmaMartingale 𝓕 P X := by
  have hK : StronglyMeasurable[𝓕.predictable] fun z ↦ min |φ z| 1 :=
    @StronglyMeasurable.inf _ _ _ _ 𝓕.predictable _ _ _
      (continuous_abs.comp_stronglyMeasurable hφ) stronglyMeasurable_const
  have h0 (z : ℝ≥0 × Ω) : 0 < min |φ z| 1 := lt_min (abs_pos.2 (hφ0 z)) one_pos
  exact ⟨hX, _, _, hX.isIntegralOperator_stochInt, hK, h0, ⟨1, fun z ↦ min_le_right _ _⟩,
    isLocalMartingale_stochInt_of_abs_le hX hφ hφb hM hK (c := 1) fun z ↦ by
      rw [abs_of_pos (h0 z), one_mul]
      exact min_le_left _ _⟩

/-- An adapted càdlàg local martingale is a σ-martingale. -/
theorem isSigmaMartingale_of_isLocalMartingale (hX : IsLocalMartingale X 𝓕 P)
    (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) : IsSigmaMartingale 𝓕 P X := by
  have hI := isIntegrator_of_isLocalMartingale hX ha hc
  have h1 : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  exact isSigmaMartingale_of_ne_zero hI (φ := 1) stronglyMeasurable_const (fun _ ↦ one_ne_zero) h1
    (hI.isIntegralOperator_stochInt.isLocalMartingale hX stronglyMeasurable_const h1)

namespace IsSigmaMartingale

/-- The integrand of a σ-martingale, with the integral taken as `stochInt`. -/
private lemma exists_integrand_stochInt (hX : IsSigmaMartingale 𝓕 P X) : ∃ φ : ℝ≥0 × Ω → ℝ,
    StronglyMeasurable[𝓕.predictable] φ ∧ (∀ z, 0 < φ z) ∧ (∃ c, ∀ z, φ z ≤ c) ∧
      IsLocalMartingale (stochInt 𝓕 P X φ) 𝓕 P := by
  obtain ⟨I, φ, hI, hφ, h0, ⟨c, hc⟩, hM⟩ := hX.exists_integrand
  have hb : IsLocallyBounded 𝓕 P φ :=
    isLocallyBounded_of_bounded fun z ↦ (abs_of_pos (h0 z)).trans_le (hc z)
  have hJ := hX.isIntegrator.isIntegralOperator_stochInt
  exact ⟨φ, hφ, h0, ⟨c, hc⟩, isLocalMartingale_congr_ae hM (hJ.adapted φ hφ hb)
    (hJ.cadlag φ hφ hb) (hI.ae_eq hJ hφ hb)⟩

/-- The integrand of a σ-martingale and its local martingale. -/
private lemma exists_integrand' (hX : IsSigmaMartingale 𝓕 P X) : ∃ φ : ℝ≥0 × Ω → ℝ,
    StronglyMeasurable[𝓕.predictable] φ ∧ (∀ z, 0 < φ z) ∧ IsLocallyBounded 𝓕 P φ ∧
      ∀ (K : ℝ≥0 × Ω → ℝ) (c : ℝ), StronglyMeasurable[𝓕.predictable] K →
        (∀ z, |K z| ≤ c * φ z) → IsLocalMartingale (stochInt 𝓕 P X K) 𝓕 P := by
  obtain ⟨φ, hφ, h0, ⟨c, hc⟩, hM⟩ := hX.exists_integrand_stochInt
  have hb : IsLocallyBounded 𝓕 P φ :=
    isLocallyBounded_of_bounded fun z ↦ (abs_of_pos (h0 z)).trans_le (hc z)
  exact ⟨φ, hφ, h0, hb, fun K c hK hle ↦ isLocalMartingale_stochInt_of_abs_le hX.isIntegrator hφ hb
    hM hK fun z ↦ (hle z).trans_eq (by rw [abs_of_pos (h0 z)])⟩

/-- An adapted càdlàg process whose increments from the time `0` are indistinguishable from those of
a σ-martingale is a σ-martingale. -/
theorem congr_ae (hX : IsSigmaMartingale 𝓕 P X) (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) (h : ∀ᵐ ω ∂P, ∀ t, X t ω - X 0 ω = Y t ω - Y 0 ω) :
    IsSigmaMartingale 𝓕 P Y := by
  have h0 : StronglyMeasurable[𝓕 0] (Y 0 - X 0) := (ha 0).sub (hX.isIntegrator.adapted 0)
  have hY : IsIntegrator 𝓕 P Y := by
    refine (hX.isIntegrator.add (isIntegrator_const h0)).congr ha hc ?_
    filter_upwards [h] with ω hω t
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith [hω t]
  obtain ⟨φ, hφ, hφ0, hb, hM⟩ := hX.exists_integrand'
  have hI := hY.isIntegralOperator_stochInt
  exact isSigmaMartingale_of_ne_zero hY hφ (fun z ↦ (hφ0 z).ne') hb (isLocalMartingale_congr_ae
    (hM φ 1 hφ fun z ↦ by rw [abs_of_pos (hφ0 z), one_mul]) (hI.adapted φ hφ hb)
    (hI.cadlag φ hφ hb) (stochInt_congr_of_sub_eq hX.isIntegrator hY h hφ hb))

/-- **Sums of σ-martingales are σ-martingales.** -/
theorem add (hX : IsSigmaMartingale 𝓕 P X) (hY : IsSigmaMartingale 𝓕 P Y) :
    IsSigmaMartingale 𝓕 P (X + Y) := by
  obtain ⟨φ, hφ, hφ0, hφb, hM⟩ := hX.exists_integrand'
  obtain ⟨ψ, hψ, hψ0, -, hN⟩ := hY.exists_integrand'
  have hXY := hX.isIntegrator.add hY.isIntegrator
  have hK : StronglyMeasurable[𝓕.predictable] fun z ↦ min (φ z) (ψ z) :=
    @StronglyMeasurable.inf _ _ _ _ 𝓕.predictable _ _ _ hφ hψ
  have h0 (z : ℝ≥0 × Ω) : 0 < min (φ z) (ψ z) := lt_min (hφ0 z) (hψ0 z)
  have hKb : IsLocallyBounded 𝓕 P fun z ↦ min (φ z) (ψ z) := hφb.of_abs_le fun z ↦ by
    rw [abs_of_pos (h0 z), abs_of_pos (hφ0 z)]
    exact min_le_left _ _
  have hI := hXY.isIntegralOperator_stochInt
  refine isSigmaMartingale_of_ne_zero hXY hK (fun z ↦ (h0 z).ne') hKb (isLocalMartingale_congr_ae
    (isLocalMartingale_add (hM _ 1 hK fun z ↦ ?_) (hN _ 1 hK fun z ↦ ?_)) (hI.adapted _ hK hKb)
    (hI.cadlag _ hK hKb) ((hX.isIntegrator.isIntegralOperator_stochInt.add
      hY.isIntegrator.isIntegralOperator_stochInt).ae_eq hI hK hKb))
  · rw [abs_of_pos (h0 z), one_mul]
    exact min_le_left _ _
  · rw [abs_of_pos (h0 z), one_mul]
    exact min_le_right _ _

/-- Multiples of σ-martingales are σ-martingales. -/
theorem const_smul (hX : IsSigmaMartingale 𝓕 P X) (a : ℝ) : IsSigmaMartingale 𝓕 P (a • X) := by
  obtain ⟨φ, hφ, hφ0, hb, hM⟩ := hX.exists_integrand'
  have haX := hX.isIntegrator.const_smul a
  have hI := haX.isIntegralOperator_stochInt
  exact isSigmaMartingale_of_ne_zero haX hφ (fun z ↦ (hφ0 z).ne') hb (isLocalMartingale_congr_ae
    ((hM φ 1 hφ fun z ↦ by rw [abs_of_pos (hφ0 z), one_mul]).mul_of_measurable_bot (g := fun _ ↦ a)
      measurable_const) (hI.adapted φ hφ hb) (hI.cadlag φ hφ hb)
    ((hX.isIntegrator.isIntegralOperator_stochInt.const_smul a).ae_eq hI hφ hb))

/-- A σ-martingale stopped at a stopping time is a σ-martingale. -/
theorem stoppedProcess (hX : IsSigmaMartingale 𝓕 P X) (hτ : IsStoppingTime 𝓕 τ) :
    IsSigmaMartingale 𝓕 P (MeasureTheory.stoppedProcess X τ) := by
  obtain ⟨φ, hφ, hφ0, hb, hM⟩ := hX.exists_integrand'
  have hXτ := hX.isIntegrator.stoppedProcess hτ
  have hI := hXτ.isIntegralOperator_stochInt
  refine isSigmaMartingale_of_ne_zero hXτ hφ (fun z ↦ (hφ0 z).ne') hb (isLocalMartingale_congr_ae
    (hM (cutIoc τ φ) 1 (stronglyMeasurable_cutIoc hτ hφ) fun z ↦ ?_) (hI.adapted φ hφ hb)
    (hI.cadlag φ hφ hb) ?_)
  · rw [one_mul, ← abs_of_pos (hφ0 z)]
    exact abs_cutIoc_le τ φ z
  · filter_upwards [hX.isIntegrator.isIntegralOperator_stochInt.ae_eq_cutIoc_of_stopped hI hτ hφ hb]
      with ω h t using (h t).symm

end IsSigmaMartingale

/-! ### Countably many integrands -/

/-- **One integrand from countably many.** Let `X` be an integrator and let the predictable `g j`
have values in `[0, 1]`, such that each `∫ g j dX` is a local martingale with an integrable bound.
If for almost every path at each time `t > 0` some `g j` is positive, then there is one bounded
predictable `φ > 0` for which `∫ φ dX` is a martingale with an integrable bound. -/
private theorem exists_martingale_of_seq (hX : IsIntegrator 𝓕 P X) {g : ℕ → ℝ≥0 × Ω → ℝ}
    (hg : ∀ j, StronglyMeasurable[𝓕.predictable] (g j)) (h0 : ∀ j z, 0 ≤ g j z)
    (h1 : ∀ j z, g j z ≤ 1) (hM : ∀ j, IsLocalMartingale (stochInt 𝓕 P X (g j)) 𝓕 P)
    (hB : ∀ j, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t, |stochInt 𝓕 P X (g j) t ω| ≤ B ω)
    (hcov : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ j, 0 < g j (t, ω)) :
    ∃ φ : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] φ ∧ (∀ z, 0 < φ z) ∧
      (∃ c, ∀ z, φ z ≤ c) ∧ Martingale (stochInt 𝓕 P X φ) 𝓕 P ∧
        ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t, |stochInt 𝓕 P X φ t ω| ≤ B ω := by
  classical
  have hI := hX.isIntegralOperator_stochInt
  choose B hBi hB using hB
  obtain ⟨c, C, hc, hC, hCB⟩ := exists_integrable_ae_sum_mul_norm_le hBi
  simp only [Real.norm_eq_abs] at hCB
  have hgb (j : ℕ) : IsLocallyBounded 𝓕 P (g j) := isLocallyBounded_of_bounded (c := 1) fun z ↦ by
    rw [abs_of_nonneg (h0 j z)]
    exact h1 j z
  -- the partial sums of the weighted integrands
  let G (n : ℕ) : ℝ≥0 × Ω → ℝ := ∑ j ∈ Finset.range n, c j • g j
  have hG (n : ℕ) := hI.sum_ae_eq (Finset.range n) (fun j _ ↦ (hg j).const_smul (c j))
    fun j _ ↦ (hgb j).const_mul (c j)
  have hsmul (j : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      stochInt 𝓕 P X (c j • g j) t ω = c j * stochInt 𝓕 P X (g j) t ω := by
    filter_upwards [hI.add_smul (c j) 0 (g j) stronglyMeasurable_zero
      (isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp) (hg j) (hgb j),
      hI.zero_integrand_ae_eq] with ω h h' t
    rw [← zero_add (c j • g j), h t, h' t, zero_add]
  have hGe (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P X (G n) t ω =
      ∑ j ∈ Finset.range n, c j * stochInt 𝓕 P X (g j) t ω := by
    filter_upwards [(hG n).2.2, ae_all_iff.2 hsmul] with ω h h' t
    simp only [G, h t, h']
  have hGB (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, |stochInt 𝓕 P X (G n) t ω| ≤ C ω := by
    filter_upwards [hGe n, ae_all_iff.2 hB, hCB] with ω h h' h2 t
    rw [h t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans (h2 n))
    rw [abs_mul, abs_of_pos (hc j).1]
    exact mul_le_mul_of_nonneg_left ((h' j t).trans (le_abs_self _)) (hc j).1.le
  have hGM (n : ℕ) : Martingale (stochInt 𝓕 P X (G n)) 𝓕 P :=
    Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1) (isLocalMartingale_congr_ae
      (isLocalMartingale_sum (Finset.range n) fun j _ ↦ (hM j).mul_of_measurable_bot
        (g := fun _ ↦ c j) measurable_const) (hI.adapted _ (hG n).1 (hG n).2.1)
      (hI.cadlag _ (hG n).1 (hG n).2.1) ((hGe n).mono fun _ h t ↦ (h t).symm)))
      (hI.adapted _ (hG n).1 (hG n).2.1) fun _ ↦ ⟨C, hC, (hGB n).mono fun _ h t _ ↦ h t⟩
  -- the whole series
  have hle (j : ℕ) (z : ℝ≥0 × Ω) : c j * g j z ≤ (1 / 2) ^ j :=
    (mul_le_of_le_one_right (hc j).1.le (h1 j z)).trans (hc j).2
  have h0' (j : ℕ) (z : ℝ≥0 × Ω) : 0 ≤ c j * g j z := mul_nonneg (hc j).1.le (h0 j z)
  have hs (z : ℝ≥0 × Ω) : Summable fun j ↦ c j * g j z :=
    .of_nonneg_of_le (h0' · z) (hle · z) summable_geometric_two
  let F : ℝ≥0 × Ω → ℝ := fun z ↦ ∑' j, c j * g j z
  have hGF (z : ℝ≥0 × Ω) (n : ℕ) : G n z = ∑ j ∈ Finset.range n, c j * g j z := by
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hF2 (z : ℝ≥0 × Ω) : F z ≤ 2 :=
    ((hs z).tsum_le_tsum (hle · z) summable_geometric_two).trans_eq tsum_geometric_two
  have hF0 (z : ℝ≥0 × Ω) : 0 ≤ F z := tsum_nonneg (h0' · z)
  have hlim (z : ℝ≥0 × Ω) : Tendsto (fun n ↦ G n z) atTop (𝓝 (F z)) := by
    simp only [hGF]
    exact (hs z).hasSum.tendsto_sum_nat
  have hFm : StronglyMeasurable[𝓕.predictable] F :=
    @stronglyMeasurable_of_tendsto _ _ _ 𝓕.predictable _ _ _ _ _ _ _ (fun n ↦ (hG n).1)
      (tendsto_pi_nhds.2 hlim)
  have hFb : IsLocallyBounded 𝓕 P F := isLocallyBounded_of_bounded fun z ↦
    (abs_of_nonneg (hF0 z)).trans_le (hF2 z)
  -- the integrand is changed to `1` where the series is `0`
  let φ : ℝ≥0 × Ω → ℝ := fun z ↦ if F z = 0 then 1 else F z
  have hFs : MeasurableSet[𝓕.predictable] {z | F z = 0} :=
    hFm.measurableSet_eq_fun stronglyMeasurable_const
  have hφ : StronglyMeasurable[𝓕.predictable] φ := stronglyMeasurable_const.ite hFs hFm
  have hφ0 (z : ℝ≥0 × Ω) : 0 < φ z := by
    by_cases h : F z = 0
    · simp only [φ, h, ite_true, zero_lt_one]
    · simpa only [φ, h, ite_false] using (hF0 z).lt_of_ne' h
  have hφ2 (z : ℝ≥0 × Ω) : φ z ≤ 2 := by
    by_cases h : F z = 0
    · simp only [φ, h, ite_true, one_le_two]
    · simpa only [φ, h, ite_false] using hF2 z
  have hφb : IsLocallyBounded 𝓕 P φ := isLocallyBounded_of_bounded fun z ↦
    (abs_of_pos (hφ0 z)).trans_le (hφ2 z)
  have hφF : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P X F t ω = stochInt 𝓕 P X φ t ω := by
    refine hI.ae_eq_of_indistinguishable hFm hFb hφ hφb (hcov.mono fun ω h t ht ↦ ?_)
    obtain ⟨j, hj⟩ := h t ht
    exact (ite_eq_right ((hs _).tsum_pos (h0' · _) j (mul_pos (hc j).1 hj)).ne').symm
  obtain ⟨θ, -, hθ⟩ := (hI.tendsto G F (fun _ ↦ 2) (fun n ↦ (hG n).1) hFm
    (isLocallyBounded_of_bounded (c := 2) fun _ ↦ by simp) (fun n z ↦ by
      rw [hGF, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ h0' j z)]
      exact ((hs z).sum_le_tsum _ fun j _ ↦ h0' j z).trans (hF2 z)) hlim).exists_subseq_ae_tendsto
  have hlim' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k ↦ stochInt 𝓕 P X (G (θ k)) t ω) atTop
      (𝓝 (stochInt 𝓕 P X φ t ω)) := by
    filter_upwards [hθ, hφF] with ω h h' t
    rw [← h' t]
    exact h t
  refine ⟨φ, hφ, hφ0, ⟨2, hφ2⟩, Martingale.of_dominated_limits (hI.adapted _ hφ hφb)
    (fun k ↦ hGM (θ k)) (fun t ↦ ⟨C, hC, fun k ↦ (hGB (θ k)).mono fun _ h ↦ h t⟩)
    fun t ↦ hlim'.mono fun _ h ↦ h t, C, hC, ?_⟩
  filter_upwards [hlim', ae_all_iff.2 fun k ↦ hGB (θ k)] with ω h h' t
  exact le_of_tendsto' (h t).abs fun k ↦ h' k t

/-- What `isSigmaMartingale_of_iUnion` and `isSigmaMartingale_iff_exists_martingale` have in
common. -/
private theorem exists_martingale_of_iUnion (hX : IsIntegrator 𝓕 P X) {D : ℕ → Set (ℝ≥0 × Ω)}
    (hD : ∀ n, MeasurableSet[𝓕.predictable] (D n))
    (hcov : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ n, (t, ω) ∈ D n)
    (h : ∀ n, IsSigmaMartingale 𝓕 P (stochInt 𝓕 P X ((D n).indicator 1))) :
    ∃ φ : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] φ ∧ (∀ z, 0 < φ z) ∧
      (∃ c, ∀ z, φ z ≤ c) ∧ Martingale (stochInt 𝓕 P X φ) 𝓕 P ∧
        ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t, |stochInt 𝓕 P X φ t ω| ≤ B ω := by
  have hI := hX.isIntegralOperator_stochInt
  choose φ hφ hφ0 hφb hφM using fun n ↦ (h n).exists_integrand'
  have h1m (n : ℕ) : StronglyMeasurable[𝓕.predictable] ((D n).indicator (1 : ℝ≥0 × Ω → ℝ)) :=
    stronglyMeasurable_const.indicator (hD n)
  have h01 (n : ℕ) (z : ℝ≥0 × Ω) : 0 ≤ (D n).indicator (1 : ℝ≥0 × Ω → ℝ) z ∧
      (D n).indicator (1 : ℝ≥0 × Ω → ℝ) z ≤ 1 :=
    ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) z, indicator_le_self' (fun _ _ ↦ zero_le_one) z⟩
  have h1b (n : ℕ) := isLocallyBounded_indicator_one (𝓕 := 𝓕) (P := P) (D n)
  -- for each `n` an integrand `K n` which is positive exactly on `D n`
  let k (n : ℕ) : ℝ≥0 × Ω → ℝ := fun z ↦ min (φ n z) 1
  have hk0 (n : ℕ) (z : ℝ≥0 × Ω) : 0 < k n z := lt_min (hφ0 n z) one_pos
  have hkm (n : ℕ) : StronglyMeasurable[𝓕.predictable] (k n) :=
    @StronglyMeasurable.inf _ _ _ _ 𝓕.predictable _ _ _ (hφ n) stronglyMeasurable_const
  have hkb (n : ℕ) : IsLocallyBounded 𝓕 P (k n) := isLocallyBounded_of_bounded (c := 1) fun z ↦
    (abs_of_pos (hk0 n z)).trans_le (min_le_right _ _)
  let K (n : ℕ) : ℝ≥0 × Ω → ℝ := k n * (D n).indicator 1
  have hKm (n : ℕ) : StronglyMeasurable[𝓕.predictable] (K n) := (hkm n).mul (h1m n)
  have hK0 (n : ℕ) (z : ℝ≥0 × Ω) : 0 ≤ K n z := mul_nonneg (hk0 n z).le (h01 n z).1
  have hK1 (n : ℕ) (z : ℝ≥0 × Ω) : K n z ≤ 1 :=
    (mul_le_of_le_one_left (h01 n z).1 (min_le_right _ _)).trans (h01 n z).2
  have hKb (n : ℕ) : IsLocallyBounded 𝓕 P (K n) := isLocallyBounded_of_bounded (c := 1) fun z ↦
    (abs_of_nonneg (hK0 n z)).trans_le (hK1 n z)
  have hKM (n : ℕ) : IsLocalMartingale (stochInt 𝓕 P X (K n)) 𝓕 P := by
    refine isLocalMartingale_congr_ae (hφM n (k n) 1 (hkm n) fun z ↦ ?_)
      (hI.adapted _ (hKm n) (hKb n)) (hI.cadlag _ (hKm n) (hKb n))
      ((h n).isIntegrator.isIntegralOperator_stochInt.ae_eq (hI.assoc (h1m n) (h1b n)) (hkm n)
        (hkb n))
    rw [abs_of_pos (hk0 n z), one_mul]
    exact min_le_left _ _
  -- cut the integrands off at the times up to which their integrals have integrable bounds
  choose S hS hSB using fun n ↦ (hKM n).locally_abs_le
  choose B hB hSB using hSB
  let ρ (n m : ℕ) : Ω → WithTop ℝ≥0 := min (S n m) fun _ ↦ ((m : ℝ≥0) : WithTop ℝ≥0)
  have hρ (n m : ℕ) : IsStoppingTime 𝓕 (ρ n m) :=
    ((hS n).isStoppingTime m).min (isStoppingTime_const 𝓕 (m : ℝ≥0))
  let g (j : ℕ) : ℝ≥0 × Ω → ℝ := cutIoc (ρ j.unpair.1 j.unpair.2) (K j.unpair.1)
  have hg0 (j : ℕ) (z : ℝ≥0 × Ω) : 0 ≤ g j z := indicator_nonneg (fun z _ ↦ hK0 _ z) z
  have hgK (j : ℕ) (z : ℝ≥0 × Ω) : g j z ≤ K j.unpair.1 z :=
    indicator_le_self' (fun z _ ↦ hK0 _ z) z
  have hgm (j : ℕ) : StronglyMeasurable[𝓕.predictable] (g j) :=
    stronglyMeasurable_cutIoc (hρ _ _) (hKm _)
  refine exists_martingale_of_seq hX hgm hg0 (fun j z ↦ (hgK j z).trans (hK1 _ z))
    (fun j ↦ isLocalMartingale_stochInt_of_abs_le hX (hKm _) (hKb _) (hKM _) (hgm j) (c := 1)
      fun z ↦ by rw [one_mul]; exact abs_cutIoc_le _ _ z)
    (fun j ↦ ⟨B j.unpair.1 j.unpair.2 j.unpair.2, hB _ _ _, ?_⟩) ?_
  · set n := j.unpair.1
    set m := j.unpair.2
    filter_upwards [hI.stoppedProcess_ae_eq (hρ n m) (hKm n) (hKb n), hI.zero_ae_eq (hKm n) (hKb n)]
      with ω h2 h3 t
    have hB0 : 0 ≤ B n m m ω := (abs_nonneg _).trans (hSB n m m ω 0 zero_le)
    refine (congrArg abs (h2 t)).trans_le ?_
    set u := (min (t : WithTop ℝ≥0) (ρ n m ω)).untopA with hu
    have hu1 : (u : WithTop ℝ≥0) ≤ ρ n m ω := (coe_untopA_min _ _).trans_le (min_le_right _ _)
    change |stochInt 𝓕 P X (K n) u ω| ≤ _
    rcases eq_zero_or_pos u with h4 | h4
    · rwa [h4, h3, abs_zero]
    have h5 := hSB n m m ω u (WithTop.coe_le_coe.1 (hu1.trans (min_le_right _ _)))
    have h6 : (u : WithTop ℝ≥0) ≤ S n m ω := hu1.trans (min_le_left _ _)
    rwa [stoppedProcess_eq_of_le h6, indicator_of_mem (s := {ω | ⊥ < S n m ω})
      ((WithTop.coe_pos.2 h4).trans_le h6)] at h5
  · filter_upwards [hcov, ae_all_iff.2 fun n ↦ (hS n).tendsto_top] with ω h2 h3 t ht
    obtain ⟨n, hn⟩ := h2 t ht
    obtain ⟨m, hm, hm'⟩ := ((h3 n).eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).and
      (eventually_ge_atTop ⌈t⌉₊) |>.exists
    refine ⟨Nat.pair n m, ?_⟩
    simp only [g, Nat.unpair_pair]
    have hρt : (t : WithTop ℝ≥0) ≤ ρ n m ω :=
      le_min hm.le (WithTop.coe_le_coe.2 (Nat.ceil_le.1 hm'))
    rw [cutIoc_of_le ht hρt]
    refine mul_pos (hk0 n _) ?_
    rw [indicator_of_mem hn]
    exact one_pos

/-- An integrator is a σ-martingale if `∫ φ dX` is a martingale for a bounded predictable
`φ > 0`. -/
private theorem isSigmaMartingale_of_martingale (hX : IsIntegrator 𝓕 P X)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (h0 : ∀ z, 0 < φ z) (hc : ∃ c, ∀ z, φ z ≤ c)
    (hM : Martingale (stochInt 𝓕 P X φ) 𝓕 P) : IsSigmaMartingale 𝓕 P X :=
  ⟨hX, _, φ, hX.isIntegralOperator_stochInt, hφ, h0, hc,
    Martingale.IsLocalMartingale hM (hX.isIntegralOperator_stochInt.cadlag φ hφ <|
    have ⟨_, hc⟩ := hc
    isLocallyBounded_of_bounded fun z ↦ (abs_of_pos (h0 z)).trans_le (hc z))⟩

/-- **σ-martingales may be recognised on countably many predictable sets.** Let `X` be an integrator
and `D n` predictable sets such that almost every path has each time `t > 0` in one of them. If all
`∫ 1_{D n} dX` are σ-martingales, for example local martingales, then `X` is a σ-martingale. -/
theorem isSigmaMartingale_of_iUnion (hX : IsIntegrator 𝓕 P X) {D : ℕ → Set (ℝ≥0 × Ω)}
    (hD : ∀ n, MeasurableSet[𝓕.predictable] (D n))
    (hcov : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ n, (t, ω) ∈ D n)
    (h : ∀ n, IsSigmaMartingale 𝓕 P (stochInt 𝓕 P X ((D n).indicator 1))) :
    IsSigmaMartingale 𝓕 P X :=
  have ⟨_, hφ, h0, hc, hM, _⟩ := exists_martingale_of_iUnion hX hD hcov h
  isSigmaMartingale_of_martingale hX hφ h0 hc hM

/-- **The integral `∫ φ dX` may be taken a martingale below an integrable random variable**, in the
definition of a σ-martingale. -/
theorem isSigmaMartingale_iff_exists_martingale : IsSigmaMartingale 𝓕 P X ↔ IsIntegrator 𝓕 P X ∧
    ∃ φ : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] φ ∧ (∀ z, 0 < φ z) ∧
      (∃ c, ∀ z, φ z ≤ c) ∧ Martingale (stochInt 𝓕 P X φ) 𝓕 P ∧
        ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t, |stochInt 𝓕 P X φ t ω| ≤ B ω := by
  refine ⟨fun hX ↦ ⟨hX.isIntegrator, ?_⟩, fun ⟨hX, φ, hφ, h0, hc, hM, _⟩ ↦
    isSigmaMartingale_of_martingale hX hφ h0 hc hM⟩
  have hI := hX.isIntegrator.isIntegralOperator_stochInt
  have h1m : StronglyMeasurable[𝓕.predictable] (1 : ℝ≥0 × Ω → ℝ) := stronglyMeasurable_const
  have h1b : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  refine exists_martingale_of_iUnion hX.isIntegrator (D := fun _ ↦ univ) (fun _ ↦ .univ)
    (.of_forall fun ω t _ ↦ ⟨0, mem_univ _⟩) fun _ ↦ ?_
  rw [indicator_univ]
  refine hX.congr_ae (hI.adapted _ h1m h1b) (hI.cadlag _ h1m h1b) ?_
  filter_upwards [hI.one_ae_eq] with ω h t
  rw [h t, h 0, sub_self, sub_zero]

/-- **The definition by predictable sets**: `X` is a σ-martingale exactly if it is an integrator and
there are predictable sets `D 0 ⊆ D 1 ⊆ …` with the union `[0, ∞) × Ω` such that all `∫ 1_{D n} dX`
are local martingales. -/
theorem isSigmaMartingale_iff_exists_iUnion : IsSigmaMartingale 𝓕 P X ↔ IsIntegrator 𝓕 P X ∧
    ∃ D : ℕ → Set (ℝ≥0 × Ω), Monotone D ∧ (∀ n, MeasurableSet[𝓕.predictable] (D n)) ∧
      ⋃ n, D n = univ ∧ ∀ n, IsLocalMartingale (stochInt 𝓕 P X ((D n).indicator 1)) 𝓕 P := by
  refine ⟨fun hX ↦ ⟨hX.isIntegrator, ?_⟩, fun ⟨hX, D, _, hD, hU, hM⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ, hφ0, -, hM⟩ := hX.exists_integrand'
    have hD (n : ℕ) : MeasurableSet[𝓕.predictable] {z | 1 ≤ (n + 1) * φ z} :=
      @measurableSet_le _ _ _ _ _ 𝓕.predictable _ _ _ _ _ measurable_const
        (hφ.measurable.const_mul _)
    refine ⟨fun n ↦ {z | 1 ≤ (n + 1) * φ z}, fun m n hmn z (hz : 1 ≤ (m + 1) * φ z) ↦
      hz.trans (mul_le_mul_of_nonneg_right (by gcongr) (hφ0 z).le), hD, ?_, fun n ↦
        hM _ (n + 1) (stronglyMeasurable_const.indicator (hD n)) fun z ↦ ?_⟩
    · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (φ z)⁻¹
      refine ⟨n, (inv_mul_cancel₀ (hφ0 z).ne').symm.trans_le ?_⟩
      exact mul_le_mul_of_nonneg_right (hn.trans (le_add_of_nonneg_right zero_le_one)) (hφ0 z).le
    · by_cases hz : z ∈ {z | 1 ≤ (n + 1) * φ z}
      · rw [indicator_of_mem hz, Pi.one_apply, abs_one]
        exact hz
      · rw [indicator_of_notMem hz, abs_zero]
        exact mul_nonneg (by positivity) (hφ0 z).le
  · have hI := hX.isIntegralOperator_stochInt
    have hDm (n : ℕ) : StronglyMeasurable[𝓕.predictable] ((D n).indicator (1 : ℝ≥0 × Ω → ℝ)) :=
      stronglyMeasurable_const.indicator (hD n)
    have hDb (n : ℕ) := isLocallyBounded_indicator_one (𝓕 := 𝓕) (P := P) (D n)
    exact isSigmaMartingale_of_iUnion hX hD
      (.of_forall fun ω t _ ↦ mem_iUnion.1 (hU.symm ▸ mem_univ (t, ω))) fun n ↦
        isSigmaMartingale_of_isLocalMartingale (hM n) (hI.adapted _ (hDm n) (hDb n))
          (hI.cadlag _ (hDm n) (hDb n))

omit [𝓕.IsComplete P] in
/-- **Being an integrator is a local property**: let `τ n` be a localising sequence. An adapted
càdlàg process is an integrator exactly if it is one when stopped at each `τ n`. -/
theorem isIntegrator_iff_forall_stoppedProcess {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P) (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsIntegrator 𝓕 P X ↔ ∀ n, IsIntegrator 𝓕 P (stoppedProcess X (τ n)) := by
  refine ⟨fun h n ↦ h.stoppedProcess (hτ.isStoppingTime n), fun h ↦ .of_tendstoEmery h
    (l := atTop) (tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ ?_) ha hc⟩
  · filter_upwards [ENNReal.tendsto_nhds_zero.1 (hτ.toIsPreLocalizingSequence.tendsto_measure_le T)
      ε hε] with n hn
    refine (emerySup_le_add_of_agree (ρ := τ n) (Z := 0) (.of_forall fun ω t ht ↦ ?_) T ε).trans
      (by rwa [emerySup_zero 𝓕 P T hε, add_zero])
    rw [Pi.sub_apply, Pi.sub_apply, stoppedProcess_eq_of_le ht, sub_self]
    rfl
  · exact .of_forall fun n ↦ by simp [stoppedProcess, hε.ne']

/-- **Being a σ-martingale is a local property**: let `τ n` be a localising sequence. An adapted
càdlàg process is a σ-martingale exactly if it is one when stopped at each `τ n`. -/
theorem isSigmaMartingale_iff_forall_stoppedProcess {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P) (ha : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsSigmaMartingale 𝓕 P X ↔ ∀ n, IsSigmaMartingale 𝓕 P (stoppedProcess X (τ n)) := by
  refine ⟨fun h n ↦ h.stoppedProcess (hτ.isStoppingTime n), fun h ↦ ?_⟩
  have hX := (isIntegrator_iff_forall_stoppedProcess hτ ha hc).2 fun n ↦ (h n).isIntegrator
  have hI := hX.isIntegralOperator_stochInt
  have h1m : StronglyMeasurable[𝓕.predictable] (1 : ℝ≥0 × Ω → ℝ) := stronglyMeasurable_const
  have h1b : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  have hDm (n : ℕ) := stronglyMeasurable_cutIoc (hτ.isStoppingTime n) h1m
  have hDb (n : ℕ) : IsLocallyBounded 𝓕 P (cutIoc (τ n) (1 : ℝ≥0 × Ω → ℝ)) :=
    h1b.of_abs_le (abs_cutIoc_le (τ n) 1)
  refine isSigmaMartingale_of_iUnion hX (D := fun n ↦ support (cutIoc (τ n) (1 : ℝ≥0 × Ω → ℝ)))
    (fun n ↦ ((hDm n).measurableSet_eq_fun stronglyMeasurable_zero).compl) ?_ fun n ↦ ?_
  · filter_upwards [hτ.tendsto_top] with ω hω t ht
    obtain ⟨n, hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    exact ⟨n, by simp [cutIoc_of_le ht hn.le]⟩
  · have e : (support (cutIoc (τ n) (1 : ℝ≥0 × Ω → ℝ))).indicator (1 : ℝ≥0 × Ω → ℝ)
        = cutIoc (τ n) 1 := by
      rw [cutIoc, support_indicator, support_one, inter_univ]
    rw [e]
    refine (h n).congr_ae (hI.adapted _ (hDm n) (hDb n)) (hI.cadlag _ (hDm n) (hDb n)) ?_
    filter_upwards [hI.stoppedProcess_ae_eq (hτ.isStoppingTime n) h1m h1b, hI.one_ae_eq]
      with ω h1 h2 t
    rw [h1, h1]
    simp only [stoppedProcess, h2, sub_sub_sub_cancel_right]

namespace IsSigmaMartingale

/-! ### When a σ-martingale is a local martingale -/

/-- **The lemma of Ansel and Stricker, as an equivalence.** A σ-martingale is a local martingale
exactly if along a localising sequence and on each time interval `[0, T]` its jumps have an
integrable lower bound. The size of the positive jumps is free. -/
theorem isLocalMartingale_iff (hX : IsSigmaMartingale 𝓕 P X) :
    IsLocalMartingale X 𝓕 P ↔ ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ (n : ℕ) (T : ℝ≥0), ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
        (t : WithTop ℝ≥0) ≤ τ n ω → B ω ≤ X t ω - leftLim (X · ω) t := by
  have hXa := hX.isIntegrator.adapted
  have hXc := hX.isIntegrator.cadlag
  refine ⟨fun h ↦ ?_, fun ⟨τ, hτ, hJ⟩ ↦ ?_⟩
  · obtain ⟨τ, hτ, hB⟩ := h.locally_abs_le
    refine ⟨τ, hτ, fun n T ↦ ?_⟩
    obtain ⟨B, hBi, hB⟩ := hB n T
    refine ⟨fun ω ↦ -(B ω + B ω), (hBi.add hBi).neg, .of_forall fun ω t ht htτ ↦ ?_⟩
    have hB0 : 0 ≤ B ω := (abs_nonneg _).trans (hB ω 0 zero_le)
    rcases eq_zero_or_pos t with rfl | h0
    · rw [leftLim_eq_of_eq_bot _ (by simp), sub_self]
      linarith
    have h2 (s : ℝ≥0) (hs : s ≤ t) : |X s ω| ≤ B ω := by
      have h := hB ω s (hs.trans ht)
      rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hs).trans htτ),
        indicator_of_mem (s := {ω | ⊥ < τ n ω}) ((WithTop.coe_pos.2 h0).trans_le htτ)] at h
    have h3 := abs_leftLim_le_of_forall_lt (hXc ω) h0 fun s hs ↦ h2 s hs.le
    linarith [neg_abs_le (X t ω), h2 t le_rfl, le_abs_self (leftLim (X · ω) t)]
  have hI := hX.isIntegrator.isIntegralOperator_stochInt
  obtain ⟨-, D, hDmono, hD, hDU, hGM⟩ := isSigmaMartingale_iff_exists_iUnion.1 hX
  let G (n : ℕ) : ℝ≥0 × Ω → ℝ := (D n).indicator 1
  have hG (n : ℕ) : StronglyMeasurable[𝓕.predictable] (G n) :=
    stronglyMeasurable_const.indicator (hD n)
  have hG01 (n : ℕ) (z : ℝ≥0 × Ω) : 0 ≤ G n z ∧ G n z ≤ 1 :=
    ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) z, indicator_le_self' (fun _ _ ↦ zero_le_one) z⟩
  have hG1 (n : ℕ) (z : ℝ≥0 × Ω) : |G n z| ≤ 1 :=
    (abs_of_nonneg (hG01 n z).1).trans_le (hG01 n z).2
  have h1b : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  have h1m : StronglyMeasurable[𝓕.predictable] (1 : ℝ≥0 × Ω → ℝ) := stronglyMeasurable_const
  have hGb (n : ℕ) : IsLocallyBounded 𝓕 P (G n) := isLocallyBounded_of_bounded (hG1 n)
  have hGlim (z : ℝ≥0 × Ω) : Tendsto (fun n ↦ G n z) atTop (𝓝 ((1 : ℝ≥0 × Ω → ℝ) z)) := by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hDU.symm ▸ mem_univ z)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (indicator_of_mem (hDmono hn hm) _).symm
  have h1M : IsLocalMartingale (stochInt 𝓕 P X 1) 𝓕 P := by
    refine isLocalMartingale_of_tendstoUcp_of_neg_jump hGM (fun n ↦ hI.adapted _ (hG n) (hGb n))
      (fun n ↦ hI.cadlag _ (hG n) (hGb n)) (fun n ↦ hI.zero_ae_eq (hG n) (hGb n))
      (hI.adapted _ h1m h1b) (hI.cadlag _ h1m h1b) (hI.tendsto G 1 1 hG h1m h1b hG1 hGlim) hτ
      fun n T ↦ ?_
    obtain ⟨B, hB, hBJ⟩ := hJ n T
    refine ⟨fun ω ↦ |B ω|, hB.abs, fun k ↦ ?_⟩
    filter_upwards [hBJ, hI.jump_ae_eq (hG k) (hGb k), hI.jump_ae_eq h1m h1b]
      with ω h1 h2 h3 t ht htτ
    rw [h2 t, h3 t, Pi.one_apply, one_mul, abs_mul]
    refine ⟨?_, (mul_le_of_le_one_left (abs_nonneg _) (hG1 k _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))⟩
    have h4 := (neg_abs_le (B ω)).trans (h1 t ht htτ)
    nlinarith [hG01 k (t, ω), abs_nonneg (B ω), mul_le_mul_of_nonneg_left h4 (hG01 k (t, ω)).1,
      mul_le_of_le_one_left (abs_nonneg (B ω)) (hG01 k (t, ω)).2]
  refine isLocalMartingale_congr_ae (isLocalMartingale_add h1M (isLocalMartingale_const (hXa 0)))
    hXa hXc ?_
  filter_upwards [hI.one_ae_eq] with ω h t
  rw [h t, sub_add_cancel]

/-- **The lemma of Ansel and Stricker**: a σ-martingale with an integrable lower bound for its
increments from the time `0`, on each time interval `[0, T]`, is a local martingale. -/
theorem isLocalMartingale_of_le (hX : IsSigmaMartingale 𝓕 P X)
    (hb : ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, B ω ≤ X t ω - X 0 ω) :
    IsLocalMartingale X 𝓕 P := by
  have hXc := hX.isIntegrator.cadlag
  have hZa : StronglyAdapted 𝓕 fun t ω ↦ X t ω - X 0 ω := fun t ↦
    (hX.isIntegrator.adapted t).sub ((hX.isIntegrator.adapted 0).mono (𝓕.mono zero_le))
  have hZc (ω : Ω) : IsCadlag fun t ↦ X t ω - X 0 ω := (hXc ω).sub .const
  refine hX.isLocalMartingale_iff.2 ⟨_, isLocalizingSequence_supReachTime hZa hZc, fun n T ↦ ?_⟩
  obtain ⟨B, hB, hBT⟩ := hb T
  refine ⟨fun ω ↦ -(|B ω| + n), (hB.abs.add (integrable_const _)).neg, ?_⟩
  filter_upwards [hBT] with ω hω t ht htτ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_zero_or_pos t with rfl | h0
  · rw [leftLim_eq_of_eq_bot _ (by simp), sub_self]
    linarith [abs_nonneg (B ω)]
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have h1 : leftLim (X · ω) t ≤ X 0 ω + n := by
    refine le_of_tendsto ((hXc ω).tendsto_nhdsLT_leftLim t) (eventually_nhdsWithin_of_forall
      fun s hs ↦ ?_)
    have h2 := abs_le_of_lt_supReachTime (hZc ω).isRightContinuous
      ((WithTop.coe_lt_coe.2 (mem_Iio.1 hs)).trans_le htτ)
    linarith [le_abs_self (X s ω - X 0 ω)]
  linarith [hω t ht, neg_abs_le (B ω)]

/-- **A σ-martingale with integrable lower bounds is a supermartingale**, if its starting value is
integrable. -/
theorem supermartingale_of_le (hX : IsSigmaMartingale 𝓕 P X) (h0 : Integrable (X 0) P)
    (hb : ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, B ω ≤ X t ω) :
    Supermartingale X 𝓕 P :=
  supermartingale_of_isLocalMartingale_of_integrable_le (hX.isLocalMartingale_of_le fun T ↦
    have ⟨B, hB, hBT⟩ := hb T
    ⟨B - X 0, hB.sub h0, hBT.mono fun _ h t ht ↦ sub_le_sub_right (h t ht) _⟩)
    hX.isIntegrator.adapted h0 hb

/-- **A locally bounded σ-martingale is a local martingale.** -/
theorem isLocalMartingale_of_isLocallyBounded (hX : IsSigmaMartingale 𝓕 P X)
    (hb : IsLocallyBounded 𝓕 P (uncurry X)) : IsLocalMartingale X 𝓕 P := by
  obtain ⟨ρ, c, hρ, hc⟩ := hb.exists_bound_of_pos (hX.isIntegrator.adapted 0)
  refine hX.isLocalMartingale_iff.2 ⟨ρ, hρ, fun n T ↦ ⟨fun _ ↦ -(|c n| + |c n|),
    integrable_const _, .of_forall fun ω t _ htρ ↦ ?_⟩⟩
  rcases eq_zero_or_pos t with rfl | h0
  · rw [leftLim_eq_of_eq_bot _ (by simp), sub_self]
    linarith [abs_nonneg (c n)]
  have h1 (s : ℝ≥0) (hs : s ≤ t) : |X s ω| ≤ |c n| :=
    (hc n ω s ((WithTop.coe_pos.2 h0).trans_le htρ) ((WithTop.coe_le_coe.2 hs).trans htρ)).trans
      (le_abs_self _)
  have h2 := abs_leftLim_le_of_forall_lt (hX.isIntegrator.cadlag ω) h0 fun s hs ↦ h1 s hs.le
  linarith [neg_abs_le (X t ω), h1 t le_rfl, le_abs_self (leftLim (X · ω) t)]

/-- **A σ-martingale with almost surely continuous paths is a local martingale.** -/
theorem isLocalMartingale_of_ae_continuous (hX : IsSigmaMartingale 𝓕 P X)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) : IsLocalMartingale X 𝓕 P := by
  refine hX.isLocalMartingale_iff.2 ⟨_, isLocalizingSequence_const_top 𝓕 P,
    fun n T ↦ ⟨0, integrable_zero _ _ _, ?_⟩⟩
  filter_upwards [hc] with ω h t _ _
  rw [h.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
  rfl

end IsSigmaMartingale

/-! ### Integrals against σ-martingales -/

/-- **Integrals against σ-martingales are σ-martingales**: if all `S i` are σ-martingales, for
example local martingales, and the vector `H` is integrable against `S`, then `∫ H dS` is a
σ-martingale. -/
theorem IsVectorIntegral.isSigmaMartingale (hY : IsVectorIntegral 𝓕 P S H Y)
    (hS : ∀ i, IsSigmaMartingale 𝓕 P (S i)) : IsSigmaMartingale 𝓕 P Y := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  choose φ hφ hφ0 hφb hM using fun i ↦ (hS i).exists_integrand'
  -- a common integrand, so small that its products with the `H i` are below the `φ i`
  let ψ : ℝ≥0 × Ω → ℝ := normalizer fun i ↦ H i / φ i
  have hψ : StronglyMeasurable[𝓕.predictable] ψ := stronglyMeasurable_normalizer fun i ↦
    ((hY.predictable i).measurable.div (hφ i).measurable).stronglyMeasurable
  have hψb : IsLocallyBounded 𝓕 P ψ := isLocallyBounded_of_bounded (abs_normalizer_le _)
  have hle (i : ι) (z : ℝ≥0 × Ω) : |(ψ * H i) z| ≤ 1 * φ i z := by
    have h := abs_normalizer_mul_le (fun i ↦ H i / φ i) i z
    rwa [Pi.mul_apply, Pi.div_apply, ← mul_div_assoc, abs_div, abs_of_pos (hφ0 i z),
      div_le_iff₀ (hφ0 i z)] at h
  have hm (i : ι) : StronglyMeasurable[𝓕.predictable] (ψ * H i) := hψ.mul (hY.predictable i)
  have hint := hY.isIntegrator
  have hI := hint.isIntegralOperator_stochInt
  refine isSigmaMartingale_of_ne_zero hint hψ (fun z ↦ (normalizer_pos _ z).ne') hψb
    (isLocalMartingale_congr_ae (isLocalMartingale_sum Finset.univ fun i _ ↦
      hM i _ 1 (hm i) (hle i)) (hI.adapted _ hψ hψb) (hI.cadlag _ hψ hψb) ?_)
  filter_upwards [hY.stochInt_ae_eq hψ hψb fun i ↦
    (hφb i).of_abs_le fun z ↦ (hle i z).trans_eq (by rw [one_mul, abs_of_pos (hφ0 i z)])]
    with ω h t
  rw [h t, sumInt, Finset.sum_apply, Finset.sum_apply]

/-- **The integral of a predictable, locally bounded `K` against a σ-martingale is a
σ-martingale.** -/
theorem IsSigmaMartingale.stochInt (hX : IsSigmaMartingale 𝓕 P X)
    (hK : StronglyMeasurable[𝓕.predictable] K) (hb : IsLocallyBounded 𝓕 P K) :
    IsSigmaMartingale 𝓕 P (MathFinLib.stochInt 𝓕 P X K) :=
  (isVectorIntegral_stochInt hX.isIntegrator hK hb).isSigmaMartingale fun _ ↦ hX

/-- **σ-martingales are the integrals against local martingales**: `X` is a σ-martingale exactly if
it is adapted and càdlàg and `X - X 0` is the integral `∫ K dM` of a predictable `K` against a local
martingale `M`. That `M` is adapted and càdlàg is part of `IsVectorIntegral`, since `M` is an
integrator. -/
theorem isSigmaMartingale_iff_exists_isVectorIntegral :
    IsSigmaMartingale 𝓕 P X ↔ StronglyAdapted 𝓕 X ∧ (∀ ω, IsCadlag (X · ω)) ∧
      ∃ (M : ℝ≥0 → Ω → ℝ) (K : ℝ≥0 × Ω → ℝ), IsLocalMartingale M 𝓕 P ∧
        IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ K) fun t ω ↦ X t ω - X 0 ω := by
  refine ⟨fun hX ↦ ?_, fun ⟨ha, hc, M, K, hM, hY⟩ ↦ (hY.isSigmaMartingale fun i ↦
    isSigmaMartingale_of_isLocalMartingale hM (hY.integrator i).adapted
      (hY.integrator i).cadlag).congr_ae ha hc
        (.of_forall fun ω t ↦ by simp only [sub_self, sub_zero])⟩
  have hXI := hX.isIntegrator
  refine ⟨hXI.adapted, hXI.cadlag, ?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  obtain ⟨φ, hφ, hφ0, hb, hM⟩ := hX.exists_integrand'
  have hI := hXI.isIntegralOperator_stochInt
  have hMl := hM φ 1 hφ fun z ↦ by rw [abs_of_pos (hφ0 z), one_mul]
  have hMI := hI.isIntegrator hXI hφ hb
  refine ⟨stochInt 𝓕 P X φ, φ⁻¹, hMl, ?_⟩
  have e : φ * φ⁻¹ = 1 := funext fun z ↦ mul_inv_cancel₀ (hφ0 z).ne'
  have h1 : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  have hZ : IsIntegrator 𝓕 P fun t ω ↦ X t ω - X 0 ω :=
    (hXI.add (isIntegrator_const (hXI.adapted 0).neg)).congr
      (fun t ↦ (hXI.adapted t).sub ((hXI.adapted 0).mono (𝓕.mono zero_le)))
      (fun ω ↦ (hXI.cadlag ω).sub .const) (.of_forall fun ω t ↦ (sub_eq_add_neg _ _).symm)
  refine (isVectorIntegral_iff_of_ne_zero (fun _ ↦ hMI)
    (fun _ ↦ hφ.measurable.inv.stronglyMeasurable) hφ (fun z ↦ (hφ0 z).ne') hb
    fun _ ↦ by rwa [e]).2 ⟨hZ, .of_forall fun ω ↦ sub_self _, ?_⟩
  filter_upwards [stochInt_congr_of_sub_eq hZ hXI (.of_forall fun ω t ↦ by simp) hφ hb,
    hMI.isIntegralOperator_stochInt.one_ae_eq, hI.zero_ae_eq hφ hb] with ω h2 h3 h4 t
  simp only [sumInt, Finset.univ_unique, Finset.sum_singleton, e]
  rw [h2 t, h3 t, h4, sub_zero]

/-- **The lemma of Ansel and Stricker for integrals**: let `Y = ∫ H dS` for σ-martingales `S i`. If
`Y` has an integrable lower bound on each time interval `[0, T]`, then `Y` is a local martingale. -/
theorem IsVectorIntegral.isLocalMartingale_of_le (hY : IsVectorIntegral 𝓕 P S H Y)
    (hS : ∀ i, IsSigmaMartingale 𝓕 P (S i))
    (hb : ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, B ω ≤ Y t ω) :
    IsLocalMartingale Y 𝓕 P := by
  refine (hY.isSigmaMartingale hS).isLocalMartingale_of_le fun T ↦ ?_
  obtain ⟨B, hB, hBT⟩ := hb T
  refine ⟨B, hB, ?_⟩
  filter_upwards [hBT, hY.zero_ae_eq] with ω h h0 t ht
  rw [h0, sub_zero]
  exact h t ht

/-- **Admissible gains are supermartingales**: let `Y = ∫ H dS` for σ-martingales `S i`. If `Y` has
an integrable lower bound on each time interval `[0, T]`, then `Y` is a supermartingale. -/
theorem IsVectorIntegral.supermartingale_of_le (hY : IsVectorIntegral 𝓕 P S H Y)
    (hS : ∀ i, IsSigmaMartingale 𝓕 P (S i))
    (hb : ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, B ω ≤ Y t ω) :
    Supermartingale Y 𝓕 P :=
  (hY.isSigmaMartingale hS).supermartingale_of_le ((integrable_congr hY.zero_ae_eq).2
    (integrable_zero _ _ _)) hb

/-- **Admissible gains have nonpositive mean**: let `Y = ∫ H dS` for σ-martingales `S i`. If `Y` has
an integrable lower bound on `[0, T]`, then `Y T` is integrable with a mean of at most `0`. -/
theorem IsVectorIntegral.integrable_and_integral_nonpos (hY : IsVectorIntegral 𝓕 P S H Y)
    (hS : ∀ i, IsSigmaMartingale 𝓕 P (S i)) {T : ℝ≥0} {B : Ω → ℝ} (hB : Integrable B P)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, B ω ≤ Y t ω) : Integrable (Y T) P ∧ ∫ ω, Y T ω ∂P ≤ 0 := by
  let Z : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess Y fun _ ↦ (T : WithTop ℝ≥0)
  have e (t : ℝ≥0) : Z t = Y (min t T) := funext fun ω ↦ stoppedProcess_coe Y (fun _ ↦ T) t ω
  have h0 : Z 0 =ᵐ[P] 0 := by
    rw [e, min_eq_left zero_le]
    exact hY.zero_ae_eq
  have h : Supermartingale Z 𝓕 P := ((hY.isSigmaMartingale hS).stoppedProcess
    (isStoppingTime_const 𝓕 T)).supermartingale_of_le
      ((integrable_congr h0).2 (integrable_zero _ _ _)) fun _ ↦ ⟨B, hB, hb.mono fun ω h t _ ↦
        (h _ (min_le_right _ _)).trans_eq (congrFun (e t) ω).symm⟩
  rw [← min_self T, ← e]
  exact ⟨h.integrable T, h.integral_nonpos_of_bot h0 T⟩

/-- **Integrals against continuous local martingales are local martingales**: let `Y = ∫ H dS` for
σ-martingales `S i` with almost surely continuous paths. Then `Y` is a local martingale. -/
theorem IsVectorIntegral.isLocalMartingale_of_ae_continuous (hY : IsVectorIntegral 𝓕 P S H Y)
    (hS : ∀ i, IsSigmaMartingale 𝓕 P (S i)) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (S i · ω)) :
    IsLocalMartingale Y 𝓕 P :=
  (hY.isSigmaMartingale hS).isLocalMartingale_of_ae_continuous (hY.ae_continuous hc)

end Complete

/-! ### Mixtures of laws -/

/-- **Mixtures of laws keep the σ-martingales.** Let the finite measures `Q` and `R` have the same
null sets, and let the filtration be complete. A σ-martingale under `Q` and under `R` is one under
`a Q + b R`, if `a` and `b` are not both `0`. -/
theorem IsSigmaMartingale.smul_add_measure {Q R : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    [IsFiniteMeasure Q] [IsFiniteMeasure R] [𝓕.IsComplete Q] (hQR : Q ≪ R) (hRQ : R ≪ Q)
    (hX : IsSigmaMartingale 𝓕 Q X) (hX' : IsSigmaMartingale 𝓕 R X) {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (hb : b ≠ ∞) (hab : a + b ≠ 0) : IsSigmaMartingale 𝓕 (a • Q + b • R) X := by
  have := Q.smul_finite ha
  have := R.smul_finite hb
  have hWQ : a • Q + b • R ≪ Q := .add_left (Measure.AbsolutelyContinuous.rfl.smul_left a)
    (hRQ.smul_left b)
  have hQW : Q ≪ a • Q + b • R := by
    rcases eq_or_ne a 0 with rfl | h
    · exact (hQR.trans (Measure.absolutelyContinuous_smul (by simpa using hab))).add_right' _
    · exact (Measure.absolutelyContinuous_smul h).add_right _
  have : 𝓕.IsComplete R := .of_absolutelyContinuous hQR
  have : 𝓕.IsComplete (a • Q + b • R) := .of_absolutelyContinuous hQW
  obtain ⟨φ, hφ, hφ0, ⟨c, hc⟩, hM⟩ := hX.exists_integrand_stochInt
  obtain ⟨ψ, hψ, hψ0, ⟨d, hd⟩, hN⟩ := hX'.exists_integrand_stochInt
  have hK : StronglyMeasurable[𝓕.predictable] fun z ↦ min (φ z) (ψ z) :=
    @StronglyMeasurable.inf _ _ _ _ 𝓕.predictable _ _ _ hφ hψ
  have h0 (z : ℝ≥0 × Ω) : 0 < min (φ z) (ψ z) := lt_min (hφ0 z) (hψ0 z)
  have hb' (μ : Measure Ω) : IsLocallyBounded 𝓕 μ fun z ↦ min (φ z) (ψ z) :=
    isLocallyBounded_of_bounded (c := c) fun z ↦ by
      rw [abs_of_pos (h0 z)]
      exact (min_le_left _ _).trans (hc z)
  have hI := hX.isIntegrator.isIntegralOperator_stochInt
  have hJ := hX'.isIntegrator.isIntegralOperator_stochInt
  have hXW := hX.isIntegrator.of_absolutelyContinuous hWQ
  have hIW := hXW.isIntegralOperator_stochInt
  have h1 := isLocalMartingale_stochInt_of_abs_le hX.isIntegrator hφ
    (isLocallyBounded_of_bounded fun z ↦ (abs_of_pos (hφ0 z)).trans_le (hc z)) hM hK (c := 1)
    fun z ↦ by rw [abs_of_pos (h0 z), abs_of_pos (hφ0 z), one_mul]; exact min_le_left _ _
  have h2 := isLocalMartingale_stochInt_of_abs_le hX'.isIntegrator hψ
    (isLocallyBounded_of_bounded fun z ↦ (abs_of_pos (hψ0 z)).trans_le (hd z)) hN hK (c := 1)
    fun z ↦ by rw [abs_of_pos (h0 z), abs_of_pos (hψ0 z), one_mul]; exact min_le_right _ _
  have h3 := isLocalMartingale_congr_ae h2 (hI.adapted _ hK (hb' _)) (hI.cadlag _ hK (hb' _))
    (hI.ae_eq_of_le_of_absolutelyContinuous hJ le_rfl hRQ hK (hb' _) (hb' _))
  exact isSigmaMartingale_of_ne_zero hXW hK (fun z ↦ (h0 z).ne') (hb' _)
    (isLocalMartingale_congr_ae (h1.smul_add_measure hQR hRQ h3 ha hb)
      (hIW.adapted _ hK (hb' _)) (hIW.cadlag _ hK (hb' _))
      ((hI.ae_eq_of_le_of_absolutelyContinuous hIW le_rfl hWQ hK (hb' _) (hb' _)).mono
        fun ω h t ↦ (h t).symm))

/-! ### A σ-martingale which is not a local martingale -/

section OneJump

variable {T : Ω → ℝ≥0} {g : Ω → ℝ}

/-- The filtration in which nothing is known before the time `T` and everything from `T` on: an
event at the time `t` contains almost all or almost nothing of `{t < T}`. -/
private def revealAt (P : Measure Ω) (T : Ω → ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq t :=
    { MeasurableSet' := fun A ↦
        MeasurableSet A ∧ (P (A ∩ {ω | t < T ω}) = 0 ∨ P ({ω | t < T ω} \ A) = 0)
      measurableSet_empty := ⟨.empty, .inl (by simp)⟩
      measurableSet_compl := fun A ⟨hA, h⟩ ↦ ⟨hA.compl, h.symm.imp
        (fun h ↦ by rwa [inter_comm, ← Set.sdiff_eq]) fun h ↦ by rwa [Set.sdiff_compl, inter_comm]⟩
      measurableSet_iUnion := fun A hA ↦ by
        refine ⟨.iUnion fun n ↦ (hA n).1, ?_⟩
        by_cases h : ∃ n, P ({ω | t < T ω} \ A n) = 0
        · exact .inr (measure_mono_null (sdiff_subset_sdiff_right (subset_iUnion A h.choose))
            h.choose_spec)
        · rw [iUnion_inter]
          exact .inl (measure_iUnion_null fun n ↦ (hA n).2.resolve_right fun hn ↦ h ⟨n, hn⟩) }
  mono' s t hst A hA :=
    have h : {ω | t < T ω} ⊆ {ω | s < T ω} := fun _ hω ↦ hst.trans_lt hω
    ⟨hA.1, hA.2.imp (measure_mono_null (inter_subset_inter_right _ h))
      (measure_mono_null (sdiff_subset_sdiff_left h))⟩
  le' _ _ hA := hA.1

private lemma isComplete_revealAt [P.IsComplete] : (revealAt P T).IsComplete P :=
  ⟨fun _ hs _ ↦ ⟨Measure.IsComplete.out' _ hs, .inl (measure_mono_null inter_subset_left hs)⟩⟩

private lemma isRightContinuous_revealAt : (revealAt P T).IsRightContinuous := by
  refine ⟨fun t A hA ↦ ?_⟩
  rw [Filtration.rightCont_eq] at hA
  simp only [MeasurableSpace.measurableSet_iInf] at hA
  have hA' (n : ℕ) : MeasurableSet[revealAt P T (t + 1 / (n + 1))] A :=
    hA _ (lt_add_of_pos_right t (by positivity))
  have hU : {ω | t < T ω} = ⋃ n : ℕ, {ω | t + 1 / (n + 1) < T ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ le_self_add.trans_lt hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt h)
    exact ⟨n, by rwa [add_comm, ← lt_tsub_iff_right]⟩
  refine ⟨(hA' 0).1, ?_⟩
  by_cases h : ∀ n : ℕ, P (A ∩ {ω | t + 1 / (n + 1) < T ω}) = 0
  · rw [hU, inter_iUnion]
    exact .inl (measure_iUnion_null h)
  · push Not at h
    obtain ⟨m, hm⟩ := h
    refine .inr ?_
    rw [hU, iUnion_sdiff]
    have hmono {k n : ℕ} (hkn : k ≤ n) :
        {ω | t + 1 / ((k : ℝ≥0) + 1) < T ω} ⊆ {ω | t + 1 / ((n : ℝ≥0) + 1) < T ω} := fun ω hω ↦
      lt_of_le_of_lt (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) t) hω
    refine measure_iUnion_null fun n ↦ measure_mono_null
      (sdiff_subset_sdiff_left (hmono (le_max_left n m)))
      ((hA' (max n m)).2.resolve_left fun h ↦ hm ?_)
    refine measure_mono_null (inter_subset_inter_right _ (hmono (le_max_right n m))) ?_
    simpa using h

/-- The process which jumps from `0` to `g` at the time `T`. -/
private noncomputable def jumpAt (T : Ω → ℝ≥0) (g : Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ↦ {ω | T ω ≤ t}.indicator g

private lemma stronglyAdapted_jumpAt (hT : Measurable T) (hg : Measurable g) :
    StronglyAdapted (revealAt P T) (jumpAt T g) := fun t ↦ by
  have h (B : Set ℝ) (hB : MeasurableSet B) :
      MeasurableSet[revealAt P T t] (jumpAt T g t ⁻¹' B) := by
    refine ⟨(hg.indicator (hT measurableSet_Iic)) hB, ?_⟩
    have h0 {ω : Ω} (hω : t < T ω) : jumpAt T g t ω = 0 := indicator_of_notMem (not_le.2 hω) _
    by_cases h : (0 : ℝ) ∈ B
    · refine .inr (measure_mono_null (fun ω hω ↦ hω.2 ?_) measure_empty)
      rwa [mem_preimage, h0 hω.1]
    · refine .inl (measure_mono_null (fun ω hω ↦ h ?_) measure_empty)
      rw [← h0 hω.2]
      exact hω.1
  exact (Measurable.stronglyMeasurable (mα := revealAt P T t) fun B hB ↦ h B hB)

private lemma isCadlagFiniteVariation_jumpAt (hT : Measurable T) (hg : Measurable g)
    (h0 : ∀ ω, T ω = 0 → g ω = 0) : IsCadlagFiniteVariation (revealAt P T) (jumpAt T g) where
  adapted := stronglyAdapted_jumpAt hT hg
  cadlag ω := by
    have h1 {t : ℝ≥0} (ht : T ω ≤ t) : jumpAt T g t ω = g ω :=
      indicator_of_mem (s := {ω | T ω ≤ t}) ht _
    have h2 {t : ℝ≥0} (ht : t < T ω) : jumpAt T g t ω = 0 := indicator_of_notMem (not_le.2 ht) _
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rcases le_or_gt (T ω) t with ht | ht
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [h1 ht, h1 (ht.trans (mem_Ioi.1 hs).le)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
        rw [h2 ht, h2 hs]
    · rcases lt_or_ge (T ω) t with ht | ht
      · refine ⟨g ω, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hs
        exact (h1 (mem_Ioi.1 hs).le).symm
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (h2 ((mem_Iio.1 hs).trans_le ht)).symm
  zero ω := by
    by_cases h : T ω ≤ 0
    · exact (indicator_of_mem (s := {ω | T ω ≤ 0}) h _).trans (h0 ω (nonpos_iff_eq_zero.1 h))
    · exact indicator_of_notMem (s := {ω | T ω ≤ 0}) h _
  boundedVariation ω := by
    have hm : Monotone fun t ↦ (Ici (T ω)).indicator (1 : ℝ≥0 → ℝ) t := fun s t hst ↦ by
      by_cases hs : T ω ≤ s
      · simp [hs, hs.trans hst]
      · simp only [indicator_of_notMem (show s ∉ Ici (T ω) from hs)]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have h := (lipschitzWith_smul (g ω)).comp_locallyBoundedVariationOn
      (hm.monotoneOn univ).locallyBoundedVariationOn
    convert h using 1
    funext t
    by_cases ht : T ω ≤ t
    · simp [jumpAt, ht]
    · simp [jumpAt, ht]

private lemma martingale_jumpAt [IsFiniteMeasure P] (hT : Measurable T) (hg : Measurable g)
    (hgi : Integrable g P) (h : ∀ s t, ∫ ω in {ω | s < T ω ∧ T ω ≤ t}, g ω ∂P = 0) :
    Martingale (jumpAt T g) (revealAt P T) P := by
  have hi (t : ℝ≥0) : Integrable (jumpAt T g t) P := hgi.indicator (hT measurableSet_Iic)
  refine martingale_iff_setIntegral_eq.mpr ⟨stronglyAdapted_jumpAt hT hg, hi, fun s t hst A hA ↦ ?_⟩
  set E : Set Ω := {ω | s < T ω ∧ T ω ≤ t} with hE
  have hEm : MeasurableSet E := hT measurableSet_Ioc
  have e : jumpAt T g t - jumpAt T g s = E.indicator g := by
    funext ω
    by_cases h1 : T ω ≤ s
    · simp [jumpAt, hE, h1, h1.trans hst]
    · by_cases h2 : T ω ≤ t
      · simp [jumpAt, hE, h1, h2, not_le.1 h1]
      · simp [jumpAt, hE, h1, h2]
  refine (sub_eq_zero.1 ?_).symm
  rw [← integral_sub (hi t).integrableOn (hi s).integrableOn]
  refine (integral_congr_ae (.of_forall fun ω ↦ congrFun e ω)).trans ?_
  rw [setIntegral_indicator hEm]
  rcases hA.2 with h1 | h1
  · exact setIntegral_measure_zero _
      (measure_mono_null (inter_subset_inter_right _ fun ω hω ↦ hω.1) h1)
  · rw [← h s t]
    refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, measure_mono_null (fun ω hω ↦ ?_) h1⟩)
    · rw [sdiff_eq_empty.2 inter_subset_right, measure_empty]
    · exact ⟨hω.1.1, fun hA ↦ hω.2 ⟨hA, hω.1⟩⟩

/-- If a process with one jump is a local martingale, then its jump up to a time `a` at which it may
still be to come is integrable. -/
private lemma integrableOn_of_isLocalMartingale_jumpAt [IsFiniteMeasure P] (hT : Measurable T)
    (hg : Measurable g) (h0 : ∀ ω, T ω = 0 → g ω = 0)
    (h : IsLocalMartingale (jumpAt T g) (revealAt P T) P) {a : ℝ≥0} (ha : P {ω | a < T ω} ≠ 0) :
    IntegrableOn g {ω | T ω ≤ a} P := by
  obtain ⟨S, hS, hB⟩ := h.locally_abs_le
  obtain ⟨n, hn⟩ : ∃ n, P ({ω | (a : WithTop ℝ≥0) < S n ω} ∩ {ω | a < T ω}) ≠ 0 := by
    by_contra! hc
    refine ha (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (hc n), hS.tendsto_top]
      with ω h1 h2 h3
    obtain ⟨n, hn⟩ := (h2.eventually (eventually_gt_nhds (WithTop.coe_lt_top a))).exists
    exact h1 n ⟨hn, h3⟩
  -- the localising time is almost surely after `T` where `T ≤ a`
  have h1 (s : ℝ≥0) (hs : s ≤ a) : ∀ᵐ ω ∂P, s < T ω → (s : WithTop ℝ≥0) < S n ω := by
    have h2 := ((hS.isStoppingTime n).measurableSet_gt s).2.resolve_left fun h2 ↦
      hn (measure_mono_null (inter_subset_inter (fun ω hω ↦ (WithTop.coe_le_coe.2 hs).trans_lt hω)
        fun ω hω ↦ hs.trans_lt hω) h2)
    exact (measure_eq_zero_iff_ae_notMem.1 h2).mono fun ω h3 h4 ↦
      not_not.1 fun h5 ↦ h3 ⟨h4, h5⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h2 : ∀ᵐ ω ∂P, ∀ s ∈ D, s ≤ a → s < T ω → (s : WithTop ℝ≥0) < S n ω :=
    (ae_ball_iff hDc).2 fun s _ ↦ by
      by_cases hs : s ≤ a
      · exact (h1 s hs).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hs
  obtain ⟨B, hBi, hB⟩ := hB n a
  refine Integrable.mono' hBi.integrableOn hg.aestronglyMeasurable
    ((ae_restrict_iff' (hT measurableSet_Iic)).2 ?_)
  filter_upwards [h2] with ω h2 (hTa : T ω ≤ a)
  rcases eq_zero_or_pos (T ω) with h3 | h3
  · rw [h0 ω h3, norm_zero]
    exact (abs_nonneg _).trans (hB ω 0 zero_le)
  have h4 : (T ω : WithTop ℝ≥0) ≤ S n ω := by
    by_contra! hc
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (hc.trans (WithTop.coe_lt_top _)).ne
    rw [← hu] at hc
    obtain ⟨s, hsD, hs⟩ := hDd.exists_between (WithTop.coe_lt_coe.1 hc)
    have h5 := h2 s hsD (hs.2.le.trans hTa) hs.2
    rw [← hu] at h5
    exact hs.1.not_gt (WithTop.coe_lt_coe.1 h5)
  have h5 := hB ω (T ω) hTa
  rwa [stoppedProcess_eq_of_le h4, indicator_of_mem (s := {ω | ⊥ < S n ω})
    ((WithTop.coe_pos.2 h3).trans_le h4), jumpAt, indicator_of_mem (s := {ω' | T ω' ≤ T ω}) le_rfl]
    at h5

/-- A process with one jump is a σ-martingale if it is a martingale without the jumps at small
times. -/
private lemma isSigmaMartingale_jumpAt [IsFiniteMeasure P] [P.IsComplete] (hT : Measurable T)
    (hg : Measurable g) (h0 : ∀ ω, T ω = 0 → g ω = 0) {a : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, Martingale (jumpAt T ({ω | a n < T ω}.indicator g)) (revealAt P T) P) :
    IsSigmaMartingale (revealAt P T) P (jumpAt T g) := by
  have := isComplete_revealAt (P := P) (T := T)
  have hX := (isCadlagFiniteVariation_jumpAt (P := P) hT hg h0).isIntegrator (P := P)
  have hI := hX.isIntegralOperator_stochInt
  have h1m : StronglyMeasurable[(revealAt P T).predictable] (1 : ℝ≥0 × Ω → ℝ) :=
    stronglyMeasurable_const
  have h1b : IsLocallyBounded (revealAt P T) P (1 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  let c (n : ℕ) : ℝ≥0 × Ω → ℝ := cutIoc (fun _ ↦ (a n : WithTop ℝ≥0)) 1
  have hτ (n : ℕ) := isStoppingTime_const (revealAt P T) (a n)
  have hcm (n : ℕ) : StronglyMeasurable[(revealAt P T).predictable] (c n) :=
    stronglyMeasurable_cutIoc (hτ n) h1m
  have hcb (n : ℕ) : IsLocallyBounded (revealAt P T) P (c n) := h1b.of_abs_le (abs_cutIoc_le _ 1)
  have hD (n : ℕ) : MeasurableSet[(revealAt P T).predictable] (support (c n)) :=
    ((hcm n).measurableSet_eq_fun stronglyMeasurable_zero).compl
  have hDe (n : ℕ) : (support (c n))ᶜ.indicator 1 = 1 + (-1 : ℝ) • c n := by
    have e : (support (c n)).indicator 1 = c n := by
      simp only [c]
      rw [cutIoc, support_indicator, support_one, inter_univ]
    rw [indicator_compl, e, neg_one_smul, sub_eq_add_neg]
  refine isSigmaMartingale_of_iUnion hX (D := fun n ↦ (support (c n))ᶜ) (fun n ↦ (hD n).compl)
    (.of_forall fun ω t ht ↦ ?_) fun n ↦ ?_
  · obtain ⟨n, hn⟩ := (ha.eventually (gt_mem_nhds ht)).exists
    refine ⟨n, notMem_support.2 (cutIoc_of_notMem (fun hz ↦ ?_) _)⟩
    exact hn.not_ge (WithTop.coe_le_coe.1 (mem_stochIoc_zero.1 hz).2)
  · rw [hDe]
    have hm : StronglyMeasurable[(revealAt P T).predictable] (1 + (-1 : ℝ) • c n) :=
      h1m.add ((hcm n).const_smul _)
    have hb : IsLocallyBounded (revealAt P T) P (1 + (-1 : ℝ) • c n) :=
      h1b.add ((hcb n).const_mul _)
    have hgn : Measurable ({ω | a n < T ω}.indicator g) := hg.indicator (hT measurableSet_Ioi)
    have hY := isCadlagFiniteVariation_jumpAt (P := P) hT hgn fun ω hω ↦
      indicator_of_notMem (by simp [hω]) _
    refine (isSigmaMartingale_of_isLocalMartingale (Martingale.IsLocalMartingale (h n) hY.cadlag)
      hY.adapted hY.cadlag).congr_ae (hI.adapted _ hm hb) (hI.cadlag _ hm hb) ?_
    filter_upwards [hI.add_smul (-1) 1 (c n) h1m h1b (hcm n) (hcb n), hI.one_ae_eq,
      hI.stoppedProcess_ae_eq (hτ n) h1m h1b, hI.zero_ae_eq hm hb] with ω h1 h2 h3 h4 t
    rw [h4, hY.zero, sub_zero, sub_zero, h1 t, h2 t]
    simp only [c]
    rw [h3 t, stoppedProcess_coe, h2]
    by_cases h5 : T ω ≤ t
    · by_cases h6 : T ω ≤ a n
      · simp [jumpAt, h5, h6]
      · simp [jumpAt, h5, h6, not_le.1 h6]
    · simp [jumpAt, h5]

end OneJump

/-- **A σ-martingale need not be a local martingale.** There are a probability and a filtration with
the usual conditions for which some σ-martingale is not a local martingale. In the example `U` is
uniform on `[-1/2, 1/2]`, nothing is known before the time `|U|`, and `X` jumps at this time from
`0` to `1 / U`. The integrals `∫ 1_{(1/n, ∞)} dX` keep the jump only if it comes after `1/n`. Such a
jump is bounded, and its sign does not depend on its time, so these integrals are martingales. But
no localising sequence makes the jump `1 / U` integrable: before the jump a stopping time does not
depend on the outcome, so if it is not almost surely `0`, then almost all jumps at small times come
before it. -/
theorem exists_isSigmaMartingale_not_isLocalMartingale :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ 𝓕.IsComplete P ∧ 𝓕.IsRightContinuous ∧
        IsSigmaMartingale 𝓕 P X ∧ ¬IsLocalMartingale X 𝓕 P := by
  let μ : Measure ℝ := volume.restrict (Icc (-(1 / 2)) (1 / 2))
  have hμ : μ univ = 1 := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  let r : NullMeasurableSpace ℝ μ → ℝ := fun x ↦ x
  have hr : Measurable r := fun B hB ↦ hB.nullMeasurableSet
  have hmap : μ.completion.map r = μ := Measure.ext fun B hB ↦ by
    rw [Measure.map_apply hr hB]
    rfl
  have hP : IsProbabilityMeasure μ.completion := ⟨hμ⟩
  let T : NullMeasurableSpace ℝ μ → ℝ≥0 := fun ω ↦ ‖r ω‖₊
  have hT : Measurable T := hr.nnNorm
  let g : NullMeasurableSpace ℝ μ → ℝ := fun ω ↦ (r ω)⁻¹
  have hg : Measurable g := hr.inv
  have h0 (ω : NullMeasurableSpace ℝ μ) (h : T ω = 0) : g ω = 0 := by
    simp only [g, nnNorm_eq_zero.1 h, inv_zero]
  refine ⟨NullMeasurableSpace ℝ μ, inferInstance, μ.completion, revealAt μ.completion T, jumpAt T g,
    hP, isComplete_revealAt, isRightContinuous_revealAt, isSigmaMartingale_jumpAt hT hg h0
      (a := fun n ↦ 1 / (n + 1)) tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦
        martingale_jumpAt hT (hg.indicator (hT measurableSet_Ioi)) ?_ fun s t ↦ ?_, fun h ↦ ?_⟩
  · -- the truncated jump is bounded
    refine .of_bound (hg.indicator (hT measurableSet_Ioi)).aestronglyMeasurable (n + 1)
      (.of_forall fun ω ↦ ?_)
    by_cases h : 1 / ((n : ℝ≥0) + 1) < T ω
    · rw [indicator_of_mem (s := {ω | 1 / ((n : ℝ≥0) + 1) < T ω}) h, norm_inv]
      have h1 : 1 / ((n : ℝ) + 1) < ‖r ω‖ := by exact_mod_cast h
      exact inv_le_of_inv_le₀ (by positivity) (by rw [← one_div]; exact h1.le)
    · rw [indicator_of_notMem (s := {ω | 1 / ((n : ℝ≥0) + 1) < T ω}) h, norm_zero]
      positivity
  · -- the truncated jump is odd
    let E : Set ℝ := {x | s < ‖x‖₊ ∧ ‖x‖₊ ≤ t} ∩ {x | 1 / ((n : ℝ≥0) + 1) < ‖x‖₊}
    have hE : MeasurableSet E :=
      (measurable_nnNorm measurableSet_Ioc).inter (measurable_nnNorm measurableSet_Ioi)
    let G : ℝ → ℝ := E.indicator fun x ↦ x⁻¹
    have hG : Measurable G := measurable_inv.indicator hE
    have hodd (x : ℝ) : G (-x) = -G x := by
      by_cases hx : x ∈ E
      · have hx' : -x ∈ E := by simpa only [E, mem_inter_iff, mem_ofPred_eq, nnNorm_neg] using hx
        simp only [G, indicator_of_mem hx, indicator_of_mem hx', inv_neg]
      · have hx' : -x ∉ E := by simpa only [E, mem_inter_iff, mem_ofPred_eq, nnNorm_neg] using hx
        simp only [G, indicator_of_notMem hx, indicator_of_notMem hx', neg_zero]
    have e : ∫ ω in {ω | s < T ω ∧ T ω ≤ t}, {ω | 1 / ((n : ℝ≥0) + 1) < T ω}.indicator g ω
        ∂μ.completion = ∫ x, G x ∂μ := by
      have h1 : MeasurableSet {ω | 1 / ((n : ℝ≥0) + 1) < T ω} := hT measurableSet_Ioi
      have h2 : MeasurableSet
        ({ω | s < T ω ∧ T ω ≤ t} ∩ {ω | 1 / ((n : ℝ≥0) + 1) < T ω}) := hr hE
      rw [setIntegral_indicator h1, ← integral_indicator h2]
      refine Eq.trans ?_ (congrArg (fun ν ↦ ∫ x, G x ∂ν) hmap)
      rw [integral_map hr.aemeasurable hG.aestronglyMeasurable]
      rfl
    rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have h1 := intervalIntegral.integral_comp_neg (a := -(1 / 2)) (b := 1 / 2) G
    simp only [hodd, intervalIntegral.integral_neg, neg_neg] at h1
    linarith
  · -- the jump is not integrable, however small the times are
    have h1 : μ.completion {ω | (1 / 4 : ℝ≥0) < T ω} ≠ 0 := fun h1 ↦ by
      have h2 : μ (Ioc (1 / 4) (1 / 2)) = 0 := by
        refine measure_mono_null (t := {x : ℝ | (1 / 4 : ℝ≥0) < ‖x‖₊}) (fun x hx ↦ ?_) h1
        have h3 : (1 / 4 : ℝ) < ‖x‖ := hx.1.trans_le (le_abs_self x)
        exact_mod_cast h3
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))), Real.volume_Ioc] at h2
      norm_num at h2
    have h2 := integrableOn_of_isLocalMartingale_jumpAt hT hg h0 h h1
    let E : Set ℝ := {x | ‖x‖₊ ≤ 1 / 4}
    have hE : MeasurableSet E := measurable_nnNorm measurableSet_Iic
    have h3 : Integrable (E.indicator fun x ↦ x⁻¹) μ := by
      rw [← hmap, integrable_map_measure (measurable_inv.indicator hE).aestronglyMeasurable
        hr.aemeasurable]
      exact (integrable_indicator_iff (hr hE)).2 h2
    have h4 (x : ℝ) (hx : x ∈ Ioc 0 (1 / 4)) : E.indicator (fun x ↦ x⁻¹) x = x⁻¹ := by
      have h5 : ‖x‖ ≤ 1 / 4 := (abs_of_pos hx.1).trans_le hx.2
      exact indicator_of_mem (show ‖x‖₊ ≤ 1 / 4 by exact_mod_cast h5) _
    have hsub : Ioc (0 : ℝ) (1 / 4) ⊆ Icc (-(1 / 2)) (1 / 2) := fun x hx ↦
      ⟨by linarith [hx.1], hx.2.trans (by norm_num)⟩
    have h5 : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 (1 / 4)) :=
      (IntegrableOn.mono_set h3 hsub).congr_fun h4 measurableSet_Ioc
    have h6 := intervalIntegrable_inv_iff.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 h5)
    norm_num at h6

end MathFinLib
