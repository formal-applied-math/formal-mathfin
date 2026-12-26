/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.ModelFree.HedgingComparison
public import MathFinLib.Contracts.Instruments.Options
public import MathFinLib.Pricing.Value
public import MathFinLib.Probability.Laws.SemimartingaleWasserstein

/-!
# Hedging errors are Lipschitz in the adapted Wasserstein distance

A claim is a Lipschitz function of the path up to the horizon. It is hedged, with a given capital
and holdings bounded by `k`, under the law of a continuous semimartingale in the usual filtration
of the path. The least mean shortfall is Lipschitz in the law for the adapted Wasserstein
distance.

## Main definitions

* `MathFinLib.pathHedgingError`: the hedging error under a law of the path.

## Main results

* `MathFinLib.pathHedgingError_ne_top`: it is finite under a semimartingale law.
* `MathFinLib.pathHedgingError_terminal_zero`: without trading it is a call price.
* `MathFinLib.abs_pathHedgingError_sub_le`: it is Lipschitz in the law.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020], Theorem 1.5.

## Tags

hedging, stability, adapted Wasserstein distance, semimartingale, MSC 91G20, MSC 49Q22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.Contracts
open scoped NNReal ENNReal

namespace MathFinLib

variable {T : ℝ≥0} {P Q : ProbabilityMeasure (HorizonPath T)} {C : HorizonPath T → ℝ} {L : ℝ≥0}

/-- The least mean shortfall `E (C - m - ∫_0^T H dX)⁺` of a hedge of the claim `C` with capital
`m`, over the predictable strategies `H` with `|H| ≤ k`, where the path `X` has the law `P` and
`H` is predictable for the usual filtration of the path. It is `⊤` if the price has no
semimartingale decomposition under `P`, since then there is no gain to compare with. -/
noncomputable def pathHedgingError (P : ProbabilityMeasure (HorizonPath T))
    (C : HorizonPath T → ℝ) (m : ℝ) (k : ℝ≥0) : ℝ≥0∞ :=
  semimartingaleHedgingError (lawFiltration P) (completedMeasure P.toMeasure)
    (horizonProcess T) C m k T

/-- Under a semimartingale law, simple strategies give the hedging error. -/
private theorem pathHedgingError_eq_simpleShortfall (hP : IsSemimartingaleLaw P)
    (C : HorizonPath T → ℝ) (m : ℝ) (k : ℝ≥0) :
    pathHedgingError P C m k =
      simpleShortfall (lawFiltration P)
        (completedMeasure P.toMeasure) (horizonProcess T) C m k T := by
  have h := hP
  obtain ⟨M, A, D, hX, hD, -⟩ := h
  refine semimartingaleHedgingError_eq_simpleShortfall hX hD ?_ C m k
  rw [lintegral_completedMeasure]
  refine ne_top_of_le_ne_top (hP.lintegral_ne_top hX hD) (lintegral_mono fun ω ↦ ?_)
  exact add_le_add le_add_self le_rfl

/-- **Without trading the hedging error is a call price**: for holdings `0` the least mean shortfall
of the price at `T` with capital `K` is the undiscounted value of the European call with strike
`K`. -/
theorem pathHedgingError_terminal_zero (hP : IsSemimartingaleLaw P) (K : ℝ) :
    pathHedgingError P (horizonProcess T T) K 0 =
      ENNReal.ofReal ((europeanCall K T).value P.toMeasure (fun _ _ ↦ 1)
        fun _ ↦ horizonProcess T) := by
  have hX : Measurable (horizonProcess T T) :=
    ((stronglyAdapted_horizonProcess T).mono ((horizonPathFiltration T).le T)).measurable
  have hle (ω : HorizonPath T) : ‖horizonProcess T T ω‖ₑ ≤ ‖ω‖ₑ :=
    eNorm_le_iff_norm_le.2 (ω.norm_coe_le_norm _)
  have hi : Integrable (horizonProcess T T) P.toMeasure :=
    ⟨hX.aestronglyMeasurable, (lintegral_mono hle).trans_lt hP.lintegral_enorm_ne_top.lt_top⟩
  have e (V : SimpleProcess ℝ (lawFiltration P)) (hV : ∀ t ω, |V t ω| ≤ ((0 : ℝ≥0) : ℝ))
      (ω : HorizonPath T) : simpleInt V (horizonProcess T) T ω = 0 := by
    have h : ∀ t, V t ω = (0 : SimpleProcess ℝ (lawFiltration P)) t ω := fun t ↦ by
      simpa using hV t ω
    rw [simpleInt_congr _ fun t _ ↦ h t]
    simp [simpleInt]
  have hi' : Integrable (fun ω ↦ max (horizonProcess T T ω - K) 0) P.toMeasure :=
    (hi.sub (integrable_const K)).pos_part
  have hr : ENNReal.ofReal ((europeanCall K T).value P.toMeasure (fun _ _ ↦ 1)
      fun _ ↦ horizonProcess T) =
      ∫⁻ ω, ENNReal.ofReal (horizonProcess T T ω - K) ∂P.toMeasure := by
    have hv : (europeanCall K T).value P.toMeasure (fun _ _ ↦ 1) (fun _ ↦ horizonProcess T) =
        ∫ ω, max (horizonProcess T T ω - K) 0 ∂P.toMeasure := by
      rw [europeanCall, Contract.value_pay]
      simp [europeanCallPayoff, Payoff.eval, scenarioAt]
    rw [hv, ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun _ ↦ le_max_right _ _)]
    simp [ENNReal.ofReal_max]
  rw [pathHedgingError_eq_simpleShortfall hP, hr, simpleShortfall]
  refine le_antisymm (iInf₂_le_of_le 0 (fun t ω ↦ by simp) (le_of_eq ?_))
    (le_iInf₂ fun V hV ↦ le_of_eq ?_)
  · simp only [e 0 fun t ω ↦ by simp, sub_zero, lintegral_completedMeasure]
  · simp only [e V hV, sub_zero, lintegral_completedMeasure]
/-- A claim which is Lipschitz in the path is hedged with finite error. -/
theorem pathHedgingError_ne_top (hP : IsSemimartingaleLaw P)
    (hC : LipschitzWith L C) (m : ℝ) (k : ℝ≥0) :
    pathHedgingError P C m k ≠ ∞ := by
  rw [pathHedgingError_eq_simpleShortfall hP]
  refine ne_top_of_le_ne_top ?_ (iInf₂_le 0 fun t ω ↦ by simp)
  have e (ω : HorizonPath T) :
      simpleInt (0 : SimpleProcess ℝ (lawFiltration P))
        (horizonProcess T) T ω = 0 := by
    simp [simpleInt]
  simp only [e, sub_zero]
  rw [lintegral_completedMeasure]
  have hle (ω : HorizonPath T) :
      ENNReal.ofReal (C ω - m) ≤ ENNReal.ofReal (|C 0 - m|) + L * ‖ω‖ₑ := by
    have h : |C ω - C 0| ≤ L * ‖ω - 0‖ := hC.norm_sub_le ω 0
    rw [sub_zero] at h
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg,
      ← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [le_abs_self (C ω - C 0), le_abs_self (C 0 - m)]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact ENNReal.add_ne_top.2 ⟨by simp,
    ENNReal.mul_ne_top ENNReal.coe_ne_top hP.lintegral_enorm_ne_top⟩

/-- **Hedging errors are Lipschitz in the adapted Wasserstein distance**: for a claim `C` which is
`L`-Lipschitz for the sup norm and holdings bounded by `k`,
`e(P) ≤ e(Q) + 16 (L + k) d(P, Q)`. -/
private theorem pathHedgingError_le_add_semimartingaleDist (hP : IsSemimartingaleLaw P)
    (hQ : IsSemimartingaleLaw Q) (hC : LipschitzWith L C) (m : ℝ) (k : ℝ≥0) :
    pathHedgingError P C m k
      ≤ pathHedgingError Q C m k + bdgConst 1 * (L + k) * semimartingaleDist P Q := by
  have hCc : Continuous C := hC.continuous
  have hCm (μ : Measure (HorizonPath T)) : AEMeasurable C (completedMeasure μ) :=
    (hCc.measurable.mono (ambient_le_completion μ) le_rfl).aemeasurable
  set K : ℝ≥0∞ := bdgConst 1 * (L + k) with hK
  have key (π : ProbabilityMeasure (HorizonPair T)) (h : IsBicausalPathCoupling P Q π)
      (M A : ℝ≥0 → HorizonPath T → ℝ)
      (hX : IsSemimartingaleDecomposition (lawFiltration P)
        (completedMeasure P.toMeasure) (horizonProcess T) M A)
      (N B : ℝ≥0 → HorizonPath T → ℝ)
      (hY : IsSemimartingaleDecomposition (lawFiltration Q)
        (completedMeasure Q.toMeasure) (horizonProcess T) N B)
      (D : ℝ≥0 → HorizonPair T → ℝ)
      (hD : IsLocalBracket (usualFiltration (pairFiltration T) π.toMeasure)
        (completedMeasure π.toMeasure) (fun t z ↦ M t z.1 - N t z.2) D) :
      pathHedgingError P C m k
        ≤ pathHedgingError Q C m k + K * pathCost π.toMeasure A B D := by
    obtain ⟨DM, hDM, -⟩ := exists_isLocalBracket hX.localMartingale hX.adapted hX.continuous
      hX.zero
    have hmom : ∫⁻ ω, ENNReal.ofReal (DM T ω) ^ (1 / 2 : ℝ) + eVariationOn (A · ω) (Iic T)
        ∂completedMeasure P.toMeasure ≠ ∞ := by
      rw [lintegral_completedMeasure]
      refine ne_top_of_le_ne_top (hP.lintegral_ne_top hX hDM) (lintegral_mono fun ω ↦ ?_)
      exact add_le_add le_add_self le_rfl
    have hsup (z : HorizonPair T) : ENNReal.ofReal (C z.1 - C z.2)
        ≤ L * runningSup (fun t ↦ horizonProcess T t z.1 - horizonProcess T t z.2) T := by
      have h1 : ‖z.1 - z.2‖ₑ
          ≤ runningSup (fun t ↦ horizonProcess T t z.1 - horizonProcess T t z.2) T := by
        set c := runningSup (fun t ↦ horizonProcess T t z.1 - horizonProcess T t z.2) T with hc
        rcases eq_or_ne c ∞ with htop | htop
        · exact htop ▸ le_top
        rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal htop, ContinuousMap.norm_le _
          ENNReal.toReal_nonneg]
        rintro ⟨s, hs⟩
        rw [← ENNReal.ofReal_le_iff_le_toReal htop, ofReal_norm, hc]
        have e (x : HorizonPath T) : x ⟨s, hs⟩ = horizonProcess T s x :=
          congrArg x (Subtype.ext (min_eq_left hs.2).symm)
        rw [ContinuousMap.sub_apply, e, e]
        exact enorm_le_runningSup
          (fun t ↦ horizonProcess T t z.1 - horizonProcess T t z.2) hs.2
      refine le_trans ?_ (mul_le_mul_right h1 _)
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC.norm_sub_le _ _))
    have hB2 := simpleShortfall_le_of_immersion h.isImmersion_usual_fst
      h.isImmersion_usual_snd hX hDM T hmom hY hD (hCm _) (hCm _) L
      (.of_forall hsup) m k
    rw [lintegral_completedMeasure] at hB2
    rw [pathHedgingError_eq_simpleShortfall hP, pathHedgingError_eq_simpleShortfall hQ]
    exact hB2
  rcases eq_or_ne K 0 with h0 | h0
  · obtain ⟨π, h⟩ : ∃ π, IsBicausalPathCoupling P Q π := ⟨_, isBicausalPathCoupling_prod P Q⟩
    have h' := hP
    have h'' := hQ
    obtain ⟨M, A, -, hX, -⟩ := h'
    obtain ⟨N, B, -, hY, -⟩ := h''
    have hZ := h.isSemimartingaleDecomposition_sub hX hY
    obtain ⟨D, hD, -⟩ := exists_isLocalBracket hZ.localMartingale hZ.adapted hZ.continuous
      hZ.zero
    have := key _ h M A hX N B hY D hD
    rw [h0, zero_mul] at this ⊢
    exact this
  have htop : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩)
  rw [← tsub_le_iff_left, mul_comm]
  refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl htop)).1
    (le_semimartingaleDist fun π h M A hX N B hY D hD ↦ ?_)
  refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl htop)).2 ?_
  rw [tsub_le_iff_left, mul_comm]
  exact key π h M A hX N B hY D hD

/-- The hedging errors of two semimartingale laws differ by at most `16 (L + k)` times their
adapted Wasserstein distance. -/
theorem abs_pathHedgingError_sub_le (hP : IsSemimartingaleLaw P) (hQ : IsSemimartingaleLaw Q)
    (hC : LipschitzWith L C) (m : ℝ) (k : ℝ≥0) :
    |(pathHedgingError P C m k).toReal - (pathHedgingError Q C m k).toReal|
      ≤ bdgConst 1 * (L + k) * (semimartingaleDist P Q).toReal := by
  have key {P Q : ProbabilityMeasure (HorizonPath T)} (hP : IsSemimartingaleLaw P)
      (hQ : IsSemimartingaleLaw Q) :
      (pathHedgingError P C m k).toReal
        ≤ (pathHedgingError Q C m k).toReal
          + bdgConst 1 * (L + k) * (semimartingaleDist P Q).toReal := by
    have hfin : (bdgConst 1 : ℝ≥0∞) * (L + k) * semimartingaleDist P Q ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩))
        (semimartingaleDist_ne_top hP hQ)
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨pathHedgingError_ne_top hQ hC m k, hfin⟩)
      (pathHedgingError_le_add_semimartingaleDist hP hQ hC m k)
    rw [ENNReal.toReal_add (pathHedgingError_ne_top hQ hC m k) hfin] at h
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.coe_add, NNReal.coe_add] using h
  have h1 := key hP hQ
  have h2 := key hQ hP
  rw [semimartingaleDist_comm Q P] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end MathFinLib
