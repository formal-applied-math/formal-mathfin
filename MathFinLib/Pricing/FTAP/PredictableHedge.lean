/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Pricing.FTAP.NoArbitrageLocal

/-!
# Pricing bounds for arbitrary predictable holdings

On a finite discrete horizon an integrable claim superhedged by a predictable strategy has
martingale price at most the strategy's initial capital. Holdings may be unbounded and neither
the hedge nor intermediate wealth is assumed integrable. At each step localise both the period's
position and the preceding wealth on countably many observable sets. The truncated gain has
conditional expectation zero, giving the preceding wealth bound. Iterate backwards. The bound
obtained at every date shows in turn that gains bounded below by an integrable variable at the
horizon are integrable at every date.

## Main results

* `condExp_le_of_le_add_martingale_gain`: the one-period conditional comparison.
* `integrable_martingale_gain_of_le`: the gain of one period is integrable once it is bounded below
  by an integrable variable.
* `IsEMM.condExp_le_of_predictable_superhedge`: the wealth of a superhedge dominates the
  conditional price of the claim at every date.
* `IsEMM.integrable_martingaleTransform_of_le`: gains bounded below at the horizon by an integrable
  variable are integrable at every date.
* `IsEMM.integral_le_of_predictable_superhedge`: weak superhedging duality for an integrable
  claim on a finite horizon, with arbitrary predictable positions.
* `IsEMM.integral_eq_of_predictable_replication`: equality for a replicating strategy.

## References

* [M. R. Tehranchi, *Characterizing attainable claims: a new proof*][Tehranchi2010],
  §2, the localisation argument for an integrable terminal gain.

## Tags

replication, superhedging, predictable strategy, martingale transform, MSC 91G20, MSC 60G42
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

namespace MathFinLib

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {S : ℕ → Ω → F} {T : ℕ}

/-- A one-step hedge majorising an integrable claim pays at least its conditional mark at the
start of the period. The position `a` and the preceding wealth `Z` are predictable and may be
unbounded. -/
theorem condExp_le_of_le_add_martingale_gain [IsFiniteMeasure Q] (hS : Martingale S 𝓕 Q)
    {t : ℕ} {X Z : Ω → ℝ} {a : Ω → F} (hX : Integrable X Q)
    (hZ : StronglyMeasurable[𝓕 t] Z) (ha : StronglyMeasurable[𝓕 t] a)
    (h : X ≤ᵐ[Q] fun ω ↦ Z ω + ⟪a ω, S (t + 1) ω - S t ω⟫_ℝ) :
    Q[X | 𝓕 t] ≤ᵐ[Q] Z := by
  classical
  let A (n : ℕ) : Set Ω := {ω | ‖Z ω‖ ≤ (n : ℝ) ∧ ‖a ω‖ ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet[𝓕 t] (A n) := (measurableSet_le hZ.norm.measurable
    measurable_const).inter (measurableSet_le ha.norm.measurable measurable_const)
  have hcut (n : ℕ) :
      (A n).indicator (Q[X | 𝓕 t]) ≤ᵐ[Q] (A n).indicator Z := by
    have hb (ω : Ω) : ‖(A n).indicator a ω‖ ≤ (n : ℝ) := by
      by_cases hω : ω ∈ A n
      · simpa [hω] using hω.2
      · simp [hω]
    have hZi : Integrable ((A n).indicator Z) Q := Integrable.of_bound
      (((hZ.indicator (hA n)).mono (𝓕.le t)).aestronglyMeasurable) n
      (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ A n
        · simpa [hω] using hω.1
        · simp [hω])
    let G : Ω → ℝ := fun ω ↦ ⟪(A n).indicator a ω, S (t + 1) ω - S t ω⟫_ℝ
    have hGi : Integrable G Q :=
      integrable_inner_sub hS (ha.indicator (hA n)) (ae_of_all _ hb)
    have hmajor : (A n).indicator X ≤ᵐ[Q] (A n).indicator Z + G := by
      filter_upwards [h] with ω hω
      change X ω ≤ _ at hω
      by_cases hw : ω ∈ A n
      · simpa [G, hw] using hω
      · simp [G, hw]
    calc
      _ =ᵐ[Q] Q[(A n).indicator X | 𝓕 t] := (condExp_indicator hX (hA n)).symm
      _ ≤ᵐ[Q] Q[(A n).indicator Z + G | 𝓕 t] :=
        condExp_mono (hX.indicator (𝓕.le t _ (hA n))) (hZi.add hGi) hmajor
      _ =ᵐ[Q] Q[(A n).indicator Z | 𝓕 t] + Q[G | 𝓕 t] := condExp_add hZi hGi _
      _ =ᵐ[Q] (A n).indicator Z := by
        rw [condExp_of_stronglyMeasurable (𝓕.le t) (hZ.indicator (hA n)) hZi]
        simpa using (EventuallyEq.refl (ae Q) ((A n).indicator Z)).add
          (condExp_inner_sub_eq_zero hS t.le_succ (ha.indicator (hA n)) (ae_of_all _ hb))
  filter_upwards [ae_all_iff.2 hcut] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖Z ω‖ ‖a ω‖)
  have hωn : ω ∈ A n := ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
  simpa [hωn] using hω n

/-- An integrable payoff given by preceding wealth plus one predictable martingale increment
has conditional expectation equal to the preceding wealth. -/
theorem condExp_eq_of_eq_add_martingale_gain [IsFiniteMeasure Q] (hS : Martingale S 𝓕 Q)
    {t : ℕ} {X Z : Ω → ℝ} {a : Ω → F} (hX : Integrable X Q)
    (hZ : StronglyMeasurable[𝓕 t] Z) (ha : StronglyMeasurable[𝓕 t] a)
    (h : X =ᵐ[Q] fun ω ↦ Z ω + ⟪a ω, S (t + 1) ω - S t ω⟫_ℝ) :
    Q[X | 𝓕 t] =ᵐ[Q] Z := by
  have hneg := condExp_le_of_le_add_martingale_gain hS hX.neg hZ.neg ha.neg
    (X := -X) (Z := -Z) (a := -a) (h.mono fun ω hω ↦ by
      change X ω = _ at hω
      simp [hω])
  refine (condExp_le_of_le_add_martingale_gain hS hX hZ ha h.le).antisymm ?_
  filter_upwards [hneg, condExp_neg (μ := Q) X (𝓕 t)] with ω hn he
  change Z ω ≤ Q[X | 𝓕 t] ω
  rw [he] at hn
  exact neg_le_neg_iff.mp hn

/-- The gain of one period is integrable as soon as it is bounded below by an integrable variable,
whatever the size of the position. Its truncations have mean zero, so their negative parts bound
their `L¹` norms, and Fatou's lemma passes to the limit. -/
theorem integrable_martingale_gain_of_le [IsFiniteMeasure Q] (hS : Martingale S 𝓕 Q)
    {t : ℕ} {Y : Ω → ℝ} {a : Ω → F} (ha : StronglyMeasurable[𝓕 t] a) (hY : Integrable Y Q)
    (h : Y ≤ᵐ[Q] fun ω ↦ ⟪a ω, S (t + 1) ω - S t ω⟫_ℝ) :
    Integrable (fun ω ↦ ⟪a ω, S (t + 1) ω - S t ω⟫_ℝ) Q := by
  let A (n : ℕ) : Set Ω := {ω | ‖a ω‖ ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet[𝓕 t] (A n) :=
    measurableSet_le ha.norm.measurable measurable_const
  have hb (n : ℕ) (ω : Ω) : ‖(A n).indicator a ω‖ ≤ (n : ℝ) := by
    by_cases hω : ω ∈ A n
    · rw [Set.indicator_of_mem hω]
      exact hω
    · simp [hω]
  let G (n : ℕ) (ω : Ω) : ℝ := ⟪(A n).indicator a ω, S (t + 1) ω - S t ω⟫_ℝ
  have hG (n : ℕ) : Integrable (G n) Q :=
    integrable_inner_sub hS (ha.indicator (hA n)) (ae_of_all _ (hb n))
  have hGY (n : ℕ) : ∀ᵐ ω ∂Q, ‖G n ω‖ ≤ G n ω + 2 * ‖Y ω‖ := by
    filter_upwards [h] with ω hω
    have hlow : -‖Y ω‖ ≤ G n ω := by
      by_cases hω' : ω ∈ A n
      · simpa [G, hω'] using (neg_le_of_abs_le le_rfl).trans hω
      · simp [G, hω']
    rw [Real.norm_eq_abs (G n ω)]
    rcases abs_cases (G n ω) with ⟨he, -⟩ | ⟨he, -⟩ <;> linarith [norm_nonneg (Y ω)]
  have hbound (n : ℕ) : ∫⁻ ω, ‖G n ω‖ₑ ∂Q ≤ ENNReal.ofReal (2 * ∫ ω, ‖Y ω‖ ∂Q) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hG n)]
    refine ENNReal.ofReal_le_ofReal ((integral_mono_ae (hG n).norm
      ((hG n).add (hY.norm.const_mul 2)) (hGY n)).trans_eq ?_)
    refine (integral_add (hG n) (hY.norm.const_mul 2)).trans ?_
    rw [integral_const_mul,
      integral_inner_sub_eq_zero hS t.le_succ (ha.indicator (hA n)) (ae_of_all _ (hb n)), zero_add]
  have hlim (ω : Ω) : Tendsto (fun n ↦ G n ω) atTop
      (nhds ⟪a ω, S (t + 1) ω - S t ω⟫_ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖a ω‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hω : ω ∈ A n := hN.trans (by exact_mod_cast hn)
    simp [G, hω]
  refine ⟨(((ha.mono (𝓕.le t)).aestronglyMeasurable).inner
    ((hS.integrable (t + 1)).sub (hS.integrable t)).aestronglyMeasurable), ?_⟩
  calc ∫⁻ ω, ‖⟪a ω, S (t + 1) ω - S t ω⟫_ℝ‖ₑ ∂Q
      = ∫⁻ ω, liminf (fun n ↦ ‖G n ω‖ₑ) atTop ∂Q :=
        lintegral_congr fun ω ↦ (hlim ω).eNorm.liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖G n ω‖ₑ ∂Q) atTop :=
        lintegral_liminf_le' fun n ↦ (hG n).aestronglyMeasurable.eNorm
    _ ≤ ENNReal.ofReal (2 * ∫ ω, ‖Y ω‖ ∂Q) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hbound)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Weak superhedging duality at every date.** If capital `c`, known at time zero, and the gains
of predictable positions dominate an integrable claim at the horizon, then under an equivalent
martingale measure the wealth at every earlier date dominates the conditional price of the claim.
Neither `c` nor the wealth is assumed integrable. -/
theorem IsEMM.condExp_le_of_predictable_superhedge (hQ : IsEMM 𝓕 P S T Q)
    {φ : ℕ → Ω → F} (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1)))
    {X c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 0] c) (hX : Integrable X Q)
    (h : X ≤ᵐ[P] fun ω ↦ c ω + martingaleTransform φ S T ω) {n : ℕ} (hn : n ≤ T) :
    Q[X | 𝓕 n] ≤ᵐ[Q] fun ω ↦ c ω + martingaleTransform φ S n ω := by
  have := hQ.isProb
  have hZ (n : ℕ) (hn : n ≤ T) :
      StronglyMeasurable[𝓕 n] (fun ω ↦ c ω + martingaleTransform φ S n ω) :=
    (hc.mono (𝓕.mono n.zero_le)).add
      (stronglyMeasurable_martingaleTransform (fun _ hj ↦ hQ.adapted hj) hφ n hn)
  induction hn using Nat.decreasingInduction with
  | self =>
    exact condExp_le_of_le_add_martingale_gain (a := 0) hQ.martingale hX (hZ T le_rfl)
      stronglyMeasurable_zero (by
        filter_upwards [hQ.ac.ae_le h] with ω hω
        change X ω ≤ _ at hω
        simpa using hω)
  | of_succ n hn ih =>
    refine (condExp_condExp_of_le (𝓕.mono n.le_succ) (𝓕.le (n + 1))).symm.le.trans
      (condExp_le_of_le_add_martingale_gain hQ.martingale integrable_condExp (hZ n hn.le)
        (hφ n hn) ?_)
    simpa only [martingaleTransform_succ, Pi.add_apply, min_eq_left (Nat.succ_le_of_lt hn),
      min_eq_left hn.le, add_assoc] using ih

/-- Any predictable superhedge of an integrable discounted claim costs at least its expectation
under an equivalent martingale measure. The terminal comparison is enough on a finite horizon. -/
theorem IsEMM.integral_le_of_predictable_superhedge (hQ : IsEMM 𝓕 P S T Q)
    {φ : ℕ → Ω → F} (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1)))
    {X : Ω → ℝ} (hX : Integrable X Q) {c : ℝ}
    (h : X ≤ᵐ[P] fun ω ↦ c + martingaleTransform φ S T ω) : (∫ ω, X ω ∂Q) ≤ c := by
  have := hQ.isProb
  rw [← integral_condExp (m := 𝓕 0) (μ := Q) (f := X) (𝓕.le 0)]
  refine (integral_mono_ae integrable_condExp (integrable_const c) ?_).trans_eq (by simp)
  simpa using hQ.condExp_le_of_predictable_superhedge (c := fun _ ↦ c) hφ
    stronglyMeasurable_const hX h T.zero_le

/-- **Gains bounded below by an integrable variable at the horizon are integrable at every
date**, under each equivalent martingale measure integrating the bound. The positions need not be
bounded. -/
theorem IsEMM.integrable_martingaleTransform_of_le (hQ : IsEMM 𝓕 P S T Q)
    {φ : ℕ → Ω → F} (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1)))
    {Y : Ω → ℝ} (hY : Integrable Y Q) (h : Y ≤ᵐ[P] martingaleTransform φ S T) {n : ℕ}
    (hn : n ≤ T) : Integrable (martingaleTransform φ S n) Q := by
  have := hQ.isProb
  induction n with
  | zero => simp
  | succ n ih =>
    have hnt : n < T := hn
    have hlow := hQ.condExp_le_of_predictable_superhedge (c := 0) hφ stronglyMeasurable_zero hY
      (by simpa using h) hn
    have hgain := integrable_martingale_gain_of_le hQ.martingale (hφ n hnt)
      (integrable_condExp.sub (ih hnt.le)) (hlow.mono fun ω hω ↦ by
        simp only [Pi.zero_apply, zero_add, martingaleTransform_succ, Pi.add_apply] at hω
        simpa only [Pi.sub_apply, min_eq_left hn, min_eq_left hnt.le, sub_le_iff_le_add'] using hω)
    rw [martingaleTransform_succ]
    exact (ih hnt.le).add (by simpa only [min_eq_left hn, min_eq_left hnt.le] using hgain)

/-- An integrable claim replicated by arbitrary predictable positions is priced at its
constant initial capital under any equivalent martingale measure integrating it. -/
theorem IsEMM.integral_eq_of_predictable_replication (hQ : IsEMM 𝓕 P S T Q)
    {φ : ℕ → Ω → F} (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1)))
    {X : Ω → ℝ} (hX : Integrable X Q) {c : ℝ}
    (h : X =ᵐ[P] fun ω ↦ c + martingaleTransform φ S T ω) : (∫ ω, X ω ∂Q) = c := by
  refine le_antisymm (hQ.integral_le_of_predictable_superhedge hφ hX h.le) ?_
  have hneg := hQ.integral_le_of_predictable_superhedge (fun t ht ↦ (hφ t ht).neg) hX.neg
    (c := -c) (φ := -φ) ?_
  · change (∫ ω, -X ω ∂Q) ≤ -c at hneg
    rw [integral_neg] at hneg
    exact neg_le_neg_iff.mp hneg
  · apply h.mono
    intro ω hω
    change X ω = _ at hω
    simp [hω, martingaleTransform, inner_neg_left, Finset.sum_neg_distrib]

end MathFinLib
