/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.FTAP

/-!
# Pricing bounds for arbitrary predictable holdings

On a finite discrete horizon an integrable claim superhedged by a predictable strategy has
martingale price at most the strategy's initial capital. Holdings may be unbounded and neither
the hedge nor intermediate wealth is assumed integrable. At each step localise both the period's
position and the preceding wealth on countably many observable sets. The truncated gain has
conditional expectation zero, giving the preceding wealth bound. Iterate backwards.

## Main results

* `condExp_le_of_le_add_martingale_gain`: the one-period conditional comparison.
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

/-- Any predictable superhedge of an integrable discounted claim costs at least its expectation
under an equivalent martingale measure. The terminal comparison is enough on a finite horizon. -/
theorem IsEMM.integral_le_of_predictable_superhedge (hQ : IsEMM 𝓕 P S T Q)
    {φ : ℕ → Ω → F} (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1)))
    {X : Ω → ℝ} (hX : Integrable X Q) {c : ℝ}
    (h : X ≤ᵐ[P] fun ω ↦ c + martingaleTransform φ S T ω) : (∫ ω, X ω ∂Q) ≤ c := by
  have := hQ.isProb
  have hstep (n : ℕ) (hn : n ≤ T) {Y : Ω → ℝ} (hY : Integrable Y Q)
      (hYle : Y ≤ᵐ[Q] fun ω ↦ c + martingaleTransform φ S n ω) : (∫ ω, Y ω ∂Q) ≤ c := by
    induction n generalizing Y with
    | zero =>
      refine (integral_mono_ae hY (integrable_const c) ?_).trans_eq ?_
      · simpa using hYle
      · simp
    | succ n ih =>
      have hnt : n < T := hn
      have hns : StronglyMeasurable[𝓕 n] (fun ω ↦ c + martingaleTransform φ S n ω) :=
        stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum (Finset.range n)
          fun k hk ↦ by
            have hkn := Finset.mem_range.1 hk
            exact ((hφ k (hkn.trans hnt)).mono (𝓕.mono hkn.le)).inner
              (((hQ.adapted ((Nat.succ_le_of_lt hkn).trans hnt.le)).mono
                  (𝓕.mono (Nat.succ_le_of_lt hkn))).sub
                ((hQ.adapted (hkn.le.trans hnt.le)).mono (𝓕.mono hkn.le))))
      rw [← integral_condExp (m := 𝓕 n) (μ := Q) (f := Y) (𝓕.le n)]
      apply ih hnt.le integrable_condExp
      apply condExp_le_of_le_add_martingale_gain hQ.martingale hY hns (hφ n hnt)
      simpa only [martingaleTransform_succ, Pi.add_apply, min_eq_left hn, min_eq_left hnt.le,
        add_assoc] using hYle
  exact hstep T le_rfl hX (hQ.ac.ae_le h)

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
