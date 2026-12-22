/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.DynamicSuperhedging

/-!
# Optional decomposition on a finite trading horizon

An adapted process that is a supermartingale under every equivalent martingale measure can
be financed by predictable trading and cumulative nonnegative consumption. To find the
holdings for one step, hedge the process increment restricted to an atom of current
information at zero capital. Conditioning the terminal hedge on the next date removes
later gains. The prefix gains are constant on the atom, with nonpositive value there:
their overall mean is zero and their integral on the complement is nonnegative. The
holding for the step therefore dominates the process increment on the atom. The capital
released by trading above the increment is the consumption for that step.

## Main results

* `exists_optionalDecomposition`: under a full-support reference law and an equivalent
  martingale measure, a process that is a supermartingale under every such measure has a
  decomposition into its initial value, dynamic trading gains and cumulative consumption.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.2, uniform Doob decomposition.

## Tags

optional decomposition, supermartingale, predictable trading, consumption, finite-state market,
MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}
  [Finite Ω] [MeasurableSingletonClass Ω] {V : ℕ → Ω → ℝ}

omit [CompleteSpace F] [Finite Ω] [MeasurableSingletonClass Ω] in
private theorem stronglyMeasurable_value_le_horizon (hQ : IsEMM 𝓕 P S T Q)
    (hV : ∀ Q', IsEMM 𝓕 P S T Q' → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q')
    {n : ℕ} (hn : n ≤ T) : StronglyMeasurable[𝓕 n] (V n) := by
  simpa only [min_eq_left hn] using (hV Q hQ).stronglyAdapted n

private theorem exists_holding_dominates_increment_on_atom (hP : ∀ ω, 0 < P {ω})
    (hQ : IsEMM 𝓕 P S T Q)
    (hV : ∀ Q', IsEMM 𝓕 P S T Q' → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q')
    {t : ℕ} (ht : t < T) (x : Ω) :
    ∃ θ : Ω → F, StronglyMeasurable[𝓕 t] θ ∧ ∀ ω ∈ @measurableAtom Ω (𝓕 t) x,
      V (t + 1) ω - V t ω ≤ ⟪θ ω, S (t + 1) ω - S t ω⟫_ℝ := by
  let A := @measurableAtom Ω (𝓕 t) x
  have hA : MeasurableSet[𝓕 t] A := @MeasurableSet.measurableAtom_of_countable Ω (𝓕 t) _ x
  have hAm : MeasurableSet A := 𝓕.le t A hA
  let Y := A.indicator (fun ω ↦ V (t + 1) ω - V t ω)
  have hY : StronglyMeasurable[𝓕 (t + 1)] Y :=
    ((stronglyMeasurable_value_le_horizon hQ hV ht).sub
      ((stronglyMeasurable_value_le_horizon hQ hV ht.le).mono (𝓕.mono t.le_succ))).indicator
        (𝓕.mono t.le_succ A hA)
  have hprice (Q' : Measure Ω) (hQ' : IsEMM 𝓕 P S T Q') : (∫ ω, Y ω ∂Q') ≤ 0 := by
    have := hQ'.isProb
    dsimp only [Y]
    rw [integral_indicator hAm, integral_sub Integrable.of_finite Integrable.of_finite]
    apply sub_nonpos.2
    simpa only [min_eq_left (Nat.succ_le_of_lt ht), min_eq_left ht.le] using
      (hV Q' hQ').setIntegral_le t.le_succ hA
  obtain ⟨_, ⟨φ, hφ, hb, rfl⟩, hhedge⟩ :=
    (exists_dynamicSuperhedge_iff_forall_emm_price_le hP hQ Y 0).2 hprice
  obtain ⟨W, hW, hprefix⟩ := hQ.exists_martingale_gains_eq_through_horizon hφ hb
  have := hQ.isProb
  have hpos (ω : Ω) : 0 < Q {ω} := pos_iff_ne_zero.2 fun hz ↦ (hP ω).ne' (hQ.ac' hz)
  have hnext (ω : Ω) : Y ω ≤ W (t + 1) ω := by
    apply (ae_iff_forall_of_singleton_ne_zero fun ω ↦ (hpos ω).ne').1 ?_ ω
    have hle : Y ≤ᵐ[Q] W T := Filter.Eventually.of_forall fun ω ↦ by
      simpa only [hprefix T le_rfl, zero_add] using hhedge ω
    have hcond := condExp_mono (m := 𝓕 (t + 1)) Integrable.of_finite (hW.integrable T) hle
    rw [condExp_of_stronglyMeasurable (𝓕.le (t + 1)) hY Integrable.of_finite] at hcond
    filter_upwards [hcond, hW.condExp_ae_eq (Nat.succ_le_of_lt ht)] with ω h₁ h₂
    exact h₁.trans_eq h₂
  have hcompl : 0 ≤ ∫ ω in Aᶜ, W (t + 1) ω ∂Q := by
    refine integral_nonneg_of_ae ((ae_restrict_iff' hAm.compl).2 (Filter.Eventually.of_forall ?_))
    intro ω hω
    change (0 : ℝ) ≤ W (t + 1) ω
    simpa only [Y, Set.indicator_of_notMem hω] using hnext ω
  have hmean : (∫ ω, W t ω ∂Q) = 0 := by
    simpa [hprefix 0 (Nat.zero_le T)] using
      (hW.setIntegral_eq (Nat.zero_le t) MeasurableSet.univ).symm
  have hAle : (∫ ω in A, W t ω ∂Q) ≤ 0 := by
    linarith [hmean, integral_add_compl hAm (hW.integrable t), hcompl,
      hW.setIntegral_eq t.le_succ hA.compl]
  have hconst : Set.EqOn (W t) (fun _ ↦ W t x) A := fun ω hω ↦
    @mem_of_mem_measurableAtom Ω (𝓕 t) x ω hω _
      ((hW.stronglyAdapted t).measurable (measurableSet_singleton (W t x))) rfl
  have hx : W t x ≤ 0 := by
    have hQpos : 0 < Q A := (hpos x).trans_le (measure_mono (Set.singleton_subset_iff.mpr
      (@mem_measurableAtom_self Ω (𝓕 t) x)))
    have hQreal : 0 < Q.real A := ENNReal.toReal_pos hQpos.ne' (measure_ne_top _ _)
    rw [setIntegral_congr_fun hAm hconst, setIntegral_const, smul_eq_mul] at hAle
    exact nonpos_of_mul_nonpos_right hAle hQreal
  refine ⟨φ (t + 1), hφ t ht, fun ω hω ↦ ?_⟩
  have hstep : W (t + 1) ω = W t ω + ⟪φ (t + 1) ω, S (t + 1) ω - S t ω⟫_ℝ := by
    rw [hprefix (t + 1) ht, hprefix t ht.le]
    exact congrFun (martingaleTransform_succ φ S t) ω
  have h := hnext ω
  dsimp only [Y] at h
  rw [Set.indicator_of_mem hω, hstep, hconst hω] at h
  exact h.trans (add_le_of_nonpos_left hx)

private theorem exists_holding_dominates_increment (hP : ∀ ω, 0 < P {ω})
    (hQ : IsEMM 𝓕 P S T Q)
    (hV : ∀ Q', IsEMM 𝓕 P S T Q' → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q')
    {t : ℕ} (ht : t < T) :
    ∃ θ : Ω → F, StronglyMeasurable[𝓕 t] θ ∧ ∀ ω,
      V (t + 1) ω - V t ω ≤ ⟪θ ω, S (t + 1) ω - S t ω⟫_ℝ := by
  classical
  let _ := Fintype.ofFinite Ω
  let atom := @measurableAtom Ω (𝓕 t)
  let cells := Finset.univ.image atom
  have hcell (A : Set Ω) (hA : A ∈ cells) : ∃ θ : Ω → F, StronglyMeasurable[𝓕 t] θ ∧
      ∀ ω ∈ A, V (t + 1) ω - V t ω ≤ ⟪θ ω, S (t + 1) ω - S t ω⟫_ℝ := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hA
    exact exists_holding_dominates_increment_on_atom hP hQ hV ht x
  choose! θ hθ using hcell
  refine ⟨fun ω ↦ ∑ A ∈ cells, A.indicator (θ A) ω, ?_, fun ω ↦ ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum cells fun A hA ↦ (hθ A hA).1.indicator ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hA
    exact @MeasurableSet.measurableAtom_of_countable Ω (𝓕 t) _ x
  · have hmem : atom ω ∈ cells := Finset.mem_image_of_mem _ (Finset.mem_univ ω)
    have hatom : ω ∈ atom ω := @mem_measurableAtom_self Ω (𝓕 t) ω
    change _ ≤ ⟪∑ A ∈ cells, A.indicator (θ A) ω, _⟫_ℝ
    rw [Finset.sum_eq_single_of_mem (atom ω) hmem, Set.indicator_of_mem hatom]
    · exact (hθ _ hmem).2 ω hatom
    · intro A hA hne
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hA
      have hnot : ω ∉ atom x :=
        fun hw ↦ hne (@measurableAtom_eq_of_mem Ω (𝓕 t) ω x hw).symm
      exact Set.indicator_of_notMem hnot _

/-- Under an equivalent martingale measure on a finite full-support state space, a process
that is a supermartingale under every equivalent martingale measure admits a predictable
trading strategy and an adapted increasing consumption process. The decomposition holds
in every state and at every date up to the horizon. -/
theorem exists_optionalDecomposition (hP : ∀ ω, 0 < P {ω}) (hQ : IsEMM 𝓕 P S T Q)
    (hV : ∀ Q', IsEMM 𝓕 P S T Q' → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q') :
    ∃ (φ : ℕ → Ω → F) (C : ℕ → Ω → ℝ),
      (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      (∀ n ≤ T, StronglyMeasurable[𝓕 n] (C n)) ∧ C 0 = 0 ∧
      (∀ n < T, C n ≤ C (n + 1)) ∧
      ∀ n ≤ T, V n = fun ω ↦ V 0 ω + martingaleTransform φ S n ω - C n ω := by
  classical
  choose! θ hθ using fun t ht ↦ exists_holding_dominates_increment hP hQ hV (t := t) ht
  let φ (n : ℕ) : Ω → F := if n = 0 then 0 else θ (n - 1)
  let C (n : ℕ) (ω : Ω) := V 0 ω + martingaleTransform φ S n ω - V n ω
  have hφ (n : ℕ) (hn : n < T) : StronglyMeasurable[𝓕 n] (φ (n + 1)) :=
    by simpa [φ] using (hθ n hn).1
  let values (p : Fin (T + 1) × Ω) := ‖φ p.1 p.2‖
  obtain ⟨K, hK⟩ := (Set.finite_range values).bddAbove
  have hbound (n : ℕ) (hn : n ≤ T) (ω : Ω) : ‖φ n ω‖ ≤ K :=
    hK (Set.mem_range_self (f := values) (⟨n, Nat.lt_succ_of_le hn⟩, ω))
  refine ⟨φ, C, hφ, ⟨K, hbound⟩,
    fun n hn ↦ ?_, ?_, fun n hn ω ↦ ?_, fun n hn ↦ ?_⟩
  · exact (((stronglyMeasurable_value_le_horizon hQ hV (Nat.zero_le T)).mono
      (𝓕.mono (Nat.zero_le n))).add (stronglyMeasurable_martingaleTransform
      (fun _ hj ↦ hQ.adapted hj) hφ n hn)).sub (stronglyMeasurable_value_le_horizon hQ hV hn)
  · funext ω
    simp [C]
  · have hstep := (hθ n hn).2 ω
    have hposition : φ (n + 1) = θ n := by simp [φ]
    have hsum : martingaleTransform φ S (n + 1) ω = martingaleTransform φ S n ω +
        ⟪θ n ω, S (n + 1) ω - S n ω⟫_ℝ := by
      simpa only [Pi.add_apply, hposition] using
        congrFun (martingaleTransform_succ φ S n) ω
    change C n ω ≤ C (n + 1) ω
    dsimp only [C]
    rw [hsum]
    linarith
  · funext ω
    dsimp only [C]
    ring

end MathFinLib
