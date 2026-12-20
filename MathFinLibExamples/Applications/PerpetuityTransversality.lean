/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Transversality of a geometrically declining perpetuity

The stream pays `(1/2)^n` on each date `n ≥ 1`, with a unit discount account. A price of
`(1/2)^t + b` after date `t` satisfies the one-step recursion for any constant `b ≥ 0`. The
fundamental value of the payments is `(1/2)^t`, and the residual is the constant martingale `b`.
Transversality selects the fundamental value.

The example also uses different probability laws. The state labels are nonnegative
integers with a Poisson law of rate one for the pricing calculation and of rate two for
the subjective calculation. The label is part of the initial information, both laws charge
every label, and their likelihood ratio is unbounded. Each proposed value process is
deterministic and bounded across dates. The uniform-integrability transfer theorem evaluates
the perpetuity under the subjective law in the same units. The pricing law is an equivalent
martingale measure for discounted gains at every finite horizon. The laws and payments are
illustrative specifications.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §1.4.4, on pricing by conditioning future cashflows.
* [O. Blanchard and M. Watson, *Bubbles, Rational Expectations and Financial
  Markets*][BlanchardWatson1982], §I, equations (2)–(3), for the fundamental-value decomposition.
-/

@[expose] public section

namespace MathFinLib.Examples.PerpetuityTransversality

open MathFinLib MathFinLib.DCF MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- The pricing law is Poisson with mean one. -/
noncomputable def Q : Measure ℕ := poissonMeasure 1

/-- The subjective law is Poisson with mean two. -/
noncomputable def P : Measure ℕ := poissonMeasure 2

instance : IsProbabilityMeasure Q := by unfold Q; infer_instance
instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- The state label is observed at issue and remains known thereafter. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace ℕ) :=
  Filtration.const ℕ (inferInstance : MeasurableSpace ℕ) le_rfl

/-- The cashflows strictly after issue decline by one half per period. -/
noncomputable def payout (n : ℕ) (_ : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / 2) ^ n

/-- The proposed post-payment value with a constant residual. -/
noncomputable def firm (b : ℝ) (n : ℕ) (_ : ℕ) : ℝ := (1 / 2) ^ n + b

private theorem poisson_ac (r : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    poissonMeasure r ≪ poissonMeasure s := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  have he : A = ∅ := eq_empty_of_forall_notMem fun n hn ↦ by
    have hz : poissonMeasure s {n} = 0 := measure_mono_null (singleton_subset_iff.mpr hn) hA
    have hpos := poissonMeasure_real_singleton_pos n hs
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl _) hpos
  rw [he, measure_empty]

private theorem ac : P ≪ Q := poisson_ac 2 one_pos

private theorem atom_ratio (n : ℕ) : P.real {n} = (Real.exp (-1) * 2 ^ n) * Q.real {n} := by
  have hExp : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  simp only [P, Q, poissonMeasure_real_singleton, NNReal.coe_ofNat, NNReal.coe_one, one_pow,
    mul_one, hExp]
  ring

/-- The Poisson laws are absolutely continuous in the direction needed for transfer,
and no finite upper bound on the subjective likelihood ratio is possible. -/
theorem unbounded_relative_likelihood :
    P ≪ Q ∧ ∀ M : ℝ, ∃ n : ℕ, M * Q.real {n} < P.real {n} := by
  refine ⟨ac, fun M ↦ ?_⟩
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := ((tendsto_atTop.1 hpow) (M / Real.exp (-1) + 1)).exists
  refine ⟨n, ?_⟩
  have hlt : M / Real.exp (-1) < (2 : ℝ) ^ n := (lt_add_one _).trans_le hn
  rw [atom_ratio, mul_comm (Real.exp (-1))]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (Real.exp_pos _)).1 hlt)
    (poissonMeasure_real_singleton_pos n one_pos)

private theorem geometric_inputs (μ : Measure ℕ) [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 ≤ b) :
    NonnegativeDeflatedValuation μ information payout (firm b) where
  cashflow_integrable _ := integrable_const _
  cashflow_nonneg _ := ae_of_all _ fun _ ↦ by unfold payout; split_ifs <;> positivity
  value_integrable _ := integrable_const _
  value_nonneg _ := ae_of_all _ fun _ ↦ by unfold firm; positivity
  value_adapted _ := stronglyMeasurable_const
  step n := by
    rw [show payout (n + 1) + firm b (n + 1) =
      (fun _ ↦ (1 / 2 : ℝ) ^ n + b) from by
        funext ω
        simp [payout, firm, Pi.add_apply, pow_succ]
        ring,
      condExp_const (information.le n)]
    rfl

/-- The pricing law is equivalent to the physical law and prices the discounted
gains of every member of the family on any finite horizon. -/
theorem discountedGains_priced (b : ℝ) (hb : 0 ≤ b) (T : ℕ) :
    IsEMM information P (discountedGains (fun _ ↦ 0) payout (firm b)) T Q := by
  have hEquiv : IsEquivProbMeasure P Q :=
    ⟨inferInstance, poisson_ac 1 (by norm_num), ac⟩
  refine (isEMM_discountedGains_iff (CF := payout) (V := firm b) (r := fun _ ↦ 0)
    hEquiv (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _)
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ measurable_const)).2 fun n _ ↦ ?_
  simpa only [add_zero, one_smul] using (geometric_inputs Q hb).step n

private theorem geometric_tv :
    RiskNeutralTransversality Q information 1 (firm 0) := by
  intro t
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (t + n)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat t).2 hp
  refine ae_of_all _ fun _ ↦ ?_
  simpa only [firm, Pi.one_apply, div_one, add_zero, condExp_const (information.le t)] using ht

private theorem geometric_ui : UnifIntegrable (firm 0) 1 P := by
  have hu : UnifIntegrable (fun _ : ℕ ↦ fun _ : ℕ ↦ (1 : ℝ)) 1 P :=
    unifIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const 1)
  refine hu.ae_mono (fun _ ↦ (integrable_const _).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun _ ↦ ?_)
  apply eNorm_le_iff_norm_le.mpr
  change ‖(1 / 2 : ℝ) ^ n + 0‖ ≤ ‖(1 : ℝ)‖
  rw [add_zero, Real.norm_of_nonneg (by positivity), norm_one]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The value of all future payments under the subjective law is the geometric
post-payment value even though the density ratio relative to the pricing law is unbounded. -/
theorem subjective_perpetuity (t : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ s ∈ Finset.Ioc t (t + n),
      P[payout s | information t] ω) atTop (𝓝 (firm 0 t ω)) := by
  have hp := geometric_inputs P (b := 0) le_rfl
  have hq := geometric_inputs Q (b := 0) le_rfl
  have hh := infinite_deflated_valuation_of_unifIntegrable
    (F := information) (B := 1) (K := 1) (C := payout) (V := firm 0)
    ac (fun n ↦ ae_of_all _ fun ω ↦
      ⟨by simp, by simp, by simpa using (show 0 ≤ firm 0 n ω by unfold firm; positivity)⟩)
    (fun n ↦ by simpa using hq.value_integrable n) (fun n ↦ by simpa using hp.value_integrable n)
    (by simpa using hp.value_adapted) (fun n ↦ by simpa using hp.cashflow_integrable n)
    (fun n ↦ by
      filter_upwards [hp.cashflow_nonneg n] with ω hω
      change 0 ≤ payout (n + 1) ω at hω
      simpa only [Pi.one_apply, div_one] using hω)
    (fun n ↦ by simpa using hp.step n)
    geometric_tv (by simpa using geometric_ui) t
  simpa only [Pi.one_apply, div_one] using hh

/-- Any nonnegative constant residual is an admitted martingale, and the fundamental part
is the value selected by transversality. -/
theorem constantResidual (b : ℝ) (hb : 0 ≤ b) :
    Martingale (firm b - fundamentalDeflatedValue Q information payout) information Q ∧
      ∀ t, (firm b t - fundamentalDeflatedValue Q information payout t) =ᵐ[Q] fun _ ↦ b := by
  refine ⟨(geometric_inputs Q hb).residual_martingale.1, fun t ↦ ?_⟩
  have h := ((geometric_inputs Q (b := 0) le_rfl).transversal_iff.1 geometric_tv) t
  filter_upwards [h] with ω hω
  simp only [Pi.sub_apply, ← hω, firm, add_zero]
  ring

/-- The perpetual continuation has a constant nonzero limit whenever the residual
is positive. With zero residual the limit is zero at every valuation date. -/
theorem expectedContinuation_limit (b : ℝ) (hb : 0 ≤ b) (t : ℕ) :
    ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Q[firm b (t + n) | information t] ω) atTop (𝓝 b) := by
  filter_upwards [(geometric_inputs Q hb).tendsto_continuation t, (constantResidual b hb).2 t]
    with ω hlim hω
  change firm b t ω - fundamentalDeflatedValue Q information payout t ω = b at hω
  rwa [hω] at hlim

/-- Among the nonnegative deflated values pricing this stream, the transversal one is
unique and has initial value one. -/
theorem transversalInitialValue {V : ℕ → ℕ → ℝ}
    (hV : NonnegativeDeflatedValuation Q information payout V)
    (hTV : RiskNeutralTransversality Q information 1 V) :
    V 0 =ᵐ[Q] fun _ ↦ 1 := by
  have h := hV.transversal_unique (geometric_inputs Q (b := 0) le_rfl) hTV geometric_tv 0
  filter_upwards [h] with ω hω
  simpa only [firm, pow_zero, add_zero] using hω

end MathFinLib.Examples.PerpetuityTransversality
