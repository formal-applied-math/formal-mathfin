/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.Transversality
public import Mathlib.Probability.Martingale.Basic

/-!
# Fundamental discounted cashflow value and the residual martingale

For nonnegative integrable discounted payouts and a nonnegative integrable adapted solution
of the discounted pricing recursion, the finite sums of conditionally valued payouts
increase to the fundamental value. The finite-cutoff formula bounds these sums by the
given value, so the fundamental value is integrable at each date and satisfies the same
recursion. Subtraction shows that the residual value is a nonnegative martingale.

At each valuation date the residual is the almost sure limit of the conditional expected
discounted continuation values. Transversality sets this residual to zero and gives
uniqueness for the given law, filtration and cashflows.

The residual need not vanish: in `ExitLaw` it is strictly positive on the surviving paths under
the subjective law, while it is zero under the risk-neutral law for the same cash flows and values.
`AdjustedContinuation` reads it in units of the valuation date.

## Main definitions

* `partialDeflatedValue`, `fundamentalDeflatedValue`: the finite and infinite discounted
  sums of future conditionally valued payments.
* `NonnegativeDeflatedValuation`: the hypotheses on the payouts and admitted value process.

## Main results

* `NonnegativeDeflatedValuation.supermartingale`: the deflated value is a supermartingale.
* `NonnegativeDeflatedValuation.tendsto_partialDeflatedValue`: chronological convergence.
* `NonnegativeDeflatedValuation.fundamental`: the fundamental value prices the payouts.
* `NonnegativeDeflatedValuation.residual_martingale`: the difference is a nonnegative martingale.
* `NonnegativeDeflatedValuation.transversal_iff`: equality with the fundamental value
  is equivalent to transversality.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §1.4.4.
* [O. J. Blanchard and M. W. Watson, *Bubbles, Rational Expectations and Financial
  Markets*][BlanchardWatson1982], §I, equations (2)–(3) for the constant-rate decomposition.
  Here all values and payments are already in deflated units.
* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], Theorem 2.4.8,
  for the finite-date cashflow recursion.

## Tags

fundamental value, discounted dividends, martingale residual, transversality,
MSC 91G50, MSC 60G44, JEL G32
-/

@[expose] public section

namespace MathFinLib.DCF

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {Q : Measure Ω} {F : Filtration ℕ mΩ} {C V : ℕ → Ω → ℝ}

/-- Deflated payments after date `t` through cutoff `t + n`, conditionally valued at `t`. -/
noncomputable def partialDeflatedValue (Q : Measure Ω) (F : Filtration ℕ mΩ)
    (C : ℕ → Ω → ℝ) (t n : ℕ) : Ω → ℝ :=
  ∑ s ∈ Finset.Ioc t (t + n), Q[C s | F t]

/-- The fundamental value, in deflated units, is the supremum of the future-payment sums.
`NonnegativeDeflatedValuation` gives an almost sure upper bound on these sums. -/
noncomputable def fundamentalDeflatedValue (Q : Measure Ω) (F : Filtration ℕ mΩ)
    (C : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  fun ω ↦ ⨆ n : ℕ, partialDeflatedValue Q F C t n ω

/-- Admitted nonnegative deflated cashflows and prices. The pricing recursion and the
hypotheses concern the deflated amounts under the valuation law. -/
structure NonnegativeDeflatedValuation (Q : Measure Ω) (F : Filtration ℕ mΩ)
    (C V : ℕ → Ω → ℝ) : Prop where
  /-- Future deflated payouts are integrable. -/
  cashflow_integrable : ∀ i, Integrable (C (i + 1)) Q
  /-- Future deflated payouts are nonnegative. -/
  cashflow_nonneg : ∀ i, 0 ≤ᵐ[Q] C (i + 1)
  /-- Deflated firm values are integrable. -/
  value_integrable : ∀ i, Integrable (V i) Q
  /-- Deflated firm values are nonnegative. -/
  value_nonneg : ∀ i, 0 ≤ᵐ[Q] V i
  /-- Deflated firm values are known at the respective date. -/
  value_adapted : StronglyAdapted F V
  /-- The value conditions the next deflated payout and the next deflated firm value. -/
  step : ∀ i, V i =ᵐ[Q] Q[C (i + 1) + V (i + 1) | F i]

namespace NonnegativeDeflatedValuation

variable [IsProbabilityMeasure Q] (h : NonnegativeDeflatedValuation Q F C V)

include h in
/-- With nonnegative payments, the deflated value is a supermartingale. -/
theorem supermartingale : Supermartingale V F Q := by
  refine supermartingale_nat h.value_adapted h.value_integrable fun n ↦ ?_
  filter_upwards [h.step n, condExp_add (h.cashflow_integrable n) (h.value_integrable (n + 1))
    (F n), condExp_nonneg (m := F n) (h.cashflow_nonneg n)] with ω hs ha hn
  rw [hs, ha]
  exact le_add_of_nonneg_left hn

include h in
private theorem value_eq_partial_add (t n : ℕ) :
    V t =ᵐ[Q] partialDeflatedValue Q F C t n + Q[V (t + n) | F t] := by
  have hh := valuationWithContinuation (P := Q) (F := F) (CF := C) (V := V)
    (T := t + n) (t := t) (u := t + n) (k := fun _ ↦ 0)
    (fun i _ ↦ h.cashflow_integrable i) (fun i _ ↦ h.value_integrable i)
    (h.value_adapted t).measurable (by simp)
    (fun i _ ↦ by simpa using h.step i) (Nat.le_add_right t n) le_rfl
  filter_upwards [hh] with ω hω
  simpa [partialDeflatedValue, discountDenom, Pi.add_apply, Finset.sum_apply] using hω

private theorem partial_integrable (Q : Measure Ω) (F : Filtration ℕ mΩ)
    (C : ℕ → Ω → ℝ) (t n : ℕ) : Integrable (partialDeflatedValue Q F C t n) Q :=
  integrable_finsetSum' _ fun _ _ ↦ integrable_condExp

private theorem partial_measurable (Q : Measure Ω) (F : Filtration ℕ mΩ)
    (C : ℕ → Ω → ℝ) (t n : ℕ) : StronglyMeasurable[F t] (partialDeflatedValue Q F C t n) :=
  Finset.stronglyMeasurable_sum _ fun _ _ ↦ stronglyMeasurable_condExp

include h

omit [IsProbabilityMeasure Q] in
private theorem monotone_partial (t : ℕ) :
    ∀ᵐ ω ∂Q, Monotone (fun n ↦ partialDeflatedValue Q F C t n ω) := by
  have hn : ∀ᵐ ω ∂Q, ∀ i : ℕ, 0 ≤ Q[C (i + 1) | F t] ω :=
    ae_all_iff.2 fun i ↦ condExp_nonneg (h.cashflow_nonneg i)
  filter_upwards [hn] with ω hnω
  apply monotone_nat_of_le_succ
  intro n
  simp only [partialDeflatedValue, Finset.sum_apply, ← Nat.add_assoc,
    Finset.sum_Ioc_succ_top (Nat.le_add_right t n)]
  exact le_add_of_nonneg_right (hnω (t + n))

private theorem partial_le (t n : ℕ) :
    partialDeflatedValue Q F C t n ≤ᵐ[Q] V t := by
  filter_upwards [h.value_eq_partial_add t n, condExp_nonneg (m := F t) (h.value_nonneg (t + n))]
    with ω hω hn
  rw [hω]
  exact le_add_of_nonneg_right hn

/-- The chronological sums of expected deflated future cashflows converge at each
valuation date to the fundamental value. -/
theorem tendsto_partialDeflatedValue (t : ℕ) :
    ∀ᵐ ω ∂Q, Tendsto (fun n ↦ partialDeflatedValue Q F C t n ω) atTop
      (𝓝 (fundamentalDeflatedValue Q F C t ω)) := by
  filter_upwards [h.monotone_partial t, ae_all_iff.2 (h.partial_le t)] with ω hm hb
  exact tendsto_atTop_ciSup hm ⟨V t ω, by rintro _ ⟨n, rfl⟩; exact hb n⟩

private theorem fundamental_bounds (t : ℕ) :
    ∀ᵐ ω ∂Q, 0 ≤ fundamentalDeflatedValue Q F C t ω ∧
      fundamentalDeflatedValue Q F C t ω ≤ V t ω := by
  filter_upwards [h.tendsto_partialDeflatedValue t, h.monotone_partial t,
    ae_all_iff.2 (h.partial_le t)] with ω hl hm hb
  have hz : partialDeflatedValue Q F C t 0 ω = 0 := by simp [partialDeflatedValue]
  exact ⟨ge_of_tendsto' hl (fun n ↦ by simpa only [hz] using hm (Nat.zero_le n)),
    le_of_tendsto' hl hb⟩

omit h in
private theorem fundamental_adapted (Q : Measure Ω) (F : Filtration ℕ mΩ) (C : ℕ → Ω → ℝ) :
    StronglyAdapted F (fundamentalDeflatedValue Q F C) := fun t ↦
  (Measurable.iSup fun n ↦ (partial_measurable Q F C t n).measurable).stronglyMeasurable

private theorem fundamental_integrable (t : ℕ) :
    Integrable (fundamentalDeflatedValue Q F C t) Q :=
  (h.value_integrable t).mono'
    ((fundamental_adapted Q F C t).mono (F.le t)).aestronglyMeasurable
    ((h.fundamental_bounds t).mono fun _ ⟨hn, hle⟩ ↦ (Real.norm_of_nonneg hn).trans_le hle)

omit h in
private theorem partial_condExp_succ (t n : ℕ) :
    Q[partialDeflatedValue Q F C (t + 1) n | F t] =ᵐ[Q]
      partialDeflatedValue Q F C t (n + 1) - Q[C (t + 1) | F t] := by
  have hsplit : partialDeflatedValue Q F C t (n + 1) =
      Q[C (t + 1) | F t] + ∑ s ∈ Finset.Ioc (t + 1) (t + 1 + n), Q[C s | F t] := by
    unfold partialDeflatedValue
    rw [show t + (n + 1) = t + 1 + n by omega,
      ← Finset.sum_Ioc_consecutive (fun s ↦ Q[C s | F t]) (Nat.le_succ t)
        (Nat.le_add_right (t + 1) n), Nat.Ioc_succ_singleton, Finset.sum_singleton]
  have htower : ∀ᵐ ω ∂Q, ∀ s : ℕ, Q[Q[C s | F (t + 1)] | F t] ω = Q[C s | F t] ω :=
    ae_all_iff.2 fun s ↦
      condExp_condExp_of_le (F.mono (Nat.le_succ t)) (F.le (t + 1)) (f := C s)
  rw [hsplit]
  unfold partialDeflatedValue
  filter_upwards [condExp_finsetSum (s := Finset.Ioc (t + 1) (t + 1 + n))
    (f := fun s ↦ Q[C s | F (t + 1)]) (fun _ _ ↦ integrable_condExp) (F t), htower]
    with ω hsum hω
  rw [hsum]
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun s _ ↦ hω s

private theorem partial_abs_le (t n : ℕ) :
    ∀ᵐ ω ∂Q, ‖partialDeflatedValue Q F C t n ω‖ ≤ V t ω := by
  filter_upwards [h.monotone_partial t, h.partial_le t n] with ω hm hb
  have hn := hm (Nat.zero_le n)
  change partialDeflatedValue Q F C t 0 ω ≤ partialDeflatedValue Q F C t n ω at hn
  have hz : partialDeflatedValue Q F C t 0 ω = 0 := by simp [partialDeflatedValue]
  rw [hz] at hn
  rw [Real.norm_of_nonneg hn]
  exact hb

private theorem fundamental_condExp_succ (t : ℕ) :
    Q[fundamentalDeflatedValue Q F C (t + 1) | F t] =ᵐ[Q]
      fundamentalDeflatedValue Q F C t - Q[C (t + 1) | F t] := by
  let E := Q[C (t + 1) | F t]
  have hEm : StronglyMeasurable[F t] E := stronglyMeasurable_condExp
  have hEi : Integrable E Q := integrable_condExp
  have hVn (n : ℕ) : ∀ᵐ ω ∂Q,
      ‖(partialDeflatedValue Q F C t (n + 1) - E) ω‖ ≤ V t ω + ‖E ω‖ := by
    filter_upwards [h.partial_abs_le t (n + 1)] with ω hω
    exact (norm_sub_le _ _).trans (add_le_add hω le_rfl)
  have hmass := tendsto_condExp_unique (m := F t) (μ := Q)
    (partialDeflatedValue Q F C (t + 1)) (fun n ↦ partialDeflatedValue Q F C t (n + 1) - E)
    (fundamentalDeflatedValue Q F C (t + 1)) (fundamentalDeflatedValue Q F C t - E)
    (partial_integrable Q F C (t + 1)) (fun n ↦ (partial_integrable Q F C t (n + 1)).sub hEi)
    (h.tendsto_partialDeflatedValue (t + 1))
    ((h.tendsto_partialDeflatedValue t).mono fun ω hω ↦
      ((tendsto_add_atTop_iff_nat 1).2 hω).sub tendsto_const_nhds)
    (V (t + 1)) (h.value_integrable (t + 1)) (fun ω ↦ V t ω + ‖E ω‖)
    ((h.value_integrable t).add hEi.norm) (h.partial_abs_le (t + 1)) hVn
    (fun n ↦ (partial_condExp_succ t n).trans (ae_of_all _ fun ω ↦
      (congrFun (condExp_of_stronglyMeasurable (F.le t)
        ((partial_measurable Q F C t (n + 1)).sub hEm)
        ((partial_integrable Q F C t (n + 1)).sub hEi)) ω).symm))
  rwa [condExp_of_stronglyMeasurable (F.le t) ((fundamental_adapted Q F C t).sub hEm)
    ((h.fundamental_integrable t).sub hEi)] at hmass

/-- The fundamental value is itself an admissible nonnegative deflated price. -/
theorem fundamental : NonnegativeDeflatedValuation Q F C (fundamentalDeflatedValue Q F C) where
  cashflow_integrable := h.cashflow_integrable
  cashflow_nonneg := h.cashflow_nonneg
  value_integrable := h.fundamental_integrable
  value_nonneg t := (h.fundamental_bounds t).mono fun _ hω ↦ hω.1
  value_adapted := fundamental_adapted Q F C
  step t := by
    filter_upwards [h.fundamental_condExp_succ t,
      condExp_add (h.cashflow_integrable t) (h.fundamental_integrable (t + 1)) (F t)] with ω hh ha
    simp only [Pi.sub_apply, Pi.add_apply] at hh ha
    rw [ha]
    linarith

/-- The excess of an admitted value over the fundamental discounted cashflow value
is a nonnegative martingale under the valuation law. -/
theorem residual_martingale :
    Martingale (V - fundamentalDeflatedValue Q F C) F Q ∧
      ∀ t, 0 ≤ᵐ[Q] V t - fundamentalDeflatedValue Q F C t := by
  refine ⟨martingale_nat (h.value_adapted.sub h.fundamental.value_adapted)
    (fun n ↦ (h.value_integrable n).sub (h.fundamental_integrable n)) ?_, ?_⟩
  · intro n
    filter_upwards [condExp_sub (h.value_integrable (n + 1))
      (h.fundamental_integrable (n + 1)) (F n),
      h.step n, h.fundamental.step n, condExp_add (h.cashflow_integrable n)
        (h.value_integrable (n + 1)) (F n), condExp_add (h.cashflow_integrable n)
        (h.fundamental_integrable (n + 1)) (F n)] with ω hd hv hw ha hb
    simp only [Pi.sub_apply, Pi.add_apply] at hd hv hw ha hb ⊢
    rw [hd, hv, hw, ha, hb, add_sub_add_left_eq_sub]
  · intro t
    exact (h.fundamental_bounds t).mono fun ω hω ↦ sub_nonneg.mpr hω.2

/-- At every valuation date the conditional continuation values converge to the
nonnegative difference between the admitted and the fundamental deflated values. -/
theorem tendsto_continuation (t : ℕ) :
    ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Q[V (t + n) | F t] ω) atTop
      (𝓝 (V t ω - fundamentalDeflatedValue Q F C t ω)) := by
  filter_upwards [h.tendsto_partialDeflatedValue t, ae_all_iff.2 (h.value_eq_partial_add t)] with
    ω hlim he
  have hEq (n : ℕ) : (V t ω - partialDeflatedValue Q F C t n ω) = Q[V (t + n) | F t] ω := by
    have hn := he n
    change V t ω = partialDeflatedValue Q F C t n ω + Q[V (t + n) | F t] ω at hn
    linarith
  exact (tendsto_const_nhds.sub hlim).congr hEq

/-- Transversality is equivalent to the vanishing of the residual. -/
theorem transversal_iff :
    RiskNeutralTransversality Q F 1 V ↔ ∀ t, V t =ᵐ[Q] fundamentalDeflatedValue Q F C t := by
  constructor
  · intro ht t
    have h0 : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Q[V (t + n) | F t] ω) atTop (𝓝 0) := by
      simpa only [Pi.one_apply, div_one] using ht t
    filter_upwards [h.tendsto_continuation t, h0] with ω hℓ hω
    exact sub_eq_zero.mp (tendsto_nhds_unique hℓ hω)
  · intro heq t
    filter_upwards [h.tendsto_continuation t, heq t] with ω hω he
    simpa [he] using hω

/-- Two admitted transversal deflated values of the same cashflows under the same
law and filtration agree almost surely at each date. -/
theorem transversal_unique {W : ℕ → Ω → ℝ} (hw : NonnegativeDeflatedValuation Q F C W)
    (hv : RiskNeutralTransversality Q F 1 V) (htw : RiskNeutralTransversality Q F 1 W) :
    ∀ t, V t =ᵐ[Q] W t :=
  fun t ↦ ((h.transversal_iff.1 hv) t).trans (((hw.transversal_iff.1 htw) t).symm)

end NonnegativeDeflatedValuation
end MathFinLib.DCF
