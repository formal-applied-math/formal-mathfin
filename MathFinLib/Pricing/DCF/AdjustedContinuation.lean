/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.MilesEzzellResidual
public import MathFinLib.Pricing.DCF.GordonGrowth
public import MathFinLib.Pricing.DCF.FundamentalValue

/-!
# The discounted continuation of a value that solves the pricing recursion

Let cash flows and values be nonnegative and integrable, values adapted, and let the value solve
the one-period recursion at deterministic positive gross rates `1 + ρ i`. Deflating by the account
of these rates gives a `NonnegativeDeflatedValuation`. Its residual, put back into units of the
valuation date, is the limit of the discounted conditional expected values. It is nonnegative,
grows in conditional expectation at the rate `ρ`, and is what remains of the value after the
discounted cash flows.

With deterministic conditional cash-flow growth and a convergent multiplier, the value is that
multiple of the current cash flow plus the continuation. This gives the residual in the
Miles–Ezzell identity its meaning: it is the continuation of the levered value at the adjusted
rate. The continuation is not assumed to vanish, and nothing here makes it vanish.

## Main definitions

* `continuationValue`

## Main results

* `nonnegativeDeflatedValuation_of_discountDenom`: the deflated account.
* `tendsto_continuationValue`: the continuation is the limit of discounted expected values.
* `continuationValue_nonneg`, `integrable_continuationValue`, `continuationValue_step`.
* `tendsto_sum_discounted_cashFlow`: value minus continuation is the sum of discounted payments.
* `value_eq_ratio_add_continuationValue`: the decomposition under deterministic growth.
* `milesEzzell_residual_continuationValue`: the weighted average cost of capital with the
  correction evaluated on the continuation.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorems 2.3 and 2.13.

## Tags

discounted cash flow, transversality, market-value financing, martingale residual, MSC 91G50,
MSC 60G44, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Filtration ℕ m} {CF W : ℕ → Ω → ℝ} {ρ g B : ℕ → ℝ}

omit [IsProbabilityMeasure M] in
/-- A nonnegative solution of the recursion at positive deterministic gross rates, deflated by
the account of those rates, is an admitted deflated valuation. -/
theorem nonnegativeDeflatedValuation_of_discountDenom
    (hρ : ∀ i, 0 < 1 + ρ i)
    (hC : ∀ i, Integrable (CF (i + 1)) M) (hC0 : ∀ i, 0 ≤ᵐ[M] CF (i + 1))
    (hW : ∀ i, Integrable (W i) M) (hW0 : ∀ i, 0 ≤ᵐ[M] W i) (hWm : StronglyAdapted F W)
    (hstep : ∀ i, (1 + ρ i) • W i =ᵐ[M] M[CF (i + 1) + W (i + 1) | F i]) :
    NonnegativeDeflatedValuation M F (fun i ↦ (discountDenom ρ 0 i)⁻¹ • CF i)
      (fun i ↦ (discountDenom ρ 0 i)⁻¹ • W i) := by
  have hd (i : ℕ) : 0 < (discountDenom ρ 0 i)⁻¹ :=
    inv_pos.2 (discountDenom_pos fun j _ ↦ hρ j)
  refine ⟨fun i ↦ (hC i).smul _, fun i ↦ ?_, fun i ↦ (hW i).smul _, fun i ↦ ?_,
    fun i ↦ (hWm i).const_smul _, fun i ↦ ?_⟩
  · filter_upwards [hC0 i] with ω hω using mul_nonneg (hd _).le hω
  · filter_upwards [hW0 i] with ω hω using mul_nonneg (hd _).le hω
  · rw [← smul_add]
    filter_upwards [condExp_smul (μ := M) (discountDenom ρ 0 (i + 1))⁻¹
      (CF (i + 1) + W (i + 1)) (F i), hstep i] with ω hs hp
    rw [hs, Pi.smul_apply, Pi.smul_apply, ← hp, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, discountDenom_succ ρ (Nat.zero_le i), mul_inv, mul_assoc,
      inv_mul_cancel_left₀ (hρ i).ne']

/-- The residual of the deflated value over the fundamental value of the deflated cash flows,
in units of date `t`. -/
noncomputable def continuationValue (M : Measure Ω) (F : Filtration ℕ m) (CF W : ℕ → Ω → ℝ)
    (ρ : ℕ → ℝ) (t : ℕ) : Ω → ℝ :=
  discountDenom ρ 0 t • ((discountDenom ρ 0 t)⁻¹ • W t -
    fundamentalDeflatedValue M F (fun i ↦ (discountDenom ρ 0 i)⁻¹ • CF i) t)

section

variable (h : NonnegativeDeflatedValuation M F (fun i ↦ (discountDenom ρ 0 i)⁻¹ • CF i)
  (fun i ↦ (discountDenom ρ 0 i)⁻¹ • W i)) (hρ : ∀ i, 0 < 1 + ρ i)

include h hρ

/-- The continuation is the limit of the expected values discounted from the valuation date. -/
theorem tendsto_continuationValue (t : ℕ) :
    ∀ᵐ ω ∂M, Tendsto (fun n ↦ (M[W (t + n) | F t]) ω / discountDenom ρ t (t + n)) atTop
      (𝓝 (continuationValue M F CF W ρ t ω)) := by
  have hd (i s : ℕ) : discountDenom ρ i s ≠ 0 := (discountDenom_pos fun j _ ↦ hρ j).ne'
  filter_upwards [h.tendsto_continuation t, ae_all_iff.2 fun n ↦
    condExp_smul (μ := M) (discountDenom ρ 0 (t + n))⁻¹ (W (t + n)) (F t)] with ω hl hs
  refine (hl.const_mul (discountDenom ρ 0 t)).congr fun n ↦ ?_
  rw [hs n, Pi.smul_apply, smul_eq_mul,
    ← discountDenom_mul_consecutive ρ (Nat.zero_le t) (Nat.le_add_right t n), mul_inv,
    mul_assoc, mul_inv_cancel_left₀ (hd _ _), inv_mul_eq_div]

theorem continuationValue_nonneg (t : ℕ) : 0 ≤ᵐ[M] continuationValue M F CF W ρ t := by
  filter_upwards [h.residual_martingale.2 t] with ω hω
  exact mul_nonneg (discountDenom_pos fun j _ ↦ hρ j).le hω

omit hρ in
theorem integrable_continuationValue (t : ℕ) :
    Integrable (continuationValue M F CF W ρ t) M :=
  ((h.value_integrable t).sub (h.fundamental.value_integrable t)).smul _

omit hρ in
/-- The continuation grows in conditional expectation at the rate of the recursion. -/
theorem continuationValue_step (t : ℕ) :
    (1 + ρ t) • continuationValue M F CF W ρ t =ᵐ[M]
      M[continuationValue M F CF W ρ (t + 1) | F t] := by
  set R : ℕ → Ω → ℝ := (fun i ↦ (discountDenom ρ 0 i)⁻¹ • W i) -
    fundamentalDeflatedValue M F (fun i ↦ (discountDenom ρ 0 i)⁻¹ • CF i)
  have hH (i : ℕ) : continuationValue M F CF W ρ i = discountDenom ρ 0 i • R i := rfl
  have hm : M[R (t + 1) | F t] =ᵐ[M] R t :=
    h.residual_martingale.1.condExp_ae_eq (Nat.le_succ t)
  filter_upwards [hm, condExp_smul (μ := M) (discountDenom ρ 0 (t + 1)) (R (t + 1)) (F t)]
    with ω hR hs
  rw [hH, hH, hs, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hR,
    discountDenom_succ ρ (Nat.zero_le t), smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The discounted expected payments after `t` add up to the value less the continuation. -/
theorem tendsto_sum_discounted_cashFlow (t : ℕ) :
    ∀ᵐ ω ∂M, Tendsto (fun n ↦ ∑ s ∈ Finset.Ioc t (t + n),
      (M[CF s | F t]) ω / discountDenom ρ t s) atTop
        (𝓝 (W t ω - continuationValue M F CF W ρ t ω)) := by
  have hd (i s : ℕ) : discountDenom ρ i s ≠ 0 := (discountDenom_pos fun j _ ↦ hρ j).ne'
  filter_upwards [h.tendsto_partialDeflatedValue t, ae_all_iff.2 fun s ↦
    condExp_smul (μ := M) (discountDenom ρ 0 s)⁻¹ (CF s) (F t)] with ω hl hs
  have he : W t ω - continuationValue M F CF W ρ t ω = discountDenom ρ 0 t *
      fundamentalDeflatedValue M F (fun i ↦ (discountDenom ρ 0 i)⁻¹ • CF i) t ω := by
    simp only [continuationValue, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sub, mul_inv_cancel_left₀ (hd _ _), sub_sub_cancel]
  rw [he]
  refine (hl.const_mul (discountDenom ρ 0 t)).congr fun n ↦ ?_
  rw [partialDeflatedValue, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs' ↦ ?_
  rw [hs s, Pi.smul_apply, smul_eq_mul,
    ← discountDenom_mul_consecutive ρ (Nat.zero_le t) (Finset.mem_Ioc.1 hs').1.le, mul_inv,
    mul_assoc, mul_inv_cancel_left₀ (hd _ _), inv_mul_eq_div]

/-- Under deterministic conditional growth and a convergent multiplier, the value is that
multiple of the current cash flow plus the continuation. -/
theorem value_eq_ratio_add_continuationValue {t : ℕ}
    (hC : ∀ i, Integrable (CF i) M) (hCm : Measurable[F t] (CF t))
    (hg : ∀ i, M[CF (i + 1) | F i] =ᵐ[M] (1 + g i) • CF i)
    (hL : Tendsto (fun n ↦ cashFlowValueMultiplier g ρ t (t + n)) atTop (𝓝 (B t))) :
    W t =ᵐ[M] B t • CF t + continuationValue M F CF W ρ t := by
  filter_upwards [tendsto_sum_discounted_cashFlow h hρ t,
    cashFlow_partialSums_limit hC hCm hg hL] with ω h1 h2
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← tendsto_nhds_unique h1 h2, sub_add_cancel]

omit [IsProbabilityMeasure M] in
/-- The pricing recursion recovered from the deflated account. -/
theorem pricing_step_of_deflated (t : ℕ) :
    (1 + ρ t) • W t =ᵐ[M] M[CF (t + 1) + W (t + 1) | F t] := by
  have hd (i : ℕ) : discountDenom ρ 0 i ≠ 0 := (discountDenom_pos fun j _ ↦ hρ j).ne'
  have hs := h.step t
  rw [← smul_add] at hs
  filter_upwards [hs, condExp_smul (μ := M) (discountDenom ρ 0 (t + 1))⁻¹
    (CF (t + 1) + W (t + 1)) (F t)] with ω hω hc
  rw [hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    discountDenom_succ ρ (Nat.zero_le t), mul_inv, mul_assoc] at hω
  have h' := mul_left_cancel₀ (inv_ne_zero (hd t)) hω
  rw [Pi.smul_apply, smul_eq_mul, h', mul_inv_cancel_left₀ (hρ t).ne']

end

/-- **Miles–Ezzell with the continuation of the levered value.** Under the pricing law the
nonnegative levered value solves the recursion at the adjusted rates `r i - τ₀ * r i * l i`, and
the nonnegative unlevered cash flows grow deterministically with a convergent multiplier at
`t + 1`. The weighted average cost of capital at `t` is the Miles–Ezzell rate plus a correction,
evaluated on the continuation values at `t + 1` and `t`. The change of measure for the next cash
flow is a hypothesis, and no transversality of the levered value is assumed. -/
theorem milesEzzell_residual_continuationValue
    {P Q : Measure Ω} [IsProbabilityMeasure Q] {τ : ℝ → ℝ} {Bu Xu Vl : ℕ → Ω → ℝ}
    {r l gQ B : ℕ → ℝ} {k τ₀ : ℝ} {t : ℕ}
    (hequiv : IsEquivProbMeasure P Q)
    (h : NonnegativeDeflatedValuation Q F
      (fun i ↦ (discountDenom (fun j ↦ r j - τ₀ * r j * l j) 0 i)⁻¹ •
        firmCashFlowAfterTax τ Bu Xu i)
      (fun i ↦ (discountDenom (fun j ↦ r j - τ₀ * r j * l j) 0 i)⁻¹ • Vl i))
    (hρ : ∀ i, 0 < 1 + (r i - τ₀ * r i * l i))
    (hk : 1 + k ≠ 0) (hr : 1 + r t ≠ 0)
    (hVne : ∀ᵐ ω ∂P, Vl t ω ≠ 0)
    (hCP : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1)) P)
    (hCQ : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu i) Q)
    (hVP : Integrable (Vl (t + 1)) P)
    (hCm : Measurable[F (t + 1)] (firmCashFlowAfterTax τ Bu Xu (t + 1)))
    (hg : ∀ i, Q[firmCashFlowAfterTax τ Bu Xu (i + 1) | F i] =ᵐ[Q]
      (1 + gQ i) • firmCashFlowAfterTax τ Bu Xu i)
    (hL : Tendsto (fun n ↦ cashFlowValueMultiplier gQ (fun j ↦ r j - τ₀ * r j * l j)
      (t + 1) (t + 1 + n)) atTop (𝓝 (B (t + 1))))
    (hc : Q[firmCashFlowAfterTax τ Bu Xu (t + 1) | F t] =ᵐ[Q]
      ((1 + r t) / (1 + k)) • P[firmCashFlowAfterTax τ Bu Xu (t + 1) | F t]) :
    let H := continuationValue Q F (firmCashFlowAfterTax τ Bu Xu) Vl
      (fun j ↦ r j - τ₀ * r j * l j)
    waccCostOfCapital P F τ Bu Xu Vl t =ᵐ[P] fun ω ↦
      (1 + k) * (1 + (r t - τ₀ * r t * l t)) / (1 + r t) - 1 +
        ((P[H (t + 1) | F t]) ω -
          (1 + k) / (1 + r t) * ((1 + (r t - τ₀ * r t * l t)) * H t ω)) / Vl t ω := by
  intro H
  have hdec : Vl (t + 1) =ᵐ[Q] B (t + 1) • firmCashFlowAfterTax τ Bu Xu (t + 1) + H (t + 1) :=
    value_eq_ratio_add_continuationValue h hρ hCQ hCm hg hL
  have hHP : Integrable (H (t + 1)) P := by
    refine (hVP.sub (hCP.const_mul (B (t + 1)))).congr (hequiv.ac'.ae_le ?_)
    filter_upwards [hdec] with ω hω
    rw [Pi.sub_apply, hω, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  filter_upwards [milesEzzell_residual_identity hequiv hk hr hVne hCP (hCQ (t + 1)) hHP
      (integrable_continuationValue h (t + 1)) hdec hc (pricing_step_of_deflated h hρ t),
    hequiv.ac'.ae_le (continuationValue_step h t)] with ω hw hH
  rw [hw, ← hH]
  rfl

end MathFinLib.DCF
