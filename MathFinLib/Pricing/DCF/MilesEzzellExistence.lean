/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.GordonGrowth
public import MathFinLib.Pricing.DCF.AdjustmentFormulas

/-!
# Existence of a transversal Miles–Ezzell value

Construct the value from the given cash flows, rather than
assuming a value process exists. The price-dividend ratio is deterministic.
The constant-rate specialization uses the existing geometric-series
convergence theorem.

For the corporate-tax economic model, nonnegative unlevered after-tax cash
flows are an explicit separate modeling assumption. They are not part of
martingale-like growth, and the general Gordon–Shapiro theorem does not
require them. Strict positivity of cash flows and of the gross growth factor
is sufficient for positive constructed firm values; uniqueness of transversal
prices requires no sign assumption.

## Main results

* `priceDividendRatio_valuation`: a deterministic price-dividend ratio
  with the required recursion and limit constructs a transversal value.
* `priceDividendRatio_recursion_of_limit`: deterministic ratio recursion from convergence.
* `milesEzzell_variable_value_exists`: existence for time-dependent rates.
* `milesEzzell_constant_value_exists`: the constant-rate existence
  theorem under risk-neutral cash-flow growth below the adjusted rate.
* `milesEzzell_constant_value_pos`: positivity under strictly positive unlevered
  cash flows and strictly positive risk-neutral gross growth.
* `milesEzzell_growth_condition_iff`: the constant-rate growth condition
  in terms of the Miles–Ezzell WACC.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorems 2.2, 2.3 and 2.13.

## Tags

discounted cash flow, price-dividend ratio, existence, transversality, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Filtration ℕ m} {CF : ℕ → Ω → ℝ} {g k A : ℕ → ℝ}

/-- Construct transversal prices from the cash flows and deterministic
price-dividend ratios. No pre-existing value process is assumed. The
price-dividend ratio recursion and convergence are purely deterministic. -/
theorem priceDividendRatio_valuation
    (hCF : ∀ i, Integrable (CF i) M)
    (hknown : ∀ i, Measurable[F i] (CF i))
    (hg : ∀ i, M[CF (i + 1) | F i] =ᵐ[M] (1 + g i) • CF i)
    (hk : ∀ i, 1 + k i ≠ 0)
    (hA : ∀ i, (1 + k i) * A i = (1 + A (i + 1)) * (1 + g i))
    (hL : ∀ i, Tendsto (fun n => cashFlowValueMultiplier g k i (i + n)) atTop (𝓝 (A i))) :
    let V : ℕ → Ω → ℝ := fun i => A i • CF i
    (∀ i, Integrable (V i) M) ∧
    (∀ i, Measurable[F i] (V i)) ∧
    (∀ i, (1 + k i) • V i =ᵐ[M] M[CF (i + 1) + V (i + 1) | F i]) ∧
    (∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) := by
  let V : ℕ → Ω → ℝ := fun i => A i • CF i
  have hV : ∀ i, Integrable (V i) M := fun i => (hCF i).const_mul (A i)
  have hknownV : ∀ i, Measurable[F i] (V i) := fun i => measurable_const.mul (hknown i)
  have hstep : ∀ i, (1+k i) • V i =ᵐ[M] M[CF (i+1) + V (i+1) | F i] := by
    intro i
    have hpay : CF (i+1) + V (i+1) = (1+A (i+1)) • CF (i+1) := by
      funext ω
      change CF (i + 1) ω + A (i + 1) * CF (i + 1) ω = (1 + A (i + 1)) * CF (i + 1) ω
      ring
    rw [hpay]
    filter_upwards [condExp_smul (μ := M) (1+A (i+1)) (CF (i+1)) (F i), hg i] with ω hs hc
    change (M[(1 + A (i + 1)) • CF (i + 1) | F i]) ω =
      (1 + A (i + 1)) * (M[CF (i + 1) | F i]) ω at hs
    change (M[CF (i + 1) | F i]) ω = (1 + g i) * CF i ω at hc
    change (1 + k i) * (A i * CF i ω) = (M[(1 + A (i + 1)) • CF (i + 1) | F i]) ω
    rw [hs, hc]
    calc
      _ = ((1+k i)*A i)*CF i ω := by ring
      _ = _ := by rw [hA i]; ring
  refine ⟨hV, hknownV, hstep, ?_⟩
  intro t
  apply (infinite_proportional_value_iff_transversality
    hCF hV (hknown t) (hknownV t) hg hk hstep (hL t)).mp
  exact ae_of_all M fun _ => rfl

/-- Factor the first period out of a deterministic discount denominator. -/
private theorem discountDenom_head_for_existence (k : ℕ → ℝ) (t n : ℕ) :
    discountDenom k t (t+1+n) = (1+k t)*discountDenom k (t+1) (t+1+n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, discountDenom_succ k (le_refl t), discountDenom_self,
      one_mul, mul_one]
  | succ n ih =>
    rw [Nat.add_succ, discountDenom_succ k (by omega : t ≤ t + 1 + n),
      discountDenom_succ k (Nat.le_add_right (t+1) n), ih, mul_assoc]

/-- First-period decomposition of a finite price-dividend ratio. -/
private theorem priceDividendRatio_head (g k : ℕ → ℝ)
    (hk : ∀ i, 1 + k i ≠ 0) (t n : ℕ) :
    cashFlowValueMultiplier g k t (t+1+n) =
      ((1+g t)/(1+k t))*(1+cashFlowValueMultiplier g k (t+1) (t+1+n)) := by
  have hterm (j : ℕ) : discountDenom g t (t + 1 + j) / discountDenom k t (t + 1 + j) =
      ((1+g t)/(1+k t)) *
        (discountDenom g (t+1) (t+1+j) / discountDenom k (t+1) (t+1+j)) := by
    have hd : discountDenom k (t + 1) (t + 1 + j) ≠ 0 :=
      discountDenom_ne_zero (T := t + 1 + j) (fun i _ => hk i) le_rfl
    rw [discountDenom_head_for_existence g t j, discountDenom_head_for_existence k t j]
    field_simp [hk t, hd]
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    unfold cashFlowValueMultiplier
    rw [Finset.sum_Ioc_succ_top (le_refl t)]
    simp [discountDenom_succ _ (le_refl t)]
  | succ n ih =>
    rw [Nat.add_succ]
    unfold cashFlowValueMultiplier at *
    rw [Finset.sum_Ioc_succ_top (by omega : t ≤ t + 1 + n),
      Finset.sum_Ioc_succ_top (Nat.le_add_right (t+1) n), ih,
      Nat.add_assoc (t + 1) n 1, hterm (n + 1)]
    ring

/-- Convergence of deterministic price-dividend ratios implies the
one-period recursion for their limits. No firm value is used. -/
theorem priceDividendRatio_recursion_of_limit
    (hk : ∀ i, 1 + k i ≠ 0)
    (hL : ∀ i, Tendsto (fun n => cashFlowValueMultiplier g k i (i + n)) atTop (𝓝 (A i))) :
    ∀ i, (1+k i)*A i = (1+A (i+1))*(1+g i) := by
  intro i
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun j hj => by omega
  have hl : Tendsto (fun n => cashFlowValueMultiplier g k i (i + 1 + n))
      atTop (𝓝 (A i)) := by
    have hh := (hL i).comp hshift
    change Tendsto (fun n => cashFlowValueMultiplier g k i (i + (n + 1))) atTop (𝓝 (A i)) at hh
    simpa only [Nat.add_assoc, Nat.add_comm 1] using hh
  have hr : Tendsto (fun n => cashFlowValueMultiplier g k i (i + 1 + n))
      atTop (𝓝 (((1+g i)/(1+k i))*(1+A (i+1)))) := by
    simp_rw [priceDividendRatio_head g k hk i]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add (hL (i + 1)))
  have he := tendsto_nhds_unique hl hr
  rw [he]
  field_simp [hk i]

/-- For deterministic time-dependent rates, convergence of the deterministic
price-dividend ratios constructs a transversal value from the given unlevered
cash flows. Its existence is not an assumption. Take M=Q in the application. -/
theorem milesEzzell_variable_value_exists
    {τ : ℝ → ℝ} {τ₀ : ℝ} {Bu Xu : ℕ → Ω → ℝ} {r l gQ B : ℕ → ℝ}
    (hCF : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu i) M)
    (hknown : ∀ i, Measurable[F i] (firmCashFlowAfterTax τ Bu Xu i))
    (hg : ∀ i, M[firmCashFlowAfterTax τ Bu Xu (i + 1) | F i] =ᵐ[M]
      (1 + gQ i) • firmCashFlowAfterTax τ Bu Xu i)
    (hb : ∀ i, 1 + (r i - τ₀ * r i * l i) ≠ 0)
    (hL : ∀ i, Tendsto (fun n => cashFlowValueMultiplier gQ
      (fun j => r j - τ₀ * r j * l j) i (i + n)) atTop (𝓝 (B i))) :
    let V : ℕ → Ω → ℝ := fun i => B i • firmCashFlowAfterTax τ Bu Xu i
    (∀ i, Integrable (V i) M) ∧
    (∀ i, Measurable[F i] (V i)) ∧
    (∀ i, (1 + (r i - τ₀ * r i * l i)) • V i =ᵐ[M]
      M[firmCashFlowAfterTax τ Bu Xu (i + 1) + V (i + 1) | F i]) ∧
    (∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t + n) | F t]) ω /
        discountDenom (fun j => r j - τ₀ * r j * l j) t (t + n)) atTop (𝓝 0)) :=
  priceDividendRatio_valuation hCF hknown hg hb
    (priceDividendRatio_recursion_of_limit hb hL) hL

/-- Under constant risk-neutral cash-flow growth `gQ` and constant
risk-free rate, tax rate and debt ratio, the value constructed from the
unlevered cash flows is transversal and satisfies the adjusted recursion.
The rate `r - τ₀*r*l` is the adjusted discount rate, not a new risk-free rate.
The growth bound is imposed only on given economic quantities. -/
theorem milesEzzell_constant_value_exists
    {τ : ℝ → ℝ} {Bu Xu : ℕ → Ω → ℝ} {gQ r τ₀ l : ℝ}
    (hCF : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu i) M)
    (hknown : ∀ i, Measurable[F i] (firmCashFlowAfterTax τ Bu Xu i))
    (hg : ∀ i, M[firmCashFlowAfterTax τ Bu Xu (i + 1) | F i] =ᵐ[M]
      (1 + gQ) • firmCashFlowAfterTax τ Bu Xu i)
    (hg0 : 0 ≤ 1 + gQ) (hb : 0 < 1 + (r - τ₀ * r * l)) (hgb : gQ < r - τ₀ * r * l) :
    let V : ℕ → Ω → ℝ := fun i =>
      ((1 + gQ) / (r - τ₀ * r * l - gQ)) • firmCashFlowAfterTax τ Bu Xu i
    (∀ i, Integrable (V i) M) ∧
    (∀ i, Measurable[F i] (V i)) ∧
    (∀ i, (1 + (r - τ₀ * r * l)) • V i =ᵐ[M]
      M[firmCashFlowAfterTax τ Bu Xu (i + 1) + V (i + 1) | F i]) ∧
    (∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t + n) | F t]) ω /
        discountDenom (fun _ => r-τ₀*r*l) t (t+n)) atTop (𝓝 0)) := by
  let a := r-τ₀*r*l
  have hdiff : a - gQ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgb)
  have hrec : (1 + a) * ((1 + gQ) / (a - gQ)) =
      (1+(1+gQ)/(a-gQ))*(1+gQ) := by
    field_simp [hdiff]; ring
  exact priceDividendRatio_valuation
    (g := fun _ => gQ) (k := fun _ => a) (A := fun _ => (1 + gQ) / (a - gQ))
    hCF hknown hg (fun _ => hb.ne') (fun _ => hrec)
    (fun t => cashFlowValueMultiplier_const_limit gQ a t hg0 hb hgb)

/-- The risk-neutral growth bound is equivalent to subjective cash-flow
growth being below the Miles–Ezzell candidate WACC. Both denominators
are positive; the identity does not assume the existence of levered value. -/
theorem milesEzzell_growth_condition_iff (g k r τ₀ l : ℝ)
    (hk : 0 < 1 + k) (hr : 0 < 1 + r) :
    (1+g)*(1+r)/(1+k)-1 < r-τ₀*r*l ↔
      g < (1+k)*(1-τ₀*r*l/(1+r))-1 := by
  constructor
  · intro h
    have h1 : (1+g)*(1+r)/(1+k) < 1+(r-τ₀*r*l) := by linarith
    have h2 := (div_lt_iff₀ hk).mp h1
    have h3 : 1+g < (1+k)*(1+(r-τ₀*r*l))/(1+r) := by
      apply (lt_div_iff₀ hr).2
      simpa only [mul_comm (1+k) (1+(r-τ₀*r*l))] using h2
    have hi : (1 + k) * (1 + (r - τ₀ * r * l)) / (1 + r) =
        (1+k)*(1-τ₀*r*l/(1+r)) := by field_simp [hr.ne']; ring
    rw [hi] at h3
    linarith
  · intro h
    have hi : (1 + k) * (1 + (r - τ₀ * r * l)) / (1 + r) =
        (1+k)*(1-τ₀*r*l/(1+r)) := by field_simp [hr.ne']; ring
    have h1 : 1+g < (1+k)*(1+(r-τ₀*r*l))/(1+r) := by rw [hi]; linarith
    have h2 := (lt_div_iff₀ hr).mp h1
    have h3 : (1+g)*(1+r)/(1+k) < 1+(r-τ₀*r*l) := by
      apply (div_lt_iff₀ hk).2
      simpa only [mul_comm (1+k) (1+(r-τ₀*r*l))] using h2
    linarith

omit [IsProbabilityMeasure M] in
/-- Strictly positive unlevered cash flows and a positive risk-neutral
gross growth factor make the constant-rate Miles–Ezzell value positive.
These sign assumptions are not needed for uniqueness of transversal prices. -/
theorem milesEzzell_constant_value_pos
    {τ : ℝ → ℝ} {Bu Xu : ℕ → Ω → ℝ} {gQ r τ₀ l : ℝ}
    (hCFpos : ∀ i, ∀ᵐ ω ∂M, 0 < firmCashFlowAfterTax τ Bu Xu i ω)
    (hg0 : 0 < 1 + gQ) (hgb : gQ < r - τ₀ * r * l) :
    ∀ i, ∀ᵐ ω ∂M,
      0 < ((1+gQ)/(r-τ₀*r*l-gQ)) * firmCashFlowAfterTax τ Bu Xu i ω := by
  intro i
  filter_upwards [hCFpos i] with ω hw
  exact mul_pos (div_pos hg0 (sub_pos.mpr hgb)) hw

end MathFinLib.DCF
