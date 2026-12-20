/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.AdjustmentFormulas

/-!
# Miles–Ezzell with a one-period residual

At the next date, write firm value as a deterministic multiple of cash flow
plus an integrable remainder `H`. This decomposition is an input to the local
identity. Identifying `H` with the limit of a discounted continuation requires
a separate argument. The identity allows nonzero adjusted continuation.

## Main results

* `costOfCapital_residual_adjustment`: the exact return correction for a
  next-date residual.
* `milesEzzell_residual_identity`: its firm-income-tax specialization.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  Theorems 2.3 and 2.13.

## Tags

discounted cash flow, price-dividend ratio, transversality, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P Q : Measure Ω}
  {F : Filtration ℕ m} {CF W : ℕ → Ω → ℝ} {H : Ω → ℝ}
  {t : ℕ} {a b k B : ℝ}

/-- The exact correction to the shared-cash-flow adjustment. The next-date
value is decomposed into a deterministic price-dividend ratio times the cash
flow plus a residual. No continuation limit is assumed in this local lemma.
The cash-flow change-of-measure identity can be supplied by Theorem 2.3. -/
theorem costOfCapital_residual_adjustment
    (hequiv : IsEquivProbMeasure P Q)
    (hk : 1 + k ≠ 0) (ha : 1 + a ≠ 0)
    (hWne : ∀ᵐ ω ∂P, W t ω ≠ 0)
    (hCP : Integrable (CF (t + 1)) P) (hCQ : Integrable (CF (t + 1)) Q)
    (hHP : Integrable H P) (hHQ : Integrable H Q)
    (hdec : W (t + 1) =ᵐ[Q] B • CF (t + 1) + H)
    (hc : Q[CF (t + 1) | F t] =ᵐ[Q]
      ((1 + a) / (1 + k)) • P[CF (t + 1) | F t])
    (hw : (1 + b) • W t =ᵐ[Q] Q[CF (t + 1) + W (t + 1) | F t]) :
    costOfCapital P F CF W t =ᵐ[P] fun ω =>
      (1+k)*(1+b)/(1+a)-1 +
        ((P[H | F t]) ω - ((1+k)/(1+a)) * (Q[H | F t]) ω) / W t ω := by
  have splitPayoff {M : Measure Ω} (hC : Integrable (CF (t + 1)) M)
      (hH : Integrable H M)
      (hd : W (t + 1) =ᵐ[M] B • CF (t + 1) + H) :
      M[CF (t + 1) + W (t + 1) | F t] =ᵐ[M]
        (1+B) • M[CF (t+1) | F t] + M[H | F t] := by
    have hpay : CF (t+1) + W (t+1) =ᵐ[M] (1+B) • CF (t+1) + H := by
      filter_upwards [hd] with ω hω
      change W (t + 1) ω = B * CF (t + 1) ω + H ω at hω
      change CF (t + 1) ω + W (t + 1) ω = (1 + B) * CF (t + 1) ω + H ω
      rw [hω]
      ring
    have hsum := condExp_add (hC.const_mul (1 + B)) hH (F t)
    have hsmul := condExp_smul (μ := M) (1 + B) (CF (t + 1)) (F t)
    apply (condExp_congr_ae (m := F t) hpay).trans
    filter_upwards [hsum, hsmul] with ω hsumω hsmulω
    change (M[(1 + B) • CF (t + 1) + H | F t]) ω =
      (M[(1 + B) • CF (t + 1) | F t]) ω + (M[H | F t]) ω at hsumω
    change (M[(1 + B) • CF (t + 1) | F t]) ω =
      (1 + B) * (M[CF (t + 1) | F t]) ω at hsmulω
    change (M[(1 + B) • CF (t + 1) + H | F t]) ω =
      (1 + B) * (M[CF (t + 1) | F t]) ω + (M[H | F t]) ω
    rw [hsumω, hsmulω]
  have hp := splitPayoff hCP hHP (hequiv.ac'.ae_le hdec)
  have hq := splitPayoff hCQ hHQ hdec
  filter_upwards [hp, hequiv.ac'.ae_le hq, hequiv.ac'.ae_le hc,
    hequiv.ac'.ae_le hw, hWne] with ω hp' hq' hc' hw' hv
  change (P[CF (t + 1) + W (t + 1) | F t]) ω =
    (1 + B) * (P[CF (t + 1) | F t]) ω + (P[H | F t]) ω at hp'
  change (Q[CF (t + 1) + W (t + 1) | F t]) ω =
    (1 + B) * (Q[CF (t + 1) | F t]) ω + (Q[H | F t]) ω at hq'
  change (Q[CF (t + 1) | F t]) ω =
    ((1 + a) / (1 + k)) * (P[CF (t + 1) | F t]) ω at hc'
  change (1 + b) * W t ω = (Q[CF (t + 1) + W (t + 1) | F t]) ω at hw'
  have hmain : (1 + B) * (P[CF (t + 1) | F t]) ω =
      ((1+k)/(1+a)) * ((1+b) * W t ω - (Q[H | F t]) ω) := by
    rw [hw', hq', hc']
    field_simp [hk, ha]; ring
  change (P[CF (t + 1) + W (t + 1) | F t]) ω / W t ω - 1 =
    (1+k)*(1+b)/(1+a)-1 +
      ((P[H | F t]) ω - ((1 + k) / (1 + a)) * (Q[H | F t]) ω) / W t ω
  rw [hp', hmain]
  field_simp [ha, hv]; ring

/-- Firm-income-tax specialization. The adjusted pricing recursion is the
one derived by `marketValueFinancing_pricingStep`; no adjusted transversality
is assumed. The residual correction need not vanish. -/
theorem milesEzzell_residual_identity
    {τ : ℝ → ℝ} {Bu Xu : ℕ → Ω → ℝ} {r τ₀ l : ℝ}
    (hequiv : IsEquivProbMeasure P Q)
    (hk : 1 + k ≠ 0) (hr : 1 + r ≠ 0)
    (hWne : ∀ᵐ ω ∂P, W t ω ≠ 0)
    (hCP : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1)) P)
    (hCQ : Integrable (firmCashFlowAfterTax τ Bu Xu (t + 1)) Q)
    (hHP : Integrable H P) (hHQ : Integrable H Q)
    (hdec : W (t + 1) =ᵐ[Q] B • firmCashFlowAfterTax τ Bu Xu (t + 1) + H)
    (hc : Q[firmCashFlowAfterTax τ Bu Xu (t + 1) | F t] =ᵐ[Q]
      ((1 + r) / (1 + k)) • P[firmCashFlowAfterTax τ Bu Xu (t + 1) | F t])
    (hw : (1 + (r - τ₀ * r * l)) • W t =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bu Xu (t + 1) + W (t + 1) | F t]) :
    waccCostOfCapital P F τ Bu Xu W t =ᵐ[P] fun ω =>
      (1+k)*(1+(r-τ₀*r*l))/(1+r)-1 +
        ((P[H | F t]) ω - ((1 + k) / (1 + r)) * (Q[H | F t]) ω) / W t ω :=
  costOfCapital_residual_adjustment hequiv hk hr hWne hCP hCQ hHP hHQ hdec hc hw

end MathFinLib.DCF
