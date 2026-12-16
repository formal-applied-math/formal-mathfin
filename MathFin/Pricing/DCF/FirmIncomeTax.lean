/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.CostOfCapital
public import Mathlib.Probability.Process.Adapted

/-!
# Firm income tax and default-free debt refinancing

A constant tariff applies to every signed tax base. The firm produces cash flows;
investors' personal income is not taxed here. The tax bases of the two firms differ
only by deductible interest. Debt is represented by its market value and is repaid
with interest before the next balance is raised.

## Main definitions

* `IsConstantTaxTariff`, `firmIncomeTax`
* `debtInterest`, `debtCashFlow`

## Main results

* `firmIncomeTax_adapted`, `firmIncomeTax_difference`
* `debtInterest_measurable_succ`, `debtInterest_adapted`, `debtCashFlow_adapted`
* `debtCashFlow_add_value`

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §2

## Tags

discounted cash flow, debt financing, firm income tax, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFin.DCF

section FirmIncomeTax

open ProbabilityTheory

/-! ## Firm income tax -/

/-- The tariff is constant for every signed tax base, with a rate strictly
between zero and one. -/
def IsConstantTaxTariff (τ : ℝ → ℝ) : Prop :=
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ ∀ b : ℝ, τ b = τ₀

/-- The signed tax liability: positive for a payment and negative for a refund
under a constant strictly positive tariff. -/
noncomputable def firmIncomeTax {Ω : Type*} (τ : ℝ → ℝ) (B : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun t ω => τ (B t ω) * B t ω

/-- A constant tariff applied to an adapted tax base gives an adapted tax
liability, without requiring a probability measure or integrability. -/
theorem firmIncomeTax_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {B : ℕ → Ω → ℝ} {τ : ℝ → ℝ}
    (hτ : IsConstantTaxTariff τ) (hB : Adapted F B) :
    Adapted F (firmIncomeTax τ B) := by
  obtain ⟨τ₀, _, _, hτ₀⟩ := hτ
  intro t
  have h : firmIncomeTax τ B t = fun ω => τ₀ * B t ω := by
    funext ω
    simp only [firmIncomeTax, hτ₀]
  rw [h]
  exact measurable_const.mul (hB t)

/-- Compare two firms subject to the same constant tariff. If the levered
firm's base differs from the unlevered firm's base only by deductible interest,
the unlevered tax liability minus the levered tax liability is the tax rate
times interest at every date and state. Neither base is specified by a formula
in terms of cash flows, and no sign assumption on either base is needed. -/
theorem firmIncomeTax_difference {Ω : Type*} {τ : ℝ → ℝ}
    {Bu Bl Z : ℕ → Ω → ℝ} (hτ : IsConstantTaxTariff τ)
    (hbase : ∀ t ω, Bl t ω = Bu t ω - Z t ω) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ (∀ b : ℝ, τ b = τ₀) ∧
      ∀ t ω, firmIncomeTax τ Bu t ω - firmIncomeTax τ Bl t ω = τ₀ * Z t ω := by
  obtain ⟨τ₀, hpos, hlt, hrate⟩ := hτ
  refine ⟨τ₀, hpos, hlt, hrate, ?_⟩
  intro t ω
  simp only [firmIncomeTax, hrate, hbase]
  rw [mul_sub, sub_sub_cancel]

end FirmIncomeTax

section DebtFinancing

open ProbabilityTheory

/-! ## One-period debt refinancing -/

/-- The interest due at date `t + 1` on the debt market value `D t`
raised at date `t`, with the same deterministic risk-free rate `r t` as in DCF
pricing. The zero-date payment is a placeholder since DCF payments start at date one. -/
noncomputable def debtInterest {Ω : Type*} (D : ℕ → Ω → ℝ) (r : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | t + 1, ω => r t * D t ω

/-- Net cash flow to debt holders: full repayment without default of the old
balance plus risk-free interest, less the new balance raised at the same date.
There is only one debt market-value process; the date-zero payment is a placeholder. -/
noncomputable def debtCashFlow {Ω : Type*} (D : ℕ → Ω → ℝ) (r : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | t + 1, ω => D t ω + debtInterest D r (t + 1) ω - D (t + 1) ω

/-- Interest on the current debt is already known at the borrowing date. -/
theorem debtInterest_measurable_succ {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {D : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hD : Adapted F D) (t : ℕ) :
    Measurable[F t] (debtInterest D r (t + 1)) :=
  measurable_const.mul (hD t)

/-- An adapted debt process yields adapted interest payments at the
deterministic risk-free rates. -/
theorem debtInterest_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {D : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hD : Adapted F D) :
    Adapted F (debtInterest D r) := by
  intro t
  cases t with
  | zero => exact measurable_const
  | succ t =>
    exact (debtInterest_measurable_succ (r := r) hD t).mono (F.mono (Nat.le_succ t)) le_rfl

/-- All net financing payments are adapted when the debt market-value process is adapted. -/
theorem debtCashFlow_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {D : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hD : Adapted F D) :
    Adapted F (debtCashFlow D r) := by
  have hZ : Adapted F (debtInterest D r) := debtInterest_adapted hD
  intro t
  cases t with
  | zero => exact measurable_const
  | succ t =>
    exact (((hD t).mono (F.mono (Nat.le_succ t)) le_rfl).add
      (hZ (t + 1))).sub (hD (t + 1))

/-- The debt holder's net payment plus the new debt value is the risk-free
gross payoff on the previous debt value. -/
theorem debtCashFlow_add_value {Ω : Type*} (D : ℕ → Ω → ℝ) (r : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    debtCashFlow D r (t + 1) ω + D (t + 1) ω = (1 + r t) * D t ω := by
  change (D t ω + r t * D t ω - D (t + 1) ω) + D (t + 1) ω = _
  rw [sub_add_cancel, add_mul, one_mul]

end DebtFinancing

end MathFin.DCF
