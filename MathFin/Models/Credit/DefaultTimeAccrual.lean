/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Credit.DefaultTime
public import MathFin.Models.Credit.DefaultTimeMesh

/-!
# The CDS with the accrual convention, CS01 and jump to default

`Models/Credit/DefaultTime.lean` writes the CDS on a payment grid with a premium leg that pays
in arrears on survival and no accrual: default falls partway through a period and the accrued
stub is not paid. Bagaria ch. 16, Calc. 16.3 adds the convention: the buyer owes half a period's
spread when default falls in a period, paid at the end of that period. The exact stub `s·(τ − tᵢ)`
is not a fixed-observation payoff in the tower (payoffs observe fixed dates), and the convention
is the printed form; as a contract the accrual leg pays `s · (tᵢ₊₁ − tᵢ)/2` times the default
indicator's jump over the period (`cdsAccrualLeg`), and its kernel is the **grid accrual**
`∑ D(tᵢ₊₁) · (tᵢ₊₁ − tᵢ)/2 · (S tᵢ − S tᵢ₊₁)` (`cdsAccrualGrid`). The grid annuity plus the grid
accrual is the **grid risky annuity** of Calc. 16.3 (`cdsRiskyAnnuityGrid`), and the premium leg
with the convention is worth `s` times it (`value_cdsPremiumLegAccrual`).

The buyer's value against the corrected premium leg is protection less spread times the risky
annuity (`value_cdsBuyerAccrual`), zero exactly at the **accrual-grid par spread**
`(1 − R) · losses / risky annuity` (`value_cdsBuyerAccrual_eq_zero_iff`). Because the value is
affine in the spread, the desk numbers of Calc. 16.7, Def. 16.8 and Def. 16.9 drop out:
the change in value for a spread move `Δ` is `−Δ` times the risky annuity
(`value_cdsBuyerAccrual_sub`, `hasDerivAt_value_cdsBuyerAccrual` — CS01 is the annuity times a
basis point), the mark of a contract struck at `K` against the par spread is
`(par − K) · annuity` (`value_cdsBuyerAccrual_mark`, the grid form of eq. (16.6)), and jump to
default — the recovery complement less the marked value — splits into the survival-weighted
protection reserve plus the premium mark (`jumpToDefaultBuyer_value_cdsBuyerAccrual`).

The first-order cost of the payment convention (Calc. 16.6, eq. (16.5)): on grids of `[0, T]` of
mesh at most `δ` under a continuous positive hazard, the grid legs stay within an explicit
constant times `δ` of the continuous legs (`abs_cdsLossesGrid_sub_le`,
`abs_cdsAnnuityGrid_sub_le`) and the accrual correction stays within `(δ/2)` times the grid
losses (`abs_cdsAccrualGrid_le`), from the Riemann–Stieltjes error bound of
`Models/Credit/DefaultTimeMesh.lean`. The text's spread-level leading constant `rδ/2` for the
relative error under the accrual convention is an approximation these bounds do not derive.

## Main definitions

* `cdsAccrualLeg`, `cdsAccrualGrid`, `cdsRiskyAnnuityGrid`, `cdsPremiumLegAccrual`,
  `cdsBuyerAccrual`, `cdsParSpreadGridAccrual`, `jumpToDefaultBuyer`.

## Main results

* `value_cdsAccrualLeg`, `value_cdsPremiumLegAccrual`, `value_cdsBuyerAccrual`,
  `value_cdsBuyerAccrual_eq_zero_iff` — the accrual convention priced.
* `value_cdsBuyerAccrual_sub`, `hasDerivAt_value_cdsBuyerAccrual`,
  `value_cdsBuyerAccrual_mark` — CS01 and the upfront mark of eq. (16.6).
* `jumpToDefaultBuyer_value_cdsBuyerAccrual` — Def. 16.9 against the marked contract value.
* `abs_cdsLossesGrid_sub_le`, `abs_cdsAnnuityGrid_sub_le`, `abs_cdsAccrualGrid_le` — the
  payment-convention cost is first order in the mesh.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 16 (Calc. 16.3,
  Calc. 16.6 eq. (16.5), Calc. 16.7 eq. (16.6), Def. 16.8, Def. 16.9)
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]
* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5

## Tags

credit default swap, accrued interest, risky annuity, CS01, jump to default, payment convention,
par spread, MSC 91G40, JEL G12, JEL G33
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathFin.Contracts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **accrual leg** of a CDS at spread `s` on the grid `t`, with the half-period convention
(Bagaria ch. 16, Calc. 16.3): at `t (i + 1)`, for `i < n`, pay `s · (t (i + 1) − t i)/2` times the
default indicator's jump `N (t (i + 1)) − N (t i)` over the period. -/
noncomputable def cdsAccrualLeg (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) : Contract Unit :=
  payFlows (fun i ↦ t (i + 1))
    (fun i ↦ .mul (.const (s * (((t (i + 1) : ℝ) - t i) / 2)))
      (.sub (.obs () (t (i + 1))) (.obs () (t i)))) n

/-- The **grid accrual** (accrual-leg kernel) of the survival function `S` on the grid `t`:
`∑ D(tᵢ₊₁) · (tᵢ₊₁ − tᵢ)/2 · (S tᵢ − S tᵢ₊₁)`. -/
noncomputable def cdsAccrualGrid (D : ℝ≥0 → ℝ) (S : ℝ → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, D (t (i + 1)) * (((t (i + 1) : ℝ) - t i) / 2 * (S (t i) - S (t (i + 1))))

/-- The **grid risky annuity** (Bagaria ch. 16, Calc. 16.3's `RiskyAnn`): the grid annuity plus
the grid accrual. -/
noncomputable def cdsRiskyAnnuityGrid (D : ℝ≥0 → ℝ) (S : ℝ → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  cdsAnnuityGrid D S t n + cdsAccrualGrid D S t n

/-- The **premium leg with the accrual convention**: the grid premium leg plus the accrual leg. -/
noncomputable def cdsPremiumLegAccrual (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) : Contract Unit :=
  Contract.both (cdsPremiumLeg t s n) (cdsAccrualLeg t s n)

/-- The **protection buyer's CDS with the accrual convention**: receive the grid protection leg,
pay the premium leg with the accrual convention. -/
noncomputable def cdsBuyerAccrual (t : ℕ → ℝ≥0) (s R : ℝ) (n : ℕ) : Contract Unit :=
  .both (cdsProtectionLeg t R n) (.scale (-1) (cdsPremiumLegAccrual t s n))

/-- The **accrual-grid par spread**: `(1 − R) · grid losses / grid risky annuity`. -/
noncomputable def cdsParSpreadGridAccrual (D : ℝ≥0 → ℝ) (S : ℝ → ℝ) (t : ℕ → ℝ≥0) (R : ℝ) (n : ℕ) :
    ℝ :=
  (1 - R) * cdsLossesGrid D S t n / cdsRiskyAnnuityGrid D S t n

/-- **Jump to default**, protection-buyer side (Bagaria ch. 16, Def. 16.9): the change in value
if the name defaults immediately — the recovery complement `1 − R` received, less the value
already marked. -/
def jumpToDefaultBuyer (R V : ℝ) : ℝ := (1 - R) - V

/-- Along a scenario `σ` whose observation at `u` is the default indicator `σ () u`, the accrual
leg pays `∑ D(tᵢ₊₁) · s (tᵢ₊₁ − tᵢ)/2 · (σ () tᵢ₊₁ − σ () tᵢ)`. -/
theorem pathPV_cdsAccrualLeg (D : ℝ≥0 → ℝ) (σ : Scenario Unit) (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    (cdsAccrualLeg t s n).pathPV D σ
      = ∑ i ∈ Finset.range n, D (t (i + 1)) *
          (s * (((t (i + 1) : ℝ) - t i) / 2) * (σ () (t (i + 1)) - σ () (t i))) := by
  simp [cdsAccrualLeg, pathPV_payFlows, Payoff.eval]

section Value

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {τ : Ω → ℝ} {S : ℝ → ℝ}

private theorem integrable_one_sub_defaultIndicator (hτ : Measurable τ) (u : ℝ≥0) :
    Integrable (fun ω ↦ 1 - defaultIndicator τ () u ω) Q :=
  (integrable_const (1 : ℝ)).sub (integrable_defaultIndicator hτ u)

private theorem integrable_sub_defaultIndicator (hτ : Measurable τ) (u v : ℝ≥0) :
    Integrable (fun ω ↦ defaultIndicator τ () u ω - defaultIndicator τ () v ω) Q :=
  (integrable_defaultIndicator hτ u).sub (integrable_defaultIndicator hτ v)

omit [IsProbabilityMeasure Q] in
private theorem integral_defaultIndicator
    (hτ : Measurable τ) (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (u : ℝ≥0) :
    ∫ ω, defaultIndicator τ () u ω ∂Q = 1 - S u := by
  rw [← hS u]
  exact integral_indicator_one (measurableSet_le hτ measurable_const)

private theorem integrable_pathPV_cdsAccrualLeg (hτ : Measurable τ) (D : ℝ≥0 → ℝ)
    (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (cdsAccrualLeg t s n).pathPV D (scenarioAt (defaultIndicator τ) ω)) Q := by
  simp only [pathPV_cdsAccrualLeg]
  exact integrable_finsetSum _ fun i _ ↦
    ((integrable_sub_defaultIndicator hτ (t (i + 1)) (t i)).const_mul _).const_mul _

private theorem integrable_pathPV_cdsProtectionLeg (hτ : Measurable τ) (D : ℝ≥0 → ℝ)
    (t : ℕ → ℝ≥0) (R : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (cdsProtectionLeg t R n).pathPV D (scenarioAt (defaultIndicator τ) ω)) Q :=
  by
  simp only [pathPV_cdsProtectionLeg]
  exact integrable_finsetSum _ fun i _ ↦
    ((integrable_sub_defaultIndicator hτ (t (i + 1)) (t i)).const_mul _).const_mul _

private theorem integrable_pathPV_cdsPremiumLegAccrual (hτ : Measurable τ) (D : ℝ≥0 → ℝ)
    (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (cdsPremiumLegAccrual t s n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := by
  have h1 : Integrable (fun ω ↦ (cdsPremiumLeg t s n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := by
    simp only [pathPV_cdsPremiumLeg]
    exact integrable_finsetSum _ fun i _ ↦
      ((integrable_one_sub_defaultIndicator hτ (t (i + 1))).const_mul _).const_mul _
  have h2 : Integrable (fun ω ↦ (cdsAccrualLeg t s n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := integrable_pathPV_cdsAccrualLeg hτ D t s n
  rw [cdsPremiumLegAccrual]
  simp only [Contract.pathPV_both]
  exact h1.add h2

/-- **The accrual leg is `s` times the grid accrual.** Against a default time `τ` with survival
function `S`, the accrual leg of the CDS is worth `s · cdsAccrualGrid D S t n`. -/
theorem value_cdsAccrualLeg (hτ : Measurable τ) (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u)
    (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    (cdsAccrualLeg t s n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = s * cdsAccrualGrid D S t n := by
  simp only [Contract.value, pathPV_cdsAccrualLeg, scenarioAt, cdsAccrualGrid, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦
    ((integrable_sub_defaultIndicator hτ (t (i + 1)) (t i)).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_sub (integrable_defaultIndicator hτ _)
    (integrable_defaultIndicator hτ _), integral_defaultIndicator hτ hS,
    integral_defaultIndicator hτ hS]
  ring

/-- **The premium leg with the accrual convention is `s` times the grid risky annuity.** -/
theorem value_cdsPremiumLegAccrual (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    (cdsPremiumLegAccrual t s n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = s * cdsRiskyAnnuityGrid D S t n := by
  have h1 : Integrable (fun ω ↦ (cdsPremiumLeg t s n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := by
    simp only [pathPV_cdsPremiumLeg]
    exact integrable_finsetSum _ fun i _ ↦
      ((integrable_one_sub_defaultIndicator hτ (t (i + 1))).const_mul _).const_mul _
  have h2 : Integrable (fun ω ↦ (cdsAccrualLeg t s n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := integrable_pathPV_cdsAccrualLeg hτ D t s n
  rw [cdsPremiumLegAccrual,
    Contract.value_both Q (fun t _ ↦ D t) (defaultIndicator τ) (cdsPremiumLeg t s n)
      (cdsAccrualLeg t s n) h1 h2, value_cdsPremiumLeg hτ hS, value_cdsAccrualLeg hτ hS,
    cdsRiskyAnnuityGrid]
  ring

/-- **The protection buyer's CDS with the accrual convention is worth protection less `s` times
the grid risky annuity**: `(1 − R)` times the grid losses minus `s` times the risky annuity. -/
theorem value_cdsBuyerAccrual (hτ : Measurable τ) (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u)
    (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s R : ℝ) (n : ℕ) :
    (cdsBuyerAccrual t s R n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = (1 - R) * cdsLossesGrid D S t n - s * cdsRiskyAnnuityGrid D S t n := by
  have hprot : Integrable (fun ω ↦ (cdsProtectionLeg t R n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := integrable_pathPV_cdsProtectionLeg hτ D t R n
  have hprem : Integrable (fun ω ↦ (Contract.scale (-1) (cdsPremiumLegAccrual t s n)).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := by
    simp only [Contract.pathPV_scale]
    exact (integrable_pathPV_cdsPremiumLegAccrual hτ D t s n).const_mul _
  rw [cdsBuyerAccrual,
    Contract.value_both Q (fun t _ ↦ D t) (defaultIndicator τ) (cdsProtectionLeg t R n)
      (Contract.scale (-1) (cdsPremiumLegAccrual t s n)) hprot hprem, Contract.value_scale,
    value_cdsProtectionLeg hτ hS, value_cdsPremiumLegAccrual hτ hS]
  ring

/-- **The buyer's accrual CDS is worth zero exactly at the accrual-grid par spread** (nonzero
risky annuity). -/
theorem value_cdsBuyerAccrual_eq_zero_iff (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s R : ℝ)
    (n : ℕ) (hA : cdsRiskyAnnuityGrid D S t n ≠ 0) :
    (cdsBuyerAccrual t s R n).value Q (fun t _ ↦ D t) (defaultIndicator τ) = 0
      ↔ s = cdsParSpreadGridAccrual D S t R n := by
  rw [value_cdsBuyerAccrual hτ hS, cdsParSpreadGridAccrual, eq_div_iff hA, sub_eq_zero, eq_comm]

/-- **The buyer's accrual CDS is affine in the spread**: moving the spread from `s` to `s'`
changes the value by `−(s' − s)` times the grid risky annuity. This is the formal content behind
CS01 (Bagaria ch. 16, Def. 16.8): for a one-basis-point move, `Δ = 1/10000`, the value changes by
the annuity scaled by a basis point. -/
theorem value_cdsBuyerAccrual_sub (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s s' R : ℝ)
    (n : ℕ) :
    (cdsBuyerAccrual t s' R n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      - (cdsBuyerAccrual t s R n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = (s - s') * cdsRiskyAnnuityGrid D S t n := by
  rw [value_cdsBuyerAccrual hτ hS, value_cdsBuyerAccrual hτ hS]
  ring

/-- The buyer's accrual CDS value has derivative `−` the grid risky annuity at every spread: the
risky annuity is the sensitivity of the contract's value to the spread (Bagaria ch. 16, after
Calc. 16.3). -/
theorem hasDerivAt_value_cdsBuyerAccrual (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s R : ℝ)
    (n : ℕ) :
    HasDerivAt (fun x : ℝ ↦ (cdsBuyerAccrual t x R n).value Q (fun t _ ↦ D t)
      (defaultIndicator τ)) (-(cdsRiskyAnnuityGrid D S t n)) s := by
  have hf : ∀ x : ℝ, (cdsBuyerAccrual t x R n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = (1 - R) * cdsLossesGrid D S t n - x * cdsRiskyAnnuityGrid D S t n :=
    fun x ↦ value_cdsBuyerAccrual hτ hS D t x R n
  simpa [hf] using
    HasDerivAt.const_sub ((1 - R) * cdsLossesGrid D S t n)
      ((hasDerivAt_id s).mul_const (cdsRiskyAnnuityGrid D S t n))

/-- **The mark of an off-market contract** (Bagaria ch. 16, Calc. 16.7, eq. (16.6)): a buyer
paying `K` when the accrual-grid par spread is `s` holds a position worth `(s − K)` times the
grid risky annuity — the upfront that settles against the running spread. -/
theorem value_cdsBuyerAccrual_mark (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (K R : ℝ)
    (n : ℕ) (hA : cdsRiskyAnnuityGrid D S t n ≠ 0) :
    (cdsBuyerAccrual t K R n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = (cdsParSpreadGridAccrual D S t R n - K) * cdsRiskyAnnuityGrid D S t n := by
  rw [value_cdsBuyerAccrual hτ hS, cdsParSpreadGridAccrual]
  field_simp

/-- **Jump to default of the protection buyer, against the marked contract value** (Bagaria
ch. 16, Def. 16.9): the recovery complement less the marked value is the survival-weighted
protection reserve `(1 − R) · (1 − losses)` plus the premium mark `s · risky annuity`. The
protection received at immediate default is the contract `cdsProtectionAtDefault` paying at the
hit: its path value along a scenario with default at `0` is `(1 − R) · D 0`
(`pathPV_cdsProtectionAtDefault`). -/
theorem jumpToDefaultBuyer_value_cdsBuyerAccrual (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s R : ℝ)
    (n : ℕ) :
    jumpToDefaultBuyer R ((cdsBuyerAccrual t s R n).value Q (fun t _ ↦ D t)
        (defaultIndicator τ))
      = (1 - R) * (1 - cdsLossesGrid D S t n) + s * cdsRiskyAnnuityGrid D S t n := by
  rw [jumpToDefaultBuyer, value_cdsBuyerAccrual hτ hS]
  ring

end Value

/-! ### The first-order cost of the payment convention

Bagaria ch. 16, Calc. 16.6 (eq. (16.5)) reads the cost of paying quarterly against the
continuous fair spread as first order in the accrual period. On the library's grid legs the same
order follows from the Riemann–Stieltjes error bound of `DefaultTimeMesh.lean`: the grid legs
stay within an explicit constant times the mesh `δ` of the continuous legs. -/

section ConventionCost

open Cox DefaultDensity

variable {h : ℝ → ℝ}

private theorem sum_grid_steps {t : ℕ → ℝ≥0} (n : ℕ) :
    ∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) = (t n : ℝ) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    linarith

private theorem abs_sub_le_of_hasDeriv {g g' : ℝ → ℝ} {K a b x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt g (g' z) z) (hb : ∀ z ∈ Set.Icc a b, |g' z| ≤ K) :
    |g y - g x| ≤ K * |y - x| := by
  have hseg (p q : ℝ) (hpq : p ≤ q) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
      (w : ℝ) (hw : w ∈ Set.Icc p q) : |g w - g p| ≤ K * (w - p) := by
    have hmem : ∀ z ∈ Set.Icc p q, z ∈ Set.Icc a b := fun z hz ↦
      ⟨le_trans hp.1 hz.1, le_trans hz.2 hq.2⟩
    have hcont : ContinuousOn g (Set.Icc p q) := fun z hz ↦
      (hd z (hmem z hz)).continuousAt.continuousWithinAt
    have hIco : ∀ z ∈ Set.Ico p q, z ∈ Set.Icc p q := fun z hz ↦ ⟨hz.1, le_of_lt hz.2⟩
    have hbound := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
      (fun z hz ↦ (hd z (hmem z (hIco z hz))).hasDerivWithinAt)
      (fun z hz ↦ hb z (hmem z (hIco z hz))) w hw
    simpa [Real.norm_eq_abs] using hbound
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (show (0 : ℝ) ≤ y - x by linarith)]
    exact hseg x y hxy hx hy y ⟨hxy, le_refl _⟩
  · have h1 := hseg y x hxy hy hx x ⟨hxy, le_refl _⟩
    rw [abs_sub_comm (g y) (g x), abs_of_nonpos (sub_nonpos.2 hxy)]
    linarith

private theorem hazardSurvival_le_one {h : ℝ → ℝ} (hnn : ∀ s, 0 ≤ h s) {t : ℝ} (ht : 0 ≤ t) :
    hazardSurvival h t ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2
    (intervalIntegral.integral_nonneg ht fun s _ ↦ hnn s))

private theorem hazardSurvival_antitone {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    {u v : ℝ} (huv : u ≤ v) : hazardSurvival h v ≤ hazardSurvival h u := by
  have hint : IntervalIntegrable h volume u v := hh.intervalIntegrable u v
  have hint0 : IntervalIntegrable h volume 0 u := hh.intervalIntegrable 0 u
  have hsplit : cumulativeIntensity h u + ∫ x in u..v, h x = cumulativeIntensity h v := by
    rw [show cumulativeIntensity h u = ∫ x in (0 : ℝ)..u, h x from rfl,
      show cumulativeIntensity h v = ∫ x in (0 : ℝ)..v, h x from rfl]
    exact intervalIntegral.integral_add_adjacent_intervals hint0 hint
  have hge : cumulativeIntensity h u ≤ cumulativeIntensity h v := by
    rw [← hsplit]
    have hpos : 0 ≤ ∫ x in u..v, h x :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hnn s
    linarith
  have hform : hazardSurvival h = fun t ↦ Real.exp (-(cumulativeIntensity h t)) := rfl
  rw [hform]
  change Real.exp (-cumulativeIntensity h v) ≤ Real.exp (-cumulativeIntensity h u)
  exact Real.exp_monotone (neg_le_neg_iff.2 hge)

/-- The derivative of the flat discount curve. -/
private theorem hasDerivAt_flat {r : ℝ} (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(r * y)))
        (Real.exp (-(r * z)) * -(r * 1)) z :=
  (((hasDerivAt_id z).const_mul r).neg).exp

private theorem osc_flat_le {r T δ K : ℝ} {t : ℕ → ℝ≥0} {n : ℕ}
    (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T, |Real.exp (-(r * z)) * -(r * 1)| ≤ K)
    (i : ℕ) (hi : i < n) (s : ℝ) (hs : s ∈ Set.Icc (t i : ℝ) (t (i + 1) : ℝ)) :
    |Real.exp (-(r * (t (i + 1) : ℝ))) - Real.exp (-(r * s))| ≤ K * δ := by
  have hTend : (t (i + 1) : ℝ) ≤ T :=
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  obtain ⟨hs1, hs2⟩ := hs
  have hsub : |(t (i + 1) : ℝ) - s| ≤ δ := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (t (i + 1) : ℝ) - s by linarith)]
    calc (t (i + 1) : ℝ) - s ≤ (t (i + 1) : ℝ) - t i := by linarith
    _ ≤ δ := hgrid.2.2.2 i hi
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hb s
    ⟨le_trans (NNReal.coe_nonneg _) hs1, le_trans hs2 hTend⟩)
  refine (abs_sub_le_of_hasDeriv (x := s) (y := (t (i + 1) : ℝ)) ⟨hs1, hs2⟩
    ⟨NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i)), le_refl _⟩ (fun z _ ↦ hasDerivAt_flat z)
    (fun z hz ↦ hb z ⟨le_trans (NNReal.coe_nonneg _) hz.1, le_trans hz.2 hTend⟩)).trans
    (mul_le_mul_of_nonneg_left hsub hK)

private theorem abs_cdsLossesGrid_sub_le {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (r T δ K : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T, |Real.exp (-(r * z)) * -(r * 1)| ≤ K) :
    |cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      - Cox.cdsLosses r h T| ≤ K * δ := by
  have key := abs_sum_mul_integral_sub_integral_le (g := fun s : ℝ ↦ Real.exp (-(r * s)))
    (f := DefaultDensity.defaultDensity h) (by fun_prop)
    (DefaultDensity.continuous_defaultDensity hh)
    (t := fun i ↦ (t i : ℝ)) (fun i j hij ↦ NNReal.coe_le_coe.2 (hgrid.1 hij)) n
    (fun i hi s hs ↦ osc_flat_le hgrid hb i hi s hs)
  beta_reduce at key
  rw [hgrid.2.1, hgrid.2.2.1, NNReal.coe_zero] at key
  have hsum : ∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
      * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), DefaultDensity.defaultDensity h s
      = cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [DefaultDensity.integral_defaultDensity hh]
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * DefaultDensity.defaultDensity h s
      = Cox.cdsLosses r h T := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [DefaultDensity.defaultDensity]
    ring
  have hbound : ∫ s in (0 : ℝ)..T, |DefaultDensity.defaultDensity h s| ≤ 1 := by
    rw [intervalIntegral.integral_congr (g := DefaultDensity.defaultDensity h) fun s _ ↦
        abs_of_nonneg (DefaultDensity.defaultDensity_nonneg (fun s ↦ (hpos s).le) s),
      DefaultDensity.integral_defaultDensity_zero hh]
    linarith [hazardSurvival_pos h T]
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _)
    (hb 0 ⟨(by norm_num : (0 : ℝ) ≤ 0), hT⟩)
  calc |cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      - Cox.cdsLosses r h T|
      = |(∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), DefaultDensity.defaultDensity h s)
        - (∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * DefaultDensity.defaultDensity h s)| := by
        rw [hsum, hint]
    _ ≤ K * δ * ∫ s in (0 : ℝ)..T, |DefaultDensity.defaultDensity h s| := key
    _ ≤ K * δ := (mul_le_mul_of_nonneg_left hbound (mul_nonneg hK0 hδ)).trans_eq (by ring)

private theorem abs_cdsAnnuityGrid_sub_le {h : ℝ → ℝ} (hh : Continuous h) (r T δ K : ℝ)
    (hT : 0 ≤ T) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T, |(Real.exp (-(r * z)) * -(r * 1)) * hazardSurvival h z
        + Real.exp (-(r * z)) * (-defaultDensity h z)| ≤ K) :
    |cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      - Cox.cdsAnnuity r h T| ≤ K * δ * T := by
  have hg : ∀ z ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-(r * y)) * hazardSurvival h y)
        ((Real.exp (-(r * z)) * -(r * 1)) * hazardSurvival h z
          + Real.exp (-(r * z)) * (-defaultDensity h z)) z := fun z _ ↦
    (hasDerivAt_flat z).mul (hasDerivAt_hazardSurvival hh.locallyIntegrable hh.continuousAt)
  have hTend : ∀ i < n, (t (i + 1) : ℝ) ≤ T := fun i hi =>
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hb T ⟨hT, le_refl _⟩)
  have key := abs_sum_mul_integral_sub_integral_le
    (g := fun s : ℝ ↦ Real.exp (-(r * s)) * hazardSurvival h s) (f := fun _ : ℝ ↦ (1:ℝ))
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(r * s))).mul
      (continuous_iff_continuousAt.2 fun _ ↦
        (hasDerivAt_hazardSurvival hh.locallyIntegrable hh.continuousAt).continuousAt))
    continuous_const
    (t := fun i ↦ (t i : ℝ)) (fun i j hij ↦ NNReal.coe_le_coe.2 (hgrid.1 hij)) n
    (fun i hi s hs ↦
      (abs_sub_le_of_hasDeriv (x := s) (y := (t (i + 1) : ℝ)) hs
        ⟨NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i)), le_refl _⟩
        (fun z hz ↦ hg z ⟨le_trans (NNReal.coe_nonneg (t i)) hz.1,
          le_trans hz.2 (hTend i hi)⟩)
        (fun z hz ↦ hb z ⟨le_trans (NNReal.coe_nonneg (t i)) hz.1,
          le_trans hz.2 (hTend i hi)⟩)).trans
      (mul_le_mul_of_nonneg_left (by
        obtain ⟨hs1, hs2⟩ := hs
        rw [abs_of_nonneg (show (0 : ℝ) ≤ (t (i + 1) : ℝ) - s by linarith)]
        calc (t (i + 1) : ℝ) - s ≤ (t (i + 1) : ℝ) - t i := by linarith
        _ ≤ δ := hgrid.2.2.2 i hi) hK))
  beta_reduce at key
  rw [hgrid.2.1, hgrid.2.2.1, NNReal.coe_zero] at key
  have hsum : ∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
      * hazardSurvival h (t (i + 1) : ℝ) * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), (1 : ℝ)
      = cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hint : ∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * hazardSurvival h s * (1 : ℝ)
      = Cox.cdsAnnuity r h T := by
    simp only [mul_one, Cox.cdsAnnuity]
  have hone : ∫ s in (0 : ℝ)..T, |(1 : ℝ)| = T := by simp
  calc |cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      - Cox.cdsAnnuity r h T|
      = |(∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * hazardSurvival h (t (i + 1) : ℝ) * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), (1 : ℝ))
        - (∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * hazardSurvival h s * (1 : ℝ))| := by
        rw [hsum, hint]
    _ ≤ K * δ * ∫ s in (0 : ℝ)..T, |(1 : ℝ)| := key
    _ = K * δ * T := by rw [hone]

private theorem abs_cdsAccrualGrid_le {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (r T δ : ℝ) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ) :
    |cdsAccrualGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n|
      ≤ δ / 2 * cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n := by
  have hSneg : ∀ i < n, 0 ≤ hazardSurvival h (t i : ℝ) - hazardSurvival h (t (i + 1) : ℝ) :=
    fun i hi ↦ sub_nonneg.2 (hazardSurvival_antitone hh (fun s ↦ (hpos s).le)
      (NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i))))
  have hD0 : ∀ i, 0 ≤ (t (i + 1) : ℝ) - t i :=
    fun i ↦ sub_nonneg.2 (NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i)))
  have hnonneg : 0 ≤ cdsAccrualGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u)))
      (hazardSurvival h) t n :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (div_nonneg (hD0 i) (by norm_num : (0 : ℝ) ≤ 2))
        (hSneg i (Finset.mem_range.1 hi)))
  have hterm : ∀ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
      * (((t (i + 1) : ℝ) - t i) / 2 * (hazardSurvival h (t i : ℝ)
        - hazardSurvival h (t (i + 1) : ℝ)))
      ≤ (δ / 2) * (Real.exp (-(r * (t (i + 1) : ℝ)))
        * (hazardSurvival h (t i : ℝ) - hazardSurvival h (t (i + 1) : ℝ))) := by
    intro i hi
    have hin : i < n := Finset.mem_range.1 hi
    rw [← mul_assoc, mul_comm (Real.exp (-(r * (t (i + 1) : ℝ))))
      (((t (i + 1) : ℝ) - t i) / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).2
        (mul_le_mul_of_nonneg_right (hgrid.2.2.2 i hin) (by norm_num : (0 : ℝ) ≤ 2)))
      (mul_nonneg (Real.exp_pos _).le (hSneg i hin))
  have hle : cdsAccrualGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      ≤ δ / 2 * cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n := by
    rw [cdsAccrualGrid, cdsLossesGrid]
    calc ∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * (((t (i + 1) : ℝ) - t i) / 2 * (hazardSurvival h (t i : ℝ)
            - hazardSurvival h (t (i + 1) : ℝ)))
        ≤ ∑ i ∈ Finset.range n, (δ / 2) * (Real.exp (-(r * (t (i + 1) : ℝ)))
          * (hazardSurvival h (t i : ℝ) - hazardSurvival h (t (i + 1) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = δ / 2 * ∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * (hazardSurvival h (t i : ℝ) - hazardSurvival h (t (i + 1) : ℝ)) := by
          rw [Finset.mul_sum]
  rw [abs_of_nonneg hnonneg]
  exact hle

private theorem abs_div_sub_div_le {L L' A A' eL eA B c a : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (haA' : a ≤ A') (hcA : A ≤ c)
    (hL0 : 0 ≤ L) (hLB : L ≤ B)
    (heL : |L' - L| ≤ eL) (heA : |A' - A| ≤ eA) (heL0 : 0 ≤ eL) (heA0 : 0 ≤ eA) :
    |L' / A' - L / A| ≤ (eL * c + B * eA) / (a * a) := by
  have hA : A ≠ 0 := ne_of_gt (lt_of_lt_of_le ha haA)
  have hA' : A' ≠ 0 := ne_of_gt (lt_of_lt_of_le ha haA')
  have hd1 : a * a ≤ A' * A :=
    le_trans (mul_le_mul_of_nonneg_right haA' (le_of_lt ha))
      (mul_le_mul_of_nonneg_left haA (le_of_lt (lt_of_lt_of_le ha haA')))
  have hden : 0 < A' * A := lt_of_lt_of_le (mul_pos ha ha) hd1
  have hB0 : 0 ≤ B := le_trans hL0 hLB
  have hc0 : 0 ≤ c := le_trans (le_of_lt ha) (le_trans haA hcA)
  have habs : |(L' - L) * A - L * (A' - A)| ≤ eL * c + B * eA := by
    have htri : |(L' - L) * A - L * (A' - A)|
        ≤ |(L' - L) * A| + |L * (A' - A)| := by
      have hh := abs_add_le ((L' - L) * A) (-(L * (A' - A)))
      rw [abs_neg] at hh
      rw [sub_eq_add_neg]
      exact hh
    have h1 : |(L' - L) * A| ≤ eL * c := by
      calc |(L' - L) * A| = |L' - L| * |A| := abs_mul _ _
      _ ≤ eL * |A| := mul_le_mul_of_nonneg_right heL (abs_nonneg _)
      _ = eL * A := by rw [abs_of_nonneg (le_of_lt (lt_of_lt_of_le ha haA))]
      _ ≤ eL * c := mul_le_mul_of_nonneg_left hcA heL0
    have hLabs : |L| ≤ B := by rw [abs_of_nonneg hL0]; exact hLB
    have h2 : |L * (A' - A)| ≤ B * eA := by
      calc |L * (A' - A)| = |L| * |A' - A| := abs_mul _ _
      _ ≤ B * |A' - A| := mul_le_mul_of_nonneg_right hLabs (abs_nonneg (A' - A))
      _ ≤ B * eA := mul_le_mul_of_nonneg_left heA hB0
    linarith
  have hkey : L' / A' - L / A = ((L' - L) * A - L * (A' - A)) / (A' * A) := by
    rw [div_sub_div L' L hA' hA]
    ring
  have hinv : (A' * A)⁻¹ ≤ (a * a)⁻¹ := by
    rw [inv_le_inv₀ hden (mul_pos ha ha)]
    exact hd1
  rw [hkey, abs_div, abs_of_nonneg hden.le]
  refine le_trans (mul_le_mul_of_nonneg_right habs (inv_nonneg.2 hden.le))
    (mul_le_mul_of_nonneg_left hinv
      (add_nonneg (mul_nonneg heL0 hc0) (mul_nonneg hB0 heA0)))

end ConventionCost

section FirstOrderBounds

open Cox DefaultDensity

variable {h : ℝ → ℝ}

private theorem flatDeriv_bound {r T z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) T) :
    |Real.exp (-(r * z)) * -(r * 1)| ≤ |r| * Real.exp (|r| * T) := by
  have hrz : -(r * z) ≤ |r| * T := by
    have h1 : |r * z| ≤ |r| * T := by
      rw [abs_mul, abs_of_nonneg hz.1]
      exact mul_le_mul_of_nonneg_left hz.2 (abs_nonneg r)
    linarith [abs_le.1 h1]
  rw [abs_mul, abs_neg, mul_one, abs_of_nonneg (Real.exp_pos _).le,
    mul_comm (Real.exp (-(r * z))) (|r|)]
  exact mul_le_mul_of_nonneg_left (Real.exp_monotone hrz) (abs_nonneg r)

private theorem annDeriv_bound {h : ℝ → ℝ} (hnn : ∀ s, 0 ≤ h s) {r T hbar z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) T) (hbdd : ∀ s ∈ Set.Icc (0 : ℝ) T, h s ≤ hbar) (hbar0 : 0 ≤ hbar) :
    |(Real.exp (-(r * z)) * -(r * 1)) * hazardSurvival h z
        + Real.exp (-(r * z)) * (-defaultDensity h z)|
      ≤ (|r| + hbar) * Real.exp (|r| * T) := by
  have hS1 : hazardSurvival h z ≤ 1 := hazardSurvival_le_one hnn hz.1
  have hE : Real.exp (-(r * z)) ≤ Real.exp (|r| * T) :=
    Real.exp_monotone (by
      have h1 : |r * z| ≤ |r| * T := by
        rw [abs_mul, abs_of_nonneg hz.1]
        exact mul_le_mul_of_nonneg_left hz.2 (abs_nonneg r)
      linarith [abs_le.1 h1])
  have hAB := abs_add_le ((Real.exp (-(r * z)) * -(r * 1)) * hazardSurvival h z)
    (Real.exp (-(r * z)) * (-defaultDensity h z))
  have hA : |(Real.exp (-(r * z)) * -(r * 1)) * hazardSurvival h z|
      ≤ Real.exp (|r| * T) * |r| := by
    rw [abs_mul, abs_mul, abs_neg, mul_one, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (hazardSurvival_pos h z).le]
    calc Real.exp (-(r * z)) * |r| * hazardSurvival h z
        ≤ Real.exp (|r| * T) * |r| * hazardSurvival h z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (abs_nonneg r))
            (hazardSurvival_pos h z).le
      _ ≤ Real.exp (|r| * T) * |r| * 1 :=
          mul_le_mul_of_nonneg_left hS1 (mul_nonneg (Real.exp_pos _).le (abs_nonneg r))
      _ = Real.exp (|r| * T) * |r| := by ring
  have hhs : h z * hazardSurvival h z ≤ hbar :=
    le_trans (mul_le_mul_of_nonneg_right (hbdd z hz) (hazardSurvival_pos h z).le)
      (le_trans (mul_le_mul_of_nonneg_left hS1 hbar0) (le_of_eq (mul_one hbar)))
  have hB : |Real.exp (-(r * z)) * (-defaultDensity h z)| ≤ Real.exp (|r| * T) * hbar := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Real.exp_pos _).le, defaultDensity,
      abs_of_nonneg (mul_nonneg (hnn z) (hazardSurvival_pos h z).le)]
    calc Real.exp (-(r * z)) * (h z * hazardSurvival h z)
        = (h z * hazardSurvival h z) * Real.exp (-(r * z)) := by
          rw [mul_comm (Real.exp (-(r * z))) (h z * hazardSurvival h z)]
      _ ≤ (h z * hazardSurvival h z) * Real.exp (|r| * T) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg (hnn z) (hazardSurvival_pos h z).le)
      _ ≤ Real.exp (|r| * T) * hbar := by
          refine le_trans (mul_le_mul_of_nonneg_right hhs (Real.exp_pos _).le) ?_
          exact le_of_eq (mul_comm hbar (Real.exp (|r| * T)))
  have hswap : (|r| + hbar) * Real.exp (|r| * T)
      = Real.exp (|r| * T) * |r| + Real.exp (|r| * T) * hbar := by
    rw [add_mul]
    congr 1 <;> rw [mul_comm]
  refine le_trans hAB ?_
  rw [hswap]
  exact add_le_add hA hB

private theorem cdsAnnuity_ge_a0 {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    (r T : ℝ) (hT : 0 ≤ T) :
    Real.exp (-(|r| * T)) * hazardSurvival h T * T ≤ Cox.cdsAnnuity r h T := by
  have h1 : Cox.cdsAnnuity r h T
      = ∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * hazardSurvival h s := rfl
  rw [h1]
  have hexp : ∀ s ∈ Set.Icc (0 : ℝ) T, Real.exp (-(|r| * T)) ≤ Real.exp (-(r * s)) := by
    intro s hs
    refine Real.exp_monotone ?_
    have h2 : |r * s| ≤ |r| * T := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg r)
    linarith [abs_le.1 h2]
  have hInt : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(r * s)) * hazardSurvival h s)
      volume (0 : ℝ) T :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(r * s))).mul
      (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_hazardSurvival
        hh.locallyIntegrable hh.continuousAt).continuousAt)).intervalIntegrable 0 T
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on hT
    (continuous_const.intervalIntegrable (μ := volume) 0 T) hInt
    (fun s hs ↦ mul_le_mul (hexp s hs) (hazardSurvival_antitone hh hnn hs.2)
      (hazardSurvival_pos h T).le (Real.exp_pos _).le))
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_comm (Real.exp (-(|r| * T)) * hazardSurvival h T) T

private theorem cdsAnnuityGrid_ge_a0 {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    (r T δ : ℝ) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ) :
    Real.exp (-(|r| * T)) * hazardSurvival h T * T
      ≤ cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n := by
  have hTend : ∀ i < n, (t (i + 1) : ℝ) ≤ T := fun i hi =>
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  rw [cdsAnnuityGrid]
  calc Real.exp (-(|r| * T)) * hazardSurvival h T * T
      = Real.exp (-(|r| * T)) * hazardSurvival h T
          * ∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) := by
        rw [sum_grid_steps n, hgrid.2.2.1, hgrid.2.1, NNReal.coe_zero, sub_zero]
    _ ≤ ∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * (((t (i + 1) : ℝ) - t i) * hazardSurvival h (t (i + 1) : ℝ)) := by
        have hterm : ∀ i ∈ Finset.range n, Real.exp (-(|r| * T)) * hazardSurvival h T
            * ((t (i + 1) : ℝ) - t i)
            ≤ Real.exp (-(r * (t (i + 1) : ℝ)))
              * (((t (i + 1) : ℝ) - t i) * hazardSurvival h (t (i + 1) : ℝ)) := by
          intro i hi
          have hin : i < n := Finset.mem_range.1 hi
          have hexp : Real.exp (-(|r| * T)) ≤ Real.exp (-(r * (t (i + 1) : ℝ))) := by
            refine Real.exp_monotone ?_
            have h2 : |r * (t (i + 1) : ℝ)| ≤ |r| * T := by
              rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hTend i hin) (abs_nonneg r)
            linarith [abs_le.1 h2]
          have hP : Real.exp (-(|r| * T)) * hazardSurvival h T
              ≤ Real.exp (-(r * (t (i + 1) : ℝ))) * hazardSurvival h (t (i + 1) : ℝ) :=
            mul_le_mul hexp (hazardSurvival_antitone hh hnn (hTend i hin))
              (hazardSurvival_pos h T).le (Real.exp_pos _).le
          refine le_trans (mul_le_mul_of_nonneg_right hP
            (sub_nonneg.2 (NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i))))) ?_
          exact le_of_eq (show (Real.exp (-(r * (t (i + 1) : ℝ)))
              * hazardSurvival h (t (i + 1) : ℝ)) * ((t (i + 1) : ℝ) - t i)
            = Real.exp (-(r * (t (i + 1) : ℝ)))
              * (((t (i + 1) : ℝ) - t i) * hazardSurvival h (t (i + 1) : ℝ)) from by ring)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm

end FirstOrderBounds

end MathFin.Contracts
