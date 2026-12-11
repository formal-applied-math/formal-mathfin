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
(`value_cdsBuyerAccrual_sub`, `hasDerivAt_value_cdsBuyerAccrual`; CS01 is this finite
difference in the spread, with `Δ = 1/10000` one instance), for a nonzero risky annuity the mark
of a contract struck at `K` against the par spread is `(par − K) · annuity`
(`value_cdsBuyerAccrual_mark`, the grid form of eq. (16.6)), and the jump-to-default number,
the value of the protection paid at immediate default
(`value_cdsProtectionAtDefault_immediate`, `(1 − R) · D 0`) less the marked contract value, is
`(1 − R) · (D 0 − losses) + s · annuity`
(`value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual`). Under the
Cox default time the value theorems apply with the hypotheses discharged
(`value_cdsBuyerAccrual_coxDefaultTime`).

The discretisation error of the payment grid (Calc. 16.6, eq. (16.5)): on grids of `[0, T]` of
mesh at most `δ` under a continuous nonnegative hazard, the grid legs stay within an explicit
constant times `δ` of the continuous legs (`abs_cdsLossesGrid_sub_le`,
`abs_cdsAnnuityGrid_sub_le`, from the Riemann–Stieltjes error bound of
`Models/Credit/DefaultTimeMesh.lean`) and the accrual correction stays within `(δ/2)` times the
grid losses (`abs_cdsAccrualGrid_le`, a termwise sum bound). The text's spread-level leading
constant `rδ/2` for the relative error under the accrual convention is an approximation these
bounds do not derive.

## Main definitions

* `cdsAccrualLeg`, `cdsAccrualGrid`, `cdsRiskyAnnuityGrid`, `cdsPremiumLegAccrual`,
  `cdsBuyerAccrual`, `cdsParSpreadGridAccrual`.

## Main results

* `pathPV_cdsAccrualLeg` — the accrual leg's pathwise PV: the discounted half-period spread
  at each jump of the default indicator.
* `value_cdsAccrualLeg`, `value_cdsPremiumLegAccrual`, `value_cdsBuyerAccrual`,
  `value_cdsBuyerAccrual_eq_zero_iff` — the accrual convention priced.
* `value_cdsBuyerAccrual_sub`, `hasDerivAt_value_cdsBuyerAccrual`,
  `value_cdsBuyerAccrual_mark` — CS01 and the upfront mark of eq. (16.6).
* `value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual` — Def. 16.9: the contract after
  immediate default less the marked contract.
* `value_cdsBuyerAccrual_coxDefaultTime` — the value theorems instantiated at the Cox default
  time.
* `abs_cdsLossesGrid_sub_le`, `abs_cdsAnnuityGrid_sub_le`, `abs_cdsAccrualGrid_le` — the
  discretisation error of the grid legs is first order in the mesh.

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

/-- Along a scenario `σ` whose observation at `u` is the default indicator `σ () u`, the accrual
leg pays `∑ D(tᵢ₊₁) · s (tᵢ₊₁ − tᵢ)/2 · (σ () tᵢ₊₁ − σ () tᵢ)`. -/
theorem pathPV_cdsAccrualLeg (D : ℝ≥0 → ℝ) (σ : Scenario Unit) (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    (cdsAccrualLeg t s n).pathPV D σ
      = ∑ i ∈ Finset.range n, D (t (i + 1)) *
          (s * (((t (i + 1) : ℝ) - t i) / 2) * (σ () (t (i + 1)) - σ () (t i))) := by
  simp [cdsAccrualLeg, pathPV_payFlows, Payoff.eval]

section Value

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {τ : Ω → ℝ} {S : ℝ → ℝ}

private theorem integrable_pathPV_cdsAccrualLeg (hτ : Measurable τ) (D : ℝ≥0 → ℝ)
    (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (cdsAccrualLeg t s n).pathPV D (scenarioAt (defaultIndicator τ) ω)) Q := by
  simp only [pathPV_cdsAccrualLeg]
  exact integrable_finsetSum _ fun i _ ↦
    ((integrable_sub_defaultIndicator hτ (t (i + 1)) (t i)).const_mul _).const_mul _

private theorem integrable_pathPV_cdsPremiumLegAccrual (hτ : Measurable τ) (D : ℝ≥0 → ℝ)
    (t : ℕ → ℝ≥0) (s : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (cdsPremiumLegAccrual t s n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := by
  have h1 : Integrable (fun ω ↦ (cdsPremiumLeg t s n).pathPV D
      (scenarioAt (defaultIndicator τ) ω)) Q := integrable_pathPV_cdsPremiumLeg hτ D t s n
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
  simp only [Contract.value_eq_integral, pathPV_cdsAccrualLeg, scenarioAt, cdsAccrualGrid,
    Finset.mul_sum]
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
      (scenarioAt (defaultIndicator τ) ω)) Q := integrable_pathPV_cdsPremiumLeg hτ D t s n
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

section Cox

open MathFin.Cox

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {h : ℝ → ℝ}

/-- **The buyer's accrual CDS under the Cox default time**: the protection buyer's CDS with the
accrual convention on the grid `t`, priced against the default time built from a unit-exponential
clock `ξ` by inverting the cumulative hazard of a continuous positive intensity `h` with divergent
cumulative hazard, is worth `(1 − R)` times the grid losses of the hazard curve less `s` times
its grid risky annuity — the accrual-convention counterpart of `value_cdsBuyer_coxDefaultTime`,
and the instantiation that discharges the value section's `hτ`/`hS` hypotheses. -/
theorem value_cdsBuyerAccrual_coxDefaultTime (hh : Continuous h) (hpos : ∀ s, 0 < h s)
    (hdiv : Filter.Tendsto (cumHazard h) Filter.atTop Filter.atTop) {ξ : Ω → ℝ}
    (hξmeas : Measurable ξ) (hξlaw : Measure.map ξ μ = expMeasure 1) (D : ℝ≥0 → ℝ)
    (t : ℕ → ℝ≥0) (s R : ℝ) (n : ℕ) :
    (cdsBuyerAccrual t s R n).value μ (fun t _ ↦ D t) (defaultIndicator (coxDefaultTime h ξ))
      = (1 - R) * cdsLossesGrid D (hazardSurvival h) t n
        - s * cdsRiskyAnnuityGrid D (hazardSurvival h) t n :=
  value_cdsBuyerAccrual (measurable_coxDefaultTime hh hpos hξmeas)
    (measureReal_coxDefaultTime_le hh hpos hdiv hξmeas hξlaw) D t s R n

end Cox

/-- **The buyer's accrual CDS is affine in the spread**: moving the spread from `s` to `s'`
changes the value by `−(s' − s)` times the grid risky annuity. This is the formal content behind
CS01 (Bagaria ch. 16, Def. 16.8): CS01 is this finite difference in the spread, and `Δ = 1/10000`
(one basis point) is one instance. -/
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
grid risky annuity — the upfront that settles against the running spread. The hypothesis `hA`
(a nonzero grid risky annuity) is needed because the par spread divides by it. -/
theorem value_cdsBuyerAccrual_mark (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (K R : ℝ)
    (n : ℕ) (hA : cdsRiskyAnnuityGrid D S t n ≠ 0) :
    (cdsBuyerAccrual t K R n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = (cdsParSpreadGridAccrual D S t R n - K) * cdsRiskyAnnuityGrid D S t n := by
  rw [value_cdsBuyerAccrual hτ hS, cdsParSpreadGridAccrual]
  field_simp

/-- **The protection paid at immediate default is worth `(1 − R) · D 0`.** Against the default
indicator of a time that is `0` on every path, the protection leg paid at the default time
(`cdsProtectionAtDefault`) pays `(1 − R)` discounted at `0`, so under a probability measure it is
worth `(1 − R) · D 0` for any horizon `T`. -/
theorem value_cdsProtectionAtDefault_immediate (Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : ℝ≥0 → ℝ) (T : ℝ≥0) (R : ℝ) :
    (cdsProtectionAtDefault T R).value Q (fun t _ ↦ D t) (defaultIndicator fun _ : Ω ↦ (0 : ℝ))
      = (1 - R) * D 0 := by
  rw [value_cdsProtectionAtDefault]
  congr 1
  simp [Set.indicator]

/-- **Jump to default of the protection buyer, through the contracts** (Bagaria ch. 16, Def. 16.9):
the value of the position just after default minus its value just before. Just after an immediate
default the buyer holds the protection paid at the default time, worth `(1 − R) · D 0`
(`value_cdsProtectionAtDefault_immediate`; `D 0` is the discount at the default date); just before
it holds the marked contract `cdsBuyerAccrual`, worth `(1 − R) · losses − s · risky annuity`
(`value_cdsBuyerAccrual`). The difference is `(1 − R) · (D 0 − losses) + s · risky annuity`, which
is `(1 − R) · (1 − losses) + s · annuity` when `D 0 = 1`. The post-default value is the
protection-at-default contract alone: the grid legs of the buyer's contract are not evaluated
there. -/
theorem value_cdsProtectionAtDefault_immediate_sub_cdsBuyerAccrual (hτ : Measurable τ)
    (hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - S u) (D : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (s R : ℝ)
    (n : ℕ) (T : ℝ≥0) :
    (cdsProtectionAtDefault T R).value Q (fun t _ ↦ D t) (defaultIndicator fun _ : Ω ↦ (0 : ℝ))
      - (cdsBuyerAccrual t s R n).value Q (fun t _ ↦ D t) (defaultIndicator τ)
      = (1 - R) * (D 0 - cdsLossesGrid D S t n) + s * cdsRiskyAnnuityGrid D S t n := by
  rw [value_cdsProtectionAtDefault_immediate, value_cdsBuyerAccrual hτ hS]
  ring

end Value

/-! ### The discretisation error of the payment grid

Bagaria ch. 16, Calc. 16.6 (eq. (16.5)) reads the cost of paying quarterly against the
continuous fair spread as first order in the accrual period. On the library's grid legs the
discretisation error is first order in the mesh, by the Riemann–Stieltjes error bound of
`DefaultTimeMesh.lean`: the grid legs stay within an explicit constant times the mesh `δ` of the
continuous legs. -/

section ConventionCost

open Cox DefaultDensity

variable {h : ℝ → ℝ}

/-- The hazard survival function is nonincreasing for a continuous nonnegative hazard. -/
theorem hazardSurvival_antitone {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    {u v : ℝ} (huv : u ≤ v) : hazardSurvival h v ≤ hazardSurvival h u := by
  have hint : IntervalIntegrable h volume u v := hh.intervalIntegrable u v
  have hint0 : IntervalIntegrable h volume 0 u := hh.intervalIntegrable 0 u
  have hsplit : cumulativeIntensity h u + ∫ x in u..v, h x = cumulativeIntensity h v := by
    rw [show cumulativeIntensity h u = ∫ x in (0:ℝ)..u, h x from rfl,
      show cumulativeIntensity h v = ∫ x in (0:ℝ)..v, h x from rfl]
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

/-- On a cell `[t i, t (i + 1)]` of a grid of mesh at most `δ`, a function differentiable on the
cell with derivative bounded by `K` moves by at most `K · δ` between the right end of the cell and
any point of it. -/
private theorem abs_sub_le_of_osc {g g' : ℝ → ℝ} {K T δ : ℝ} {t : ℕ → ℝ≥0} {n : ℕ}
    (hgrid : IsGridOfMesh t n T δ) {i : ℕ} (hi : i < n)
    (hd : ∀ z ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ)), HasDerivAt g (g' z) z)
    (hb : ∀ z ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ)), |g' z| ≤ K)
    (s : ℝ) (hs : s ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ))) :
    |g ((t (i + 1) : ℝ)) - g s| ≤ K * δ := by
  have hTend : (t (i + 1) : ℝ) ≤ T :=
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  have hmem : ∀ z ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ)), z ∈ Set.Icc (0 : ℝ) T := fun z hz ↦
    ⟨le_trans (NNReal.coe_nonneg _) hz.1, le_trans hz.2 hTend⟩
  have hseg (p q : ℝ) (hpq : p ≤ q) (hp : p ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ)))
      (hq : q ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ))) (w : ℝ)
      (hw : w ∈ Set.Icc p q) : |g w - g p| ≤ K * (w - p) := by
    have hmem2 : ∀ z ∈ Set.Icc p q, z ∈ Set.Icc ((t i : ℝ)) ((t (i + 1) : ℝ)) := fun z hz ↦
      ⟨le_trans hp.1 hz.1, le_trans hz.2 hq.2⟩
    have hcont : ContinuousOn g (Set.Icc p q) := fun z hz ↦
      (hd z (hmem2 z hz)).continuousAt.continuousWithinAt
    have hIco : ∀ z ∈ Set.Ico p q, z ∈ Set.Icc p q := fun z hz ↦ ⟨hz.1, le_of_lt hz.2⟩
    have hbound := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
      (fun z hz ↦ (hd z (hmem2 z (hIco z hz))).hasDerivWithinAt)
      (fun z hz ↦ hb z (hmem2 z (hIco z hz))) w hw
    simpa [Real.norm_eq_abs] using hbound
  obtain ⟨hs1, hs2⟩ := hs
  have hD0 : 0 ≤ (t (i + 1) : ℝ) - t i :=
    sub_nonneg.2 (NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i)))
  have hδ0 : 0 ≤ δ := le_trans hD0 (hgrid.2.2.2 i hi)
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hb s ⟨hs1, hs2⟩)
  rcases le_total s (t (i + 1) : ℝ) with hxy | hxy
  · have hstep := hseg s (t (i + 1) : ℝ) hxy ⟨hs1, hs2⟩
      ⟨NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i)), le_refl _⟩
      (t (i + 1) : ℝ) ⟨hxy, le_refl _⟩
    refine le_trans hstep (mul_le_mul_of_nonneg_left ?_ hK)
    calc (t (i + 1) : ℝ) - s ≤ (t (i + 1) : ℝ) - t i := by linarith
    _ ≤ δ := hgrid.2.2.2 i hi
  · have hstep := hseg (t (i + 1) : ℝ) s hxy ⟨NNReal.coe_le_coe.2 (hgrid.1 (Nat.le_succ i)),
      le_refl _⟩ ⟨hs1, hs2⟩ s ⟨hxy, le_refl _⟩
    rw [abs_sub_comm (g (t (i + 1) : ℝ)) (g s)]
    refine le_trans hstep (mul_le_mul_of_nonneg_left (le_trans (sub_nonpos.2 hs2) hδ0) hK)

/-- **The grid losses are within `K · δ` of the continuous losses** on a grid of `[0, T]` of mesh
at most `δ`, for a flat discount derivative bounded by `K` on `[0, T]`: the discretisation error
of the Riemann–Stieltjes sum is first order in the mesh (Bagaria ch. 16, Calc. 16.6). The bound
`K` is on the discount's derivative `|r| · e^{−r z}`; with `K = |r| · e^{|r| T}` this is
`|cdsLossesGrid − Cox.cdsLosses| ≤ |r| e^{|r| T} δ`. -/
theorem abs_cdsLossesGrid_sub_le {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    (r T δ K : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T, |r| * Real.exp (-(r * z)) ≤ K) :
    |cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      - Cox.cdsLosses r h T| ≤ K * δ := by
  have hb' (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) T) : |Real.exp (-(r * z)) * -(r * 1)| ≤ K := by
    rw [abs_mul, abs_neg, mul_one, abs_of_pos (Real.exp_pos _)]
    linarith [hb z hz]
  have hTend : ∀ i < n, (t (i + 1) : ℝ) ≤ T := fun i hi ↦
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  have key := abs_sum_mul_integral_sub_integral_le (g := fun s : ℝ ↦ Real.exp (-(r * s)))
    (f := DefaultDensity.defaultDensity h) (by fun_prop)
    (DefaultDensity.continuous_defaultDensity hh)
    (t := fun i ↦ (t i : ℝ)) (fun i j hij ↦ NNReal.coe_le_coe.2 (hgrid.1 hij)) n
    (fun i hi s hs ↦ abs_sub_le_of_osc hgrid hi
      (fun z _ ↦ (((hasDerivAt_id z).const_mul r).neg).exp)
      (fun z hz ↦ hb' z ⟨le_trans (NNReal.coe_nonneg (t i)) hz.1, le_trans hz.2 (hTend i hi)⟩)
      s hs)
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
        abs_of_nonneg (DefaultDensity.defaultDensity_nonneg hnn s),
      DefaultDensity.integral_defaultDensity_zero hh]
    linarith [hazardSurvival_pos h T]
  have hK0 : 0 ≤ K := le_trans (by positivity) (hb 0 ⟨le_rfl, hT⟩)
  calc |cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      - Cox.cdsLosses r h T|
      = |(∑ i ∈ Finset.range n, Real.exp (-(r * (t (i + 1) : ℝ)))
          * ∫ s in (t i : ℝ)..(t (i + 1) : ℝ), DefaultDensity.defaultDensity h s)
        - (∫ s in (0 : ℝ)..T, Real.exp (-(r * s)) * DefaultDensity.defaultDensity h s)| := by
        rw [hsum, hint]
    _ ≤ K * δ * ∫ s in (0:ℝ)..T, |DefaultDensity.defaultDensity h s| := key
    _ ≤ K * δ := (mul_le_mul_of_nonneg_left hbound (mul_nonneg hK0 hδ)).trans_eq (by ring)

/-- **The grid annuity is within `K · δ · T` of the continuous annuity** on a grid of `[0, T]` of
mesh at most `δ`, for a discount-times-survival derivative bounded by `K` on `[0, T]`: the same
first-order discretisation error, for the premium leg's kernel. With
`K = (|r| + h̄) e^{|r| T}` (the derivative bound of `e^{−rs} S(s)` for `0 ≤ h ≤ h̄` on
`[0, T]`) this
is `|cdsAnnuityGrid − Cox.cdsAnnuity| ≤ (|r| + h̄) e^{|r| T} δ T`. -/
theorem abs_cdsAnnuityGrid_sub_le {h : ℝ → ℝ} (hh : Continuous h)
    (r T δ K : ℝ) (hT : 0 ≤ T) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) T, |(Real.exp (-(r * z)) * -(r * 1)) * hazardSurvival h z
        + Real.exp (-(r * z)) * (-defaultDensity h z)| ≤ K) :
    |cdsAnnuityGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n
      - Cox.cdsAnnuity r h T| ≤ K * δ * T := by
  have hTend : ∀ i < n, (t (i + 1) : ℝ) ≤ T := fun i hi ↦
    hgrid.2.2.1 ▸ NNReal.coe_le_coe.2 (hgrid.1 (Nat.succ_le_of_lt hi))
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hb T ⟨hT, le_refl _⟩)
  have key := abs_sum_mul_integral_sub_integral_le
    (g := fun s : ℝ ↦ Real.exp (-(r * s)) * hazardSurvival h s) (f := fun _ : ℝ ↦ (1 : ℝ))
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(r * s))).mul
      (continuous_iff_continuousAt.2 fun _ ↦
        (hasDerivAt_hazardSurvival hh.locallyIntegrable hh.continuousAt).continuousAt))
    continuous_const
    (t := fun i ↦ (t i : ℝ)) (fun i j hij ↦ NNReal.coe_le_coe.2 (hgrid.1 hij)) n
    (fun i hi s hs ↦
      abs_sub_le_of_osc hgrid hi
        (fun z _ ↦ HasDerivAt.mul (((hasDerivAt_id z).const_mul r).neg).exp
          (hasDerivAt_hazardSurvival hh.locallyIntegrable hh.continuousAt))
        (fun z hz ↦ hb z ⟨le_trans (NNReal.coe_nonneg (t i)) hz.1,
          le_trans hz.2 (hTend i hi)⟩)
        s hs)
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
    _ ≤ K * δ * ∫ s in (0:ℝ)..T, |(1 : ℝ)| := key
    _ = K * δ * T := by rw [hone]

/-- **The grid accrual is at most half a period's worth of the grid losses**: on a grid of mesh
at most `δ`, `|cdsAccrualGrid| ≤ (δ/2) · cdsLossesGrid` for a nonincreasing survival function —
the accrual correction is first order in the mesh, one half-period's spread on the defaulting
path. -/
theorem abs_cdsAccrualGrid_le {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ s, 0 ≤ h s)
    (r T δ : ℝ) {t : ℕ → ℝ≥0} {n : ℕ} (hgrid : IsGridOfMesh t n T δ) :
    |cdsAccrualGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n|
      ≤ δ / 2 * cdsLossesGrid (fun u : ℝ≥0 ↦ Real.exp (-(r * u))) (hazardSurvival h) t n := by
  have hSneg : ∀ i < n, 0 ≤ hazardSurvival h (t i : ℝ) - hazardSurvival h (t (i + 1) : ℝ) :=
    fun i hi ↦ sub_nonneg.2 (hazardSurvival_antitone hh hnn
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

end ConventionCost


end MathFin.Contracts
