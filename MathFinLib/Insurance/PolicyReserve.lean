/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.AnnuityValue
public import MathFinLib.Insurance.SurvivalRelations

/-!
# The discrete net premium reserve and its recursion

The policy reserve of a life insurance on a life aged `x`: the expected present value of the
future benefits less the future premiums, given survival to duration `k`, and the step-to-step
recursion it satisfies, the discrete form of Thiele's equation. The contract is a finite-term
policy of `n` years with a death benefit `b j` paid at the end of year `j + 1` if the life dies in
that year, a premium `π j` paid at the start of year `j + 1` while the life is alive, and a
survival benefit `E` paid at time `n`, all discounted at the factor `v = 1/(1+i)` per year. A
term insurance has `E = 0`; an endowment insurance with sum assured `S` has `b = S` and `E = S`.

The reserve `netReserve` at duration `k` is computed from the survival probabilities `mp_{x+k}` and
the death probabilities `q_{x+k+m}` of the life conditioned to be alive at age `x + k`
(`Insurance/SurvivalModel.lean`), so it is the actuarial present value `E[…∣ X > x + k]` of the
cash flows after `k`. It satisfies

* **the reserve recursion** `(ₖV + πₖ)(1 + i) = q_{x+k} · bₖ + p_{x+k} · ₖ₊₁V`
  (`netReserve_recursion`), the reserve brought forward with interest plus the premium funds the
  death benefit with probability `q_{x+k}` and the next reserve with probability
  `p_{x+k} = 1 − q_{x+k}`, for `k < n` and a life that can reach age `x + k`;
* **the terminal value** `ₙV = E` (`netReserve_self`): nothing, for a term insurance, and the
  endowment `E` for an endowment insurance;
* **the initial value** `₀V = A − prem ä` for the level premium `prem` (`netReserve_zero`), with
  `A` the value of the benefits (`netBenefitValue`) and `ä` the premium annuity
  (`netPremiumAnnuity`), so that `₀V = 0` is the equivalence principle `prem ä = A`, and the net
  premium `prem = A / ä` has a zero initial reserve (`netReserve_zero_of_netPremium`).

## Main definitions

* `netReserve`: the net premium reserve `ₖV` at duration `k` of an `n`-year policy.
* `netBenefitValue`, `netPremiumAnnuity`: the value `A` of the benefits and the premium annuity
  `ä` of a policy at issue.

## Main results

* `netPremiumAnnuity_eq_value`: the premium stream as a life annuity due.
* `netBenefitValue_eq_value`: the protection payments and endowment under the conditional law
  of a life aged `x`.
* `netReserve_recursion`: `(ₖV + πₖ)(1 + i) = q_{x+k} bₖ + p_{x+k} ₖ₊₁V`.
* `netReserve_self`: `ₙV = E`.
* `netReserve_zero_of_netPremium`: `₀V = 0` for the net premium `A / ä`.

## References

* [D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life
  Contingent Risks*][DicksonHardyWaters2013], §7.4 (policy values)
* [Bowers and others, *Actuarial Mathematics*][BowersEtAl], Chapter 8

## Tags

net premium reserve, policy value, Thiele recursion, equivalence principle, term insurance,
endowment insurance, life-contingent, MSC 91G05, JEL G22
-/

@[expose] public section

namespace MathFinLib.SurvivalModel

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The **cash flow of year `m` after duration `k`** of a policy on a life aged `x`, as an actuarial
present value at duration `k`: the death benefit `b (k + m)` discounted over `m + 1` years and
paid with probability `mp_{x+k} · q_{x+k+m}`, less the premium `π (k + m)` discounted over `m` years
and paid with probability `mp_{x+k}`. -/
noncomputable def reserveTerm (P : Measure Ω) (X : Ω → ℝ) (x v : ℝ) (b π : ℕ → ℝ) (k m : ℕ) : ℝ :=
  v ^ (m + 1) * b (k + m) * (survive P X m (x + k) * die P X 1 (x + k + m))
    - v ^ m * π (k + m) * survive P X m (x + k)

/-- The **net premium reserve** `ₖV` at duration `k` of an `n`-year policy on a life aged `x`: the
expected present value, given survival to age `x + k`, of the death benefits `b j`, the survival
benefit `E` at time `n` and, with a minus sign, the premiums `π j`, all discounted at the factor
`v` per year. -/
noncomputable def netReserve (P : Measure Ω) (X : Ω → ℝ) (x v : ℝ) (b π : ℕ → ℝ) (E : ℝ)
    (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n - k), reserveTerm P X x v b π k m
    + v ^ (n - k) * E * survive P X (n - k : ℕ) (x + k)

/-- The **value of the benefits at issue** `A` of an `n`-year policy on a life aged `x`: the death
benefits `b m` and the survival benefit `E`, discounted at the factor `v` per year. -/
noncomputable def netBenefitValue (P : Measure Ω) (X : Ω → ℝ) (x v : ℝ) (b : ℕ → ℝ) (E : ℝ)
    (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, v ^ (m + 1) * b m * (survive P X m x * die P X 1 (x + m))
    + v ^ n * E * survive P X n x

/-- The **premium annuity** `ä` of an `n`-year policy on a life aged `x`: one paid at the start of
each of the `n` years while the life is alive, discounted at the factor `v` per year. -/
noncomputable def netPremiumAnnuity (P : Measure Ω) (X : Ω → ℝ) (x v : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, v ^ m * survive P X m x

/-- The cash flows of the years after the first, from duration `k`, are those from duration
`k + 1`, discounted one year and weighted by the probability `p_{x+k}` of surviving the first. -/
lemma reserveTerm_succ [IsProbabilityMeasure P] (hX : Measurable X) (x v : ℝ) (b π : ℕ → ℝ)
    (k m : ℕ) :
    reserveTerm P X x v b π k (m + 1)
      = v * survive P X 1 (x + k) * reserveTerm P X x v b π (k + 1) m := by
  unfold reserveTerm
  rw [show x + ((k + 1 : ℕ) : ℝ) = x + k + 1 by push_cast; ring, survive_natCast_succ hX,
    show k + (m + 1) = k + 1 + m by omega,
    show x + (k : ℝ) + ((m + 1 : ℕ) : ℝ) = x + k + 1 + m by push_cast; ring]
  ring

/-- The first year's cash flow from duration `k`, for a life that can reach age `x + k`: the
discounted death benefit `v bₖ q_{x+k}` less the premium `πₖ`. -/
lemma reserveTerm_zero [IsProbabilityMeasure P] (hX : Measurable X) {x : ℝ}
    (v : ℝ) (b π : ℕ → ℝ) {k : ℕ} (hxk : P (alive X (x + k)) ≠ 0) :
    reserveTerm P X x v b π k 0 = v * b k * die P X 1 (x + k) - π k := by
  simp only [reserveTerm, Nat.cast_zero, add_zero, pow_zero, pow_one, zero_add,
    survive_zero hX (x + k) hxk]
  ring

/-- **The net premium reserve in terms of the next one**: `ₖV = v (q_{x+k} bₖ + p_{x+k} ₖ₊₁V) − πₖ`,
for `k < n` and a life that can reach age `x + k`. -/
theorem netReserve_eq [IsProbabilityMeasure P] (hX : Measurable X) {x v : ℝ} {b π : ℕ → ℝ}
    {E : ℝ} {n k : ℕ} (hk : k < n) (hxk : P (alive X (x + k)) ≠ 0) :
    netReserve P X x v b π E n k
      = v * (die P X 1 (x + k) * b k + survive P X 1 (x + k) * netReserve P X x v b π E n (k + 1))
        - π k := by
  obtain ⟨N, hN⟩ : ∃ N, n - k = N + 1 := ⟨n - k - 1, by omega⟩
  have hN' : n - (k + 1) = N := by omega
  unfold netReserve
  rw [hN, hN', Finset.sum_range_succ', reserveTerm_zero hX v b π hxk,
    show x + ((k + 1 : ℕ) : ℝ) = x + k + 1 by push_cast; ring]
  simp only [reserveTerm_succ hX, ← Finset.mul_sum, survive_natCast_succ hX]
  ring

/-- **The discrete reserve recursion (Thiele)**: for an `n`-year policy on a life aged `x`, a
discount factor `v` with `v (1 + i) = 1`, a duration `k < n` and a life that can reach age `x + k`,
`(ₖV + πₖ)(1 + i) = q_{x+k} · bₖ + p_{x+k} · ₖ₊₁V`: the reserve brought forward with interest plus
the premium funds the death benefit with probability `q_{x+k}` and the next reserve with the
probability `p_{x+k}` of surviving the year. -/
theorem netReserve_recursion [IsProbabilityMeasure P] (hX : Measurable X) {x v i : ℝ}
    (hv : v * (1 + i) = 1) {b π : ℕ → ℝ} {E : ℝ} {n k : ℕ} (hk : k < n)
    (hxk : P (alive X (x + k)) ≠ 0) :
    (netReserve P X x v b π E n k + π k) * (1 + i)
      = die P X 1 (x + k) * b k + survive P X 1 (x + k) * netReserve P X x v b π E n (k + 1) := by
  rw [netReserve_eq hX hk hxk]
  linear_combination (die P X 1 (x + k) * b k
    + survive P X 1 (x + k) * netReserve P X x v b π E n (k + 1)) * hv

/-- **The terminal value of the reserve**: `ₙV = E`, the survival benefit: nothing for a term
insurance, the sum assured for an endowment insurance. A life that can reach age `x + n` is
assumed. -/
theorem netReserve_self [IsProbabilityMeasure P] (hX : Measurable X) {x : ℝ} (v : ℝ)
    (b π : ℕ → ℝ) (E : ℝ) {n : ℕ} (hxn : P (alive X (x + n)) ≠ 0) :
    netReserve P X x v b π E n n = E := by
  simp only [netReserve, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.cast_zero, one_mul, survive_zero hX (x + n) hxn, mul_one]

/-- **The initial reserve at a level premium** `prem`: `₀V = A − prem ä`, the value of the
benefits less the level premium times the premium annuity. -/
theorem netReserve_zero (P : Measure Ω) (X : Ω → ℝ) (x v prem : ℝ) (b : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    netReserve P X x v b (fun _ ↦ prem) E n 0
      = netBenefitValue P X x v b E n - prem * netPremiumAnnuity P X x v n := by
  unfold netReserve netBenefitValue netPremiumAnnuity reserveTerm
  simp only [Nat.sub_zero, Nat.cast_zero, add_zero, zero_add, Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [show ∑ m ∈ Finset.range n, v ^ m * prem * survive P X m x
    = ∑ m ∈ Finset.range n, prem * (v ^ m * survive P X m x) from
      Finset.sum_congr rfl fun m _ ↦ by ring]
  ring

/-- **The equivalence principle**: the level premium `prem` has a zero initial reserve exactly when
the value of the premiums equals the value of the benefits, `prem ä = A`. -/
theorem netReserve_zero_eq_zero_iff (P : Measure Ω) (X : Ω → ℝ) (x v prem : ℝ) (b : ℕ → ℝ) (E : ℝ)
    (n : ℕ) :
    netReserve P X x v b (fun _ ↦ prem) E n 0 = 0
      ↔ prem * netPremiumAnnuity P X x v n = netBenefitValue P X x v b E n := by
  rw [netReserve_zero, sub_eq_zero, eq_comm]

/-- **The net premium has a zero initial reserve**: the level premium `prem = A / ä`, determined by
the equivalence principle (`net_premium_principle`) when the premium annuity is not zero, has
`₀V = 0`. -/
theorem netReserve_zero_of_netPremium (P : Measure Ω) (X : Ω → ℝ) (x v : ℝ) (b : ℕ → ℝ) (E : ℝ)
    (n : ℕ) (hä : netPremiumAnnuity P X x v n ≠ 0) :
    netReserve P X x v b
      (fun _ ↦ netBenefitValue P X x v b E n / netPremiumAnnuity P X x v n) E n 0 = 0 :=
  (netReserve_zero_eq_zero_iff P X x v _ b E n).2
    ((net_premium_principle _ _ _ hä).2 rfl)


open ProbabilityTheory Contracts
open scoped NNReal

/-- Conditional on the insured being alive at issue, the future lifetime has
survival curve `t ↦ survive P X t x` when the conditioning event has positive
probability. The measure identity itself also holds on a null event. -/
theorem survivalFunction_futureLifetime (P : Measure Ω) (X : Ω → ℝ) (x t : ℝ) :
    survivalFunction (P[|alive X x]) (futureLifetime X x) t = survive P X t x := by
  have ha : alive (futureLifetime X x) t = alive X (x + t) := by
    ext ω
    change t < X ω - x ↔ x + t < X ω
    rw [lt_sub_iff_add_lt, add_comm]
  rw [survivalFunction, ha, survive]

/-- A unit premium paid in advance while the insured is alive is the annuity-due
contract under the conditional law of the remaining lifetime. -/
theorem netPremiumAnnuity_eq_value [IsProbabilityMeasure P] (hX : Measurable X)
    {x : ℝ} (hx : P (alive X x) ≠ 0) (v : ℝ) (D : ℝ≥0 → ℝ) (hD : ∀ k : ℕ, D k = v ^ k)
    (n : ℕ) :
    netPremiumAnnuity P X x v n =
      (lifeAnnuityFlows n).value (P[|alive X x]) (fun t _ ↦ D t)
        (defaultIndicator (futureLifetime X x)) := by
  have : IsProbabilityMeasure (P[|alive X x]) := cond_isProbabilityMeasure hx
  have hτ : Measurable (futureLifetime X x) := hX.sub_const x
  simp only [netPremiumAnnuity, value_lifeAnnuityFlows _ hτ, survivalFunction_futureLifetime, hD]

/-- The actuarial benefit value at issue is the value of the yearly death benefits
and the pure endowment under the conditional law given survival to age `x`.
The deterministic discount curve need only agree at the annual dates. -/
theorem netBenefitValue_eq_value [IsProbabilityMeasure P] (hX : Measurable X)
    {x : ℝ} (hx : P (alive X x) ≠ 0) (v : ℝ) (D : ℝ≥0 → ℝ) (hD : ∀ k : ℕ, D k = v ^ k)
    (b : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    netBenefitValue P X x v b E n =
      (Contract.both
        (payFlows (fun i ↦ ((i + 1 : ℕ) : ℝ≥0))
          (fun i ↦ .mul (.const (b i)) (.sub (.obs () ((i + 1 : ℕ) : ℝ≥0)) (.obs () i))) n)
        (.scale E (pureEndowment n))).value (P[|alive X x]) (fun t _ ↦ D t)
        (defaultIndicator (futureLifetime X x)) := by
  let Q := P[|alive X x]
  let τ := futureLifetime X x
  have hτ : Measurable τ := hX.sub_const x
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hx
  have hS : ∀ u : ℝ≥0, Q.real {ω | τ ω ≤ u} = 1 - survive P X u x := fun u ↦ by
    rw [real_le_eq_one_sub_survivalFunction hτ]
    exact congrArg (1 - ·) (survivalFunction_futureLifetime P X x u)
  simp only [netBenefitValue, Contract.value_eq_integral, Contract.pathPV_both, pathPV_payFlows,
    Contract.pathPV_scale, pureEndowment, Contract.pathPV_pay, Payoff.eval, scenarioAt]
  have hi (i : ℕ) := ((integrable_sub_defaultIndicator (Q := Q) hτ ((i + 1 : ℕ) : ℝ≥0) i).const_mul
    (b i)).const_mul (D ((i + 1 : ℕ) : ℝ≥0))
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ hi i)
      (((integrable_one_sub_defaultIndicator (Q := Q) hτ n).const_mul (D n)).const_mul E),
    integral_finsetSum _ fun i _ ↦ hi i, integral_const_mul, integral_const_mul,
    integral_one_sub_defaultIndicator Q hτ, hD, NNReal.coe_natCast, survivalFunction_futureLifetime]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, integral_sub (integrable_defaultIndicator hτ _)
      (integrable_defaultIndicator hτ _),
      integral_defaultIndicator (S := fun t ↦ survive P X t x) hτ hS,
      integral_defaultIndicator (S := fun t ↦ survive P X t x) hτ hS,
      hD, NNReal.coe_natCast, NNReal.coe_natCast,
      Nat.cast_add, Nat.cast_one, survive_add_eq_mul hX x k.cast_nonneg zero_le_one, die]
    ring
  · ring

end MathFinLib.SurvivalModel
