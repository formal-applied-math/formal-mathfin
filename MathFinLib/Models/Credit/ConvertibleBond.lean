/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Contracts.Instruments.FixedIncome
public import MathFinLib.Models.Binomial.MertonAmericanCallTree
public import MathFinLib.Models.Credit.HazardCurve
public import MathFinLib.Models.Rates.ZCB
public import MathFinLib.Pricing.DiscreteMarket
public import MathFinLib.Probability.Laws.FiniteWeights
public import MathFinLib.Probability.Martingales.TimeChange
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Tactic.DeriveFintype

/-!
# Callable convertible bonds on the binomial tree with default

A zero-coupon convertible bond pays its face at maturity. The holder may exchange it for `κ` shares
at any step. The issuer may call it at the price `C`, and the holder of a called bond takes the
larger of `C` and the shares. The issuer may also default: the stock then falls to zero and the bond
pays a recovery `R`.

**The tree.** In each step the stock moves up by `u`, down by `d`, or the issuer defaults. With `r`
the rate and `λ` the default intensity, both per step, the probabilities are

`p_u = (e^r − d e^{−λ}) / (u − d)`, `p_d = (u e^{−λ} − e^r) / (u − d)` and `1 − e^{−λ}`

(`CreditMove.prob`; [HullOFOD11eSlides], ch. 27 slide 19; [MilanovKounchev2012], Table 2). The up
and down probabilities are the survival probability `e^{−λ}` times those of the default-free tree at
the rate `r + λ`. So the rollback is the default-free one at the rate `r + λ`, plus a recovery leg
(`creditOnePeriodPrice_eq`).

**The recursion.** With `Q₁` the rollback, `Q₂` the call price and `Q₃` the conversion value, a node
before maturity is worth `max (min Q₁ Q₂) Q₃` (`convertibleBondPrice`).

**The game.** The recursion is the value of a game between the holder, who chooses a stopping time
`τ`, and the issuer, who chooses a stopping time `σ`. The bond for a pair `(τ, σ)` is a contract
with one payment (`ConvertibleTerms.contract`), valued in the market `creditMarket` at the
hazard-adjusted law. The rules `conversionTime` and `callTime` are a saddle point, and the value
there is `convertibleBondPrice` (`convertibleBondPrice_saddle`, `convertibleGameValue_optimal`).
This is Dynkin's game with the holder's payment on ties ([Kifer2013], (2.10) and (3.1)). The proof
is a submartingale argument on the paths of the tree.

The market has three states per step and two assets, so its pricing measure is not unique. The
default intensity is an input. For `0 < d < e^{r+λ} < u` and `λ > 0`, and a physical law of
i.i.d. draws in which all three moves are possible, the hazard-adjusted law is a pricing
measure (`isPricingMeasure_creditPathLaw`).

**Without the call.** Let `0 < d < e^{r+λ} < u`, `λ ≥ 0`, `κ > 0` and `R ≥ 0`. The bond is worth at
most the straight defaultable bond plus `κ` American calls struck at `F / κ`, on the default-free
tree at the rate `r + λ`, whatever the call price (`convertibleBondPrice_le_bond_add_americanCall`).
It is worth exactly that when also `r + λ ≥ 0`, `F ≥ 0`, the stock price is non-negative and the
call price is out of reach before maturity (`convertibleBondPrice_eq_bond_add_americanCall`).

One step is one unit of time. For steps of length `Δt`, `r` and `λ` are the yearly numbers times
`Δt`. The bond pays no coupon, the stock pays no dividend, and the holder has no put.

## Main definitions

* `CreditMove`, `CreditMove.factor`, `CreditMove.prob`, `CreditMove.stepLaw`: one step of the tree,
  what it does to the stock, and its law.
* `creditOnePeriodPrice`: the rollback, by state prices.
* `ConvertibleTerms`, `convertibleBondPrice`: the terms of the bond and its tree value.
* `defaultableBondPrice`: the straight bond.
* `creditSpot`, `creditMarket`, `creditPathLaw`: the stock, the market and its risk-neutral law.
* `ConvertibleSettled`, `convertibleSettlement`, `ConvertibleTerms.settlementPayoff`: when the bond
  is settled and what it then pays.
* `ConvertibleTerms.contract`, `convertibleGameValue`: the bond and its value for a pair of stopping
  times.
* `conversionTime`, `callTime`: the rules of the holder and the issuer.

## Main results

* `CreditMove.prob_up`, `CreditMove.prob_down`: the up and down probabilities are the survival
  probability times those of the default-free tree at the rate `r + λ`.
* `creditOnePeriodPrice_eq`: the rollback is the default-free one at the rate `r + λ` plus a
  recovery leg.
* `ratio_mul_le_convertibleBondPrice`, `convertibleBondPrice_succ_le`: the bond is worth at least
  its conversion value and, before maturity, at most what a call pays.
* `convertibleBondPrice_eq_of_call_le`: forced conversion, before maturity the bond is worth the
  shares when they are worth at least the call price.
* `defaultableBondPrice_succ`: the straight bond satisfies the same one-period recursion.
* `pathAdaptedAt_creditSpot`: the stock after `n` moves is a function of those moves.
* `isPricingMeasure_creditPathLaw`: the hazard-adjusted law prices the market.
* `isStoppingTime_conversionTime`, `isStoppingTime_callTime`: both rules are stopping times.
* `convertibleBondPrice_saddle`, `convertibleGameValue_optimal`: the tree value is the value of the
  game.
* `convertibleGameValue_straight`: with nothing to convert into and neither side acting, the value
  of the game is `defaultableBondPrice`.
* `convertibleBondPrice_eq_bond_add_americanCall`, `convertibleBondPrice_le_bond_add_americanCall`:
  the straight bond plus American calls.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives, 11th edition, lecture
  slides*][HullOFOD11eSlides], ch. 27 slides 18 to 22 (§27.4 of the book): the tree with default,
  the probabilities and the node rule
* [K. Milanov and O. Kounchev, *Binomial tree model for convertible bond pricing within equity to
  credit risk framework*][MilanovKounchev2012], Table 2
* [Y. Kifer, *Dynkin's games and Israeli options*][Kifer2013], (2.9), (2.10) and (3.1)

## Tags

convertible bond, callable bond, conversion, default intensity, recovery, binomial tree, Dynkin
game, Israeli option, stopping time, saddle point, MSC 91G20, MSC 91G40, MSC 60G40, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Finset Contracts
open scoped NNReal ENNReal

/-! ### One step of the tree with default -/

/-- One step of the tree with default: the stock moves up, moves down, or the issuer defaults. -/
inductive CreditMove
  /-- The stock is multiplied by `u`. -/
  | up
  /-- The stock is multiplied by `d`. -/
  | down
  /-- The issuer defaults and the stock falls to zero. -/
  | default
  deriving DecidableEq

namespace CreditMove

instance : Inhabited CreditMove := ⟨up⟩

instance : Fintype CreditMove := ⟨{up, down, default}, fun m ↦ by cases m <;> simp⟩

instance : MeasurableSpace CreditMove := ⊤

instance : DiscreteMeasurableSpace CreditMove := ⟨fun _ ↦ trivial⟩

/-- A sum over the three moves. -/
private lemma sum_eq (f : CreditMove → ℝ) : ∑ m, f m = f up + f down + f default := by
  rw [show (univ : Finset CreditMove) = {up, down, default} from rfl]
  simp [add_assoc]

/-- What a move multiplies the stock by; a default sends it to zero. -/
def factor (u d : ℝ) : CreditMove → ℝ
  | up => u
  | down => d
  | default => 0

/-- The risk-neutral probabilities of the three moves at the per-step rate `r` and default
intensity `lam`: `p_u = (e^r − d e^{−λ})/(u − d)`, `p_d = (u e^{−λ} − e^r)/(u − d)` and
`1 − e^{−λ}` for a default. They are probabilities when `d < e^{r+λ} < u` and `λ ≥ 0`. Outside that
range a number can be negative, and at `u = d` the first two are `0` by Lean's division by zero. -/
noncomputable def prob (u d r lam : ℝ) : CreditMove → ℝ
  | up => (Real.exp r - d * Real.exp (-lam)) / (u - d)
  | down => (u * Real.exp (-lam) - Real.exp r) / (u - d)
  | default => 1 - Real.exp (-lam)

variable {u d r lam : ℝ}

/-- **Survival times the default-free tree at the rate `r + λ`**, up move:
`p_u = e^{−λ} · crrUpProb u d (r + λ)`. -/
lemma prob_up : prob u d r lam up = Real.exp (-lam) * crrUpProb u d (r + lam) := by
  rw [prob, crrUpProb,
    show Real.exp r = Real.exp (-lam) * Real.exp (r + lam) by rw [← Real.exp_add]; ring_nf]
  ring

/-- Survival times the default-free tree at the rate `r + λ`, down move:
`p_d = e^{−λ} · (1 − crrUpProb u d (r + λ))`. -/
lemma prob_down (hud : u ≠ d) :
    prob u d r lam down = Real.exp (-lam) * (1 - crrUpProb u d (r + lam)) := by
  have : u - d ≠ 0 := sub_ne_zero.2 hud
  rw [prob, crrUpProb,
    show Real.exp r = Real.exp (-lam) * Real.exp (r + lam) by rw [← Real.exp_add]; ring_nf]
  field_simp
  ring

/-- The three probabilities sum to one. -/
private lemma sum_prob (hud : d < u) : ∑ m, prob u d r lam m = 1 := by
  rw [sum_eq, prob_up, prob_down hud.ne', prob]
  ring

/-- The expected growth of the stock over one step is `e^r`, defaults included. -/
private lemma sum_prob_mul_factor (hud : d < u) :
    ∑ m, prob u d r lam m * factor u d m = Real.exp r := by
  rw [sum_eq, prob_up, prob_down hud.ne',
    show Real.exp r = Real.exp (-lam) * Real.exp (r + lam) by rw [← Real.exp_add]; ring_nf,
    ← crrUpProb_mul_up_add_of_lt u d (r + lam) hud]
  simp only [factor]
  ring

/-- Under no-arbitrage at the rate `r + λ` and `λ ≥ 0` the three numbers are non-negative. -/
private lemma prob_nonneg (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam) (m : CreditMove) :
    0 ≤ prob u d r lam m := by
  have hq := crrUpProb_mem_Ioo hna
  cases m with
  | up => rw [prob_up]; exact mul_nonneg (Real.exp_pos _).le hq.1.le
  | down =>
    rw [prob_down hna.d_lt_u.ne']
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hq.2.le)
  | default => exact sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hlam))

/-- With `λ > 0` all three moves have positive probability. -/
private lemma prob_pos (hna : BinomialNoArb u d (r + lam)) (hlam : 0 < lam) (m : CreditMove) :
    0 < prob u d r lam m := by
  have hq := crrUpProb_mem_Ioo hna
  cases m with
  | up => rw [prob_up]; exact mul_pos (Real.exp_pos _) hq.1
  | down => rw [prob_down hna.d_lt_u.ne']; exact mul_pos (Real.exp_pos _) (sub_pos.2 hq.2)
  | default => exact sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam))

/-- The risk-neutral law of one step: mass `prob u d r lam m` on the move `m`. It is a probability
measure when `d < e^{r+λ} < u` and `λ ≥ 0`; elsewhere a number can be negative; it then counts as
mass `0`, and the measure need not be a probability measure. -/
noncomputable def stepLaw (u d r lam : ℝ) : Measure CreditMove :=
  Measure.ofWeights univ (prob u d r lam)

private lemma isProbabilityMeasure_stepLaw (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (stepLaw u d r lam) :=
  Measure.isProbabilityMeasure_ofWeights (fun m _ ↦ prob_nonneg hna hlam m) (sum_prob hna.d_lt_u)

private lemma stepLaw_real_singleton (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    (m : CreditMove) : (stepLaw u d r lam).real {m} = prob u d r lam m := by
  rw [measureReal_def, stepLaw, Measure.ofWeights_singleton,
    ENNReal.toReal_ofReal (prob_nonneg hna hlam m)]

end CreditMove

/-- The one-period price in the tree with default: state-price pricing of `Vu` after an up move,
`Vd` after a down move and the recovery `R` on default, at the state prices
`e^{−r} · CreditMove.prob`. It is a price when `d < e^{r+λ} < u` and `λ ≥ 0`; elsewhere the state
prices can be negative or, at `u = d`, meaningless. -/
noncomputable def creditOnePeriodPrice (u d r lam Vu Vd R : ℝ) : ℝ :=
  statePricePricing univ (fun m ↦ Real.exp (-r) * CreditMove.prob u d r lam m)
    fun | .up => Vu | .down => Vd | .default => R

variable {u d r lam : ℝ}

/-- **The hazard-adjusted rollback is the default-free one at the rate `r + λ`, plus the
recovery leg** `e^{−r}(1 − e^{−λ}) R`. -/
theorem creditOnePeriodPrice_eq (hud : u ≠ d) (Vu Vd R : ℝ) :
    creditOnePeriodPrice u d r lam Vu Vd R
      = binomialOptionPriceOnePeriod u d (r + lam) Vu Vd
        + Real.exp (-r) * (1 - Real.exp (-lam)) * R := by
  rw [creditOnePeriodPrice, statePricePricing_eq_riskNeutral, CreditMove.sum_eq,
    CreditMove.prob_up, CreditMove.prob_down hud, binomialOptionPriceOnePeriod_eq_formula,
    neg_add, Real.exp_add, CreditMove.prob]
  ring

/-! ### The convertible bond and its recursion -/

/-- The terms of a zero-coupon convertible bond. -/
structure ConvertibleTerms where
  /-- The number of shares received on conversion. -/
  ratio : ℝ
  /-- The amount redeemed at maturity. -/
  face : ℝ
  /-- The price at which the issuer may call the bond before maturity. -/
  call : ℝ
  /-- The amount received at the end of the step in which the issuer defaults. -/
  recovery : ℝ

/-- The value of a convertible bond with `n` steps to go at the stock price `S`. At maturity it is
the larger of conversion and face. Before, with `Q₁` the rollback, `Q₂` the call price and `Q₃` the
conversion value, it is `max (min Q₁ Q₂) Q₃`. As for `creditOnePeriodPrice`, it is a price when
`d < e^{r+λ} < u` and `λ ≥ 0`. -/
noncomputable def convertibleBondPrice (u d r lam : ℝ) (b : ConvertibleTerms) : ℕ → ℝ → ℝ
  | 0, S => max (b.ratio * S) b.face
  | n + 1, S =>
    max (min (creditOnePeriodPrice u d r lam (convertibleBondPrice u d r lam b n (S * u))
      (convertibleBondPrice u d r lam b n (S * d)) b.recovery) b.call) (b.ratio * S)

variable (b : ConvertibleTerms)

/-- The bond is worth at least its conversion value. -/
theorem ratio_mul_le_convertibleBondPrice (n : ℕ) (S : ℝ) :
    b.ratio * S ≤ convertibleBondPrice u d r lam b n S := by
  cases n with
  | zero => exact le_max_left _ _
  | succ n => exact le_max_right _ _

/-- Before maturity the bond is worth at most what a call pays: the call price, or the conversion
value if that is larger. -/
theorem convertibleBondPrice_succ_le (n : ℕ) (S : ℝ) :
    convertibleBondPrice u d r lam b (n + 1) S ≤ max b.call (b.ratio * S) :=
  max_le_max_right _ (min_le_right _ _)

/-- **Forced conversion**: before maturity, at a stock price where the shares are worth at least the
call price, the bond is worth the shares. -/
theorem convertibleBondPrice_eq_of_call_le (n : ℕ) {S : ℝ} (hS : b.call ≤ b.ratio * S) :
    convertibleBondPrice u d r lam b (n + 1) S = b.ratio * S :=
  le_antisymm ((convertibleBondPrice_succ_le b n S).trans_eq (max_eq_right hS))
    (ratio_mul_le_convertibleBondPrice b _ S)

/-! ### The straight bond, and the bond that is never called -/

/-- The straight defaultable bond with `n` steps to go: face on survival, recovery at the end of the
step of default, at the discount factors `zcbPrice` of the rate `r` and the survival probabilities
`survivalFromIntensity` of the constant hazard `lam`. -/
noncomputable def defaultableBondPrice (r lam face recovery : ℝ) (n : ℕ) : ℝ :=
  zcbPrice r 0 n * survivalFromIntensity (fun _ ↦ lam) n * face
    + recovery * ∑ i ∈ range n, zcbPrice r 0 (i + 1)
        * (survivalFromIntensity (fun _ ↦ lam) i - survivalFromIntensity (fun _ ↦ lam) (i + 1))

private lemma zcbPrice_from_zero (t : ℝ) : zcbPrice r 0 t = Real.exp (-(r * t)) := by
  rw [zcbPrice_eq_formula, constantRateFactor, sub_zero]

/-- The straight bond satisfies the same one-period recursion, with no option in it. -/
theorem defaultableBondPrice_succ (hud : u ≠ d) (face recovery : ℝ) (n : ℕ) :
    defaultableBondPrice r lam face recovery (n + 1)
      = creditOnePeriodPrice u d r lam (defaultableBondPrice r lam face recovery n)
        (defaultableBondPrice r lam face recovery n) recovery := by
  rw [creditOnePeriodPrice_eq hud, binomialOptionPriceOnePeriod_eq_formula]
  have hterm (i : ℕ) : Real.exp (-(r * ((i + 1 : ℕ) + 1)))
      * (Real.exp (-(lam * (i + 1 : ℕ))) - Real.exp (-(lam * ((i + 1 : ℕ) + 1))))
      = Real.exp (-(r + lam)) * (Real.exp (-(r * (i + 1)))
        * (Real.exp (-(lam * i)) - Real.exp (-(lam * (i + 1))))) := by
    simp only [mul_sub, ← Real.exp_add]
    push_cast
    ring_nf
  have hface : Real.exp (-(r * (n + 1 : ℕ))) * Real.exp (-(lam * (n + 1 : ℕ)))
      = Real.exp (-(r + lam)) * (Real.exp (-(r * n)) * Real.exp (-(lam * n))) := by
    simp only [← Real.exp_add]
    push_cast
    ring_nf
  simp only [defaultableBondPrice, survivalFromIntensity_const_exp, zcbPrice_from_zero,
    sum_range_succ' _ n, hterm, hface, ← mul_sum]
  simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Straight bond plus `ratio` American calls struck at `face / ratio`, on the default-free tree at
the rate `r + λ`. -/
private noncomputable def bondPlusCall (u d r lam : ℝ) (b : ConvertibleTerms) (n : ℕ) (S : ℝ) :
    ℝ :=
  defaultableBondPrice r lam b.face b.recovery n
    + b.ratio * americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) n S

private lemma bondPlusCall_zero (hκ : 0 < b.ratio) (S : ℝ) :
    bondPlusCall u d r lam b 0 S = max (b.ratio * S) b.face := by
  have h : b.ratio * (S - b.face / b.ratio) = b.ratio * S - b.face := by field_simp
  simp only [bondPlusCall, defaultableBondPrice, americanPrice_zero,
      survivalFromIntensity_const_exp,
    zcbPrice_from_zero, mul_max_of_nonneg _ _ hκ.le, h, mul_zero]
  rw [← max_add_add_left]
  simp

private lemma bondPlusCall_succ (hna : BinomialNoArb u d (r + lam)) (hr : 0 ≤ r + lam)
    (hκ : 0 < b.ratio) (hF : 0 ≤ b.face) (n : ℕ) (S : ℝ) :
    bondPlusCall u d r lam b (n + 1) S
      = creditOnePeriodPrice u d r lam (bondPlusCall u d r lam b n (S * u))
        (bondPlusCall u d r lam b n (S * d)) b.recovery := by
  simp only [bondPlusCall, americanCallPrice_eq_binomialPrice hna hr (div_nonneg hF hκ.le),
    binomialPrice_succ_eq_onePeriod, defaultableBondPrice_succ hna.d_lt_u.ne',
    creditOnePeriodPrice_eq hna.d_lt_u.ne', binomialOptionPriceOnePeriod_eq_formula]
  ring

private lemma creditOnePeriodPrice_bondPlusCall_le (hud : d < u) (hκ : 0 < b.ratio) (n : ℕ)
    (S : ℝ) :
    creditOnePeriodPrice u d r lam (bondPlusCall u d r lam b n (S * u))
      (bondPlusCall u d r lam b n (S * d)) b.recovery ≤ bondPlusCall u d r lam b (n + 1) S := by
  have h := mul_le_mul_of_nonneg_left (le_max_right (max (S - b.face / b.ratio) 0)
    (binomialOptionPriceOnePeriod u d (r + lam)
      (americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) n (S * u))
      (americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) n (S * d)))) hκ.le
  simp only [bondPlusCall, americanPrice_succ, defaultableBondPrice_succ hud.ne',
    creditOnePeriodPrice_eq hud.ne', binomialOptionPriceOnePeriod_eq_formula] at h ⊢
  linarith

private lemma creditOnePeriodPrice_mono (hna : BinomialNoArb u d (r + lam)) {Vu Vu' Vd Vd' R : ℝ}
    (hu : Vu ≤ Vu') (hd : Vd ≤ Vd') :
    creditOnePeriodPrice u d r lam Vu Vd R ≤ creditOnePeriodPrice u d r lam Vu' Vd' R := by
  rw [creditOnePeriodPrice_eq hna.d_lt_u.ne', creditOnePeriodPrice_eq hna.d_lt_u.ne']
  exact add_le_add_left (binomialOptionPriceOnePeriod_mono hna hu hd) _

private lemma onePeriod_ratio_mul (hud : d < u) (κ S : ℝ) :
    binomialOptionPriceOnePeriod u d r (κ * (S * u)) (κ * (S * d)) = κ * S := by
  have h := crrUpProb_mul_up_add_of_lt u d r hud
  rw [binomialOptionPriceOnePeriod_eq_formula]
  linear_combination (Real.exp (-r) * κ * S) * h + κ * S * exp_neg_mul_exp r

private lemma ratio_mul_le_bondPlusCall (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    (hκ : 0 < b.ratio) (hR : 0 ≤ b.recovery) (n : ℕ) (S : ℝ) :
    b.ratio * S ≤ bondPlusCall u d r lam b n S := by
  induction n generalizing S with
  | zero => rw [bondPlusCall_zero b hκ]; exact le_max_left _ _
  | succ n ih =>
    refine le_trans ?_ (creditOnePeriodPrice_bondPlusCall_le b hna.d_lt_u hκ n S)
    rw [creditOnePeriodPrice_eq hna.d_lt_u.ne']
    have hleg : 0 ≤ Real.exp (-r) * (1 - Real.exp (-lam)) * b.recovery :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hlam)))) hR
    calc b.ratio * S = binomialOptionPriceOnePeriod u d (r + lam) (b.ratio * (S * u))
          (b.ratio * (S * d)) := (onePeriod_ratio_mul hna.d_lt_u _ _).symm
      _ ≤ _ := (binomialOptionPriceOnePeriod_mono hna (ih _) (ih _)).trans
          (le_add_of_nonneg_right hleg)

/-- **A callable convertible is worth at most the straight bond plus `ratio` American calls** struck
at `face / ratio`, the calls being priced on the default-free tree at the rate `r + λ`. -/
theorem convertibleBondPrice_le_bond_add_americanCall (hna : BinomialNoArb u d (r + lam))
    (hlam : 0 ≤ lam) (hκ : 0 < b.ratio) (hR : 0 ≤ b.recovery) (n : ℕ) (S : ℝ) :
    convertibleBondPrice u d r lam b n S
      ≤ defaultableBondPrice r lam b.face b.recovery n
        + b.ratio * americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) n S := by
  change _ ≤ bondPlusCall u d r lam b n S
  induction n generalizing S with
  | zero => exact (bondPlusCall_zero b hκ S).ge
  | succ n ih =>
    refine max_le ((min_le_left _ _).trans ?_)
      (ratio_mul_le_bondPlusCall b hna hlam hκ hR _ S)
    exact (creditOnePeriodPrice_mono hna (ih _) (ih _)).trans
      (creditOnePeriodPrice_bondPlusCall_le b hna.d_lt_u hκ n S)

private lemma bondPlusCall_le (hna : BinomialNoArb u d (r + lam)) (hr : 0 ≤ r + lam)
    (hκ : 0 < b.ratio) (hF : 0 ≤ b.face) (n : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    bondPlusCall u d r lam b n S
      ≤ defaultableBondPrice r lam b.face b.recovery n + b.ratio * S := by
  induction n generalizing S with
  | zero =>
    rw [bondPlusCall_zero b hκ]
    have : 0 ≤ b.ratio * S := mul_nonneg hκ.le hS
    simp only [defaultableBondPrice, survivalFromIntensity_const_exp, zcbPrice_from_zero]
    simp [hF, this]
  | succ n ih =>
    rw [bondPlusCall_succ b hna hr hκ hF, defaultableBondPrice_succ hna.d_lt_u.ne']
    refine (creditOnePeriodPrice_mono hna (ih (mul_nonneg hS hna.u_pos.le))
      (ih (mul_nonneg hS hna.d_pos.le))).trans_eq ?_
    have h := onePeriod_ratio_mul (r := r + lam) hna.d_lt_u b.ratio S
    simp only [creditOnePeriodPrice_eq hna.d_lt_u.ne', binomialOptionPriceOnePeriod_eq_formula]
      at h ⊢
    linear_combination h

/-- **A convertible that is never called is the straight bond plus `ratio` American calls** struck
at `face / ratio`. The call price is out of reach when at every number `m ≥ 1` of steps to go it
is at least the straight bond plus the conversion value at the highest node. At maturity there is no
call, so `m = 0` is not constrained. -/
theorem convertibleBondPrice_eq_bond_add_americanCall (hna : BinomialNoArb u d (r + lam))
    (hlam : 0 ≤ lam) (hr : 0 ≤ r + lam) (hκ : 0 < b.ratio) (hF : 0 ≤ b.face)
    (hR : 0 ≤ b.recovery) (n : ℕ) {S : ℝ} (hS : 0 ≤ S)
    (hcall : ∀ m, 1 ≤ m → m ≤ n → defaultableBondPrice r lam b.face b.recovery m
      + b.ratio * (S * u ^ (n - m)) ≤ b.call) :
    convertibleBondPrice u d r lam b n S
      = defaultableBondPrice r lam b.face b.recovery n
        + b.ratio * americanPrice u d (r + lam) (fun x ↦ max (x - b.face / b.ratio) 0) n S := by
  change _ = bondPlusCall u d r lam b n S
  induction n generalizing S with
  | zero => exact (bondPlusCall_zero b hκ S).symm
  | succ n ih =>
    have hu := hna.u_pos.le
    have hup : ∀ m, 1 ≤ m → m ≤ n → defaultableBondPrice r lam b.face b.recovery m
        + b.ratio * (S * u * u ^ (n - m)) ≤ b.call := fun m h1 hm ↦ by
      have := hcall m h1 (by omega)
      rwa [show n + 1 - m = n - m + 1 by omega, pow_succ', ← mul_assoc S] at this
    rw [convertibleBondPrice, ih (mul_nonneg hS hu) hup,
      ih (mul_nonneg hS hna.d_pos.le) fun m h1 hm ↦ le_trans (by
        have := hna.d_lt_u.le
        gcongr) (hup m h1 hm),
      ← bondPlusCall_succ b hna hr hκ hF, min_eq_left, max_eq_left]
    · exact ratio_mul_le_bondPlusCall b hna hlam hκ hR _ S
    · refine (bondPlusCall_le b hna hr hκ hF (n + 1) hS).trans ?_
      simpa using hcall (n + 1) (by omega) le_rfl

/-! ### The market with default -/

/-- The stock after `n` moves: `S₀` times the factors, so zero from a default on. -/
noncomputable def creditSpot (S₀ u d : ℝ) (n : ℕ) (ω : ℕ → CreditMove) : ℝ :=
  S₀ * ∏ i ∈ range n, (ω i).factor u d

private lemma creditSpot_update_succ (S₀ u d : ℝ) (n : ℕ) (ω : ℕ → CreditMove) (m : CreditMove) :
    creditSpot S₀ u d (n + 1) (Function.update ω n m) = creditSpot S₀ u d n ω * m.factor u d := by
  rw [creditSpot, creditSpot, prod_range_succ, Function.update_self, mul_assoc]
  congr 2
  exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_range.1 hi).ne]

/-- The stock after `n` moves is a function of those moves. -/
lemma pathAdaptedAt_creditSpot (S₀ u d : ℝ) (n : ℕ) :
    PathAdaptedAt n (creditSpot S₀ u d n) := fun ω ω' h ↦ by
  rw [creditSpot, creditSpot, prod_congr rfl fun i hi ↦ by rw [h i (mem_range.1 hi)]]

/-- **The market with default**, one unit of time per step, under a physical law `P` of the moves:
the stock `creditSpot` and the money market `e^{r n}` after `n` steps as numéraire. -/
noncomputable def creditMarket (P : Measure (ℕ → CreditMove)) (S₀ u d r : ℝ) :
    Market Unit (ℕ → CreditMove) :=
  DiscreteMarket.ofTimeChange P flipFiltration (Nat.floor_mono (R := ℝ≥0))
    (fun _ ↦ creditSpot S₀ u d) (fun n ↦ Real.exp (r * n)) (fun _ ↦ Real.exp_pos _) fun _ n ↦
      stronglyMeasurable_flipFiltration_iff.2 (pathAdaptedAt_creditSpot S₀ u d n)

/-- The risk-neutral law of the moves: independent draws from `CreditMove.stepLaw`. When that is not
a probability measure, the infinite product is the zero measure. -/
noncomputable def creditPathLaw (u d r lam : ℝ) : Measure (ℕ → CreditMove) :=
  Measure.infinitePi fun _ ↦ CreditMove.stepLaw u d r lam

/-- **The hazard-adjusted law is a pricing measure of the market with default**, when
`0 < d < e^{r+λ} < u` and `λ > 0`, for any physical law of i.i.d. draws in which all three
moves are possible. The deflated stock is a martingale because `p_u u + p_d d = e^r`. -/
theorem isPricingMeasure_creditPathLaw (hna : BinomialNoArb u d (r + lam)) (hlam : 0 < lam)
    (ν : Measure CreditMove) [IsProbabilityMeasure ν] (hν : ∀ m, 0 < ν {m}) (S₀ : ℝ) (T : ℝ≥0) :
    (creditMarket (Measure.infinitePi fun _ ↦ ν) S₀ u d r).IsPricingMeasure T
      (creditPathLaw u d r lam) := by
  have := CreditMove.isProbabilityMeasure_stepLaw hna hlam.le
  have : IsProbabilityMeasure (creditPathLaw u d r lam) := by unfold creditPathLaw; infer_instance
  have hdefl : (fun t ↦ (creditMarket (Measure.infinitePi fun _ ↦ ν) S₀ u d r).deflated () t)
      = fun (t : ℝ≥0) ω ↦ Real.exp (-(r * ⌊t⌋₊)) * creditSpot S₀ u d ⌊t⌋₊ ω := by
    funext t ω
    simp only [Market.deflated, creditMarket, DiscreteMarket.ofTimeChange, Real.exp_neg,
      div_eq_inv_mul]
  have hM : Martingale
      (fun t ↦ (creditMarket (Measure.infinitePi fun _ ↦ ν) S₀ u d r).deflated () t)
      (creditMarket (Measure.infinitePi fun _ ↦ ν) S₀ u d r).𝓕 (creditPathLaw u d r lam) := by
    rw [hdefl]
    refine (martingale_infinitePi_of_oneStep (CreditMove.stepLaw u d r lam)
      (M := fun (n : ℕ) ω ↦ Real.exp (-(r * n)) * creditSpot S₀ u d n ω)
      (fun n ↦ (pathAdaptedAt_creditSpot S₀ u d n).const_mul _) fun n ω ↦ ?_).indexComap
        (Nat.floor_mono (R := ℝ≥0))
    have h := CreditMove.sum_prob_mul_factor (r := r) (lam := lam) hna.d_lt_u
    calc _ = Real.exp (-(r * (n + 1 : ℕ))) * creditSpot S₀ u d n ω
          * ∑ m, CreditMove.prob u d r lam m * m.factor u d := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [creditSpot_update_succ, CreditMove.stepLaw_real_singleton hna hlam.le]
          ring
      _ = _ := by
          rw [h, mul_right_comm, ← Real.exp_add]
          push_cast
          ring_nf
  have hpos (m : CreditMove) : 0 < CreditMove.stepLaw u d r lam {m} := by
    rw [CreditMove.stepLaw, Measure.ofWeights_singleton]
    exact ENNReal.ofReal_pos.2 (CreditMove.prob_pos hna hlam m)
  exact ⟨inferInstance,
    trim_flipFiltration_absolutelyContinuous (map_flips_absolutelyContinuous _ hν _),
    trim_flipFiltration_absolutelyContinuous (map_flips_absolutelyContinuous _ hpos _),
    fun ⟨⟩ ↦ martingale_min_of_martingale hM T⟩

/-! ### The bond as a contract, for a conversion time and a call time -/

/-- The bond is settled by step `n`: it has matured (`N ≤ n`), been converted (`τ ≤ n`), been called
(`σ ≤ n`), or the issuer has defaulted in one of the first `n` moves. -/
def ConvertibleSettled (N : ℕ) (τ σ : (ℕ → CreditMove) → WithTop ℕ) (n : ℕ)
    (ω : ℕ → CreditMove) : Prop :=
  N ≤ n ∨ τ ω ≤ n ∨ σ ω ≤ n ∨ ∃ i < n, ω i = .default

/-- The first step at which the bond is settled. -/
noncomputable def convertibleSettlement (N : ℕ) (τ σ : (ℕ → CreditMove) → WithTop ℕ)
    (ω : ℕ → CreditMove) : ℕ :=
  sInf {n | ConvertibleSettled N τ σ n ω}

open Classical in
/-- What the holder receives when the bond is settled at step `n`: the recovery after a default, the
larger of conversion and face at maturity, the shares on a conversion, and the larger of the call
price and the shares on a call. A conversion on the step of a call counts as a conversion. -/
noncomputable def ConvertibleTerms.settlementPayoff (b : ConvertibleTerms) (N : ℕ)
    (τ : (ℕ → CreditMove) → WithTop ℕ) (n : ℕ) (ω : ℕ → CreditMove) : Payoff Unit :=
  if ∃ i < n, ω i = .default then .const b.recovery
  else if n = N then .max (.mul (.const b.ratio) (.obs () n)) (.const b.face)
  else if τ ω ≤ n then .mul (.const b.ratio) (.obs () n)
  else .max (.const b.call) (.mul (.const b.ratio) (.obs () n))

/-- The bond along the path `ω` when the holder converts at `τ` and the issuer calls at `σ`: one
payment, at the settlement step. -/
noncomputable def ConvertibleTerms.contract (b : ConvertibleTerms) (N : ℕ)
    (τ σ : (ℕ → CreditMove) → WithTop ℕ) (ω : ℕ → CreditMove) : Contract Unit :=
  .pay (convertibleSettlement N τ σ ω) (b.settlementPayoff N τ (convertibleSettlement N τ σ ω) ω)

/-- The value of the bond in the market with default when the holder converts at `τ` and the issuer
calls at `σ`. The physical law does not enter a value; the risk-neutral one stands in its place. The
number is a value when `d < e^{r+λ} < u`, `λ ≥ 0`, and `τ` and `σ` are stopping times of
`flipFiltration`. When `creditPathLaw` is the zero measure it is `0`. A rule that looks ahead is not
excluded by the definition. -/
noncomputable def convertibleGameValue (S₀ u d r lam : ℝ) (b : ConvertibleTerms) (N : ℕ)
    (τ σ : (ℕ → CreditMove) → WithTop ℕ) : ℝ :=
  HasCashflows.valueOf (creditPathLaw u d r lam)
    (creditMarket (creditPathLaw u d r lam) S₀ u d r).deflator
    (creditMarket (creditPathLaw u d r lam) S₀ u d r).asset (b.contract N τ σ)

/-- The holder's rule: convert at the first step where the bond is worth its conversion value. -/
noncomputable def conversionTime (S₀ u d r lam : ℝ) (b : ConvertibleTerms) (N : ℕ) :
    (ℕ → CreditMove) → WithTop ℕ :=
  hittingAfter (fun n ω ↦ convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω)
    - b.ratio * creditSpot S₀ u d n ω) (Set.Iic 0) 0

/-- The issuer's rule: call at the first step where the bond is worth what a call pays. -/
noncomputable def callTime (S₀ u d r lam : ℝ) (b : ConvertibleTerms) (N : ℕ) :
    (ℕ → CreditMove) → WithTop ℕ :=
  hittingAfter (fun n ω ↦ max b.call (b.ratio * creditSpot S₀ u d n ω)
    - convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω)) (Set.Iic 0) 0

private lemma isStoppingTime_of_pathAdapted {X : ℕ → (ℕ → CreditMove) → ℝ}
    (hX : ∀ n, PathAdaptedAt n (X n)) :
    IsStoppingTime flipFiltration (hittingAfter X (Set.Iic 0) 0) :=
  Adapted.isStoppingTime_hittingAfter
    (fun n ↦ (stronglyMeasurable_flipFiltration_iff.2 (hX n)).measurable) measurableSet_Iic

variable {S₀ : ℝ} {N : ℕ} {τ σ : (ℕ → CreditMove) → WithTop ℕ}

/-- The conversion rule looks at the moves made so far only. -/
theorem isStoppingTime_conversionTime :
    IsStoppingTime flipFiltration (conversionTime S₀ u d r lam b N) :=
  isStoppingTime_of_pathAdapted fun n ω ω' h ↦ by
    simp only [pathAdaptedAt_creditSpot S₀ u d n ω ω' h]

/-- The call rule looks at the moves made so far only. -/
theorem isStoppingTime_callTime : IsStoppingTime flipFiltration (callTime S₀ u d r lam b N) :=
  isStoppingTime_of_pathAdapted fun n ω ω' h ↦ by
    simp only [pathAdaptedAt_creditSpot S₀ u d n ω ω' h]

private lemma settled_iff_of_agree (hτ : IsStoppingTime flipFiltration τ)
    (hσ : IsStoppingTime flipFiltration σ) {n k : ℕ} (hnk : n ≤ k)
    {ω ω' : ℕ → CreditMove} (h : ∀ i < k, ω i = ω' i) :
    ConvertibleSettled N τ σ n ω ↔ ConvertibleSettled N τ σ n ω' := by
  have hdef : (∃ i < n, ω i = .default) ↔ ∃ i < n, ω' i = .default :=
    exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [h i (hi.trans_le hnk)]
  rw [ConvertibleSettled, ConvertibleSettled, hτ.le_iff_of_agree hnk h, hσ.le_iff_of_agree hnk h,
    hdef]

private lemma settled_settlement (ω : ℕ → CreditMove) :
    ConvertibleSettled N τ σ (convertibleSettlement N τ σ ω) ω :=
  Nat.sInf_mem (s := {n | ConvertibleSettled N τ σ n ω}) ⟨N, .inl le_rfl⟩

private lemma ConvertibleSettled.mono {n k : ℕ} (hnk : n ≤ k) {ω : ℕ → CreditMove}
    (h : ConvertibleSettled N τ σ n ω) : ConvertibleSettled N τ σ k ω := by
  have hc : (n : WithTop ℕ) ≤ k := WithTop.coe_le_coe.2 hnk
  exact h.imp (·.trans hnk) (.imp (·.trans hc) (.imp (·.trans hc)
    fun ⟨i, hi, hd⟩ ↦ ⟨i, hi.trans_le hnk, hd⟩))

private lemma settlement_le {n : ℕ} {ω : ℕ → CreditMove} (h : ConvertibleSettled N τ σ n ω) :
    convertibleSettlement N τ σ ω ≤ n := Nat.sInf_le h

open Classical in
/-- The amount the settlement payoff pays along the path. -/
private noncomputable def settlementAmount (S₀ u d : ℝ) (b : ConvertibleTerms) (N : ℕ)
    (τ : (ℕ → CreditMove) → WithTop ℕ) (n : ℕ) (ω : ℕ → CreditMove) : ℝ :=
  if ∃ i < n, ω i = .default then b.recovery
  else if n = N then max (b.ratio * creditSpot S₀ u d n ω) b.face
  else if τ ω ≤ n then b.ratio * creditSpot S₀ u d n ω
  else max b.call (b.ratio * creditSpot S₀ u d n ω)

private lemma settlementAmount_of_agree (hτ : IsStoppingTime flipFiltration τ) {n k : ℕ}
    (hnk : n ≤ k) {ω ω' : ℕ → CreditMove} (h : ∀ i < k, ω i = ω' i) :
    settlementAmount S₀ u d b N τ n ω = settlementAmount S₀ u d b N τ n ω' := by
  have hdef : (∃ i < n, ω i = .default) ↔ ∃ i < n, ω' i = .default :=
    exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [h i (hi.trans_le hnk)]
  simp only [settlementAmount, hdef, hτ.le_iff_of_agree hnk h,
    pathAdaptedAt_creditSpot S₀ u d n ω ω' fun i hi ↦ h i (hi.trans_le hnk)]

open Classical in
/-- The discounted payment once the bond is settled, and the discounted `convertibleBondPrice`
before. -/
private noncomputable def bondProcess (S₀ u d r lam : ℝ) (b : ConvertibleTerms) (N : ℕ)
    (τ σ : (ℕ → CreditMove) → WithTop ℕ) (n : ℕ) (ω : ℕ → CreditMove) : ℝ :=
  if ConvertibleSettled N τ σ n ω then
    Real.exp (-(r * convertibleSettlement N τ σ ω))
      * settlementAmount S₀ u d b N τ (convertibleSettlement N τ σ ω) ω
  else Real.exp (-(r * n)) * convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω)

private lemma settlement_eq_of_agree (hτ : IsStoppingTime flipFiltration τ)
    (hσ : IsStoppingTime flipFiltration σ) {n : ℕ} {ω ω' : ℕ → CreditMove}
    (h : ∀ i < n, ω i = ω' i) (hs : ConvertibleSettled N τ σ n ω) :
    convertibleSettlement N τ σ ω = convertibleSettlement N τ σ ω' := by
  have hs' := (settled_iff_of_agree hτ hσ le_rfl h).1 hs
  exact le_antisymm
    (settlement_le ((settled_iff_of_agree hτ hσ (settlement_le hs') h).2 (settled_settlement ω')))
    (settlement_le ((settled_iff_of_agree hτ hσ (settlement_le hs) h).1 (settled_settlement ω)))

private lemma pathAdaptedAt_bondProcess (hτ : IsStoppingTime flipFiltration τ)
    (hσ : IsStoppingTime flipFiltration σ) (n : ℕ) :
    PathAdaptedAt n (bondProcess S₀ u d r lam b N τ σ n) := fun ω ω' h ↦ by
  have hiff := settled_iff_of_agree (N := N) hτ hσ le_rfl h
  by_cases hs : ConvertibleSettled N τ σ n ω
  · rw [bondProcess, bondProcess, ite_eq_left hs, ite_eq_left (hiff.1 hs),
      ← settlement_eq_of_agree hτ hσ h hs, settlementAmount_of_agree b hτ (settlement_le hs) h]
  · rw [bondProcess, bondProcess, ite_eq_right hs, ite_eq_right (mt hiff.2 hs),
      pathAdaptedAt_creditSpot S₀ u d n ω ω' h]

private lemma convertibleGameValue_eq :
    convertibleGameValue S₀ u d r lam b N τ σ
      = ∫ ω, bondProcess S₀ u d r lam b N τ σ N ω ∂creditPathLaw u d r lam := by
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hs : ConvertibleSettled N τ σ N ω := .inl le_rfl
  simp only [bondProcess, ite_eq_left hs]
  rw [show HasCashflows.pathPV _ _ (b.contract N τ σ ω) = Contract.pathPV _ _ _ from rfl,
    ConvertibleTerms.contract, Contract.pathPV_pay]
  congr 1
  · simp [Market.deflator, creditMarket, DiscreteMarket.ofTimeChange, Real.exp_neg]
  · simp only [ConvertibleTerms.settlementPayoff, settlementAmount]
    split_ifs <;>
      simp [Payoff.eval, scenarioAt, creditMarket, DiscreteMarket.ofTimeChange]

/-- Averaging one more move raises the process, so the first value is below every later mean. -/
private lemma le_integral_of_oneStep (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    {M : ℕ → (ℕ → CreditMove) → ℝ} (hM : ∀ n, PathAdaptedAt n (M n))
    (hstep : ∀ n ω, M n ω
      ≤ ∑ m, CreditMove.prob u d r lam m * M (n + 1) (Function.update ω n m))
    (N : ℕ) (ω₀ : ℕ → CreditMove) : M 0 ω₀ ≤ ∫ ω, M N ω ∂creditPathLaw u d r lam := by
  have := CreditMove.isProbabilityMeasure_stepLaw hna hlam
  have hsub := submartingale_infinitePi_of_oneStep (CreditMove.stepLaw u d r lam) hM
    fun n ω ↦ by simpa only [CreditMove.stepLaw_real_singleton hna hlam] using hstep n ω
  have h := hsub.setIntegral_le N.zero_le MeasurableSet.univ
  simp only [setIntegral_univ] at h
  have h0 : ∫ ω, M 0 ω ∂(Measure.infinitePi fun _ ↦ CreditMove.stepLaw u d r lam) = M 0 ω₀ := by
    rw [show M 0 = fun _ ↦ M 0 ω₀ from funext fun ω ↦ hM 0 _ _ (by simp)]
    simp
  unfold creditPathLaw
  exact h0.ge.trans h

private lemma bondProcess_step_settled (hud : d < u) (hτ : IsStoppingTime flipFiltration τ)
    (hσ : IsStoppingTime flipFiltration σ) {n : ℕ} {ω : ℕ → CreditMove}
    (hs : ConvertibleSettled N τ σ n ω) :
    ∑ m, CreditMove.prob u d r lam m
        * bondProcess S₀ u d r lam b N τ σ (n + 1) (Function.update ω n m)
      = bondProcess S₀ u d r lam b N τ σ n ω := by
  have h (m : CreditMove) : bondProcess S₀ u d r lam b N τ σ (n + 1) (Function.update ω n m)
      = bondProcess S₀ u d r lam b N τ σ n ω := by
    have hag : ∀ i < n, ω i = Function.update ω n m i := fun i hi ↦ by
      rw [Function.update_of_ne hi.ne]
    have hs' := (settled_iff_of_agree hτ hσ le_rfl hag).1 hs
    rw [bondProcess, bondProcess, ite_eq_left hs, ite_eq_left (hs'.mono n.le_succ),
      ← settlement_eq_of_agree hτ hσ hag hs, settlementAmount_of_agree b hτ (settlement_le hs) hag]
  simp only [h, ← sum_mul, CreditMove.sum_prob hud, one_mul]

/-- At a step before which the bond was not settled, the process carries the discounted payment if
the bond is settled there, and its discounted price if not. -/
private lemma bondProcess_of_not_settled_before {n : ℕ} {ω : ℕ → CreditMove}
    (hf : ∀ j < n, ¬ ConvertibleSettled N τ σ j ω) :
    bondProcess S₀ u d r lam b N τ σ n ω = Real.exp (-(r * n)) *
      open Classical in
      if ConvertibleSettled N τ σ n ω then settlementAmount S₀ u d b N τ n ω
      else convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω) := by
  rw [bondProcess]
  split_ifs with hs
  · rw [le_antisymm (settlement_le hs) (Nat.le_of_not_lt fun h ↦ hf _ h (settled_settlement ω))]
  · rfl

private lemma mem_of_hittingAfter_le {X : ℕ → (ℕ → CreditMove) → ℝ} {n : ℕ} {ω : ℕ → CreditMove}
    (hf : ∀ j < n, ¬ hittingAfter X (Set.Iic 0) 0 ω ≤ j)
    (h : hittingAfter X (Set.Iic 0) 0 ω ≤ n) : X n ω ≤ 0 := by
  obtain ⟨j, hj, hX⟩ := hittingAfter_le_iff.1 h
  rcases hj.2.lt_or_eq with hlt | rfl
  · exact absurd (hittingAfter_le_of_mem hj.1 hX) (hf j hlt)
  · exact hX

/-- With the holder's rule the process never falls below the price, whatever the issuer does. -/
private lemma le_bondProcess {n : ℕ} (hn : n ≤ N) {ω : ℕ → CreditMove}
    (hf : ∀ j < n, ¬ ConvertibleSettled N (conversionTime S₀ u d r lam b N) σ j ω)
    (hd : ¬ ∃ i < n, ω i = .default) :
    Real.exp (-(r * n)) * convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω)
      ≤ bondProcess S₀ u d r lam b N (conversionTime S₀ u d r lam b N) σ n ω := by
  rw [bondProcess_of_not_settled_before b hf]
  gcongr
  split_ifs with hs
  · rw [settlementAmount, ite_eq_right hd]
    split_ifs with hN hτ
    · rw [hN, Nat.sub_self, convertibleBondPrice]
    · exact sub_nonpos.1 (mem_of_hittingAfter_le (fun j hj h ↦ hf j hj (.inr (.inl h))) hτ)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (hn.lt_of_ne hN))
      rw [hk]
      exact convertibleBondPrice_succ_le b k _
  · exact le_rfl

/-- With the issuer's rule the process never rises above the price, whatever the holder does. -/
private lemma bondProcess_le {n : ℕ} (hn : n ≤ N) {ω : ℕ → CreditMove}
    (hf : ∀ j < n, ¬ ConvertibleSettled N τ (callTime S₀ u d r lam b N) j ω)
    (hd : ¬ ∃ i < n, ω i = .default) :
    bondProcess S₀ u d r lam b N τ (callTime S₀ u d r lam b N) n ω
      ≤ Real.exp (-(r * n)) * convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω) := by
  rw [bondProcess_of_not_settled_before b hf]
  gcongr
  split_ifs with hs
  · rw [settlementAmount, ite_eq_right hd]
    split_ifs with hN hτ
    · rw [hN, Nat.sub_self, convertibleBondPrice]
    · exact ratio_mul_le_convertibleBondPrice b _ _
    · have hσ : callTime S₀ u d r lam b N ω ≤ n := by
        rcases hs with h | h | h | h
        · exact absurd (le_antisymm hn h) hN
        · exact absurd h hτ
        · exact h
        · exact absurd h hd
      exact sub_nonpos.1 (mem_of_hittingAfter_le (fun j hj h ↦ hf j hj (.inr (.inr (.inl h)))) hσ)
  · exact le_rfl

/-- The three moves out of a step at which the bond is not settled: the new path is not settled
before the next step; after a default the process carries the recovery; otherwise no default has
happened. -/
private lemma bondProcess_next (hτ : IsStoppingTime flipFiltration τ)
    (hσ : IsStoppingTime flipFiltration σ) {n : ℕ} {ω : ℕ → CreditMove}
    (hs : ¬ ConvertibleSettled N τ σ n ω) :
    (∀ m, ∀ j < n + 1, ¬ ConvertibleSettled N τ σ j (Function.update ω n m))
      ∧ bondProcess S₀ u d r lam b N τ σ (n + 1) (Function.update ω n .default)
        = Real.exp (-(r * (n + 1 : ℕ))) * b.recovery
      ∧ ∀ m ≠ CreditMove.default, ¬ ∃ i < n + 1, Function.update ω n m i = .default := by
  have hag (m : CreditMove) : ∀ i < n, ω i = Function.update ω n m i := fun i hi ↦ by
    rw [Function.update_of_ne hi.ne]
  have hf (m : CreditMove) : ∀ j < n + 1, ¬ ConvertibleSettled N τ σ j (Function.update ω n m) :=
    fun j hj h ↦ hs ((settled_iff_of_agree hτ hσ le_rfl (hag m)).2 (h.mono (Nat.lt_succ_iff.1 hj)))
  refine ⟨hf, ?_, ?_⟩
  · have hd : ∃ i < n + 1, Function.update ω n .default i = .default :=
      ⟨n, n.lt_succ_self, Function.update_self ..⟩
    rw [bondProcess_of_not_settled_before b (hf _), ite_eq_left (.inr (.inr (.inr hd))),
      settlementAmount, ite_eq_left hd]
  · rintro m hm ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact hs (.inr (.inr (.inr ⟨i, hi', by rwa [hag m i hi']⟩)))
    · exact hm (by simpa using h)

/-- The discounted rollback is the mean of the discounted prices one move later. -/
private lemma exp_mul_creditOnePeriodPrice (n : ℕ) (Vu Vd R : ℝ) :
    Real.exp (-(r * n)) * creditOnePeriodPrice u d r lam Vu Vd R
      = CreditMove.prob u d r lam .up * (Real.exp (-(r * (n + 1 : ℕ))) * Vu)
        + CreditMove.prob u d r lam .down * (Real.exp (-(r * (n + 1 : ℕ))) * Vd)
        + CreditMove.prob u d r lam .default * (Real.exp (-(r * (n + 1 : ℕ))) * R) := by
  rw [creditOnePeriodPrice, statePricePricing_eq_riskNeutral, CreditMove.sum_eq,
    show -(r * (n + 1 : ℕ)) = -(r * n) + -r by push_cast; ring, Real.exp_add]
  ring

/-- **The tree value is the value of the convertible bond game.** In the market with default, at the
hazard-adjusted law, the holder who converts at `conversionTime` gets at least
`convertibleBondPrice` whatever stopping time the issuer calls at, and the issuer who calls at
`callTime` pays at most that whatever stopping time the holder converts at. -/
theorem convertibleBondPrice_saddle (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    (S₀ : ℝ) (N : ℕ) :
    (∀ σ, IsStoppingTime flipFiltration σ → convertibleBondPrice u d r lam b N S₀
        ≤ convertibleGameValue S₀ u d r lam b N (conversionTime S₀ u d r lam b N) σ)
      ∧ ∀ τ, IsStoppingTime flipFiltration τ →
        convertibleGameValue S₀ u d r lam b N τ (callTime S₀ u d r lam b N)
          ≤ convertibleBondPrice u d r lam b N S₀ := by
  have hprob := CreditMove.prob_nonneg hna hlam
  have hspot0 : creditSpot S₀ u d 0 (fun _ ↦ .up) = S₀ := by simp [creditSpot]
  constructor
  · intro σ hσ
    have hτ := isStoppingTime_conversionTime b (S₀ := S₀) (u := u) (d := d) (r := r) (lam := lam)
      (N := N)
    rw [convertibleGameValue_eq]
    refine le_trans ?_ (le_integral_of_oneStep hna hlam (pathAdaptedAt_bondProcess b hτ hσ)
      (fun n ω ↦ ?_) N fun _ ↦ .up)
    · simpa [hspot0] using le_bondProcess b (σ := σ) (S₀ := S₀) (u := u) (d := d) (r := r)
        (lam := lam) N.zero_le (ω := fun _ ↦ .up) (by simp) (by simp)
    by_cases hs : ConvertibleSettled N (conversionTime S₀ u d r lam b N) σ n ω
    · exact (bondProcess_step_settled b hna.d_lt_u hτ hσ hs).ge
    have hn : n < N := not_le.1 fun h ↦ hs (.inl h)
    obtain ⟨hf, hR, hd⟩ := bondProcess_next b (S₀ := S₀) (u := u) (d := d) (r := r) (lam := lam)
      hτ hσ hs
    have hup := le_bondProcess b hn (hf .up) (hd .up (by simp))
    have hdn := le_bondProcess b hn (hf .down) (hd .down (by simp))
    rw [creditSpot_update_succ] at hup hdn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hn
    have hNn : N - n = k + 1 := by omega
    have hNn' : N - (n + 1) = k := by omega
    have hroll : convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω)
        ≤ creditOnePeriodPrice u d r lam
          (convertibleBondPrice u d r lam b (N - (n + 1)) (creditSpot S₀ u d n ω * u))
          (convertibleBondPrice u d r lam b (N - (n + 1)) (creditSpot S₀ u d n ω * d))
          b.recovery := by
      have hlt := notMem_of_lt_hittingAfter (k := n) (not_le.1 fun h ↦ hs (.inr (.inl h)))
        n.zero_le
      rw [Set.mem_Iic, not_le, sub_pos, hNn] at hlt
      rw [hNn, hNn']
      rw [convertibleBondPrice] at hlt ⊢
      exact max_le ((min_le_left _ _)) ((lt_max_iff.1 hlt).resolve_right (lt_irrefl _)
        |>.le.trans (min_le_left _ _))
    rw [bondProcess, ite_eq_right hs]
    refine (mul_le_mul_of_nonneg_left hroll (Real.exp_pos _).le).trans ?_
    rw [exp_mul_creditOnePeriodPrice, CreditMove.sum_eq, hR]
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hup (hprob _))
      (mul_le_mul_of_nonneg_left hdn (hprob _))) _
  · intro τ hτ
    have hσ := isStoppingTime_callTime b (S₀ := S₀) (u := u) (d := d) (r := r) (lam := lam)
      (N := N)
    rw [convertibleGameValue_eq, ← neg_le_neg_iff, ← integral_neg]
    refine le_trans ?_ (le_integral_of_oneStep hna hlam
      (M := fun n ω ↦ -bondProcess S₀ u d r lam b N τ (callTime S₀ u d r lam b N) n ω)
      (fun n ω ω' h ↦ congrArg Neg.neg (pathAdaptedAt_bondProcess b hτ hσ n ω ω' h))
      (fun n ω ↦ ?_) N fun _ ↦ .up)
    · rw [neg_le_neg_iff]
      simpa [hspot0] using bondProcess_le b (τ := τ) (S₀ := S₀) (u := u) (d := d) (r := r)
        (lam := lam) N.zero_le (ω := fun _ ↦ .up) (by simp) (by simp)
    simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff]
    by_cases hs : ConvertibleSettled N τ (callTime S₀ u d r lam b N) n ω
    · exact (bondProcess_step_settled b hna.d_lt_u hτ hσ hs).le
    have hn : n < N := not_le.1 fun h ↦ hs (.inl h)
    obtain ⟨hf, hR, hd⟩ := bondProcess_next b (S₀ := S₀) (u := u) (d := d) (r := r) (lam := lam)
      hτ hσ hs
    have hup := bondProcess_le b hn (hf .up) (hd .up (by simp))
    have hdn := bondProcess_le b hn (hf .down) (hd .down (by simp))
    rw [creditSpot_update_succ] at hup hdn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hn
    have hNn : N - n = k + 1 := by omega
    have hNn' : N - (n + 1) = k := by omega
    have hroll : creditOnePeriodPrice u d r lam
          (convertibleBondPrice u d r lam b (N - (n + 1)) (creditSpot S₀ u d n ω * u))
          (convertibleBondPrice u d r lam b (N - (n + 1)) (creditSpot S₀ u d n ω * d))
          b.recovery
        ≤ convertibleBondPrice u d r lam b (N - n) (creditSpot S₀ u d n ω) := by
      have hlt := notMem_of_lt_hittingAfter (k := n)
        (not_le.1 fun h ↦ hs (.inr (.inr (.inl h)))) n.zero_le
      rw [Set.mem_Iic, not_le, sub_pos, hNn] at hlt
      rw [hNn, hNn']
      rw [convertibleBondPrice] at hlt ⊢
      refine le_max_of_le_left (le_min le_rfl (le_of_not_gt fun h ↦ ?_))
      rw [min_eq_right h.le] at hlt
      exact lt_irrefl _ hlt
    rw [bondProcess, ite_eq_right hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hroll (Real.exp_pos _).le)
    rw [exp_mul_creditOnePeriodPrice, CreditMove.sum_eq, hR]
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hup (hprob _))
      (mul_le_mul_of_nonneg_left hdn (hprob _))) _

/-- When both sides follow their rules the bond is worth exactly `convertibleBondPrice`. -/
theorem convertibleGameValue_optimal (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    (S₀ : ℝ) (N : ℕ) :
    convertibleGameValue S₀ u d r lam b N (conversionTime S₀ u d r lam b N)
      (callTime S₀ u d r lam b N) = convertibleBondPrice u d r lam b N S₀ :=
  have h := convertibleBondPrice_saddle b hna hlam S₀ N
  le_antisymm (h.2 _ (isStoppingTime_conversionTime b)) (h.1 _ (isStoppingTime_callTime b))

/-! ### The straight bond in the market -/

/-- With nothing to convert into and neither side ever acting, the value of the game is the straight
bond `defaultableBondPrice`, whatever the call price. -/
theorem convertibleGameValue_straight (hna : BinomialNoArb u d (r + lam)) (hlam : 0 ≤ lam)
    (S₀ : ℝ) {F : ℝ} (C R : ℝ) (hF : 0 ≤ F) (N : ℕ) :
    convertibleGameValue S₀ u d r lam ⟨0, F, C, R⟩ N (fun _ ↦ ⊤) (fun _ ↦ ⊤)
      = defaultableBondPrice r lam F R N := by
  set b : ConvertibleTerms := ⟨0, F, C, R⟩ with hb
  have htop : IsStoppingTime flipFiltration (fun _ : ℕ → CreditMove ↦ (⊤ : WithTop ℕ)) :=
    fun n ↦ by simp
  have := CreditMove.isProbabilityMeasure_stepLaw hna hlam
  have hD0 : defaultableBondPrice r lam F R 0 = F := by
    simp [defaultableBondPrice, survivalFromIntensity_const_exp, zcbPrice_from_zero]
  let M : ℕ → (ℕ → CreditMove) → ℝ := fun n ω ↦
    open Classical in
    if ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) n ω then
      bondProcess S₀ u d r lam b N (fun _ ↦ ⊤) (fun _ ↦ ⊤) n ω
    else Real.exp (-(r * n)) * defaultableBondPrice r lam F R (N - n)
  have hM (n : ℕ) : PathAdaptedAt n (M n) := fun ω ω' h ↦ by
    have hiff := settled_iff_of_agree (N := N) htop htop le_rfl h
    by_cases hs : ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) n ω
    · exact (ite_eq_left hs).trans ((pathAdaptedAt_bondProcess b htop htop n ω ω' h).trans
        (ite_eq_left (hiff.1 hs)).symm)
    · exact (ite_eq_right hs).trans (ite_eq_right (mt hiff.2 hs)).symm
  -- at maturity, on a path without default, the bond pays its face
  have hface (ω : ℕ → CreditMove)
      (hf : ∀ j < N, ¬ ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) j ω)
      (hd : ¬ ∃ i < N, ω i = .default) :
      bondProcess S₀ u d r lam b N (fun _ ↦ ⊤) (fun _ ↦ ⊤) N ω = Real.exp (-(r * N)) * F := by
    have hs : ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) N ω := .inl le_rfl
    rw [bondProcess_of_not_settled_before b hf, ite_eq_left hs, settlementAmount,
      ite_eq_right hd, ite_eq_left rfl]
    simp [hb, max_eq_right hF]
  have hstep (n : ℕ) (ω : ℕ → CreditMove) :
      ∑ m, CreditMove.prob u d r lam m * M (n + 1) (Function.update ω n m) = M n ω := by
    by_cases hs : ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) n ω
    · have h (m : CreditMove) : M (n + 1) (Function.update ω n m)
          = bondProcess S₀ u d r lam b N (fun _ ↦ ⊤) (fun _ ↦ ⊤) (n + 1)
              (Function.update ω n m) := by
        have hag : ∀ i < n, ω i = Function.update ω n m i := fun i hi ↦ by
          rw [Function.update_of_ne hi.ne]
        exact ite_eq_left (((settled_iff_of_agree htop htop le_rfl hag).1 hs).mono n.le_succ)
      simp only [h]
      rw [bondProcess_step_settled b hna.d_lt_u htop htop hs]
      exact (ite_eq_left hs).symm
    have hn : n < N := not_le.1 fun h ↦ hs (.inl h)
    obtain ⟨hf, hR, hd⟩ := bondProcess_next b (S₀ := S₀) (u := u) (d := d) (r := r) (lam := lam)
      htop htop hs
    have hdflt : M (n + 1) (Function.update ω n .default)
        = Real.exp (-(r * (n + 1 : ℕ))) * R := by
      have hs' : ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) (n + 1)
          (Function.update ω n .default) :=
        .inr (.inr (.inr ⟨n, n.lt_succ_self, Function.update_self ..⟩))
      exact (ite_eq_left hs').trans hR
    have hsurv (m : CreditMove) (hm : m ≠ .default) : M (n + 1) (Function.update ω n m)
        = Real.exp (-(r * (n + 1 : ℕ))) * defaultableBondPrice r lam F R (N - (n + 1)) := by
      by_cases hs' : ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) (n + 1)
          (Function.update ω n m)
      · have hN : N = n + 1 := by
          rcases hs' with h | h | h | h
          · omega
          · simp at h
          · simp at h
          · exact absurd h (hd m hm)
        refine (ite_eq_left hs').trans ?_
        subst hN
        rw [Nat.sub_self, hD0]
        exact hface _ (hf m) (hd m hm)
      · exact ite_eq_right hs'
    have hNn : N - n = N - (n + 1) + 1 := by omega
    rw [show M n ω = Real.exp (-(r * n)) * defaultableBondPrice r lam F R (N - n) from
        ite_eq_right hs, hNn, defaultableBondPrice_succ hna.d_lt_u.ne',
      exp_mul_creditOnePeriodPrice, CreditMove.sum_eq, hsurv .up (by simp),
      hsurv .down (by simp), hdflt]
  have hmart := martingale_infinitePi_of_oneStep (CreditMove.stepLaw u d r lam) (M := M) hM
    fun n ω ↦ by
    simpa only [CreditMove.stepLaw_real_singleton hna hlam] using hstep n ω
  have h := hmart.setIntegral_eq N.zero_le MeasurableSet.univ
  simp only [setIntegral_univ] at h
  have h0 (ω : ℕ → CreditMove) : M 0 ω = defaultableBondPrice r lam F R N := by
    by_cases hs : ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) 0 ω
    · have hN : N = 0 := by
        rcases hs with h | h | h | ⟨i, hi, -⟩
        · omega
        · simp at h
        · simp at h
        · omega
      refine (ite_eq_left hs).trans ?_
      subst hN
      rw [hD0, hface ω (by simp) (by simp)]
      simp
    · refine (ite_eq_right hs).trans ?_
      simp
  have hMN : ∀ ω, M N ω = bondProcess S₀ u d r lam b N (fun _ ↦ ⊤) (fun _ ↦ ⊤) N ω :=
    fun ω ↦ ite_eq_left
      (show ConvertibleSettled N (fun _ ↦ ⊤) (fun _ ↦ ⊤) N ω from .inl le_rfl)
  simp only [h0, hMN, integral_const, probReal_univ, one_smul] at h
  rw [convertibleGameValue_eq]
  exact h.symm

end MathFinLib
