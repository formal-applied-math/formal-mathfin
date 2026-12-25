/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Duality.SupportingPrice
public import MathFinLib.Probability.Discrete.FiltrationAtoms
public import MathFinLib.Pricing.ProportionalCosts

/-!
# Shadow prices on a finite probability space

An agent trades finitely many assets with a bid and an ask price at the dates `0, …, T`, on a
finite probability space, consumes, and liquidates at `T`. The bank account is the unit of account:
at date `t` it pays `ask · buy − bid · sell + c`, and after the last date both it and the positions
are zero. Utility of consumption `u t ω` is concave and nondecreasing on a domain `D t ω` closed
upwards, outside which it is `−∞`, and strictly increasing at the last date.

A **shadow price** is an adapted price between bid and ask at which the frictionless market has the
same optimal plan. As in Kallsen and Muhle-Karbe, it is obtained from the Lagrange multipliers of
the two terminal constraints (`exists_pos_supporting_price`): their conditional expectations are a
consistent price system `(Z⁰, Z⁰ S̃)` and `S̃` is the shadow price.

The multipliers are obtained under a constraint qualification on the domains. It is sufficient; it
is not shown to be necessary. It holds whenever some plan consumes inside every domain, for a last
utility that is finite on all of `ℝ`, and for utilities of nonnegative consumption (logarithmic,
power, square root) with a positive bid at date `0` and nonnegative initial holdings. With no such
condition there may be no shadow price (`ShadowPriceCounterexample.lean`).

## Main definitions

* `MathFinLib.IsConsumptionPlan`: adapted purchases, sales and consumption that respect the bank
  account and liquidate at `T`. With one price for both sides it is a frictionless plan.
* `MathFinLib.IsOptimalPlan`: a plan that maximises expected utility among those inside the
  domains.

## Main results

* `MathFinLib.exists_shadowPrice_of_qualification`: the shadow price, when some plan consumes
  inside every domain or the optimal plan is at the bottom of every domain.
* `MathFinLib.exists_shadowPrice`: utilities of nonnegative consumption, a positive bid at date `0`
  and nonnegative holdings.
* `MathFinLib.exists_shadowPrice_of_domain_eq_univ`: a last utility finite on all of `ℝ`.

## References

* [J. Kallsen and J. Muhle-Karbe, *Existence of shadow prices in finite probability
  spaces*][KallsenMuhleKarbe2011], §2 (the market and the plans) and Theorem 3.2 (the
  shadow price from the multipliers; the constraint qualification is a hypothesis added here).
* [D. B. Rokhlin, *On the game interpretation of a shadow price process in utility maximization
  problems under transaction costs*][Rokhlin2013], §4 (the qualification checked
  for terminal wealth from an initial position in cash).
* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], §28 (Lagrange multipliers for concave
  programmes).

## Tags

shadow price, transaction costs, optimal consumption, consistent price system, Lagrange
multiplier, MSC 91G10, MSC 91B16, MSC 90C25, JEL G11, JEL D81
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory

namespace MathFinLib

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **A consumption and trading plan** at bid and ask prices: adapted nonnegative purchases and
sales of the assets and an adapted consumption, such that the initial holdings `η₀` in the bank
account and `η` in the assets are exactly used up after the date `T`. -/
structure IsConsumptionPlan (𝓕 : Filtration ℕ mΩ) (T : ℕ) (bid ask : ℕ → Ω → ι → ℝ) (η₀ : ℝ)
    (η : ι → ℝ) (buy sell : ℕ → Ω → ι → ℝ) (c : ℕ → Ω → ℝ) : Prop where
  adapted_buy : StronglyAdapted 𝓕 buy
  adapted_sell : StronglyAdapted 𝓕 sell
  adapted_consumption : StronglyAdapted 𝓕 c
  buy_nonneg : ∀ t ω i, 0 ≤ buy t ω i
  sell_nonneg : ∀ t ω i, 0 ≤ sell t ω i
  shares : ∀ ω i, η i + ∑ t ∈ Finset.range (T + 1), (buy t ω i - sell t ω i) = 0
  bank : ∀ ω, η₀ + ∑ t ∈ Finset.range (T + 1),
    (∑ i, (bid t ω i * sell t ω i - ask t ω i * buy t ω i) - c t ω) = 0

/-- **An optimal plan**: a plan whose consumption stays in the domains of the utilities and has the
largest expected total utility among such plans. -/
structure IsOptimalPlan (P : Measure Ω) (𝓕 : Filtration ℕ mΩ) (T : ℕ)
    (bid ask : ℕ → Ω → ι → ℝ) (η₀ : ℝ) (η : ι → ℝ) (D : ℕ → Ω → Set ℝ) (u : ℕ → Ω → ℝ → ℝ)
    (buy sell : ℕ → Ω → ι → ℝ) (c : ℕ → Ω → ℝ) : Prop
    extends IsConsumptionPlan 𝓕 T bid ask η₀ η buy sell c where
  mem_domain : ∀ t ≤ T, ∀ ω, c t ω ∈ D t ω
  optimal : ∀ buy' sell' c', IsConsumptionPlan 𝓕 T bid ask η₀ η buy' sell' c' →
    (∀ t ≤ T, ∀ ω, c' t ω ∈ D t ω) →
    ∫ ω, ∑ t ∈ Finset.range (T + 1), u t ω (c' t ω) ∂P
      ≤ ∫ ω, ∑ t ∈ Finset.range (T + 1), u t ω (c t ω) ∂P

/-! ### The shadow price -/

variable [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℕ mΩ} {T : ℕ} {bid ask : ℕ → Ω → ι → ℝ} {η₀ : ℝ} {η : ι → ℝ}
  {D : ℕ → Ω → Set ℝ} {u : ℕ → Ω → ℝ → ℝ} {buy sell : ℕ → Ω → ι → ℝ} {c : ℕ → Ω → ℝ}

/-- **Shadow prices on a finite probability space.** Every state has positive probability, prices
are adapted, utilities are concave and nondecreasing on domains closed upwards and strictly
increasing at `T`, and `(buy, sell, c)` is optimal. Suppose that either some plan consumes inside
every domain, or `c` is at the bottom of every domain. Then there is an adapted price `S` between
bid and ask, equal to the ask where the plan buys and to the bid where it sells, such that the same
plan is optimal in the frictionless market with price `S`, and a positive `Z⁰` with `(Z⁰, Z⁰ S)`
a consistent price system for every asset. -/
theorem exists_shadowPrice_of_qualification (hP : ∀ ω, 0 < P.real {ω})
    (hbid : StronglyAdapted 𝓕 bid) (hask : StronglyAdapted 𝓕 ask)
    (hup : ∀ t ≤ T, ∀ ω, IsUpperSet (D t ω)) (hconc : ∀ t ≤ T, ∀ ω, ConcaveOn ℝ (D t ω) (u t ω))
    (hmono : ∀ t ≤ T, ∀ ω, MonotoneOn (u t ω) (D t ω))
    (hstrict : ∀ ω, StrictMonoOn (u T ω) (D T ω))
    (hopt : IsOptimalPlan P 𝓕 T bid ask η₀ η D u buy sell c)
    (hqual : (∃ buy' sell' c', IsConsumptionPlan 𝓕 T bid ask η₀ η buy' sell' c' ∧
        ∀ t ≤ T, ∀ ω, ∃ x ∈ D t ω, x < c' t ω) ∨
      ∀ t ≤ T, ∀ ω, ∀ x ∈ D t ω, c t ω ≤ x) :
    ∃ S : ℕ → Ω → ι → ℝ, StronglyAdapted 𝓕 S ∧
      (∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) ∧
      (∀ t ≤ T, ∀ ω i, 0 < buy t ω i → S t ω i = ask t ω i) ∧
      (∀ t ≤ T, ∀ ω i, 0 < sell t ω i → S t ω i = bid t ω i) ∧
      IsOptimalPlan P 𝓕 T S S η₀ η D u buy sell c ∧
      ∃ Z₀ : ℕ → Ω → ℝ, ∀ i, IsConsistentPriceSystem P 𝓕 T (fun t ω ↦ bid t ω i)
        (fun t ω ↦ ask t ω i) Z₀ (fun t ω ↦ Z₀ t ω * S t ω i) := by
  classical
  have := Fintype.ofFinite Ω
  have hfin (t : ℕ) : Finite (FiltrationAtom 𝓕 t) := (Set.finite_range _).to_subtype
  let _ (t : ℕ) : Fintype (FiltrationAtom 𝓕 t) := Fintype.ofFinite _
  -- The nodes of the tree, the atoms at the last date, and the incidence between them.
  let J := Σ t : Fin (T + 1), FiltrationAtom 𝓕 t
  let B := FiltrationAtom 𝓕 T
  have hJT (j : J) : (j.1 : ℕ) ≤ T := Nat.lt_succ_iff.1 j.1.2
  let node (t : ℕ) (ht : t ≤ T) (ω : Ω) : J := ⟨⟨t, Nat.lt_succ_of_le ht⟩, atomOf 𝓕 t ω⟩
  let χ (j : J) (b : B) : ℝ := if atomOf 𝓕 j.1 (b.rep) = j.2 then 1 else 0
  have hχ (t : ℕ) (ht : t ≤ T) (b : B) (f : FiltrationAtom 𝓕 t → ℝ) :
      ∑ a, χ ⟨⟨t, Nat.lt_succ_of_le ht⟩, a⟩ b * f a = f (atomOf 𝓕 t (b.rep)) := by
    simp [χ, ite_mul]
  have hsumJ (f : J → ℝ) :
      ∑ j, f j = ∑ t : Fin (T + 1), ∑ a, f ⟨t, a⟩ := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  -- Prices and the plan are constant on atoms.
  let price (side : Bool) (j : J) (i : ι) : ℝ :=
    if side then ask j.1 (j.2.rep) i else bid j.1 (j.2.rep) i
  let q (side : Bool) (j : J) (i : ι) : ℝ :=
    if side then buy j.1 (j.2.rep) i else sell j.1 (j.2.rep) i
  let zs (j : J) : ℝ := c j.1 (j.2.rep)
  -- The trades: consume more or less, buy or sell, or undo part of the optimal plan.
  let κ := (J × Bool) ⊕ (J × ι × Bool) ⊕ {x : J × ι × Bool // 0 < q x.2.2 x.1 x.2.1}
  let sgn (side : Bool) : ℝ := if side then 1 else -1
  let trade (x : J × ι × Bool) : (J → ℝ) × (B × Option ι → ℝ) :=
    (0, fun r ↦ χ x.1 r.1 * r.2.elim (-(sgn x.2.2 * price x.2.2 x.1 x.2.1))
      fun i ↦ if i = x.2.1 then sgn x.2.2 else 0)
  let consume (x : J × Bool) : (J → ℝ) × (B × Option ι → ℝ) :=
    (Pi.single x.1 (sgn x.2), fun r ↦ r.2.elim (-(sgn x.2 * χ x.1 r.1)) fun _ ↦ 0)
  let g : κ → (J → ℝ) × (B × Option ι → ℝ) :=
    Sum.elim consume (Sum.elim trade fun x ↦ -trade x.1)
  let C : Set ((J → ℝ) × (B × Option ι → ℝ)) := {y | ∃ x : κ → ℝ, 0 ≤ x ∧ ∑ k, x k • g k = y}
  -- What a nonnegative combination of the trades amounts to.
  let net (x : κ → ℝ) (side : Bool) (j : J) (i : ι) : ℝ := x (.inr (.inl (j, i, side)))
    - if h : 0 < q side j i then x (.inr (.inr ⟨(j, i, side), h⟩)) else 0
  let eat (x : κ → ℝ) (j : J) : ℝ := x (.inl (j, true)) - x (.inl (j, false))
  have hcomb (x : κ → ℝ) : ∑ k, x k • g k
      = ∑ j, eat x j • consume (j, true)
        + ∑ j, ∑ i, ∑ side, net x side j i • trade (j, i, side) := by
    have hneg (j : J) : consume (j, false) = -consume (j, true) := by
      refine Prod.ext ?_ (funext fun r ↦ ?_)
      · simp [consume, sgn, Pi.single_neg]
      · rcases r with ⟨b, _ | i⟩ <;> simp [consume, sgn]
    have hundo : ∑ y : {x : J × ι × Bool // 0 < q x.2.2 x.1 x.2.1}, x (.inr (.inr y)) • trade y.1
        = ∑ y : J × ι × Bool, (if h : 0 < q y.2.2 y.1 y.2.1 then x (.inr (.inr ⟨y, h⟩)) else 0)
          • trade y := by
      refine Finset.sum_bij_ne_zero (fun y _ _ ↦ y.1) (fun _ _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ _ _ h ↦ Subtype.ext h) (fun y _ hy ↦ ?_) (fun y _ _ ↦ by simp [y.2])
      by_cases h : 0 < q y.2.2 y.1 y.2.1
      · exact ⟨⟨y, h⟩, Finset.mem_univ _, by simpa [h] using hy, rfl⟩
      · simp [h] at hy
    simp only [κ, g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_neg,
      Finset.sum_neg_distrib, hundo]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool, hneg, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    · rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      simp only [← sub_smul]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ ↦ Fintype.sum_prod_type _
  have hz (x : κ → ℝ) : (∑ k, x k • g k).1 = eat x := by
    rw [hcomb]
    funext j
    simp [consume, trade, sgn, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  have hshares (x : κ → ℝ) (b : B) (i : ι) : (∑ k, x k • g k).2 (b, some i)
      = ∑ t : Fin (T + 1), (net x true ⟨t, atomOf 𝓕 t (b.rep)⟩ i
          - net x false ⟨t, atomOf 𝓕 t (b.rep)⟩ i) := by
    rw [hcomb]
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, consume, trade, Option.elim_some, mul_zero,
      Finset.sum_const_zero, zero_add, Fintype.sum_bool, sgn, ite_true, Bool.false_eq_true,
      ite_false]
    rw [hsumJ]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hχ t (Nat.lt_succ_iff.1 t.2) b fun a ↦ net x true ⟨t, a⟩ i - net x false ⟨t, a⟩ i]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_ite, Finset.sum_add_distrib, Fin.eta]
    ring
  have hbank (x : κ → ℝ) (b : B) : (∑ k, x k • g k).2 (b, none)
      = ∑ t : Fin (T + 1), (∑ i,
          (price false ⟨t, atomOf 𝓕 t (b.rep)⟩ i * net x false ⟨t, atomOf 𝓕 t (b.rep)⟩ i
            - price true ⟨t, atomOf 𝓕 t (b.rep)⟩ i * net x true ⟨t, atomOf 𝓕 t (b.rep)⟩ i)
          - eat x ⟨t, atomOf 𝓕 t (b.rep)⟩) := by
    rw [hcomb]
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, consume, trade, Option.elim_none, Fintype.sum_bool, sgn,
      ite_true, Bool.false_eq_true, ite_false]
    rw [hsumJ, hsumJ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hχ t (Nat.lt_succ_iff.1 t.2) b fun a ↦ ∑ i, (price false ⟨t, a⟩ i * net x false ⟨t, a⟩ i
      - price true ⟨t, a⟩ i * net x true ⟨t, a⟩ i) - eat x ⟨t, a⟩, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_sub, Finset.mul_sum, sub_eq_neg_add]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- A node function as an adapted process, and the finite sums over the dates.
  let proc (z : J → ℝ) (t : ℕ) (ω : Ω) : ℝ := if ht : t ≤ T then z (node t ht ω) else 0
  have hproc (z : J → ℝ) : StronglyAdapted 𝓕 (proc z) := fun t ↦ by
    by_cases ht : t ≤ T
    · simp only [proc, dite_eq_left ht]
      exact stronglyMeasurable_atomOf le_rfl fun a ↦ z ⟨⟨t, Nat.lt_succ_of_le ht⟩, a⟩
    · simp only [proc, dite_eq_right ht]
      exact stronglyMeasurable_const
  have hrange (f : ℕ → ℝ) : ∑ t ∈ Finset.range (T + 1), f t = ∑ t : Fin (T + 1), f t :=
    (Fin.sum_univ_eq_sum_range f _).symm
  -- A plan is a combination of the trades that leaves nothing over.
  have hplan {buy' sell' c'} (h : IsConsumptionPlan 𝓕 T bid ask η₀ η buy' sell' c') :
      ∃ x : κ → ℝ, 0 ≤ x ∧
        ∑ k, x k • g k = (fun j ↦ c' j.1 (j.2.rep) - zs j, 0) := by
    let d (j : J) : ℝ := c' j.1 (j.2.rep) - zs j
    let q' (side : Bool) (j : J) (i : ι) : ℝ :=
      if side then buy' j.1 (j.2.rep) i else sell' j.1 (j.2.rep) i
    let x : κ → ℝ := Sum.elim (fun y ↦ max (sgn y.2 * d y.1) 0)
      (Sum.elim (fun y ↦ q' y.2.2 y.1 y.2.1) fun y ↦ q y.1.2.2 y.1.1 y.1.2.1)
    have hq (side : Bool) (j : J) (i : ι) : 0 ≤ q side j i := by
      cases side
      exacts [hopt.sell_nonneg _ _ _, hopt.buy_nonneg _ _ _]
    have hq' (side : Bool) (j : J) (i : ι) : 0 ≤ q' side j i := by
      cases side
      exacts [h.sell_nonneg _ _ _, h.buy_nonneg _ _ _]
    have hx : 0 ≤ x := by
      rintro (y | y | y)
      exacts [le_max_right _ _, hq' _ _ _, y.2.le]
    have hnet (side : Bool) (j : J) (i : ι) : net x side j i = q' side j i - q side j i := by
      simp only [net, x, Sum.elim_inr, Sum.elim_inl]
      split_ifs with h0
      · rfl
      · rw [le_antisymm (not_lt.1 h0) (hq _ _ _)]
    have heat : eat x = d := funext fun j ↦ by
      simp only [eat, x, Sum.elim_inl, sgn, ite_true, Bool.false_eq_true, ite_false, one_mul,
        neg_one_mul]
      exact max_zero_sub_max_neg_zero_eq_self _
    refine ⟨x, hx, Prod.ext (by rw [hz, heat]) (funext fun r ↦ ?_)⟩
    obtain ⟨b, _ | i⟩ := r
    · rw [hbank]
      have h₁ := h.bank (b.rep)
      have h₂ := hopt.bank (b.rep)
      rw [hrange] at h₁ h₂
      have : ∀ t : Fin (T + 1), (∑ i,
            (price false ⟨t, atomOf 𝓕 t (b.rep)⟩ i * net x false ⟨t, atomOf 𝓕 t (b.rep)⟩ i
              - price true ⟨t, atomOf 𝓕 t (b.rep)⟩ i * net x true ⟨t, atomOf 𝓕 t (b.rep)⟩ i)
            - eat x ⟨t, atomOf 𝓕 t (b.rep)⟩)
          = (∑ i, (bid t (b.rep) i * sell' t (b.rep) i - ask t (b.rep) i * buy' t (b.rep) i)
              - c' t (b.rep))
            - (∑ i, (bid t (b.rep) i * sell t (b.rep) i - ask t (b.rep) i * buy t (b.rep) i)
              - c t (b.rep)) := fun t ↦ by
        simp only [hnet, heat, d, zs, price, q, q', ite_true, Bool.false_eq_true, ite_false,
          apply_rep hbid, apply_rep hask, apply_rep hopt.adapted_buy, apply_rep hopt.adapted_sell,
          apply_rep hopt.adapted_consumption, apply_rep h.adapted_buy, apply_rep h.adapted_sell,
          apply_rep h.adapted_consumption]
        rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Finset.sum_congr rfl fun t _ ↦ this t, Finset.sum_sub_distrib]
      change _ = (0 : ℝ)
      linarith
    · rw [hshares]
      have h₁ := h.shares (b.rep) i
      have h₂ := hopt.shares (b.rep) i
      rw [hrange] at h₁ h₂
      have : ∀ t : Fin (T + 1), net x true ⟨t, atomOf 𝓕 t (b.rep)⟩ i
            - net x false ⟨t, atomOf 𝓕 t (b.rep)⟩ i
          = (buy' t (b.rep) i - sell' t (b.rep) i) - (buy t (b.rep) i - sell t (b.rep) i) :=
        fun t ↦ by
          simp only [hnet, q, q', ite_true, Bool.false_eq_true, ite_false,
            apply_rep hopt.adapted_buy, apply_rep hopt.adapted_sell, apply_rep h.adapted_buy,
            apply_rep h.adapted_sell]
          ring
      rw [Finset.sum_congr rfl fun t _ ↦ this t, Finset.sum_sub_distrib]
      change _ = (0 : ℝ)
      linarith
  -- The separable problem on the nodes.
  let p (ω : Ω) : ℝ := P.real {ω}
  let Dn (j : J) : Set ℝ := {x | ∀ ω ∈ j.2.1, x ∈ D j.1 ω}
  let un (j : J) (x : ℝ) : ℝ := ∑ ω, if ω ∈ j.2.1 then p ω * u j.1 ω x else 0
  have hrep (j : J) : j.2.rep ∈ j.2.1 := FiltrationAtom.rep_mem _
  have hEU (c' : ℕ → Ω → ℝ) (hc' : StronglyAdapted 𝓕 c') :
      ∫ ω, ∑ t ∈ Finset.range (T + 1), u t ω (c' t ω) ∂P = ∑ j, un j (c' j.1 (j.2.rep)) := by
    rw [integral_fintype Integrable.of_finite, hsumJ]
    simp only [smul_eq_mul, Finset.mul_sum, hrange, un]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [mem_iff_atomOf_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_rep hc', p]
  have hDn (j : J) : IsUpperSet (Dn j) := fun x y hxy hx ω hω ↦ hup _ (hJT j) ω hxy (hx ω hω)
  have hDconv (j : J) : Convex ℝ (Dn j) := fun x hx y hy a b ha hb hab ω hω ↦
    (hconc _ (hJT j) ω).1 (hx ω hω) (hy ω hω) ha hb hab
  have huconc (j : J) : ConcaveOn ℝ (Dn j) (un j) := by
    refine ⟨hDconv j, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [un, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    split_ifs with hω
    · have h := mul_le_mul_of_nonneg_left
        ((hconc _ (hJT j) ω).2 (hx ω hω) (hy ω hω) ha hb hab) (hP ω).le
      simp only [smul_eq_mul, p] at h ⊢
      linarith
    · simp
  have humono (j : J) : MonotoneOn (un j) (Dn j) := fun x hx y hy hxy ↦ by
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    split_ifs with hω
    · exact mul_le_mul_of_nonneg_left (hmono _ (hJT j) ω (hx ω hω) (hy ω hω) hxy) (hP ω).le
    · exact le_rfl
  let last : Set J := {j | (j.1 : ℕ) = T}
  have hustrict : ∀ j ∈ last, StrictMonoOn (un j) (Dn j) := fun j hj x hx y hy hxy ↦ by
    have hj' : (j.1 : ℕ) = T := hj
    have hlt (ω : Ω) (hω : ω ∈ j.2.1) : u j.1 ω x < u j.1 ω y := by
      have hx' := hx ω hω
      have hy' := hy ω hω
      rw [hj'] at hx' hy' ⊢
      exact hstrict ω hx' hy' hxy
    refine Finset.sum_lt_sum (fun ω _ ↦ ?_) ⟨j.2.rep, Finset.mem_univ _, ?_⟩
    · split_ifs with hω
      · exact mul_le_mul_of_nonneg_left (hlt ω hω).le (hP ω).le
      · exact le_rfl
    · rw [ite_eq_left (hrep j), ite_eq_left (hrep j)]
      exact mul_lt_mul_of_pos_left (hlt _ (hrep j)) (hP _)
  have hzs (j : J) : zs j ∈ Dn j := fun ω hω ↦ by
    have hω' : ω ∈ (atomOf 𝓕 j.1 (j.2.rep)).1 := by rwa [atomOf_rep]
    have h : c j.1 ω = zs j := apply_eq_of_mem_atomOf (hopt.adapted_consumption _) hω'
    exact h ▸ hopt.mem_domain _ (hJT j) ω
  -- The cone is closed under sums and nonnegative multiples.
  have hC0 : (0 : (J → ℝ) × (B × Option ι → ℝ)) ∈ C := ⟨0, le_rfl, by simp⟩
  have hCadd {y y'} (h : y ∈ C) (h' : y' ∈ C) : y + y' ∈ C := by
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨x', hx', rfl⟩ := h'
    exact ⟨x + x', add_nonneg hx hx', by simp [add_smul, Finset.sum_add_distrib]⟩
  have hCsum {β : Type _} (s : Finset β) (f : β → (J → ℝ) × (B × Option ι → ℝ))
      (h : ∀ a ∈ s, f a ∈ C) : ∑ a ∈ s, f a ∈ C :=
    Finset.sum_induction f (· ∈ C) (fun _ _ ↦ hCadd) hC0 h
  have hCsmul {y} (h : y ∈ C) {a : ℝ} (ha : 0 ≤ a) : a • y ∈ C := by
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨a • x, smul_nonneg ha hx, by simp [Finset.smul_sum, smul_smul]⟩
  have hCgen (k : κ) : g k ∈ C :=
    ⟨Pi.single k 1, Pi.single_nonneg.2 zero_le_one, by
      rw [Fintype.sum_eq_single k fun j hj ↦ by simp [hj], Pi.single_eq_same, one_smul]⟩
  have hCconsume (x : J × Bool) : consume x ∈ C := hCgen (.inl x)
  have hCtrade (x : J × ι × Bool) : trade x ∈ C := hCgen (.inr (.inl x))
  -- At the last date the incidence is the identity.
  let lastNode (b : B) : J := ⟨Fin.last T, b⟩
  have hχlast (b b' : B) : χ (lastNode b) b' = if b' = b then 1 else 0 := by
    have : atomOf 𝓕 (lastNode b).1 (b'.rep) = b' := atomOf_rep b'
    simp only [χ]
    exact if_congr (by rw [this]) rfl rfl
  have hex (j : J) : ∃ w : J → ℝ, 0 ≤ w ∧ w ≠ 0 ∧ (∀ i ∉ last, w i = 0) ∧
      ∃ x : κ → ℝ, 0 ≤ x ∧ ∑ k, x k • g k = (w - Pi.single (M := fun _ ↦ ℝ) j 1, 0) := by
    let w : J → ℝ := ∑ b, χ j b • Pi.single (M := fun _ ↦ ℝ) (lastNode b) 1
    have hχ0 (b : B) : 0 ≤ χ j b := by
      simp only [χ]
      split_ifs <;> norm_num
    have hw : 0 ≤ w := Finset.sum_nonneg fun b _ ↦
      smul_nonneg (hχ0 b) (Pi.single_nonneg.2 zero_le_one)
    refine ⟨w, hw, fun h ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · have hb : χ j (atomOf 𝓕 T (j.2.rep)) = 1 :=
        ite_eq_left ((atomOf_rep_atomOf (hJT j)).trans (atomOf_rep j.2))
      have h0 := congrFun h (lastNode (atomOf 𝓕 T (j.2.rep)))
      have hle : χ j (atomOf 𝓕 T (j.2.rep)) ≤ w (lastNode (atomOf 𝓕 T (j.2.rep))) := by
        simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine le_trans (by simp) (Finset.single_le_sum
          (fun b _ ↦ mul_nonneg (hχ0 b) ?_) (Finset.mem_univ (atomOf 𝓕 T (j.2.rep))))
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      rw [hb, h0, Pi.zero_apply] at hle
      exact absurd hle (by norm_num)
    · simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ), mul_zero]
      rintro rfl
      exact hi rfl
    · have h : ∑ b, χ j b • consume (lastNode b, true) + consume (j, false) ∈ C :=
        hCadd (hCsum _ _ fun b _ ↦ hCsmul (hCconsume _) (hχ0 b)) (hCconsume _)
      have heq : ∑ b, χ j b • consume (lastNode b, true) + consume (j, false)
          = (w - Pi.single (M := fun _ ↦ ℝ) j 1, 0) := by
        refine Prod.ext ?_ (funext fun r ↦ ?_)
        · simp [consume, sgn, w, Prod.fst_sum, Pi.single_neg, sub_eq_add_neg]
        · obtain ⟨b', _ | i⟩ := r <;>
            simp [consume, sgn, Prod.snd_sum, Finset.sum_apply, hχlast, mul_ite]
      exact heq ▸ h
  have hsurj (r : B × Option ι → ℝ) : ∃ x : κ → ℝ, 0 ≤ x ∧ (∑ k, x k • g k).2 = r := by
    have hconsume (b : B) (a : ℝ) : ∃ y ∈ C, y.2 = Pi.single (b, none) a := by
      have h (side : Bool) (v : ℝ) (hv : 0 ≤ v) (hva : -(sgn side * v) = a) :
          ∃ y ∈ C, y.2 = Pi.single (b, none) a := by
        refine ⟨v • consume (lastNode b, side), hCsmul (hCconsume _) hv, funext fun r ↦ ?_⟩
        obtain ⟨b', _ | i⟩ := r
        · by_cases hb : b' = b
          · subst hb
            simp only [consume, hχlast, Prod.smul_snd, Pi.smul_apply, Option.elim_none, ite_true,
              mul_one, smul_eq_mul, Pi.single_eq_same, ← hva]
            ring
          · simp [consume, hχlast, hb]
        · simp [consume]
      rcases le_total a 0 with ha | ha
      · exact h true (-a) (neg_nonneg.2 ha) (by simp [sgn])
      · exact h false a ha (by simp [sgn])
    have hshare (b : B) (i : ι) (a : ℝ) : ∃ y ∈ C, y.2 = Pi.single (b, some i) a := by
      have h (side : Bool) (v : ℝ) (hv : 0 ≤ v) (hva : sgn side * v = a) :
          ∃ y ∈ C, y.2 = Pi.single (b, some i) a := by
        obtain ⟨y, hy, hy2⟩ := hconsume b (v * (sgn side * price side (lastNode b) i))
        refine ⟨v • trade (lastNode b, i, side) + y, hCadd (hCsmul (hCtrade _) hv) hy,
          funext fun r ↦ ?_⟩
        rw [Prod.snd_add, Pi.add_apply, hy2]
        obtain ⟨b', _ | i'⟩ := r
        · by_cases hb : b' = b
          · subst hb
            simp [trade, hχlast]
          · simp [trade, hχlast, hb]
        · by_cases hb : b' = b
          · subst hb
            by_cases hi : i' = i
            · subst hi
              simp [trade, hχlast, ← hva, mul_comm]
            · simp [trade, hχlast, hi]
          · simp [trade, hχlast, hb]
      rcases le_total 0 a with ha | ha
      · exact h true a ha (by simp [sgn])
      · exact h false (-a) (neg_nonneg.2 ha) (by simp [sgn])
    have hbasis (k : B × Option ι) : ∃ y ∈ C, y.2 = Pi.single k (r k) := by
      obtain ⟨b, _ | i⟩ := k
      exacts [hconsume b _, hshare b i _]
    choose y hyC hy using hbasis
    obtain ⟨x, hx, hxy⟩ : ∑ k, y k ∈ C :=
      Finset.sum_induction y (· ∈ C) (fun _ _ ↦ hCadd) hC0 fun k _ ↦ hyC k
    exact ⟨x, hx, by rw [hxy, Prod.snd_sum, Finset.sum_congr rfl fun k _ ↦ hy k,
      Finset.univ_sum_single]⟩
  -- The given plan is optimal against every combination that leaves nothing over.
  have hcone (x : κ → ℝ) (hx : 0 ≤ x) (h0 : (∑ k, x k • g k).2 = 0)
      (hmem : ∀ j, zs j + (∑ k, x k • g k).1 j ∈ Dn j) :
      ∑ j, un j (zs j + (∑ k, x k • g k).1 j) ≤ ∑ j, un j (zs j) := by
    rw [hz] at hmem ⊢
    -- a small multiple of the combination is a plan
    have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε ≤ 1 ∧
        ∀ (side : Bool) (j : J) (i : ι), 0 ≤ q side j i + ε * net x side j i := by
      refine (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)).and ?_
      refine Filter.eventually_all.2 fun side ↦ Filter.eventually_all.2 fun j ↦
        Filter.eventually_all.2 fun i ↦ ?_
      have hq : 0 ≤ q side j i := by
        cases side
        exacts [hopt.sell_nonneg _ _ _, hopt.buy_nonneg _ _ _]
      rcases hq.lt_or_eq with h | h
      · have : Filter.Tendsto (fun ε : ℝ ↦ q side j i + ε * net x side j i) (nhds 0)
            (nhds (q side j i)) := by
          have hc : Continuous fun ε : ℝ ↦ q side j i + ε * net x side j i := by fun_prop
          simpa using hc.tendsto 0
        exact eventually_nhdsWithin_of_eventually_nhds
          ((this.eventually_const_lt h).mono fun _ ↦ le_of_lt)
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hn : 0 ≤ net x side j i := by
          simp only [net, dite_eq_right h.not_lt, sub_zero]
          exact hx _
        rw [← h, zero_add]
        exact mul_nonneg (le_of_lt hε) hn
    obtain ⟨ε, ⟨hε1, hε⟩, hε0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    replace hε0 : 0 < ε := hε0
    let trades (side : Bool) (t : ℕ) (ω : Ω) (i : ι) : ℝ :=
      (if side then buy t ω i else sell t ω i) + ε * proc (fun j ↦ net x side j i) t ω
    have htrades (side : Bool) : StronglyAdapted 𝓕 (trades side) := fun t ↦ by
      refine (continuous_pi fun i ↦ continuous_apply i).comp_stronglyMeasurable ?_
      have h₀ : StronglyMeasurable[𝓕 t] fun ω ↦ (if side then buy t ω else sell t ω) := by
        cases side
        exacts [hopt.adapted_sell t, hopt.adapted_buy t]
      have h₁ : StronglyMeasurable[𝓕 t] fun ω i ↦ proc (fun j ↦ net x side j i) t ω := by
        by_cases ht : t ≤ T
        · simp only [proc, dite_eq_left ht]
          exact stronglyMeasurable_atomOf le_rfl fun a i ↦
            net x side ⟨⟨t, Nat.lt_succ_of_le ht⟩, a⟩ i
        · simp only [proc, dite_eq_right ht]
          exact stronglyMeasurable_const
      cases side <;> exact h₀.add (h₁.const_smul ε)
    have hnonneg (side : Bool) (t : ℕ) (ω : Ω) (i : ι) : 0 ≤ trades side t ω i := by
      by_cases ht : t ≤ T
      · have h := hε side (node t ht ω) i
        simp only [q, node, apply_rep hopt.adapted_buy, apply_rep hopt.adapted_sell] at h
        simpa only [trades, proc, dite_eq_left ht, node] using h
      · simp only [trades, proc, dite_eq_right ht, mul_zero, add_zero]
        cases side
        exacts [hopt.sell_nonneg _ _ _, hopt.buy_nonneg _ _ _]
    let c' (t : ℕ) (ω : Ω) : ℝ := c t ω + ε * proc (eat x) t ω
    have hc' : StronglyAdapted 𝓕 c' := fun t ↦
      (hopt.adapted_consumption t).add ((hproc _ t).const_smul ε)
    have hrepT (ω : Ω) (t : Fin (T + 1)) :
        atomOf 𝓕 t ((atomOf 𝓕 T ω).rep) = atomOf 𝓕 t ω :=
      atomOf_rep_atomOf (Nat.lt_succ_iff.1 t.2)
    have hfin (ω : Ω) (t : Fin (T + 1)) (z : J → ℝ) :
        proc z t ω = z ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ := by
      simp only [proc, dite_eq_left (Nat.lt_succ_iff.1 t.2), node, hrepT, Fin.eta]
    have hplan' : IsConsumptionPlan 𝓕 T bid ask η₀ η (trades true) (trades false) c' := by
      refine ⟨htrades _, htrades _, hc', hnonneg _, hnonneg _, fun ω i ↦ ?_, fun ω ↦ ?_⟩
      · have h₁ := hopt.shares ω i
        have h₂ := congrFun h0 (atomOf 𝓕 T ω, some i)
        rw [hshares, Pi.zero_apply] at h₂
        rw [hrange] at h₁ ⊢
        have : ∀ t : Fin (T + 1), trades true t ω i - trades false t ω i
            = (buy t ω i - sell t ω i) + ε * (net x true ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ i
              - net x false ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ i) := fun t ↦ by
          simp only [trades, hfin, ite_true, Bool.false_eq_true, ite_false]
          ring
        rw [Finset.sum_congr rfl fun t _ ↦ this t, Finset.sum_add_distrib, ← Finset.mul_sum, h₂,
          mul_zero, add_zero]
        exact h₁
      · have h₁ := hopt.bank ω
        have h₂ := congrFun h0 (atomOf 𝓕 T ω, none)
        rw [hbank, Pi.zero_apply] at h₂
        rw [hrange] at h₁ ⊢
        have : ∀ t : Fin (T + 1),
            ∑ i, (bid t ω i * trades false t ω i - ask t ω i * trades true t ω i) - c' t ω
            = (∑ i, (bid t ω i * sell t ω i - ask t ω i * buy t ω i) - c t ω)
              + ε * (∑ i, (price false ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ i
                    * net x false ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ i
                  - price true ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ i
                    * net x true ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ i)
                - eat x ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩) := fun t ↦ by
          have hp (i : ι) (side : Bool) : price side ⟨t, atomOf 𝓕 t ((atomOf 𝓕 T ω).rep)⟩ i
              = if side then ask t ω i else bid t ω i := by
            simp only [price, hrepT, apply_rep hask, apply_rep hbid]
          simp only [c', trades, hfin, hp, ite_true, Bool.false_eq_true, ite_false]
          have hsplit (N M : ι → ℝ) : ∑ i, (bid t ω i * (sell t ω i + ε * N i)
                - ask t ω i * (buy t ω i + ε * M i))
              = ∑ i, (bid t ω i * sell t ω i - ask t ω i * buy t ω i)
                + ε * ∑ i, (bid t ω i * N i - ask t ω i * M i) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsplit]
          ring
        rw [Finset.sum_congr rfl fun t _ ↦ this t, Finset.sum_add_distrib, ← Finset.mul_sum, h₂,
          mul_zero, add_zero]
        exact h₁
    have hc'j (j : J) : c' j.1 (j.2.rep) = zs j + ε * eat x j := by
      simp only [c', zs, proc, dite_eq_left (hJT j), node, atomOf_rep, Fin.eta, Sigma.eta]
    have hmix (j : J) : zs j + ε * eat x j ∈ Dn j
        ∧ (1 - ε) * un j (zs j) + ε * un j (zs j + eat x j) ≤ un j (zs j + ε * eat x j) := by
      have h1 : 0 ≤ 1 - ε := sub_nonneg.2 hε1
      have hsum : 1 - ε + ε = 1 := sub_add_cancel 1 ε
      have heq : (1 - ε) • zs j + ε • (zs j + eat x j) = zs j + ε * eat x j := by
        simp only [smul_eq_mul]
        ring
      have h₁ := hDconv j (hzs j) (hmem j) h1 hε0.le hsum
      have h₂ := (huconc j).2 (hzs j) (hmem j) h1 hε0.le hsum
      rw [heq] at h₁ h₂
      exact ⟨h₁, by simpa only [smul_eq_mul] using h₂⟩
    have hdom : ∀ t ≤ T, ∀ ω, c' t ω ∈ D t ω := fun t ht ω ↦ by
      have h := (hmix (node t ht ω)).1 ω mem_atomOf
      have heq : c' t ω = zs (node t ht ω) + ε * eat x (node t ht ω) := by
        simp only [c', zs, proc, dite_eq_left ht, node, apply_rep hopt.adapted_consumption]
      exact heq ▸ h
    have h := hopt.optimal _ _ _ hplan' hdom
    rw [hEU c' hc', hEU c hopt.adapted_consumption] at h
    simp only [hc'j] at h
    have h' := (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hmix j).2).trans h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h'
    exact le_of_mul_le_mul_left (by linarith [show ∑ j, un j (c j.1 (j.2.rep)) = ∑ j, un j (zs j)
      from rfl]) hε0
  -- The constraint qualification on the nodes.
  have hq : (∃ x : κ → ℝ, 0 ≤ x ∧ (∑ k, x k • g k).2 = 0 ∧
        ∀ j, ∃ s ∈ Dn j, s < zs j + (∑ k, x k • g k).1 j) ∨ ∀ j, ∀ s ∈ Dn j, zs j ≤ s := by
    refine hqual.imp (fun ⟨buy', sell', c', h, hint⟩ ↦ ?_) fun h j s hs ↦
      h _ (hJT j) _ s (hs _ (hrep j))
    obtain ⟨x, hx, hxy⟩ := hplan h
    refine ⟨x, hx, by rw [hxy], fun j ↦ ?_⟩
    rw [hxy]
    simp only [add_sub_cancel]
    choose s hs hlt using fun ω ↦ hint _ (hJT j) ω
    have hne : (Finset.univ.filter (· ∈ j.2.1)).Nonempty := ⟨j.2.rep, by simpa using hrep j⟩
    refine ⟨(Finset.univ.filter (· ∈ j.2.1)).sup' hne s, fun ω hω ↦ ?_, ?_⟩
    · exact hup _ (hJT j) ω (Finset.le_sup' s (by simpa using hω)) (hs ω)
    · refine (Finset.sup'_lt_iff hne).2 fun ω hω ↦ (hlt ω).trans_eq ?_
      have hω' : ω ∈ (atomOf 𝓕 j.1 (j.2.rep)).1 := by
        rw [atomOf_rep]
        simpa using hω
      exact apply_eq_of_mem_atomOf (h.adapted_consumption _) hω'
  obtain ⟨π, τ, hπ, hτ, hbudget⟩ :=
    exists_pos_supporting_price g hsurj hDn huconc humono hustrict hex hzs hcone hq
  -- Read the multipliers: the state price of a node and the value of a share there.
  let Z (j : J) : ℝ := ∑ b, χ j b * τ (b, none)
  let W (j : J) (i : ι) : ℝ := ∑ b, χ j b * τ (b, some i)
  have hτconsume (j : J) (side : Bool) : sgn side * π j - sgn side * Z j ≤ 0 := by
    have h := hτ (.inl (j, side))
    simp only [g, Sum.elim_inl, consume, Fintype.sum_prod_type, Fintype.sum_option,
      Option.elim_none, Option.elim_some, mul_zero, Finset.sum_const_zero, add_zero,
      Pi.single_apply, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    refine le_of_eq_of_le ?_ h
    simp only [Z, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hπZ (j : J) : π j = Z j := by
    have h₁ := hτconsume j true
    have h₂ := hτconsume j false
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at h₁ h₂
    linarith
  have hZ (j : J) : 0 < Z j := hπZ j ▸ hπ j
  have htrade (x : J × ι × Bool) : ∑ j, π j * (trade x).1 j + ∑ r, τ r * (trade x).2 r
      = sgn x.2.2 * (W x.1 x.2.1 - price x.2.2 x.1 x.2.1 * Z x.1) := by
    simp only [trade, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      Fintype.sum_prod_type, Fintype.sum_option, Option.elim_none, Option.elim_some,
      mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [W, Z, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hbuy (j : J) (i : ι) : W j i ≤ ask j.1 (j.2.rep) i * Z j := by
    have h : _ ≤ (0 : ℝ) := hτ (.inr (.inl (j, i, true)))
    simp only [g, Sum.elim_inr, Sum.elim_inl] at h
    rw [htrade] at h
    simpa [sgn, price, sub_nonpos] using h
  have hsell (j : J) (i : ι) : bid j.1 (j.2.rep) i * Z j ≤ W j i := by
    have h : _ ≤ (0 : ℝ) := hτ (.inr (.inl (j, i, false)))
    simp only [g, Sum.elim_inr, Sum.elim_inl] at h
    rw [htrade] at h
    simpa [sgn, price, sub_nonpos] using h
  have hundo (j : J) (i : ι) (side : Bool) (h : 0 < q side j i) :
      W j i = price side j i * Z j := by
    have h₁ : _ ≤ (0 : ℝ) := hτ (.inr (.inr ⟨(j, i, side), h⟩))
    have h₂ : _ ≤ (0 : ℝ) := hτ (.inr (.inl (j, i, side)))
    simp only [g, Sum.elim_inr, Sum.elim_inl, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
      mul_neg, Finset.sum_neg_distrib, ← neg_add] at h₁ h₂
    rw [htrade] at h₁ h₂
    have h₃ : sgn side * (W j i - price side j i * Z j) = 0 := le_antisymm h₂ (neg_nonpos.1 h₁)
    have h₄ : sgn side ≠ 0 := by cases side <;> norm_num [sgn]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h₃).resolve_left h₄)
  -- The shadow price, frozen after `T`.
  let atT (t : ℕ) (ω : Ω) : J := node (min t T) (min_le_right _ _) ω
  let S (t : ℕ) (ω : Ω) (i : ι) : ℝ := W (atT t ω) i / Z (atT t ω)
  have hatT (t : ℕ) (ht : t ≤ T) (ω : Ω) : atT t ω = node t ht ω := by
    have h (s : ℕ) (hs : s ≤ T) (hst : s = t) : node s hs ω = node t ht ω := by
      subst hst
      rfl
    exact h (min t T) (min_le_right t T) (min_eq_left ht)
  have hS : StronglyAdapted 𝓕 S := fun t ↦
    stronglyMeasurable_atomOf (min_le_left t T) fun a i ↦
      W ⟨⟨min t T, Nat.lt_succ_of_le (min_le_right _ _)⟩, a⟩ i
        / Z ⟨⟨min t T, Nat.lt_succ_of_le (min_le_right _ _)⟩, a⟩
  have hspread : ∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i) := fun t ht ω i ↦ by
    simp only [S, hatT t ht]
    have h₁ := hsell (node t ht ω) i
    have h₂ := hbuy (node t ht ω) i
    simp only [node, apply_rep hbid, apply_rep hask] at h₁ h₂
    exact ⟨(le_div_iff₀ (hZ _)).2 h₁, (div_le_iff₀ (hZ _)).2 h₂⟩
  have hSbuy : ∀ t ≤ T, ∀ ω i, 0 < buy t ω i → S t ω i = ask t ω i := fun t ht ω i h ↦ by
    have h' := hundo (node t ht ω) i true (by simpa [q, node, apply_rep hopt.adapted_buy] using h)
    simp only [price, ite_true, node, apply_rep hask] at h'
    simp only [S, hatT t ht]
    exact (div_eq_iff (hZ _).ne').2 h'
  have hSsell : ∀ t ≤ T, ∀ ω i, 0 < sell t ω i → S t ω i = bid t ω i := fun t ht ω i h ↦ by
    have h' := hundo (node t ht ω) i false (by simpa [q, node, apply_rep hopt.adapted_sell] using h)
    simp only [price, Bool.false_eq_true, ite_false, node, apply_rep hbid] at h'
    simp only [S, hatT t ht]
    exact (div_eq_iff (hZ _).ne').2 h'
  -- Every frictionless plan at `S` has the same cost.
  have hcost {buy' sell' c'} (h : IsConsumptionPlan 𝓕 T S S η₀ η buy' sell' c') :
      ∑ j, π j * c' j.1 (j.2.rep)
        = η₀ * ∑ b, τ (b, none) + ∑ b, ∑ i, τ (b, some i) * η i := by
    have hnode (t : Fin (T + 1)) (f : FiltrationAtom 𝓕 t → ℝ) :
        ∑ a, Z ⟨t, a⟩ * f a = ∑ b, τ (b, none) * f (atomOf 𝓕 t (b.rep)) := by
      simp only [Z, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hχ t (Nat.lt_succ_iff.1 t.2) b f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [Fin.eta]; ring
    have h₁ : ∑ j, π j * c' j.1 (j.2.rep)
        = ∑ b, τ (b, none) * ∑ t : Fin (T + 1), c' t (b.rep) := by
      rw [hsumJ]
      simp only [hπZ, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := B))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hnode t fun a ↦ c' t (a.rep)]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [apply_rep h.adapted_consumption]
    have h₂ (t : Fin (T + 1)) (i : ι) :
        ∑ b, τ (b, none) * (S t (b.rep) i * (sell' t (b.rep) i - buy' t (b.rep) i))
          = ∑ b, τ (b, some i) * (sell' t (b.rep) i - buy' t (b.rep) i) := by
      have ht := Nat.lt_succ_iff.1 t.2
      let δ (a : FiltrationAtom 𝓕 t) : ℝ := sell' t (a.rep) i - buy' t (a.rep) i
      have hδ (b : B) : sell' t (b.rep) i - buy' t (b.rep) i = δ (atomOf 𝓕 t (b.rep)) := by
        simp only [δ, apply_rep h.adapted_sell, apply_rep h.adapted_buy]
      have hSb (b : B) : S t (b.rep) i = W ⟨t, atomOf 𝓕 t (b.rep)⟩ i
          / Z ⟨t, atomOf 𝓕 t (b.rep)⟩ := by
        simp only [S, hatT t ht, node, Fin.eta]
      simp only [hδ, hSb]
      rw [← hnode t fun a ↦ W ⟨t, a⟩ i / Z ⟨t, a⟩ * δ a]
      have : ∀ a, Z ⟨t, a⟩ * (W ⟨t, a⟩ i / Z ⟨t, a⟩ * δ a) = W ⟨t, a⟩ i * δ a := fun a ↦ by
        rw [← mul_assoc, mul_div_cancel₀ _ (hZ _).ne']
      rw [Finset.sum_congr rfl fun a _ ↦ this a]
      simp only [W, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hχ t ht b δ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [Fin.eta]; ring
    have h₃ (b : B) : ∑ t : Fin (T + 1), c' t (b.rep) = η₀ + ∑ t : Fin (T + 1), ∑ i,
        S t (b.rep) i * (sell' t (b.rep) i - buy' t (b.rep) i) := by
      have h' := h.bank (b.rep)
      rw [hrange] at h'
      simp only [mul_sub, Finset.sum_sub_distrib] at h' ⊢
      linarith
    have h₄ (b : B) (i : ι) : ∑ t : Fin (T + 1), (sell' t (b.rep) i - buy' t (b.rep) i) = η i := by
      have h' := h.shares (b.rep) i
      rw [hrange] at h'
      rw [Finset.sum_sub_distrib] at h' ⊢
      linarith
    rw [h₁]
    simp only [h₃, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    · simp only [Finset.mul_sum]
      calc ∑ b, ∑ t : Fin (T + 1), ∑ i,
            τ (b, none) * (S t (b.rep) i * (sell' t (b.rep) i - buy' t (b.rep) i))
          = ∑ t : Fin (T + 1), ∑ i, ∑ b,
            τ (b, none) * (S t (b.rep) i * (sell' t (b.rep) i - buy' t (b.rep) i)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
        _ = ∑ t : Fin (T + 1), ∑ i, ∑ b,
            τ (b, some i) * (sell' t (b.rep) i - buy' t (b.rep) i) :=
            Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ h₂ t i
        _ = ∑ b, ∑ i, ∑ t : Fin (T + 1),
            τ (b, some i) * (sell' t (b.rep) i - buy' t (b.rep) i) := by
            rw [Finset.sum_comm]
            exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
        _ = ∑ b, ∑ i, τ (b, some i) * η i :=
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.mul_sum, h₄]
  -- The given plan is a frictionless plan at `S`.
  have hself : IsConsumptionPlan 𝓕 T S S η₀ η buy sell c := by
    refine ⟨hopt.adapted_buy, hopt.adapted_sell, hopt.adapted_consumption, hopt.buy_nonneg,
      hopt.sell_nonneg, hopt.shares, fun ω ↦ ?_⟩
    refine (congrArg (η₀ + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)).trans (hopt.bank ω)
    replace ht : t ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    refine congrArg (· - c t ω) (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    · rcases (hopt.sell_nonneg t ω i).lt_or_eq with h | h
      · rw [hSsell t ht ω i h]
      · simp [← h]
    · rcases (hopt.buy_nonneg t ω i).lt_or_eq with h | h
      · rw [hSbuy t ht ω i h]
      · simp [← h]
  have hSopt : IsOptimalPlan P 𝓕 T S S η₀ η D u buy sell c := by
    refine ⟨hself, hopt.mem_domain, fun buy' sell' c' h hdom ↦ ?_⟩
    rw [hEU c' h.adapted_consumption, hEU c hopt.adapted_consumption]
    refine hbudget _ (fun j ω hω ↦ ?_) ((hcost h).trans (hcost hself).symm).le
    have hω' : ω ∈ (atomOf 𝓕 j.1 (j.2.rep)).1 := by rwa [atomOf_rep]
    have heq : c' j.1 ω = c' j.1 (j.2.rep) :=
      apply_eq_of_mem_atomOf (h.adapted_consumption _) hω'
    exact heq ▸ hdom _ (hJT j) ω
  -- The multipliers as martingales: the consistent price system.
  let Y (o : Option ι) (ω : Ω) : ℝ := τ (atomOf 𝓕 T ω, o) / P.real (atomOf 𝓕 T ω).1
  have hYm (o : Option ι) : StronglyMeasurable[𝓕 T] (Y o) :=
    stronglyMeasurable_atomOf le_rfl fun a ↦ τ (a, o) / P.real a.1
  let M (o : Option ι) (t : ℕ) : Ω → ℝ := P[Y o | 𝓕 (min t T)]
  have hae {f g : Ω → ℝ} (h : f =ᵐ[P] g) : f = g := funext fun ω ↦ by
    by_contra hne
    have h0 : P {ω} = 0 := measure_mono_null (singleton_subset_iff.2 hne) (ae_iff.1 h)
    exact (hP ω).ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
  have hMmart (o : Option ι) : Martingale (M o) 𝓕 P := by
    have : M o = fun t ↦ P[Y o | 𝓕 t] := by
      funext t
      rcases le_total t T with h | h
      · simp only [M, min_eq_left h]
      · simp only [M, min_eq_right h]
        rw [condExp_of_stronglyMeasurable (𝓕.le T) (hYm o) Integrable.of_finite,
          condExp_of_stronglyMeasurable (𝓕.le t) ((hYm o).mono (𝓕.mono h)) Integrable.of_finite]
    rw [this]
    exact martingale_condExp _ _ _
  have hMnode (o : Option ι) (t : ℕ) (ω : Ω) :
      P.real (atomOf 𝓕 (min t T) ω).1 * M o t ω = ∑ b, χ (atT t ω) b * τ (b, o) := by
    have ht := min_le_right t T
    let a := atomOf 𝓕 (min t T) ω
    have ha : MeasurableSet[𝓕 (min t T)] a.1 :=
      @MeasurableSet.measurableAtom_of_countable Ω (𝓕 (min t T)) _ _
    have h₃ : ∫ x in a.1, Y o x ∂P = ∑ b, χ (atT t ω) b * τ (b, o) := by
      have hsub (b : B) (x : Ω) (hx : atomOf 𝓕 T x = b) :
          x ∈ a.1 ↔ atomOf 𝓕 (min t T) (b.rep) = a := by
        have hx' : atomOf 𝓕 (min t T) (b.rep) = atomOf 𝓕 (min t T) x := by
          rw [← hx]
          exact atomOf_rep_atomOf ht
        rw [hx']
        exact ⟨fun h ↦ atomOf_eq_of_mem h, fun h ↦ h ▸ mem_atomOf⟩
      have hfiber (b : B) : ∑ x ∈ Finset.univ.filter (fun x ↦ atomOf 𝓕 T x = b),
          (if x ∈ a.1 then P.real {x} * Y o x else 0) = χ (atT t ω) b * τ (b, o) := by
        have hb0 : 0 < P.real b.1 := by
          refine (hP (b.rep)).trans_le (measureReal_mono (singleton_subset_iff.2 ?_))
          exact FiltrationAtom.rep_mem b
        have hPb : ∑ x ∈ Finset.univ.filter (fun x ↦ atomOf 𝓕 T x = b), P.real {x}
            = P.real b.1 := by
          rw [sum_measureReal_singleton]
          congr 1
          ext x
          simp [mem_iff_atomOf_eq]
        have hχab : χ (atT t ω) b = if atomOf 𝓕 (min t T) (b.rep) = a then 1 else 0 := rfl
        rw [Finset.sum_congr rfl fun x hx ↦ show (if x ∈ a.1 then P.real {x} * Y o x else 0)
          = P.real {x} * (χ (atT t ω) b * (τ (b, o) / P.real b.1)) by
            have hx' := (Finset.mem_filter.1 hx).2
            rw [hχab]
            simp only [hsub b x hx', Y, hx']
            split_ifs <;> simp, ← Finset.sum_mul, hPb]
        field_simp
      rw [← integral_indicator (𝓕.le _ _ ha), integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul, indicator_apply, mul_ite, mul_zero]
      rw [← Finset.sum_fiberwise Finset.univ (atomOf 𝓕 T)]
      exact Finset.sum_congr rfl fun b _ ↦ hfiber b
    exact (measureReal_atomOf_mul_condExp P _ _ _).trans h₃
  have hatom (t : ℕ) (ω : Ω) : 0 < P.real (atomOf 𝓕 t ω).1 :=
    (hP ω).trans_le (measureReal_mono (singleton_subset_iff.2 mem_atomOf))
  have hZ₀ (t : ℕ) (ω : Ω) : 0 < M none t ω :=
    pos_of_mul_pos_right ((hZ (atT t ω)).trans_eq (hMnode none t ω).symm) (hatom _ _).le
  have hZ₁ (i : ι) (t : ℕ) (ω : Ω) : M none t ω * S t ω i = M (some i) t ω := by
    have h₀ : P.real (atomOf 𝓕 (min t T) ω).1 * M none t ω = Z (atT t ω) := hMnode none t ω
    have h₁ : P.real (atomOf 𝓕 (min t T) ω).1 * M (some i) t ω = W (atT t ω) i :=
      hMnode (some i) t ω
    simp only [S, ← h₀, ← h₁]
    have := (hatom (min t T) ω).ne'
    have := (hZ₀ t ω).ne'
    field_simp
  have hfreeze (o : Option ι) : (fun t ↦ M o (min t T)) = M o := by
    funext t
    simp only [M, min_assoc, min_self]
  refine ⟨S, hS, hspread, hSbuy, hSsell, hSopt, M none, fun i ↦
    ⟨hZ₀, (hfreeze none).symm ▸ hMmart none, ?_, .of_forall fun ω t ht ↦ ?_⟩⟩
  · simp only [hZ₁, hfreeze]
    exact ProbabilityTheory.Martingale.IsLocalMartingale (hMmart _)
      fun ω ↦ continuous_of_discreteTopology.isCadlag
  · rw [mul_div_cancel_left₀ _ (hZ₀ t ω).ne']
    exact hspread t ht ω i

/-- **Shadow prices for utilities of nonnegative consumption**: with every domain between `(0, ∞)`
and `[0, ∞)` (logarithmic, power, square-root, linear utility), positive bid prices at date `0` and
nonnegative initial holdings, an optimal plan has a shadow price. This covers the empty endowment,
where the optimal consumption is `0`. -/
theorem exists_shadowPrice (hP : ∀ ω, 0 < P.real {ω})
    (hbid : StronglyAdapted 𝓕 bid) (hask : StronglyAdapted 𝓕 ask)
    (hbid0 : ∀ ω i, 0 < bid 0 ω i) (hη₀ : 0 ≤ η₀) (hη : ∀ i, 0 ≤ η i)
    (hD : ∀ t ≤ T, ∀ ω, Ioi 0 ⊆ D t ω ∧ D t ω ⊆ Ici 0)
    (hup : ∀ t ≤ T, ∀ ω, IsUpperSet (D t ω)) (hconc : ∀ t ≤ T, ∀ ω, ConcaveOn ℝ (D t ω) (u t ω))
    (hmono : ∀ t ≤ T, ∀ ω, MonotoneOn (u t ω) (D t ω))
    (hstrict : ∀ ω, StrictMonoOn (u T ω) (D T ω))
    (hopt : IsOptimalPlan P 𝓕 T bid ask η₀ η D u buy sell c) :
    ∃ S : ℕ → Ω → ι → ℝ, StronglyAdapted 𝓕 S ∧
      (∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) ∧
      (∀ t ≤ T, ∀ ω i, 0 < buy t ω i → S t ω i = ask t ω i) ∧
      (∀ t ≤ T, ∀ ω i, 0 < sell t ω i → S t ω i = bid t ω i) ∧
      IsOptimalPlan P 𝓕 T S S η₀ η D u buy sell c ∧
      ∃ Z₀ : ℕ → Ω → ℝ, ∀ i, IsConsistentPriceSystem P 𝓕 T (fun t ω ↦ bid t ω i)
        (fun t ω ↦ ask t ω i) Z₀ (fun t ω ↦ Z₀ t ω * S t ω i) := by
  have := Fintype.ofFinite Ω
  refine exists_shadowPrice_of_qualification hP hbid hask hup hconc hmono hstrict hopt ?_
  by_cases hzero : η₀ = 0 ∧ η = 0
  · -- Nothing to start with: a plan that consumed something could be doubled, so `c = 0`.
    obtain ⟨rfl, rfl⟩ := hzero
    have hc0 (t : ℕ) (ht : t ≤ T) (ω : Ω) : 0 ≤ c t ω := (hD t ht ω).2 (hopt.mem_domain t ht ω)
    let total (ω : Ω) : ℝ := ∑ s ∈ Finset.range (T + 1), c s ω
    have htotal (ω : Ω) : 0 ≤ total ω := Finset.sum_nonneg fun s hs ↦
      hc0 s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)) ω
    let c' (t : ℕ) (ω : Ω) : ℝ := c t ω + if t = T then total ω else 0
    have hle (t : ℕ) (ω : Ω) : c t ω ≤ c' t ω := by
      refine le_add_of_nonneg_right ?_
      split_ifs
      exacts [htotal ω, le_rfl]
    have hc' : StronglyAdapted 𝓕 c' := fun t ↦ by
      refine (hopt.adapted_consumption t).add ?_
      by_cases ht : t = T
      · subst ht
        simp only [ite_true]
        refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
        exact (hopt.adapted_consumption s).mono
          (𝓕.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))
      · simp only [ite_eq_right ht]
        exact stronglyMeasurable_const
    have hshares (ω : Ω) (i : ι) :
        ∑ t ∈ Finset.range (T + 1), (buy t ω i - sell t ω i) = 0 := by
      simpa using hopt.shares ω i
    have hplan : IsConsumptionPlan 𝓕 T bid ask 0 0 ((2 : ℝ) • buy) ((2 : ℝ) • sell) c' := by
      refine ⟨hopt.adapted_buy.const_smul, hopt.adapted_sell.const_smul, hc',
        fun t ω i ↦ mul_nonneg zero_le_two (hopt.buy_nonneg t ω i),
        fun t ω i ↦ mul_nonneg zero_le_two (hopt.sell_nonneg t ω i), fun ω i ↦ ?_, fun ω ↦ ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum, hshares, mul_zero,
          Pi.zero_apply, add_zero]
      · have h := hopt.bank ω
        rw [zero_add, Finset.sum_sub_distrib] at h
        have h2 (t : ℕ) : ∑ i, (bid t ω i * ((2 : ℝ) • sell) t ω i
              - ask t ω i * ((2 : ℝ) • buy) t ω i)
            = 2 * ∑ i, (bid t ω i * sell t ω i - ask t ω i * buy t ω i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hsum : ∑ t ∈ Finset.range (T + 1), c' t ω = 2 * total ω := by
          simp only [c', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.self_mem_range_succ,
            ite_true, total]
          ring
        rw [zero_add, Finset.sum_sub_distrib, hsum]
        simp only [h2, ← Finset.mul_sum, total]
        linear_combination 2 * h
    have hdom (t : ℕ) (ht : t ≤ T) (ω : Ω) : c' t ω ∈ D t ω :=
      hup t ht ω (hle t ω) (hopt.mem_domain t ht ω)
    have htotal0 (ω : Ω) : total ω = 0 := by
      refine ((htotal ω).eq_of_not_lt fun hpos ↦ ?_).symm
      refine (hopt.optimal _ _ _ hplan hdom).not_gt ?_
      rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
      have hterm (ω : Ω) (t : ℕ) (ht : t ∈ Finset.range (T + 1)) :
          u t ω (c t ω) ≤ u t ω (c' t ω) := by
        have ht' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
        exact hmono t ht' ω (hopt.mem_domain t ht' ω) (hdom t ht' ω) (hle t ω)
      refine Finset.sum_lt_sum (fun ω _ ↦ smul_le_smul_of_nonneg_left
        (Finset.sum_le_sum (hterm ω)) measureReal_nonneg) ⟨ω, Finset.mem_univ _,
        smul_lt_smul_of_pos_left (Finset.sum_lt_sum (hterm ω)
          ⟨T, Finset.self_mem_range_succ T, ?_⟩) (hP ω)⟩
      refine hstrict ω (hopt.mem_domain T le_rfl ω) (hdom T le_rfl ω) ?_
      simpa only [c', ite_true] using lt_add_of_pos_right _ hpos
    refine Or.inr fun t ht ω x hx ↦ ?_
    have h : c t ω ≤ total ω := Finset.single_le_sum
      (fun s hs ↦ hc0 s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)) ω)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
    exact (h.trans_eq (htotal0 ω)).trans ((hD t ht ω).2 hx)
  · -- Something to start with: sell it all at date `0` and consume a positive amount each date.
    let wealth (ω : Ω) : ℝ := η₀ + ∑ i, bid 0 ω i * η i
    have hwealth (ω : Ω) : 0 < wealth ω := by
      have hsum : 0 ≤ ∑ i, bid 0 ω i * η i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hbid0 ω i).le (hη i)
      rcases hη₀.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg h hsum
      obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 :=
        Function.ne_iff.1 fun h0 ↦ hzero ⟨h.symm, h0⟩
      refine add_pos_of_nonneg_of_pos hη₀ (Finset.sum_pos' (fun i _ ↦
        mul_nonneg (hbid0 ω i).le (hη i)) ⟨i, Finset.mem_univ i, ?_⟩)
      exact mul_pos (hbid0 ω i) ((hη i).lt_of_ne' hi)
    let sell' (t : ℕ) (_ : Ω) : ι → ℝ := if t = 0 then η else 0
    let c' (_ : ℕ) (ω : Ω) : ℝ := wealth ω / (T + 1)
    have hc' : StronglyAdapted 𝓕 c' := fun t ↦ by
      have h0 : StronglyMeasurable[𝓕 t] (bid 0) := (hbid 0).mono (𝓕.mono (Nat.zero_le t))
      have hsum : StronglyMeasurable[𝓕 t] fun ω ↦ ∑ i, bid 0 ω i * η i :=
        Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          ((continuous_apply i).comp_stronglyMeasurable h0).mul_const _
      simp only [c', wealth, div_eq_mul_inv]
      exact (stronglyMeasurable_const.add hsum).mul_const _
    have hsell (ω : Ω) (f : ℕ → ι → ℝ) (i : ι) :
        ∑ t ∈ Finset.range (T + 1), f t i * sell' t ω i = f 0 i * η i := by
      rw [Finset.sum_eq_single 0 (fun t _ ht ↦ by simp [sell', ht]) (by simp)]
      simp [sell']
    refine Or.inl ⟨0, sell', c', ⟨stronglyAdapted_const' _ _, fun t ↦ stronglyMeasurable_const,
      hc', fun _ _ _ ↦ le_rfl, fun t ω i ↦ ?_, fun ω i ↦ ?_, fun ω ↦ ?_⟩,
      fun t _ ω ↦ ?_⟩
    · simp only [sell']
      split_ifs
      exacts [hη i, le_rfl]
    · have h := hsell ω (fun _ _ ↦ 1) i
      simp only [one_mul] at h
      simp only [Pi.zero_apply, zero_sub, Finset.sum_neg_distrib, h, add_neg_cancel]
    · have hsum : ∑ t ∈ Finset.range (T + 1), ∑ i, bid t ω i * sell' t ω i
          = ∑ i, bid 0 ω i * η i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ hsell ω (fun t ↦ bid t ω) i
      have hc : ∑ _t ∈ Finset.range (T + 1), wealth ω / (T + 1) = wealth ω := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
        field_simp
      simp only [Pi.zero_apply, mul_zero, sub_zero, c', Finset.sum_sub_distrib, hsum, hc, wealth]
      ring
    · have h : 0 < c' t ω := div_pos (hwealth ω) (by positivity)
      exact ⟨c' t ω / 2, (hD t ‹_› ω).1 (half_pos h), half_lt_self h⟩

/-- **Shadow prices when the last utility is finite on all of `ℝ`**: then any optimal plan has one,
whatever the prices and the initial holdings, since consumption at any date can be borrowed
against the last one. A utility on `ℝ` with values in `[−∞, ∞)` that is strictly increasing on the
whole line is of this kind. -/
theorem exists_shadowPrice_of_domain_eq_univ (hP : ∀ ω, 0 < P.real {ω})
    (hbid : StronglyAdapted 𝓕 bid) (hask : StronglyAdapted 𝓕 ask)
    (hD : ∀ ω, D T ω = univ)
    (hup : ∀ t ≤ T, ∀ ω, IsUpperSet (D t ω)) (hconc : ∀ t ≤ T, ∀ ω, ConcaveOn ℝ (D t ω) (u t ω))
    (hmono : ∀ t ≤ T, ∀ ω, MonotoneOn (u t ω) (D t ω))
    (hstrict : ∀ ω, StrictMono (u T ω))
    (hopt : IsOptimalPlan P 𝓕 T bid ask η₀ η D u buy sell c) :
    ∃ S : ℕ → Ω → ι → ℝ, StronglyAdapted 𝓕 S ∧
      (∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) ∧
      (∀ t ≤ T, ∀ ω i, 0 < buy t ω i → S t ω i = ask t ω i) ∧
      (∀ t ≤ T, ∀ ω i, 0 < sell t ω i → S t ω i = bid t ω i) ∧
      IsOptimalPlan P 𝓕 T S S η₀ η D u buy sell c ∧
      ∃ Z₀ : ℕ → Ω → ℝ, ∀ i, IsConsistentPriceSystem P 𝓕 T (fun t ω ↦ bid t ω i)
        (fun t ω ↦ ask t ω i) Z₀ (fun t ω ↦ Z₀ t ω * S t ω i) := by
  refine exists_shadowPrice_of_qualification hP hbid hask hup hconc hmono
    (fun ω ↦ (hstrict ω).strictMonoOn _) hopt (Or.inl ?_)
  -- consume one more at each date before `T` and pay for it at `T`
  let shift (t : ℕ) : ℝ := if t = T then -(T : ℝ) else 1
  have hshift : ∑ t ∈ Finset.range (T + 1), shift t = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun t ht ↦
      show shift t = 1 from ite_eq_right (Finset.mem_range.1 ht).ne]
    simp [shift]
  refine ⟨buy, sell, fun t ω ↦ c t ω + shift t,
    ⟨hopt.adapted_buy, hopt.adapted_sell,
      fun t ↦ (hopt.adapted_consumption t).add stronglyMeasurable_const,
      hopt.buy_nonneg, hopt.sell_nonneg, hopt.shares, fun ω ↦ ?_⟩, fun t ht ω ↦ ?_⟩
  · have h := hopt.bank ω
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift, add_zero] at h ⊢
    exact h
  · rcases ht.lt_or_eq with h | rfl
    · exact ⟨c t ω, hopt.mem_domain t ht ω,
        lt_add_of_pos_right _ (by simp [shift, h.ne])⟩
    · exact ⟨c t ω + shift t - 1, hD ω ▸ mem_univ _, sub_one_lt _⟩

end MathFinLib
