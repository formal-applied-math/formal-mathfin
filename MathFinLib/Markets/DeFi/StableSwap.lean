/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import MathFinLib.Markets.DeFi.ConstantProductAMM
public import MathFinLib.Markets.DeFi.ConstantMeanAMM
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.Order.IntermediateValue

/-!
# StableSwap invariant (Curve)

The StableSwap AMM of Egorov's whitepaper interpolates, through an amplification
coefficient $A \ge 0$, between the constant-product invariant the library's constant-product
pool implements and the constant-sum invariant: the whitepaper says its invariant is
constant-product when the leverage is zero and constant-sum when the leverage is infinite.
The invariant is transcribed in its printed form, for $n$ coins whose balances $x_i$ are
expressed in the whitepaper's units — those in which the coins' ideal price is $1$, so $D$
is the total amount when the coins have equal price:

$$A \, n^n \textstyle\sum_i x_i + D = A \, D \, n^n + \dfrac{D^{n+1}}{n^n \prod_i x_i}.$$

The equation is the root equation of `stableswapResidual`, and the whitepaper's two limits
are proved exactly: at $A = 0$ the equation is $D^n = n^n \prod_i x_i$, the constant-product
invariant $\prod_i x_i = (D/n)^n$; and for $A > 0$ the root's deviation from the constant-sum
value $\sum_i x_i$ is an explicit quantity divided by $A \, n^n$; a positive root's deviation
is bounded by a constant that does not depend on $A$ once $A\,n^n \ge 2$. The constant-product limit is the bridge to the
library's pool: at two tokens the $A = 0$ total is twice the constant-mean invariant of the
equal-weight pool (`constantMeanInvariant_two_sq_eq`), and the library's constant-product
swap keeps the point on the same $A = 0$ surface.

The whitepaper solves for $D$ by an iterative method whose convergence it reports
empirically; here existence and uniqueness of the positive root are proved, so the value the
iteration hunts is well defined. The whitepaper charges a fixed fee per trade and prints no
dynamic-fee formula, so none is transcribed; its iterative solution is not formalized.

## Main definitions

* `stableswapResidual`: the signed gap between the two sides of the printed invariant, as a
  function of the amplification `A`, the balances `x : Fin n → ℝ` and the total `D`. Meaningful
  for positive balances and `A ≥ 0`; on a zero balance product the division is junk.

## Main results

* `stableswap_zero_root_eq`: at `A = 0` the equation is `D ^ n = n ^ n · ∏ x`, the
  whitepaper's constant-product limit.
* `stableswap_root_unique`: for positive balances and `A ≥ 0` the equation has at most one
  positive solution in `D`.
* `stableswap_root_exists`: for positive balances and `A ≥ 0` the equation has a positive
  solution in `D` (explicit at `A = 0`, the intermediate value theorem at `A > 0`).
* `stableswap_two_zero_eq_constantMean`: at two tokens the `A = 0` total is
  `D = 2 · constantMeanInvariant ![x, y] ![1/2, 1/2]`, the bridge to the library's
  constant-product pool.
* `stableswap_two_zero_swap_preserves`: the library's constant-product swap keeps the point on
  the same `A = 0` surface with the same total.
* `stableswap_sum_deviation`: for `A > 0`, a root satisfies
  `∑ x − D = (D^(n+1) / (n^n · ∏ x) − D) / (A · n^n)` exactly.
* `stableswap_sum_deviation_le`: a positive root's deviation is at most an explicit constant
  over `A · n ^ n` once `A · n ^ n ≥ 2` — the constant-sum limit.

## References

* [M. Egorov, *StableSwap - efficient mechanism for Stablecoin liquidity*][Egorov2019],
  "Constructing the StableSwap invariant" (the printed invariant and its two limits).

## Tags

automated market maker, Curve, StableSwap, stablecoin, invariant, constant product,
decentralized exchange, MSC 91G80, JEL G23
-/

@[expose] public section

namespace MathFinLib

namespace DeFi

variable {n : ℕ}
variable {A : ℝ}

/-- **StableSwap residual**: the signed gap between the two sides of the StableSwap invariant
of the whitepaper,

  `A · n ^ n · ∑ i, x i + D = A · D · n ^ n + D ^ (n + 1) / (n ^ n · ∏ i, x i)`,

as a function of the amplification coefficient `A`, the balances `x : Fin n → ℝ` and the total
`D`. The balances are the whitepaper's: expressed in the units in which the coins' ideal price
is `1`, so `D` is the total amount when the coins have equal price. The invariant equation is
`stableswapResidual A x D = 0`, meaningful for positive balances and `A ≥ 0`; on a zero
balance product the division is junk. -/
noncomputable def stableswapResidual (A : ℝ) (x : Fin n → ℝ) (D : ℝ) : ℝ :=
  A * (n : ℝ) ^ n * ∑ i, x i + D -
    (A * D * (n : ℝ) ^ n + D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i))

/-- **The constant-product limit**: at `A = 0` the StableSwap equation is
`D ^ n = n ^ n · ∏ i, x i`, the whitepaper's constant-product invariant
`∏ x i = (D / n) ^ n` printed in its "Constructing the StableSwap invariant" section. -/
theorem stableswap_zero_root_eq (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hn : 2 ≤ n) {D : ℝ}
    (hD : 0 < D) : stableswapResidual 0 x D = 0 ↔ D ^ n = (n : ℝ) ^ n * ∏ i, x i := by
  have hNP : 0 < (n : ℝ) ^ n * ∏ i, x i :=
    mul_pos (pow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn) n)
      (Finset.prod_pos fun i _ => hx i)
  have hres : stableswapResidual 0 x D = D - D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) := by
    simp only [stableswapResidual]
    ring
  rw [hres, sub_eq_zero, eq_div_iff hNP.ne', pow_succ']
  constructor <;> intro h
  · exact (mul_left_cancel₀ hD.ne' h).symm
  · rw [h]

/-- At most one positive total not above another satisfies the equation: the linear part of
the residual cancels against the difference of powers, leaving
`d1 · d2 · (d1 ^ n − d2 ^ n) = A · n ^ n · ∑ x · (n ^ n · ∏ x) · (d2 − d1) ≥ 0`. -/
private theorem stableswap_root_le_of_le (hA : 0 ≤ A) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hn : 2 ≤ n) {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hle : d1 ≤ d2)
    (r1 : stableswapResidual A x d1 = 0) (r2 : stableswapResidual A x d2 = 0) : d1 = d2 := by
  by_contra hne
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn
  have hN : 0 < (n : ℝ) ^ n := pow_pos (by exact_mod_cast hnpos) n
  have hS : 0 < ∑ i, x i :=
    Finset.sum_pos' (fun i _ => (hx i).le) ⟨⟨0, hnpos⟩, Finset.mem_univ _, hx _⟩
  have hNP : 0 < (n : ℝ) ^ n * ∏ i, x i := mul_pos hN (Finset.prod_pos fun i _ => hx i)
  have e (d : ℝ) (r : stableswapResidual A x d = 0) :
      (A * (n : ℝ) ^ n * ∑ i, x i + d - A * d * (n : ℝ) ^ n) * ((n : ℝ) ^ n * ∏ i, x i)
        = d ^ (n + 1) := by
    simp only [stableswapResidual] at r
    have hr : A * (n : ℝ) ^ n * ∑ i, x i + d - A * d * (n : ℝ) ^ n
        = d ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) := by linarith
    rw [hr]
    exact div_mul_cancel₀ _ hNP.ne'
  have h1 := e d1 r1
  have h2 := e d2 r2
  set S : ℝ := ∑ i, x i with hSdef
  set P : ℝ := ∏ i, x i with hPdef
  have key : d2 * d1 ^ (n + 1) - d1 * d2 ^ (n + 1)
      = A * (n : ℝ) ^ n * S * ((n : ℝ) ^ n * P) * (d2 - d1) := by
    have hrw : d2 * ((A * (n : ℝ) ^ n * S + d1 - A * d1 * (n : ℝ) ^ n) * ((n : ℝ) ^ n * P))
        - d1 * ((A * (n : ℝ) ^ n * S + d2 - A * d2 * (n : ℝ) ^ n) * ((n : ℝ) ^ n * P))
          = A * (n : ℝ) ^ n * S * ((n : ℝ) ^ n * P) * (d2 - d1) := by ring
    rw [← h1, ← h2]
    exact hrw
  have hge : 0 ≤ d2 * d1 ^ (n + 1) - d1 * d2 ^ (n + 1) := by
    rw [key]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hA hN.le) hS.le) hNP.le)
      (sub_nonneg_of_le hle)
  have hlt : d1 ^ n < d2 ^ n :=
    pow_lt_pow_left₀ (lt_of_le_of_ne hle hne) hd1.le (by omega)
  rw [pow_succ', pow_succ'] at hge
  have hge2 : 0 ≤ (d1 ^ n - d2 ^ n) * (d1 * d2) := by
    linarith [show d2 * (d1 * d1 ^ n) - d1 * (d2 * d2 ^ n)
        = (d1 ^ n - d2 ^ n) * (d1 * d2) by ring, hge]
  have hcancel : (d1 ^ n - d2 ^ n) * (d1 * d2) < 0 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (sub_neg_of_lt hlt) (mul_pos hd1 hd2))
      (le_of_eq (zero_mul _))
  linarith

/-- **Uniqueness of the positive root**: for positive balances and `A ≥ 0`, the StableSwap
equation has at most one positive solution in `D`. The whitepaper hunts the solution by an
iterative method whose convergence it reports empirically; what is proved here is that the
value it hunts is unique (`stableswap_root_exists` supplies it). -/
theorem stableswap_root_unique (hA : 0 ≤ A) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hn : 2 ≤ n)
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (r1 : stableswapResidual A x d1 = 0)
    (r2 : stableswapResidual A x d2 = 0) : d1 = d2 := by
  rcases le_total d1 d2 with h | h
  · exact stableswap_root_le_of_le hA x hx hn hd1 hd2 h r1 r2
  · exact (stableswap_root_le_of_le hA x hx hn hd2 hd1 h r2 r1).symm

/-- **Existence of the root**: for positive balances and `A ≥ 0`, the StableSwap equation has
a positive solution in `D`. At `A = 0` it is explicit, the constant-product total
`(n ^ n · ∏ x) ^ (1/n)`; at `A > 0` the residual is positive at `0` and negative at an
explicit point past the root, so the intermediate value theorem produces one. -/
theorem stableswap_root_exists (hA : 0 ≤ A) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hn : 2 ≤ n) :
    ∃ D, 0 < D ∧ stableswapResidual A x D = 0 := by
  by_cases hA0 : A = 0
  · subst hA0
    have hNP : 0 < (n : ℝ) ^ n * ∏ i, x i :=
      mul_pos (pow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn) n)
        (Finset.prod_pos fun i _ => hx i)
    refine ⟨((n : ℝ) ^ n * ∏ i, x i) ^ ((1 : ℝ) / n), Real.rpow_pos_of_pos hNP _, ?_⟩
    rw [stableswap_zero_root_eq x hx hn (Real.rpow_pos_of_pos hNP _)]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hNP.le,
      show ((1 : ℝ) / n) * n = 1 by field_simp, Real.rpow_one]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hnpos : 0 < n := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn
    have hN : 0 < (n : ℝ) ^ n := pow_pos (by exact_mod_cast hnpos) n
    have hS : 0 < ∑ i, x i :=
      Finset.sum_pos' (fun i _ => (hx i).le) ⟨⟨0, hnpos⟩, Finset.mem_univ _, hx _⟩
    have hNP : 0 < (n : ℝ) ^ n * ∏ i, x i := mul_pos hN (Finset.prod_pos fun i _ => hx i)
    have hAN : 0 < A * (n : ℝ) ^ n := mul_pos hApos hN
    set T : ℝ := A * (n : ℝ) ^ n * ∑ i, x i with hT
    have hTpos : 0 < T := by rw [hT]; exact mul_pos (mul_pos hApos hN) hS
    set X : ℝ := ((n : ℝ) ^ n * ∏ i, x i) * 2 * (1 + A * (n : ℝ) ^ n) with hX
    have hXpos : 0 < X := by
      rw [hX]
      exact mul_pos (mul_pos hNP two_pos) (by linarith [hAN])
    set d₀ : ℝ := X ^ ((1 : ℝ) / n) + (T + 1) with hd0
    have hXrpow : (X ^ ((1 : ℝ) / n)) ^ n = X := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hXpos.le,
        show ((1 : ℝ) / n) * n = 1 by field_simp, Real.rpow_one]
    have hXpow : X ≤ d₀ ^ n := by
      have h1 : X ^ ((1 : ℝ) / n) ≤ d₀ := le_add_of_nonneg_right (by linarith)
      calc X = (X ^ ((1 : ℝ) / n)) ^ n := hXrpow.symm
        _ ≤ d₀ ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hXpos.le _) h1 n
    have hd0pos : 0 < d₀ := add_pos (Real.rpow_pos_of_pos hXpos _) (by linarith)
    have hr0 : stableswapResidual A x 0 = T := by
      simp only [stableswapResidual, hT]
      ring
    have hprod : 2 * d₀ ≤ d₀ ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) := by
      have h1 : d₀ * X ≤ d₀ ^ (n + 1) := by
        rw [pow_succ]
        calc d₀ * X ≤ d₀ * d₀ ^ n := mul_le_mul_of_nonneg_left hXpow hd0pos.le
          _ = d₀ ^ n * d₀ := mul_comm _ _
      have h2 : d₀ * X / ((n : ℝ) ^ n * ∏ i, x i) = d₀ * 2 * (1 + A * (n : ℝ) ^ n) := by
        have h2' : d₀ * X = d₀ * 2 * (1 + A * (n : ℝ) ^ n) * ((n : ℝ) ^ n * ∏ i, x i) := by
          rw [hX]
          ring
        rw [h2', mul_div_cancel_right₀ _ hNP.ne']
      have h3 : d₀ * X / ((n : ℝ) ^ n * ∏ i, x i)
          ≤ d₀ ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) := by
        rw [div_le_iff₀ hNP, div_mul_cancel₀ _ hNP.ne']
        exact h1
      have h4 : d₀ * 2 * (1 + A * (n : ℝ) ^ n) ≥ 2 * d₀ := by
        have h5 : d₀ * 2 * (1 + A * (n : ℝ) ^ n) ≥ d₀ * 2 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hAN]) (by linarith)
        linarith
      rw [h2] at h3
      linarith
    have hneg : stableswapResidual A x d₀ < 0 := by
      have hval : stableswapResidual A x d₀
          = T + d₀ - (A * d₀ * (n : ℝ) ^ n + d₀ ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i)) := by
        simp only [stableswapResidual, hT]
      have h1 : 0 ≤ A * d₀ * (n : ℝ) ^ n :=
        mul_nonneg (mul_nonneg hApos.le hd0pos.le) hN.le
      have h2 : T + 1 ≤ d₀ := by
        rw [hd0]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hXpos.le _)
      linarith
    have hcont : Continuous (fun d : ℝ ↦ stableswapResidual A x d) := by
      have hp : Continuous fun d : ℝ ↦ (d ^ (n + 1) : ℝ) := continuous_id.pow _
      simp only [stableswapResidual]
      have hd1 : Continuous fun d : ℝ ↦ A * d * (n : ℝ) ^ n :=
        (continuous_const.mul continuous_id).mul continuous_const
      have hd2 : Continuous fun d : ℝ ↦
          d ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) :=
        hp.div continuous_const fun _ => hNP.ne'
      exact ((continuous_const.add continuous_id).sub (hd1.add hd2))
    have himg := intermediate_value_uIcc
      (f := fun d : ℝ ↦ stableswapResidual A x d) (a := 0) (b := d₀) hcont.continuousOn
    have h01 : stableswapResidual A x d₀ < stableswapResidual A x 0 := by
      rw [hr0]; linarith
    have h0mem : (0 : ℝ) ∈ Set.uIcc (stableswapResidual A x 0) (stableswapResidual A x d₀) := by
      rw [Set.uIcc_of_gt h01]
      constructor <;> linarith
    obtain ⟨d, hd, heq⟩ := himg h0mem
    have heq2 : stableswapResidual A x d = 0 := heq
    rw [Set.uIcc_of_le hd0pos.le] at hd
    rcases eq_or_lt_of_le hd.1 with h | h
    · subst h
      rw [hr0] at heq2
      exact absurd heq2 hTpos.ne'
    · exact ⟨d, h, heq2⟩

/-- **The constant-product bridge**: at two tokens the `A = 0` total is twice the library's
constant-mean invariant of the equal-weight pool, `D = 2 · constantMeanInvariant ![x, y]
![1/2, 1/2]` — whose square is the constant product (`constantMeanInvariant_two_sq_eq`).
This is the constant-product limit of the StableSwap invariant on the library's pool. -/
theorem stableswap_two_zero_eq_constantMean (x y D : ℝ) (hx : 0 < x) (hy : 0 < y) (hD : 0 < D) :
    stableswapResidual 0 (![x, y] : Fin 2 → ℝ) D = 0
      ↔ D = 2 * constantMeanInvariant ![x, y] ![1 / 2, 1 / 2] := by
  have hvec : ∀ i : Fin 2, 0 < (![x, y] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hcMI : 0 ≤ constantMeanInvariant ![x, y] ![1 / 2, 1 / 2] := by
    rw [constantMeanInvariant_pair]
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)
  have hsq := constantMeanInvariant_two_sq_eq x y hx hy
  rw [stableswap_zero_root_eq (![x, y] : Fin 2 → ℝ) hvec (le_refl 2) hD]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  constructor <;> intro h
  · have h4 : D ^ 2 = (2 * constantMeanInvariant ![x, y] ![1 / 2, 1 / 2]) ^ 2 := by
      rw [h, mul_pow, hsq]
      norm_num
    have h1 : (0 : ℝ) ≤ 2 * constantMeanInvariant ![x, y] ![1 / 2, 1 / 2] := by linarith
    exact (pow_left_strictMonoOn₀ (M₀ := ℝ) (n := 2) two_ne_zero).injOn hD.le h1 h4
  · have h4 : D ^ 2 = 4 * (x * y) := by
      rw [h, mul_pow, hsq]
      norm_num
    exact h4

/-- **The constant-product swap stays on the `A = 0` surface**: the library's constant-product
swap of `Δ` of token X for `swapOutput x y Δ` of token Y keeps the two-token point on the same
`A = 0` StableSwap surface with the same total `D`. -/
theorem stableswap_two_zero_swap_preserves (x y Δ D : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hΔ : 0 < Δ) (hD : 0 < D) :
    stableswapResidual 0 (![x + Δ, y - swapOutput x y Δ] : Fin 2 → ℝ) D = 0
      ↔ stableswapResidual 0 (![x, y] : Fin 2 → ℝ) D = 0 := by
  have hpost : 0 < y - swapOutput x y Δ := by
    have := swap_output_lt_y x y Δ hx hΔ hy
    linarith
  have hvec1 : ∀ i : Fin 2, 0 < (![x + Δ, y - swapOutput x y Δ] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact add_pos hx hΔ
    · exact hpost
  have hvec0 : ∀ i : Fin 2, 0 < (![x, y] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  rw [stableswap_zero_root_eq (![x + Δ, y - swapOutput x y Δ] : Fin 2 → ℝ) hvec1
      (le_refl 2) hD,
    stableswap_zero_root_eq (![x, y] : Fin 2 → ℝ) hvec0 (le_refl 2) hD]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  rw [swap_preserves_invariant x y Δ hx hΔ]

/-- **The constant-sum deviation**: for `A > 0`, a root satisfies
`∑ x − D = (D ^ (n+1) / (n ^ n · ∏ x) − D) / (A · n ^ n)` exactly. The whitepaper calls its
invariant constant-sum when the leverage is infinite; the deviation is the gap the
amplification closes. -/
theorem stableswap_sum_deviation (hA : 0 < A) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hn : 2 ≤ n)
    {D : ℝ} (hroot : stableswapResidual A x D = 0) :
    ∑ i, x i - D
      = (D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) - D) / (A * (n : ℝ) ^ n) := by
  have hNP : 0 < (n : ℝ) ^ n * ∏ i, x i :=
    mul_pos (pow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn) n)
      (Finset.prod_pos fun i _ => hx i)
  have hANne : A * (n : ℝ) ^ n ≠ 0 :=
    (mul_pos hA (pow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn)
      n)).ne'
  simp only [stableswapResidual] at hroot
  have key : (∑ i, x i - D) * (A * (n : ℝ) ^ n)
      = D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) - D := by linarith
  rw [eq_div_iff hANne]
  exact key

/-- **The constant-sum deviation is `O(1/A)`**: once `A · n ^ n ≥ 2`, a positive root
satisfies `|∑ x − D| ≤ (2 · ∑ x · ((2 · ∑ x) ^ n / (n ^ n · ∏ x) + 1)) / (A · n ^ n)`. The
numerator does not depend on `A`: the root converges to the constant-sum value as the
amplification grows. -/
theorem stableswap_sum_deviation_le (hA : 0 < A) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hn : 2 ≤ n) {D : ℝ} (hD : 0 < D) (hroot : stableswapResidual A x D = 0)
    (hANN : 2 ≤ A * (n : ℝ) ^ n) :
    |∑ i, x i - D|
      ≤ (2 * (∑ i, x i) * ((2 * ∑ i, x i) ^ n / ((n : ℝ) ^ n * ∏ i, x i) + 1))
        / (A * (n : ℝ) ^ n) := by
  have hNP : 0 < (n : ℝ) ^ n * ∏ i, x i :=
    mul_pos (pow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn) n)
      (Finset.prod_pos fun i _ => hx i)
  have hAN : 0 < A * (n : ℝ) ^ n :=
    mul_pos hA (pow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn) n)
  have hQpos : 0 ≤ D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) :=
    div_nonneg (pow_nonneg hD.le _) hNP.le
  have hdev := stableswap_sum_deviation hA x hx hn hroot
  have h3 : -(D / (A * (n : ℝ) ^ n))
      ≤ (D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) - D) / (A * (n : ℝ) ^ n) := by
    have h3' : (-D) / (A * (n : ℝ) ^ n)
        ≤ (D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) - D) / (A * (n : ℝ) ^ n) := by
      rw [div_le_iff₀ hAN, div_mul_cancel₀ _ hAN.ne']
      linarith
    rwa [neg_div] at h3'
  have h4m : 2 * (D / (A * (n : ℝ) ^ n)) ≤ D := by
    have h4 : D / (A * (n : ℝ) ^ n) ≤ D / 2 := by
      rw [div_le_iff₀ hAN]
      have h7 : (D / 2) * (A * (n : ℝ) ^ n) - D = D * ((A * (n : ℝ) ^ n) / 2 - 1) := by ring
      have h8 : 0 ≤ D * ((A * (n : ℝ) ^ n) / 2 - 1) :=
        mul_nonneg hD.le (by linarith)
      linarith [h7, h8]
    have h9 := mul_le_mul_of_nonneg_right h4 two_pos.le
    rwa [mul_comm (D / (A * (n : ℝ) ^ n)) 2, div_mul_cancel₀ D two_ne_zero] at h9
  have hDle : D ≤ 2 * ∑ i, x i := by
    linarith [hdev, h3, h4m]
  have hQeq : D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i)
      = D * (D ^ n / ((n : ℝ) ^ n * ∏ i, x i)) := by
    rw [pow_succ']
    ring
  have habs2 : |D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) - D|
      ≤ D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) + D := by
    rw [abs_le]
    constructor <;> linarith
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn
  have hS : 0 < ∑ i, x i :=
    Finset.sum_pos' (fun i _ => (hx i).le) ⟨⟨0, hnpos⟩, Finset.mem_univ _, hx _⟩
  have hDn : D ^ n ≤ (2 * ∑ i, x i) ^ n := pow_le_pow_left₀ hD.le hDle n
  have hu1 : 0 ≤ D ^ n / ((n : ℝ) ^ n * ∏ i, x i) :=
    div_nonneg (pow_nonneg hD.le _) hNP.le
  have h2 : D ^ n / ((n : ℝ) ^ n * ∏ i, x i)
      ≤ (2 * ∑ i, x i) ^ n / ((n : ℝ) ^ n * ∏ i, x i) := by
    rw [div_le_iff₀ hNP, div_mul_cancel₀ _ hNP.ne']
    exact hDn
  have h1 : D * (D ^ n / ((n : ℝ) ^ n * ∏ i, x i)) + D
      ≤ (2 * ∑ i, x i) * ((2 * ∑ i, x i) ^ n / ((n : ℝ) ^ n * ∏ i, x i))
        + 2 * ∑ i, x i := by
    have hDa : D * (D ^ n / ((n : ℝ) ^ n * ∏ i, x i))
        ≤ (2 * ∑ i, x i) * (D ^ n / ((n : ℝ) ^ n * ∏ i, x i)) :=
      mul_le_mul_of_nonneg_right hDle hu1
    have h2S : (0 : ℝ) ≤ 2 * ∑ i, x i := by linarith
    have hDb : (2 * ∑ i, x i) * (D ^ n / ((n : ℝ) ^ n * ∏ i, x i))
        ≤ (2 * ∑ i, x i) * ((2 * ∑ i, x i) ^ n / ((n : ℝ) ^ n * ∏ i, x i)) :=
      mul_le_mul_of_nonneg_left h2 h2S
    linarith
  have hdist : 2 * (∑ i, x i) * ((2 * ∑ i, x i) ^ n / ((n : ℝ) ^ n * ∏ i, x i) + 1)
      = (2 * ∑ i, x i) * ((2 * ∑ i, x i) ^ n / ((n : ℝ) ^ n * ∏ i, x i))
        + 2 * ∑ i, x i := by ring
  have key : |∑ i, x i - D| * (A * (n : ℝ) ^ n)
      ≤ 2 * (∑ i, x i) * ((2 * ∑ i, x i) ^ n / ((n : ℝ) ^ n * ∏ i, x i) + 1) := by
    have habschain : |∑ i, x i - D| * (A * (n : ℝ) ^ n)
        = |D ^ (n + 1) / ((n : ℝ) ^ n * ∏ i, x i) - D| := by
      rw [hdev, abs_div, abs_of_pos hAN, div_mul_cancel₀ _ hAN.ne']
    rw [habschain, hdist]
    linarith [habs2, hQeq, h1]
  rw [le_div_iff₀ hAN]
  exact key

end DeFi

end MathFinLib
