/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Single-asset market making — closed-form (Riccati) approximation

The multi-asset Avellaneda–Stoikov market-making problem of Bergault, Evangelista, Guéant
and Vieira (*Closed-form approximations in multi-asset market making*, arXiv:1810.04383)
reduces, via a quadratic (LQ) approximation of the trade-intensity Hamiltonians, to a
Riccati system whose solution is a closed-form proxy for the value function `θ(t, q)`.

This Riccati is the LQ-**approximation** view, not the fundamental structure: for exponential
intensities the exact single-asset problem is *linearisable* by a Hopf–Cole change of variables into
a linear ODE system (Guéant–Lehalle–Fernandez-Tapia), the deeper and more faithful target (not
formalised here; the matrix-exponential derivative it needs is Mathlib's
`hasDerivAt_exp_smul_const`). We formalise the tractable approximate closed form (see
`MatrixMarketMakingRiccati` for the multi-asset analogue and the full landscape note).

Specialised here to a **single asset** (`d = 1`), we verify, in three layers:

* **Riccati coefficient** — `a(t) = Â · tanh (Â · (T − t))` solves `a' = a² − Â²` with `a(T) = 0`
  (the `tanh` derivative is derived locally — Mathlib carries none at this pin; the `T → ∞` ergodic
  limit `a(0) → Â` is a deferred follow-up).
* **Value function** — the quadratic ansatz `θ̌(t, q) = −A(t) q² − B(t) q − C(t)` solves the
  approximate Hamilton–Jacobi equation (the paper's Eq. 9) whenever `(A, B, C)` solve the
  Riccati/linear ODE system, with `A` the Riccati coefficient.
* **Quotes** — with the known exponential-intensity quote map `δ̃_ξ(p) = p + c`, the greedy
  bid/ask give a **constant** half-spread and an **inventory-linear** skew, for both the CARA
  (Model A) and risk-adjusted (Model B) objectives.

## Scope (mirroring `AlmgrenChriss.lean`)

We verify the closed-form solution of the **approximate** (quadratic-Hamiltonian) HJ equation. Out
of scope: the stochastic optimal-control substrate (existence/uniqueness of the true value function
solving the exact HJ equation, and the verification theorem linking `θ` to optimal quotes —
controlled marked-point-process control beyond the current pin); that the approximate value function
approximates the true one (justified numerically in the paper); the exact Hopf–Cole linearisation
(the fundamental structure; Mathlib's `hasDerivAt_exp_smul_const` covers the matrix-exponential
calculus it needs, so what is missing is the construction itself). The quote map `δ̃_ξ` is defined
by its closed form from Guéant [18] / Guéant–Lehalle–Fernandez-Tapia [20] and is proved to maximise
the exponential-intensity objective. The multi-asset **approximate** matrix Riccati is treated in
`MatrixMarketMakingRiccati`.

## Main definitions

* `riccatiCoeff`: the scalar Riccati coefficient `a(t) = Â · tanh (Â · (T − t))`.
* `expIntensityQuote`: the exponential-intensity quote map `δ̃(p) = p + c`.
* `quoteConstA`, `quoteConstB`: the constants `c = log (1 + γ z / k) / (γ z)` (CARA objective) and
  `c = 1 / k` (risk-adjusted objective).
* `mmQuoteBid`, `mmQuoteAsk`: the greedy bid and ask quotes `δ̃(2A(t)q + A(t)z + B(t))` and
  `δ̃(−2A(t)q + A(t)z − B(t))`.

## Main results

* `hasDerivAt_tanh`: `tanh' x = 1 − tanh² x`.
* `riccatiCoeff_terminal`, `hasDerivAt_riccatiCoeff`: `a(T) = 0` and `a' = a² − Â²`.
* `valueFunction_satisfies_approxHJ`: if `A`, `B`, `C` have the stated derivatives, the quadratic
  ansatz `−A(s) q² − B(s) q − C(s)` has time-derivative equal to the approximate
  Hamilton–Jacobi right-hand side, for `z > 0`.
* `mmHalfSpread_const`: `(δ̌ᵃ + δ̌ᵇ)/2 = A(t)·z + c`, independent of the inventory `q`.
* `mmSkew_linear`: `(δ̌ᵃ − δ̌ᵇ)/2 = −2·A(t)·q − B(t)`.
* `objective_lt_at_expIntensityQuote_cara`, `objective_lt_at_expIntensityQuote_riskNeutral`: the
  quote map is the unique maximiser of the quote objective.

## References

* [Bergault et al., *Closed-form approximations in multi-asset market
  making*][BergaultEtAlMarketMaking], Prop. 1; §3.3.3
* [Guéant, Lehalle and Fernandez-Tapia][GueantLehalleFernandezTapia]

## Tags

Avellaneda–Stoikov, market making, Riccati equation, Hamilton–Jacobi–Bellman, optimal quotes,
inventory risk, bid-ask spread, MSC 91G80, MSC 49L20, JEL G14
-/

@[expose] public section

namespace MathFinLib

open Real

/-! ## §1  Abstract scalar Riccati coefficient -/

/-- **Derivative of `tanh`** — `tanh'(x) = 1 − tanh² x` — derived from `tanh = sinh / cosh` and the
    quotient rule (Mathlib carries no `HasDerivAt` lemma for `tanh` at this pin). -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsinh : HasDerivAt Real.sinh (Real.cosh x) x := by simpa using (hasDerivAt_id x).sinh
  have hcosh : HasDerivAt Real.cosh (Real.sinh x) x := by simpa using (hasDerivAt_id x).cosh
  have hfun : Real.tanh = Real.sinh / Real.cosh := by
    funext y; simp [Real.tanh_eq_sinh_div_cosh]
  have hval : (1 : ℝ) - Real.tanh x ^ 2
      = (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [hval, hfun]
  exact hsinh.div hcosh hc

/-- **Scalar Riccati coefficient** `a(t) = Â · tanh (Â · (T − t))` — the closed-form solution of the
    normalised Riccati equation `a' = a² − Â²` with terminal value `a(T) = 0`. In the market-making
    instance, `Â = σ · √(γ · (α₂ᵇ + α₂ᵃ) · z)` and the value-function coefficient is
    `A(t) = riccatiCoeff Â T t / (2 · (α₂ᵇ + α₂ᵃ) · z)`. -/
noncomputable def riccatiCoeff (Â T t : ℝ) : ℝ := Â * Real.tanh (Â * (T - t))

/-- **Terminal condition**: `a(T) = 0`. -/
theorem riccatiCoeff_terminal (Â T : ℝ) : riccatiCoeff Â T T = 0 := by
  unfold riccatiCoeff
  rw [sub_self, mul_zero, Real.tanh_zero, mul_zero]

/-- **Riccati ODE**: `a'(t) = a(t)² − Â²`. -/
theorem hasDerivAt_riccatiCoeff (Â T t : ℝ) :
    HasDerivAt (riccatiCoeff Â T) (riccatiCoeff Â T t ^ 2 - Â ^ 2) t := by
  unfold riccatiCoeff
  have h_inner : HasDerivAt (fun s : ℝ => Â * (T - s)) (-Â) t := by
    have h_id : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    simpa using h_id.const_mul Â
  have h := ((hasDerivAt_tanh (Â * (T - t))).comp t h_inner).const_mul Â
  simp only [Function.comp_def] at h
  rw [show (Â * Real.tanh (Â * (T - t))) ^ 2 - Â ^ 2
        = Â * ((1 - Real.tanh (Â * (T - t)) ^ 2) * -Â) by ring]
  exact h

/-! ## §2  Value-function verification of the approximate Hamilton–Jacobi equation (d = 1) -/

/-- **Value-function verification (Prop. 1, `d = 1`).** The quadratic ansatz
    `θ̌(t, q) = −A(t) q² − B(t) q − C(t)` has time-derivative equal to the algebraic right-hand side
    of the approximate Hamilton–Jacobi equation (the paper's Eq. 9, `Q = ∞`) whenever `(A, B, C)`
    solve the scalar reduction of the ODE system (Eq. 11) — `A` the Riccati coefficient
    (`Â = σ · √(γ · (α₂ᵇ + α₂ᵃ) · z)`). The `B`/`C` ODE right-hand sides are pinned by the `ring`
    closure below (self-certifying). -/
theorem valueFunction_satisfies_approxHJ
    (γ σ z α₀b α₁b α₂b α₀a α₁a α₂a : ℝ) (hz : 0 < z)
    (A B C : ℝ → ℝ) (t q : ℝ)
    (hA : HasDerivAt A (2 * z * (α₂b + α₂a) * A t ^ 2 - γ * σ ^ 2 / 2) t)
    (hB : HasDerivAt B (2 * z * (α₁b - α₁a) * A t + 2 * z ^ 2 * (α₂b - α₂a) * A t ^ 2
                        + 2 * z * (α₂b + α₂a) * A t * B t) t)
    (hC : HasDerivAt C (z * (α₀b + α₀a) + z ^ 2 * (α₁b + α₁a) * A t + z * (α₁b - α₁a) * B t
                        + z ^ 3 * (α₂b + α₂a) * A t ^ 2 / 2 + z * (α₂b + α₂a) * B t ^ 2 / 2
                        + z ^ 2 * (α₂b - α₂a) * A t * B t) t) :
    HasDerivAt (fun s => -(A s) * q ^ 2 - B s * q - C s)
      (γ * σ ^ 2 / 2 * q ^ 2 - z * (α₀b + α₀a)
        - α₁b * (2 * A t * q * z + A t * z ^ 2 + B t * z)
        - α₁a * (-2 * A t * q * z + A t * z ^ 2 - B t * z)
        - (1 / (2 * z)) * (α₂b * (2 * A t * q * z + A t * z ^ 2 + B t * z) ^ 2
                    + α₂a * (-2 * A t * q * z + A t * z ^ 2 - B t * z) ^ 2)) t := by
  have hz' : z ≠ 0 := hz.ne'
  have h2z : (2 : ℝ) * z ≠ 0 := by positivity
  have hθ : HasDerivAt (fun s => -(A s) * q ^ 2 - B s * q - C s)
      (-(2 * z * (α₂b + α₂a) * A t ^ 2 - γ * σ ^ 2 / 2) * q ^ 2
        - (2 * z * (α₁b - α₁a) * A t + 2 * z ^ 2 * (α₂b - α₂a) * A t ^ 2
           + 2 * z * (α₂b + α₂a) * A t * B t) * q
        - (z * (α₀b + α₀a) + z ^ 2 * (α₁b + α₁a) * A t + z * (α₁b - α₁a) * B t
           + z ^ 3 * (α₂b + α₂a) * A t ^ 2 / 2 + z * (α₂b + α₂a) * B t ^ 2 / 2
           + z ^ 2 * (α₂b - α₂a) * A t * B t)) t :=
    ((hA.neg.mul_const (q ^ 2)).sub (hB.mul_const q)).sub hC
  convert hθ using 1
  field_simp
  ring

/-! ## §3  Closed-form quotes — constant spread + inventory-linear skew (Models A & B) -/

/-- **Exponential-intensity quote map** `δ̃_ξ(p) = p + c` (Guéant [18] / GLFT [20]); `c` is the
model constant (`quoteConstA`/`quoteConstB`). It maximises the quote objective
(`objective_lt_at_expIntensityQuote_cara`, `_riskNeutral`). -/
noncomputable def expIntensityQuote (c p : ℝ) : ℝ := p + c

/-- **Model-A (CARA, `ξ = γ`) quote constant** `c = (1 / (γ z)) · log (1 + γ z / k)`. -/
noncomputable def quoteConstA (γ z k : ℝ) : ℝ := 1 / (γ * z) * Real.log (1 + γ * z / k)

/-- **Model-B (risk-adjusted, `ξ = 0`) quote constant** `c = 1 / k`. -/
noncomputable def quoteConstB (k : ℝ) : ℝ := 1 / k

/-- **Greedy bid quote** `δ̌ᵇ = δ̃(2 A(t) q + A(t) z + B(t))` (from `Δ⁺ / z`). -/
noncomputable def mmQuoteBid (A B : ℝ → ℝ) (z c t q : ℝ) : ℝ :=
  expIntensityQuote c (2 * A t * q + A t * z + B t)

/-- **Greedy ask quote** `δ̌ᵃ = δ̃(−2 A(t) q + A(t) z − B(t))` (from `Δ⁻ / z`). -/
noncomputable def mmQuoteAsk (A B : ℝ → ℝ) (z c t q : ℝ) : ℝ :=
  expIntensityQuote c (-2 * A t * q + A t * z - B t)

/-- **Constant half-spread**: `(δ̌ᵃ + δ̌ᵇ) / 2 = A(t) · z + c`, independent of inventory `q`. Holds
for
    both models via the constant `c` (`quoteConstA` for Model A, `quoteConstB` for Model B). -/
theorem mmHalfSpread_const (A B : ℝ → ℝ) (z c t q : ℝ) :
    (mmQuoteAsk A B z c t q + mmQuoteBid A B z c t q) / 2 = A t * z + c := by
  unfold mmQuoteAsk mmQuoteBid expIntensityQuote; ring

/-- **Inventory-linear skew**: `(δ̌ᵃ − δ̌ᵇ) / 2 = −2 · A(t) · q − B(t)` (the constant `c` cancels).
-/
theorem mmSkew_linear (A B : ℝ → ℝ) (z c t q : ℝ) :
    (mmQuoteAsk A B z c t q - mmQuoteBid A B z c t q) / 2 = -2 * A t * q - B t := by
  unfold mmQuoteAsk mmQuoteBid expIntensityQuote; ring

/-- For `g, k > 0` the function `δ ↦ e^{−kδ} (1 − e^{−g(δ−p)})` is largest only at
`δ = p + log(1 + g/k)/g`, where its second factor is `g/(k + g)`. -/
theorem exp_neg_mul_one_sub_exp_lt_of_ne {g k : ℝ} (hg : 0 < g) (hk : 0 < k) (p : ℝ) {δ : ℝ}
    (hδ : δ ≠ p + Real.log (1 + g / k) / g) :
    Real.exp (-(k * δ)) * (1 - Real.exp (-(g * (δ - p))))
      < Real.exp (-(k * (p + Real.log (1 + g / k) / g))) * (g / (k + g)) := by
  have hkg : 0 < k + g := add_pos hk hg
  obtain ⟨y, rfl⟩ : ∃ y, δ = p + Real.log (1 + g / k) / g + y :=
    ⟨δ - (p + Real.log (1 + g / k) / g), by ring⟩
  have hy : y ≠ 0 := by
    rintro rfl
    exact hδ (add_zero _)
  have hE : Real.exp (-(g * (p + Real.log (1 + g / k) / g + y - p)))
      = k / (k + g) * Real.exp (-(g * y)) := by
    rw [show p + Real.log (1 + g / k) / g + y - p = Real.log (1 + g / k) / g + y by ring,
      mul_add, mul_div_cancel₀ _ hg.ne', neg_add, Real.exp_add, Real.exp_neg (Real.log _),
      Real.exp_log (by positivity), one_add_div hk.ne', inv_div]
  have hconv : Real.exp (g * y) < k / (k + g) + g / (k + g) * Real.exp ((k + g) * y) := by
    have hab : k / (k + g) + g / (k + g) = 1 := by rw [← add_div, div_self hkg.ne']
    have h := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ ((k + g) * y))
      (Ne.symm (mul_ne_zero hkg.ne' hy)) (div_pos hk hkg) (div_pos hg hkg) hab
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rwa [show g / (k + g) * ((k + g) * y) = g * y by
      rw [← mul_assoc, div_mul_cancel₀ _ hkg.ne']] at h
  have h3 := mul_lt_mul_of_pos_right hconv (Real.exp_pos (-((k + g) * y)))
  rw [add_mul (k / (k + g)), mul_assoc (g / (k + g)), ← Real.exp_add, ← Real.exp_add] at h3
  rw [show g * y + -((k + g) * y) = -(k * y) by ring, add_neg_cancel, Real.exp_zero,
    mul_one] at h3
  rw [hE, show -(k * (p + Real.log (1 + g / k) / g + y))
    = -(k * (p + Real.log (1 + g / k) / g)) + -(k * y) by ring, Real.exp_add, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  rw [mul_sub, mul_one, mul_left_comm, ← Real.exp_add,
    show -(k * y) + -(g * y) = -((k + g) * y) by ring]
  linarith

/-- With fill intensity `exp (-(k δ))` and exponential utility, `expIntensityQuote` at the
constant `quoteConstA` is the unique maximiser of the quote objective. -/
theorem objective_lt_at_expIntensityQuote_cara {γ z k : ℝ} (hγ : 0 < γ) (hz : 0 < z)
    (hk : 0 < k) (p : ℝ) {δ : ℝ} (hδ : δ ≠ expIntensityQuote (quoteConstA γ z k) p) :
    Real.exp (-(k * δ)) * (1 - Real.exp (-(γ * z * (δ - p))))
      < Real.exp (-(k * expIntensityQuote (quoteConstA γ z k) p))
        * (1 - Real.exp (-(γ * z * (expIntensityQuote (quoteConstA γ z k) p - p)))) := by
  have hg : 0 < γ * z := mul_pos hγ hz
  have hs : expIntensityQuote (quoteConstA γ z k) p
      = p + Real.log (1 + γ * z / k) / (γ * z) := by
    unfold expIntensityQuote quoteConstA
    rw [one_div_mul_eq_div]
  have hv : 1 - Real.exp (-(γ * z * (p + Real.log (1 + γ * z / k) / (γ * z) - p)))
      = γ * z / (k + γ * z) := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hg.ne', Real.exp_neg,
      Real.exp_log (by positivity), one_add_div hk.ne', inv_div,
      one_sub_div (add_pos hk hg).ne', add_sub_cancel_left]
  rw [hs] at hδ ⊢
  rw [hv]
  exact exp_neg_mul_one_sub_exp_lt_of_ne hg hk p hδ

/-- The risk-neutral case: `p + 1 / k` is the unique maximiser of `exp (-(k δ)) (δ - p)`. -/
theorem objective_lt_at_expIntensityQuote_riskNeutral {k : ℝ} (hk : 0 < k) (p : ℝ) {δ : ℝ}
    (hδ : δ ≠ expIntensityQuote (quoteConstB k) p) :
    Real.exp (-(k * δ)) * (δ - p)
      < Real.exp (-(k * expIntensityQuote (quoteConstB k) p))
        * (expIntensityQuote (quoteConstB k) p - p) := by
  have hs : expIntensityQuote (quoteConstB k) p = p + 1 / k := rfl
  rw [hs] at hδ ⊢
  obtain ⟨y, rfl⟩ : ∃ y, δ = p + 1 / k + y := ⟨δ - (p + 1 / k), by ring⟩
  have hy : y ≠ 0 := by
    rintro rfl
    exact hδ (add_zero _)
  have h := Real.add_one_lt_exp (mul_ne_zero hk.ne' hy)
  have h2 : (1 / k + y) * Real.exp (-(k * y)) < 1 / k := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    calc 1 / k + y = (k * y + 1) / k := by
          rw [eq_div_iff hk.ne', add_mul, one_div_mul_cancel hk.ne']
          ring
      _ < Real.exp (k * y) / k := div_lt_div_of_pos_right h hk
      _ = 1 / k * Real.exp (k * y) := by ring
  rw [show -(k * (p + 1 / k + y)) = -(k * (p + 1 / k)) + -(k * y) by ring, Real.exp_add,
    show p + 1 / k + y - p = 1 / k + y by ring, add_sub_cancel_left, mul_assoc,
    mul_comm (Real.exp (-(k * y)))]
  exact mul_lt_mul_of_pos_left h2 (Real.exp_pos _)

end MathFinLib
