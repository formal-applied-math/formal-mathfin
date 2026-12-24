/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Kyle's difference equations

Kyle (1985) describes the linear equilibrium of the model with `N` auctions by five sequences: the
price impact `λ_n`, the trading intensity `β_n`, the coefficients `α_n` and `δ_n` of the insider's
value function `α_n (v − p_n)² + δ_n`, and the variance `Σ_n` of the value that is left after `n`
auctions. They solve

* `α_{n−1} = 1 / (4 λ_n (1 − α_n λ_n))`,
* `δ_{n−1} = δ_n + α_n λ_n² σ_u² Δt_n`,
* `β_n Δt_n = (1 − 2 α_n λ_n) / (2 λ_n (1 − α_n λ_n))`,
* `λ_n = β_n Σ_n / σ_u²`,
* `Σ_n = (1 − β_n λ_n Δt_n) Σ_{n−1}`,

with `α_N = δ_N = 0`, a given `Σ_0 = σ_v²` and the second-order condition `λ_n (1 − α_n λ_n) > 0`.
This file proves that the system has exactly one solution for all `σ_v, σ_u > 0` and all positive
lengths `Δt_n`, which may differ from auction to auction. That the solution is the equilibrium of
the model is proved in `Markets/Microstructure/KyleSequential.lean`.

## The argument

The equations run backwards in `α` and `δ` and forwards in `Σ`, with one boundary value at each
end. A change of variables separates the two directions. The number `q_n = α_n λ_n` has no
dimension, and the second-order condition puts it into `[0, 1/2)`. With `ρ_n = α_n² Σ_n` the system
gives

`2 σ_u² Δt_n q_n² (1 − q_n) = (1 − 2 q_n) ρ_n`  and  `ρ_{n−1} = σ_u² Δt_n / (4 (1 − 2 q_n))`,

a backward recursion from `ρ_N = 0` that does not contain `Σ` at all. The cubic has one root in
`[0, 1/2)` (`existsUnique_kyleCubic`), so the `q_n` are determined, and then `Σ_0` determines the
rest forwards through `Σ_{n−1} = 2 (1 − q_n) Σ_n`. Çetin and Larsen (2023), Lemma B.1, have another
recursion without the parameters of the model, for equal lengths `Δt_n = Δ` and in the variable
`β_n √(Σ_{n−1} Δ) / σ_u`.

## Main definitions

* `KyleCoefficients N`: the five sequences.
* `KyleCoefficients.IsSolution`: Kyle's difference equations with their boundary and second-order
  conditions.

## Main results

* `existsUnique_kyleCubic`: the cubic of one step has exactly one root in `[0, 1/2)`.
* `KyleCoefficients.existsUnique_isSolution`: the system has exactly one solution.
* `KyleCoefficients.IsSolution.lam_pos`, `beta_pos`, `alpha_mul_lam_lt`, `errVar_pos`,
  `errVar_succ_lt`: the signs. The error variance falls at every auction and stays positive.
* `KyleCoefficients.isSolution_one_iff`: for one auction of length `Δt` the solution is
  `λ = σ_v / (2 σ_u √Δt)`, `β = σ_u / (σ_v √Δt)`, `α_0 = σ_u √Δt / (2 σ_v)`, `δ_0 = 0`,
  `Σ_1 = σ_v² / 2`.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], for the model. The text of the
  paper was not available to us; the equations, except the one for `δ_n`, were compared with the
  next reference.
* [U. Çetin and K. Larsen, *Is Kyle's equilibrium model stable?*][CetinLarsen2023], Theorem 2.1, for
  equal lengths: the equations for `α_{n−1}` and `β_n` with `α_N = 0`, a pair of equations for `λ_n`
  and `Σ_n` that is equivalent to the one above, and the condition `λ_n α_n < 1`. It has no `δ_n`.

## Tags

Kyle model, sequential auctions, price impact, market depth, difference equations,
MSC 91B26, JEL D82, JEL G14
-/

@[expose] public section

namespace MathFinLib

variable {N : ℕ}

/-- The five sequences of Kyle's model with `N` auctions. The auctions are numbered from `0`, so
`lam n` and `β n` belong to the auction that leads from date `n` to date `n + 1`, and
`α`, `δ`, `errVar` are indexed by the `N + 1` dates. In Kyle's notation `lam n`, `β n` are
`λ_{n+1}`, `β_{n+1}`, and `errVar n` is `Σ_n`. -/
@[ext]
structure KyleCoefficients (N : ℕ) where
  /-- The price impact `λ` of a unit of order flow. -/
  lam : Fin N → ℝ
  /-- The trading intensity: the insider orders `β n * Δt n` times the gap between value and
  price. -/
  β : Fin N → ℝ
  /-- The quadratic coefficient of the insider's value function. -/
  α : Fin (N + 1) → ℝ
  /-- The constant term of the insider's value function. -/
  δ : Fin (N + 1) → ℝ
  /-- The variance `Σ` of the value that the order flow leaves. -/
  errVar : Fin (N + 1) → ℝ

/-- **The cubic of one step.** For `s > 0` and `ρ ≥ 0` the equation `2 s q² (1 − q) = (1 − 2q) ρ`
has exactly one root `q` in `[0, 1/2)`. -/
theorem existsUnique_kyleCubic {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) :
    ∃! q : ℝ, (0 ≤ q ∧ q < 1 / 2) ∧ 2 * s * q ^ 2 * (1 - q) = (1 - 2 * q) * ρ := by
  have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 / 2 →
      2 * s * a ^ 2 * (1 - a) - (1 - 2 * a) * ρ < 2 * s * b ^ 2 * (1 - b) - (1 - 2 * b) * ρ := by
    intro a b ha hab hb
    have h1 : a ^ 2 * (1 - a) < b ^ 2 * (1 - b) := by
      have h : 0 < (b - a) * (b * (1 / 2 - b) + a * (1 / 2 - b) + a * (1 / 2 - a) + b / 2) := by
        have : 0 ≤ b * (1 / 2 - b) := mul_nonneg (by linarith) (by linarith)
        have : 0 ≤ a * (1 / 2 - b) := mul_nonneg ha (by linarith)
        have : 0 ≤ a * (1 / 2 - a) := mul_nonneg ha (by linarith)
        exact mul_pos (by linarith) (by linarith)
      nlinarith
    have h2 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < 2 * s)
    nlinarith [mul_nonneg hρ (by linarith : (0 : ℝ) ≤ b - a)]
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ : (0 : ℝ) ∈
      (fun q : ℝ ↦ 2 * s * q ^ 2 * (1 - q) - (1 - 2 * q) * ρ) '' Set.Icc 0 (1 / 2) :=
    intermediate_value_Icc (by norm_num) (by fun_prop) ⟨by simpa using hρ, by norm_num; linarith⟩
  simp only at hq
  have hq2 : q < 1 / 2 := lt_of_le_of_ne hq1 fun h ↦ by subst h; norm_num at hq; linarith
  refine ⟨q, ⟨⟨hq0, hq2⟩, by linarith⟩, fun q' ⟨⟨h0, h1⟩, h⟩ ↦ ?_⟩
  rcases lt_trichotomy q' q with hlt | heq | hlt
  · linarith [hmono q' q h0 hlt hq1]
  · exact heq
  · linarith [hmono q q' hq0 hlt h1.le]

namespace KyleCoefficients

/-- **Kyle's difference equations** for noise trading of variance `σ_u² Δt n` in auction `n` and a
value of variance `σ_v²`, with the terminal conditions and the second-order condition. -/
structure IsSolution (c : KyleCoefficients N) (σ_v σ_u : ℝ) (Δt : Fin N → ℝ) : Prop where
  alpha_last : c.α (Fin.last N) = 0
  delta_last : c.δ (Fin.last N) = 0
  errVar_zero : c.errVar 0 = σ_v ^ 2
  alpha_eq (n : Fin N) : c.α n.castSucc = 1 / (4 * c.lam n * (1 - c.α n.succ * c.lam n))
  delta_eq (n : Fin N) :
    c.δ n.castSucc = c.δ n.succ + c.α n.succ * c.lam n ^ 2 * σ_u ^ 2 * Δt n
  beta_eq (n : Fin N) : c.β n * Δt n =
    (1 - 2 * c.α n.succ * c.lam n) / (2 * c.lam n * (1 - c.α n.succ * c.lam n))
  lam_eq (n : Fin N) : c.lam n = c.β n * c.errVar n.succ / σ_u ^ 2
  errVar_eq (n : Fin N) : c.errVar n.succ = (1 - c.β n * c.lam n * Δt n) * c.errVar n.castSucc
  /-- The second-order condition of the insider's problem. -/
  secondOrder (n : Fin N) : 0 < c.lam n * (1 - c.α n.succ * c.lam n)

namespace IsSolution

variable {c c' : KyleCoefficients N} {σ_v σ_u : ℝ} {Δt : Fin N → ℝ}

/-- The quadratic coefficient of the value function is nonnegative. -/
lemma alpha_nonneg (h : c.IsSolution σ_v σ_u Δt) (n : Fin (N + 1)) : 0 ≤ c.α n := by
  induction n using Fin.lastCases with
  | last => exact h.alpha_last.ge
  | cast n =>
    have := h.secondOrder n
    rw [h.alpha_eq, mul_assoc]
    positivity

/-- The price impact is positive. -/
lemma lam_pos (h : c.IsSolution σ_v σ_u Δt) (n : Fin N) : 0 < c.lam n := by
  have h1 := h.secondOrder n
  have h2 := h.alpha_nonneg n.succ
  by_contra! h3
  nlinarith [mul_nonneg h2 (neg_nonneg.2 h3)]

/-- `α λ < 1`: the second-order condition divided by the price impact. -/
lemma alpha_mul_lam_lt_one (h : c.IsSolution σ_v σ_u Δt) (n : Fin N) :
    c.α n.succ * c.lam n < 1 := by
  linarith [(pos_iff_pos_of_mul_pos (h.secondOrder n)).1 (h.lam_pos n)]

/-- One auction multiplies the error variance by `1 / (2 (1 − α λ))`. -/
lemma errVar_castSucc (h : c.IsSolution σ_v σ_u Δt) (n : Fin N) :
    c.errVar n.castSucc = 2 * (1 - c.α n.succ * c.lam n) * c.errVar n.succ := by
  have h1 := h.lam_pos n
  have h2 : 0 < 1 - c.α n.succ * c.lam n := by linarith [h.alpha_mul_lam_lt_one n]
  have h3 : c.β n * c.lam n * Δt n = c.β n * Δt n * c.lam n := by ring
  rw [h.errVar_eq, h3, h.beta_eq]
  field_simp
  ring

/-- The error variance is positive at every date: the order flow never reveals the value. -/
lemma errVar_pos (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (n : Fin (N + 1)) :
    0 < c.errVar n := by
  induction n using Fin.induction with
  | zero => rw [h.errVar_zero]; positivity
  | succ n ih =>
    rw [h.errVar_castSucc] at ih
    exact (pos_iff_pos_of_mul_pos ih).1 (by linarith [h.alpha_mul_lam_lt_one n])

/-- The equation for the price impact, free of `β`: `2 λ² (1 − αλ) σ_u² Δt = (1 − 2αλ) Σ`. -/
lemma cubic (h : c.IsSolution σ_v σ_u Δt) (hu : 0 < σ_u) (n : Fin N) :
    2 * c.lam n ^ 2 * (1 - c.α n.succ * c.lam n) * (σ_u ^ 2 * Δt n)
      = (1 - 2 * (c.α n.succ * c.lam n)) * c.errVar n.succ := by
  have h1 := h.lam_pos n
  have h2 : 0 < 1 - c.α n.succ * c.lam n := by linarith [h.alpha_mul_lam_lt_one n]
  have h3 := h.beta_eq n
  have h4 := h.lam_eq n
  rw [eq_div_iff (by positivity)] at h3 h4
  linear_combination (2 * c.lam n * (1 - c.α n.succ * c.lam n) * Δt n) * h4 + c.errVar n.succ * h3

/-- `α λ < 1/2`: the insider trades towards the value. -/
lemma alpha_mul_lam_lt (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (n : Fin N) : c.α n.succ * c.lam n < 1 / 2 := by
  have h1 := h.lam_pos n
  have h2 : 0 < 1 - c.α n.succ * c.lam n := by linarith [h.alpha_mul_lam_lt_one n]
  have h3 := hΔ n
  have h4 : 0 < (1 - 2 * (c.α n.succ * c.lam n)) * c.errVar n.succ := by
    rw [← h.cubic hu n]; positivity
  linarith [(pos_iff_pos_of_mul_pos h4).2 (h.errVar_pos hv n.succ)]

/-- The trading intensity is positive. -/
lemma beta_pos (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u) (n : Fin N) :
    0 < c.β n := by
  have h1 := h.lam_pos n
  rw [h.lam_eq, mul_div_assoc] at h1
  exact (pos_iff_pos_of_mul_pos h1).2 (div_pos (h.errVar_pos hv _) (by positivity))

/-- Every auction reveals something: the error variance falls strictly. -/
lemma errVar_succ_lt (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (n : Fin N) : c.errVar n.succ < c.errVar n.castSucc := by
  rw [h.errVar_castSucc]
  nlinarith [h.alpha_mul_lam_lt hv hu hΔ n, h.errVar_pos hv n.succ]

/-- The dimensionless form of the cubic, with `q = α λ` and `ρ = α² Σ`. -/
private lemma cubic_q (h : c.IsSolution σ_v σ_u Δt) (hu : 0 < σ_u) (n : Fin N) :
    2 * (σ_u ^ 2 * Δt n) * (c.α n.succ * c.lam n) ^ 2 * (1 - c.α n.succ * c.lam n)
      = (1 - 2 * (c.α n.succ * c.lam n)) * (c.α n.succ ^ 2 * c.errVar n.succ) := by
  linear_combination c.α n.succ ^ 2 * h.cubic hu n

/-- The backward step of `ρ = α² Σ`. -/
private lemma rho_castSucc (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (n : Fin N) :
    c.α n.castSucc ^ 2 * c.errVar n.castSucc
      = σ_u ^ 2 * Δt n / (4 * (1 - 2 * (c.α n.succ * c.lam n))) := by
  have h1 := h.lam_pos n
  have h2 : 0 < 1 - c.α n.succ * c.lam n := by linarith [h.alpha_mul_lam_lt_one n]
  have h3 : 0 < 1 - 2 * (c.α n.succ * c.lam n) := by linarith [h.alpha_mul_lam_lt hv hu hΔ n]
  rw [h.errVar_castSucc, h.alpha_eq]
  have h4 := h.cubic hu n
  generalize 1 - c.α n.succ * c.lam n = r at h2 h4 ⊢
  generalize 1 - 2 * (c.α n.succ * c.lam n) = w at h3 h4 ⊢
  field_simp
  linear_combination -2 * h4

/-- The numbers `α λ` agree for two solutions, whatever the two variances of the value are. -/
private lemma alpha_mul_lam_eq {σ_v' : ℝ} (h : c.IsSolution σ_v σ_u Δt)
    (h' : c'.IsSolution σ_v' σ_u Δt) (hv : 0 < σ_v) (hv' : 0 < σ_v') (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (n : Fin N) :
    c.α n.succ * c.lam n = c'.α n.succ * c'.lam n := by
  have step (n : Fin N) (hρ : c.α n.succ ^ 2 * c.errVar n.succ
      = c'.α n.succ ^ 2 * c'.errVar n.succ) :
      c.α n.succ * c.lam n = c'.α n.succ * c'.lam n := by
    have hs : 0 < σ_u ^ 2 * Δt n := mul_pos (by positivity) (hΔ n)
    refine (existsUnique_kyleCubic (ρ := c.α n.succ ^ 2 * c.errVar n.succ) hs
      (mul_nonneg (sq_nonneg _) (h.errVar_pos hv _).le)).unique
      ⟨⟨mul_nonneg (h.alpha_nonneg _) (h.lam_pos n).le, h.alpha_mul_lam_lt hv hu hΔ n⟩,
        h.cubic_q hu n⟩
      ⟨⟨mul_nonneg (h'.alpha_nonneg _) (h'.lam_pos n).le, h'.alpha_mul_lam_lt hv' hu hΔ n⟩, ?_⟩
    rw [hρ]; exact h'.cubic_q hu n
  have hρ : ∀ n : Fin (N + 1), c.α n ^ 2 * c.errVar n = c'.α n ^ 2 * c'.errVar n := by
    intro n
    induction n using Fin.reverseInduction with
    | last => rw [h.alpha_last, h'.alpha_last]; ring
    | cast n ih => rw [h.rho_castSucc hv hu hΔ, h'.rho_castSucc hv' hu hΔ, step n ih]
  exact step n (hρ n.succ)

/-- **Kyle's difference equations have at most one solution.** -/
theorem unique (h : c.IsSolution σ_v σ_u Δt) (h' : c'.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v)
    (hu : 0 < σ_u) (hΔ : ∀ n, 0 < Δt n) : c = c' := by
  have hq := h.alpha_mul_lam_eq h' hv hv hu hΔ
  have hS : c.errVar = c'.errVar := funext fun n ↦ by
    induction n using Fin.induction with
    | zero => rw [h.errVar_zero, h'.errVar_zero]
    | succ n ih =>
      rw [h.errVar_castSucc, h'.errVar_castSucc, hq n] at ih
      exact mul_left_cancel₀ (by linarith [h'.alpha_mul_lam_lt_one n]) ih
  have hL : c.lam = c'.lam := funext fun n ↦ by
    have h1 := h.cubic hu n
    rw [hq n, hS, ← h'.cubic hu n] at h1
    have h2 : 0 < 1 - c'.α n.succ * c'.lam n := by linarith [h'.alpha_mul_lam_lt_one n]
    have h3 := hΔ n
    have h4 : c.lam n ^ 2 = c'.lam n ^ 2 :=
      mul_left_cancel₀ (b := c.lam n ^ 2)
        (by positivity : 2 * (1 - c'.α n.succ * c'.lam n) * (σ_u ^ 2 * Δt n) ≠ 0)
        (by linear_combination h1)
    exact (sq_eq_sq₀ (h.lam_pos n).le (h'.lam_pos n).le).1 h4
  have hα : c.α = c'.α := funext fun n ↦ by
    induction n using Fin.lastCases with
    | last => rw [h.alpha_last, h'.alpha_last]
    | cast n => rw [h.alpha_eq, h'.alpha_eq, hq n, hL]
  have hβ : c.β = c'.β := funext fun n ↦ by
    have h1 := h.lam_eq n
    rw [hL, h'.lam_eq n, hS, mul_div_assoc, mul_div_assoc] at h1
    exact (mul_right_cancel₀ (div_pos (h'.errVar_pos hv _) (by positivity)).ne' h1).symm
  have hδ : c.δ = c'.δ := funext fun n ↦ by
    induction n using Fin.reverseInduction with
    | last => rw [h.delta_last, h'.delta_last]
    | cast n ih => rw [h.delta_eq, h'.delta_eq, ih, hα, hL]
  exact KyleCoefficients.ext hL hβ hα hδ hS

end IsSolution

/-- One more auction at the front: the coefficients of the first auction followed by those of a
solution for the others. -/
private noncomputable def cons (c : KyleCoefficients N) (L b s : ℝ) : KyleCoefficients (N + 1) where
  lam := Fin.cons L c.lam
  β := Fin.cons b c.β
  α := Fin.cons (1 / (4 * L * (1 - c.α 0 * L))) c.α
  δ := Fin.cons (c.δ 0 + c.α 0 * L ^ 2 * s) c.δ
  errVar := Fin.cons (2 * (1 - c.α 0 * L) * c.errVar 0) c.errVar

/-- **Kyle's difference equations have a solution**, with a value of `α_0² Σ_0` that does not
depend on the variance of the value. -/
private lemma exists_isSolution_aux {σ_u : ℝ} (hu : 0 < σ_u) :
    ∀ (N : ℕ) (Δt : Fin N → ℝ), (∀ n, 0 < Δt n) →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ σ_v : ℝ, 0 < σ_v →
        ∃ c : KyleCoefficients N, c.IsSolution σ_v σ_u Δt ∧ c.α 0 ^ 2 * σ_v ^ 2 = ρ
  | 0, Δt, _ => ⟨0, le_rfl, fun σ_v _ ↦
      ⟨⟨Fin.elim0, Fin.elim0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ σ_v ^ 2⟩,
        ⟨rfl, rfl, rfl, fun n ↦ n.elim0, fun n ↦ n.elim0, fun n ↦ n.elim0, fun n ↦ n.elim0,
          fun n ↦ n.elim0, fun n ↦ n.elim0⟩, by simp⟩⟩
  | N + 1, Δt, hΔ => by
    obtain ⟨ρ, hρ, hc⟩ := exists_isSolution_aux hu N (fun n ↦ Δt n.succ) fun n ↦ hΔ _
    have hs : 0 < σ_u ^ 2 * Δt 0 := mul_pos (by positivity) (hΔ 0)
    obtain ⟨q, ⟨⟨hq0, hq1⟩, hq⟩, -⟩ := existsUnique_kyleCubic hs hρ
    have hr : 0 < 1 - q := by linarith
    have hw : 0 < 1 - 2 * q := by linarith
    refine ⟨σ_u ^ 2 * Δt 0 / (4 * (1 - 2 * q)), by positivity, fun σ_v hv ↦ ?_⟩
    -- the other auctions start from the variance that the first one leaves
    have hS : 0 < σ_v ^ 2 / (2 * (1 - q)) := by positivity
    obtain ⟨c, h, hcρ⟩ := hc (√(σ_v ^ 2 / (2 * (1 - q)))) (Real.sqrt_pos.2 hS)
    rw [Real.sq_sqrt hS.le] at hcρ
    have h0 : c.errVar 0 = σ_v ^ 2 / (2 * (1 - q)) := by rw [h.errVar_zero, Real.sq_sqrt hS.le]
    set L := √((1 - 2 * q) * c.errVar 0 / (2 * (1 - q) * (σ_u ^ 2 * Δt 0))) with hL
    have hS' : 0 < c.errVar 0 := h0 ▸ hS
    have hLpos : 0 < L := Real.sqrt_pos.2 (by positivity)
    have hL2 : L ^ 2 * (2 * (1 - q) * (σ_u ^ 2 * Δt 0)) = (1 - 2 * q) * c.errVar 0 := by
      rw [hL, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
    have hα := h.alpha_nonneg 0
    have hαL : c.α 0 * L = q := by
      refine (sq_eq_sq₀ (by positivity) hq0).1 ?_
      rw [← h0] at hcρ
      refine mul_right_cancel₀ (by positivity : 2 * (1 - q) * (σ_u ^ 2 * Δt 0) ≠ 0) ?_
      linear_combination c.α 0 ^ 2 * hL2 + (1 - 2 * q) * hcρ - hq
    have hΔ0 := hΔ 0
    refine ⟨c.cons L ((1 - 2 * q) / (2 * L * (1 - q)) / Δt 0) (σ_u ^ 2 * Δt 0), ?_, ?_⟩
    · constructor
      · exact h.alpha_last
      · exact h.delta_last
      · change 2 * (1 - c.α 0 * L) * c.errVar 0 = _
        rw [hαL, h0]; field_simp
      · intro n; cases n using Fin.cases with
        | zero => rfl
        | succ n => exact h.alpha_eq n
      · intro n; cases n using Fin.cases with
        | zero =>
          change c.δ 0 + c.α 0 * L ^ 2 * (σ_u ^ 2 * Δt 0) = c.δ 0 + c.α 0 * L ^ 2 * σ_u ^ 2 * Δt 0
          ring
        | succ n => exact h.delta_eq n
      · intro n; cases n using Fin.cases with
        | zero =>
          change (1 - 2 * q) / (2 * L * (1 - q)) / Δt 0 * Δt 0
            = (1 - 2 * c.α 0 * L) / (2 * L * (1 - c.α 0 * L))
          rw [mul_assoc 2 (c.α 0), hαL, div_mul_cancel₀ _ hΔ0.ne']
        | succ n => exact h.beta_eq n
      · intro n; cases n using Fin.cases with
        | zero =>
          change L = (1 - 2 * q) / (2 * L * (1 - q)) / Δt 0 * c.errVar 0 / σ_u ^ 2
          field_simp
          linear_combination hL2
        | succ n => exact h.lam_eq n
      · intro n; cases n using Fin.cases with
        | zero =>
          change c.errVar 0 = (1 - (1 - 2 * q) / (2 * L * (1 - q)) / Δt 0 * L * Δt 0)
            * (2 * (1 - c.α 0 * L) * c.errVar 0)
          rw [hαL]; field_simp; ring
        | succ n => exact h.errVar_eq n
      · intro n; cases n using Fin.cases with
        | zero => change 0 < L * (1 - c.α 0 * L); rw [hαL]; positivity
        | succ n => exact h.secondOrder n
    · change (1 / (4 * L * (1 - c.α 0 * L))) ^ 2 * σ_v ^ 2 = _
      have h1 : σ_v ^ 2 = 2 * (1 - q) * c.errVar 0 := by rw [h0]; field_simp
      rw [hαL, h1]
      generalize 1 - q = r at hr hL2 ⊢
      generalize 1 - 2 * q = w at hw hL2 ⊢
      field_simp
      linear_combination -2 * hL2

/-- **Kyle's difference equations have exactly one solution**, for all `σ_v, σ_u > 0` and all
positive lengths of the auctions. The price impacts, intensities, value functions and error
variances are therefore functions of the parameters of the model. -/
theorem existsUnique_isSolution {σ_v σ_u : ℝ} {Δt : Fin N → ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) : ∃! c : KyleCoefficients N, c.IsSolution σ_v σ_u Δt := by
  obtain ⟨_, _, h⟩ := exists_isSolution_aux hu N Δt hΔ
  obtain ⟨c, hc, -⟩ := h σ_v hv
  exact ⟨c, hc, fun c' hc' ↦ hc'.unique hc hv hu hΔ⟩

/-- **One auction.** For `N = 1` the solution of the difference equations is explicit. With the
standard deviation `σ_u √Δt` of the noise order, the price impact is `σ_v / (2 σ_u √Δt)`, the order
is `β Δt = σ_u √Δt / σ_v` per unit of the gap `v − p₀`, the value function is
`(v − p₀)² σ_u √Δt / (2 σ_v)`, and the order flow removes half of the variance. -/
theorem isSolution_one_iff {c : KyleCoefficients 1} {σ_v σ_u : ℝ} {Δt : Fin 1 → ℝ} (hv : 0 < σ_v)
    (hu : 0 < σ_u) (hΔ : 0 < Δt 0) :
    c.IsSolution σ_v σ_u Δt ↔ c = ⟨![σ_v / (2 * σ_u * √(Δt 0))], ![σ_u / (σ_v * √(Δt 0))],
      ![σ_u * √(Δt 0) / (2 * σ_v), 0], ![0, 0], ![σ_v ^ 2, σ_v ^ 2 / 2]⟩ := by
  have hs : 0 < √(Δt 0) := Real.sqrt_pos.2 hΔ
  have hs2 : Δt 0 = √(Δt 0) ^ 2 := (Real.sq_sqrt hΔ.le).symm
  have h1 : (⟨![σ_v / (2 * σ_u * √(Δt 0))], ![σ_u / (σ_v * √(Δt 0))],
      ![σ_u * √(Δt 0) / (2 * σ_v), 0], ![0, 0], ![σ_v ^ 2, σ_v ^ 2 / 2]⟩ :
        KyleCoefficients 1).IsSolution σ_v σ_u Δt := by
    generalize √(Δt 0) = s at hs hs2 ⊢
    constructor
    · rfl
    · rfl
    · rfl
    · intro n; fin_cases n; simp; field_simp; norm_num
    · intro n; fin_cases n; simp
    · intro n; fin_cases n; simp [hs2]; field_simp
    · intro n; fin_cases n; simp; field_simp
    · intro n; fin_cases n; simp [hs2]; field_simp; norm_num
    · intro n; fin_cases n; simpa using div_pos hv (by positivity)
  exact ⟨fun h ↦ h.unique h1 hv hu (Fin.forall_fin_one.2 hΔ), fun h ↦ h ▸ h1⟩

end KyleCoefficients

end MathFinLib
