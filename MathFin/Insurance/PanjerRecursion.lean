/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Jumps.CompoundPoissonMoments
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Panjer's recursion for the aggregate loss

The aggregate loss `S = X₁ + ⋯ + X_N` has the mass function of a compound distribution: if the
claim count `N` has mass function `p` and the claim sizes are i.i.d. on `ℕ` with mass function
`f`, independent of `N`, then
`g(s) = ∑ₙ pₙ f^{*n}(s)`, with `f^{*n}` the `n`-fold convolution of `f`. Computing this directly
needs the convolution powers; Panjer's recursion avoids them when the claim count is in the
`(a, b, 0)` class, `pₙ = (a + b/n) pₙ₋₁` for `n ≥ 1` (the Poisson, binomial and negative binomial
laws; the Poisson law is proved to be in it here):

  `g(s) = ∑_{j=1}^{s} (a + b j / s) f(j) g(s − j)`, `g(0) = p₀`.

The convolution power `f^{*n}(s)` is the coefficient of `Xˢ` in `(∑ⱼ f(j) Xʲ)ⁿ`
(`compoundMass`). The proof is the one by generating functions. For the truncation
`G_M = ∑_{n ≤ M} pₙ Fⁿ` of the generating series `G = ∑ pₙ Fⁿ` of `g`, with `F = ∑ f(j) Xʲ`,
the `(a, b, 0)` relation gives the identity `(1 − aF) G_M' = (a + b) F' G_M` up to a multiple of
`F^M F'`, which has no coefficient below degree `M` when `f(0) = 0`
(`derivation_key`); the coefficient of `X^{s}` of its product with `X` is the recursion
(`compoundMass_recursion`).

The law of the aggregate loss. The mixture `compoundMass` is the law of the library's
`compoundSum` (`Probability/Jumps/CompoundSum.lean`) for a claim count independent of i.i.d.
claims in `ℕ`: `P(∑_{i<N} Xᵢ = s) = compoundMass p f s` for every `s`
(`measureReal_compoundSum_eq`, with no assumption on `f(0)`), by conditioning on the count and the
law of `n` independent claims, the coefficient of `Xˢ` in `Fⁿ`
(`measureReal_sum_range_eq_coeff`). Panjer's recursion is then a statement on that law
(`measureReal_compoundSum_panjer`), and so is its compound Poisson case
(`measureReal_compoundSum_poisson`, for `IsCompoundPoisson`).

The claims are positive, `f(0) = 0`, in the recursion: the form in which it has no `g(s)` on its
right hand side. The case `f(0) > 0` is a separate argument and is not covered. The `(a, b, 0)`
class is the relation on the mass function `p` of the count (`IsAB0`); the Poisson law is in it
(`isAB0_poissonMeasure`, `a = 0`, `b = λ`), the binomial and negative binomial instances are not
formalized.

## Main definitions

* `IsAB0`: the `(a, b, 0)` relation `p (n + 1) = (a + b / (n + 1)) * p n` of a mass function.
* `compoundMass`: the mass function `g(s) = ∑ₙ pₙ f^{*n}(s)` of the compound distribution.

## Main results

* `compoundMass_recursion`: `s · g(s) = ∑_{i + j = s} (a s + b i) f(i) g(j)`, for `f(0) = 0`.
* `compoundMass_panjer`: Panjer's recursion `g(s) = ∑_{j=1}^{s} (a + b j / s) f(j) g(s − j)`.
* `compoundMass_zero`: `g(0) = p₀`.
* `isAB0_poissonMeasure`: the Poisson mass function is `(0, λ, 0)`.
* `compoundMass_poisson`, `compoundMass_poisson_zero`: the compound Poisson recursion.
* `measureReal_sum_range_eq_coeff`: the law of `n` independent integer claims is the coefficient of
  `Xˢ` in `Fⁿ`.
* `measureReal_compoundSum_eq`: `P(compoundSum N X = s) = compoundMass (P(N = ·)) (P(X₀ = ·)) s`,
  the law of the aggregate loss, for every `s`.
* `measureReal_compoundSum_panjer`: Panjer's recursion for that law (positive claims).
* `measureReal_compoundSum_of_isCompoundPoisson`, `measureReal_compoundSum_poisson`,
  `measureReal_compoundSum_poisson_zero`: the compound Poisson law, its recursion and
  `g(0) = e^{-λ}`.
* `hasSum_mul_of_recursion`: a recursion `s g(s) = Λ ∑_{j=1}^{s} a(j) g(s − j)` sums to the mean
  `∑ₛ s g(s) = Λ ∑ a`, by the Cauchy product.
* `hasSum_mul_measureReal_compoundSum_poisson`: in the compound Poisson model with integrable claims
  in `ℕ` and `f(0) = 0`, `𝔼[∑_{i<N} Xᵢ] = ∑ₛ s P(∑_{i<N} Xᵢ = s)`: the compound Poisson recursion
  summed over `s` gives `Λ 𝔼[X₀]`, which is Wald's mean.

## References

* [Klugman, Panjer and Willmot, *Loss Models*][KlugmanPanjerWillmot], §7.2 (the `(a, b, 0)` class
  and Panjer's recursion)

## Tags

Panjer recursion, aggregate loss, compound distribution, (a, b, 0) class, claim count, convolution,
generating function, MSC 91G05, MSC 60E10, JEL G22
-/

@[expose] public section

namespace MathFin

open PowerSeries Finset

/-! ### The key identity of the generating series -/

/-- **The differential identity of a truncated compound series**, in a commutative ring `A` with a
derivation `D`: if the coefficients `q n` are constants (`D (q n) = 0`) with
`(n + 1) q (n + 1) = (α (n + 1) + β) q n`, then for `G_M = ∑_{n ≤ M} qₙ Fⁿ`,
`(1 − αF) D G_M = (α + β) (D F) G_M − (α + β + α M) q_M F^M (D F)`. -/
theorem derivation_key {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (α β : A) (q : ℕ → A) (hDq : ∀ n, D (q n) = 0)
    (hq : ∀ n : ℕ, ((n : A) + 1) * q (n + 1) = (α * ((n : A) + 1) + β) * q n) (F : A) (M : ℕ) :
    (1 - α * F) * D (∑ n ∈ range (M + 1), q n * F ^ n)
      = (α + β) * D F * ∑ n ∈ range (M + 1), q n * F ^ n
        - ((α + β + α * M) * q M) * F ^ M * D F := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, hDq, Nat.cast_zero, mul_zero,
      add_zero]
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ _ (M + 1)]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hDq, smul_zero, add_zero,
      smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_succ]
    linear_combination ih + (F ^ M * D F) * hq M

/-! ### The compound mass function -/

/-- The **`(a, b, 0)` relation** of a mass function `p` on `ℕ`: `pₙ = (a + b/n) pₙ₋₁` for `n ≥ 1`,
written with `n + 1` for `n`. The Poisson law is `(0, λ, 0)`, the binomial and the negative
binomial laws are in the class with their own `a` and `b`. -/
def IsAB0 (a b : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, p (n + 1) = (a + b / ((n : ℝ) + 1)) * p n

lemma IsAB0.mul_eq {a b : ℝ} {p : ℕ → ℝ} (hp : IsAB0 a b p) (n : ℕ) :
    ((n : ℝ) + 1) * p (n + 1) = (a * ((n : ℝ) + 1) + b) * p n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hp n]
  field_simp

/-- The **compound mass function** `g(s) = ∑ₙ pₙ f^{*n}(s)` of the aggregate loss `X₁ + ⋯ + X_N`,
for a claim count `N` with mass function `p` and claim sizes on `ℕ` with mass function `f`,
independent and identically distributed and independent of `N`. The `n`-fold convolution `f^{*n}(s)`
of the claim mass function is the coefficient of `Xˢ` in `(∑ⱼ f(j) Xʲ)ⁿ`. -/
noncomputable def compoundMass (p f : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑' n, p n * coeff s ((mk f : ℝ⟦X⟧) ^ n)

/-- With no claim of size zero, `n` claims total at least `n`: `f^{*n}(s) = 0` for `s < n`. -/
lemma coeff_mk_pow_eq_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) {n s : ℕ} (h : s < n) :
    coeff s ((mk f : ℝ⟦X⟧) ^ n) = 0 := by
  obtain ⟨H, hH⟩ := X_dvd_iff.2 (show constantCoeff (mk f : ℝ⟦X⟧) = 0 from hf0)
  rw [hH, mul_pow, coeff_X_pow_mul', if_neg (not_le.2 h)]

/-- With no claim of size zero, the compound mass function is the finite sum over the counts
`n ≤ s`. -/
lemma compoundMass_eq_sum {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℕ → ℝ) (s : ℕ) :
    compoundMass p f s = ∑ n ∈ range (s + 1), p n * coeff s ((mk f : ℝ⟦X⟧) ^ n) :=
  tsum_eq_sum fun n hn ↦ by
    rw [coeff_mk_pow_eq_zero hf0 (by simpa using hn), mul_zero]

/-- `g(0) = p₀`: no claims, no loss, is the event `N = 0` when the claims are positive. -/
theorem compoundMass_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℕ → ℝ) :
    compoundMass p f 0 = p 0 := by
  simp [compoundMass_eq_sum hf0]

/-- The coefficient of the truncated series `∑_{n ≤ M} pₙ Fⁿ` in degree `t ≤ M` is `g(t)`. -/
lemma coeff_truncated {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℕ → ℝ) {t M : ℕ} (htM : t ≤ M) :
    coeff t (∑ n ∈ range (M + 1), C (p n) * (mk f : ℝ⟦X⟧) ^ n) = compoundMass p f t := by
  rw [compoundMass_eq_sum hf0, map_sum]
  simp only [coeff_C_mul]
  exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun n _ hn ↦ by
    rw [coeff_mk_pow_eq_zero hf0 (by simpa using hn), mul_zero]).symm

/-- The coefficient of `X * D φ` in degree `s` is `s` times that of `φ`. -/
lemma coeff_X_mul_derivative (φ : ℝ⟦X⟧) (s : ℕ) :
    coeff s (X * d⁄dX φ) = coeff s φ * s := by
  cases s with
  | zero => simp
  | succ r => simp [coeff_succ_X_mul, coeff_derivative]

/-- **From the differential identity to the recursion**: if `F` has no constant term and
`(1 − aF) G' = (a + b) F' G − c F^s F'`, and the coefficients of `G` up to degree `s` are `g`, then
`s · g(s) = ∑_{i + j = s} (a s + b i) F_i g(j)`: the coefficient of `Xˢ` of `X` times the
identity. -/
lemma coeff_recursion_of_key {F G : ℝ⟦X⟧} {a b c : ℝ} (g : ℕ → ℝ) {s : ℕ}
    (hF0 : constantCoeff F = 0)
    (key : (1 - C a * F) * d⁄dX G = C (a + b) * d⁄dX F * G - C c * F ^ s * d⁄dX F)
    (hG : ∀ t ≤ s, coeff t G = g t) :
    (s : ℝ) * g s = ∑ ij ∈ antidiagonal s, (a * s + b * ij.1) * coeff ij.1 F * g ij.2 := by
  have hθ : (1 - C a * F) * (X * d⁄dX G)
      = C (a + b) * (X * d⁄dX F) * G - C c * (F ^ s * (X * d⁄dX F)) := by
    linear_combination X * key
  have hzero : coeff s (F ^ s * (X * d⁄dX F)) = 0 := by
    obtain ⟨H, hH⟩ := X_dvd_iff.2 hF0
    have : F ^ s * (X * d⁄dX F) = X ^ (s + 1) * (H ^ s * d⁄dX F) := by
      rw [hH, mul_pow]
      ring
    rw [this, coeff_X_pow_mul', if_neg (by omega : ¬ (s + 1 ≤ s))]
  have hsum1 : ∑ ij ∈ antidiagonal s, coeff ij.1 F * coeff ij.2 (X * d⁄dX G)
      = ∑ ij ∈ antidiagonal s, coeff ij.1 F * (g ij.2 * ij.2) := by
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [coeff_X_mul_derivative, hG ij.2 (by have := mem_antidiagonal.1 hij; omega)]
  have hsum2 : ∑ ij ∈ antidiagonal s, coeff ij.1 (X * d⁄dX F) * coeff ij.2 G
      = ∑ ij ∈ antidiagonal s, (coeff ij.1 F * ij.1) * g ij.2 := by
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [coeff_X_mul_derivative, hG ij.2 (by have := mem_antidiagonal.1 hij; omega)]
  have hL : coeff s ((1 - C a * F) * (X * d⁄dX G))
      = g s * s - a * ∑ ij ∈ antidiagonal s, coeff ij.1 F * (g ij.2 * ij.2) := by
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_mul_derivative, coeff_mul,
      hsum1, hG s le_rfl]
  have hR : coeff s (C (a + b) * (X * d⁄dX F) * G - C c * (F ^ s * (X * d⁄dX F)))
      = (a + b) * ∑ ij ∈ antidiagonal s, (coeff ij.1 F * ij.1) * g ij.2 := by
    rw [map_sub, mul_assoc, coeff_C_mul, coeff_C_mul, hzero, mul_zero, sub_zero, coeff_mul,
      hsum2]
  have hmain : coeff s ((1 - C a * F) * (X * d⁄dX G))
      = coeff s (C (a + b) * (X * d⁄dX F) * G - C c * (F ^ s * (X * d⁄dX F))) := by
    rw [hθ]
  rw [hL, hR] at hmain
  have hrhs : ∑ ij ∈ antidiagonal s, (a * s + b * ij.1) * coeff ij.1 F * g ij.2
      = a * ∑ ij ∈ antidiagonal s, coeff ij.1 F * (g ij.2 * ij.2)
        + (a + b) * ∑ ij ∈ antidiagonal s, (coeff ij.1 F * ij.1) * g ij.2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have h : (s : ℝ) = ij.1 + ij.2 := by exact_mod_cast (mem_antidiagonal.1 hij).symm
    rw [h]
    ring
  rw [hrhs]
  linear_combination hmain

/-! ### Panjer's recursion -/

/-- **Panjer's recursion, convolution form**: for a claim count with an `(a, b, 0)` mass function
`p` and positive claim sizes with mass function `f` (`f 0 = 0`), the compound mass function `g`
satisfies `s · g(s) = ∑_{i + j = s} (a s + b i) f(i) g(j)`. -/
theorem compoundMass_recursion {a b : ℝ} {p f : ℕ → ℝ} (hp : IsAB0 a b p) (hf0 : f 0 = 0)
    (s : ℕ) :
    (s : ℝ) * compoundMass p f s
      = ∑ ij ∈ antidiagonal s, (a * s + b * ij.1) * f ij.1 * compoundMass p f ij.2 := by
  have hq : ∀ n : ℕ, ((n : ℝ⟦X⟧) + 1) * C (p (n + 1))
      = (C a * ((n : ℝ⟦X⟧) + 1) + C b) * C (p n) := by
    intro n
    have := congrArg (C : ℝ →+* ℝ⟦X⟧) (hp.mul_eq n)
    simpa only [map_mul, map_add, map_one, map_natCast] using this
  have key : (1 - C a * (mk f : ℝ⟦X⟧)) *
        d⁄dX (∑ n ∈ range (s + 1), C (p n) * (mk f : ℝ⟦X⟧) ^ n)
      = C (a + b) * d⁄dX (mk f : ℝ⟦X⟧) * (∑ n ∈ range (s + 1), C (p n) * (mk f : ℝ⟦X⟧) ^ n)
        - C ((a + b + a * s) * p s) * (mk f : ℝ⟦X⟧) ^ s * d⁄dX (mk f : ℝ⟦X⟧) := by
    simp only [map_add, map_mul, map_natCast]
    exact derivation_key d⁄dX (C a) (C b) (fun n ↦ C (p n)) (fun _ ↦ derivative_C) hq _ s
  have := coeff_recursion_of_key (compoundMass p f) (show constantCoeff (mk f : ℝ⟦X⟧) = 0 from hf0)
    key fun t ht ↦ coeff_truncated hf0 p ht
  simpa only [coeff_mk] using this

/-- **Panjer's recursion**: for a claim count with an `(a, b, 0)` mass function `p`
(`pₙ = (a + b/n) pₙ₋₁`) and positive claim sizes with mass function `f` (`f 0 = 0`), the mass
function `g` of the aggregate loss `∑_{i ≤ N} Xᵢ` satisfies, for `s ≥ 1`,
`g(s) = ∑_{j=1}^{s} (a + b j / s) f(j) g(s − j)`, and `g(0) = p₀` (`compoundMass_zero`). -/
theorem compoundMass_panjer {a b : ℝ} {p f : ℕ → ℝ} (hp : IsAB0 a b p) (hf0 : f 0 = 0) {s : ℕ}
    (hs : 0 < s) :
    compoundMass p f s
      = ∑ j ∈ Finset.Icc 1 s, (a + b * j / s) * f j * compoundMass p f (s - j) := by
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  have hIcc : ∀ H : ℕ → ℝ, H 0 = 0 → ∑ i ∈ range (s + 1), H i = ∑ j ∈ Finset.Icc 1 s, H j := by
    intro H H0
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s)]
    simp only [H0, zero_add]
    congr 1
  refine mul_left_cancel₀ hs' ?_
  rw [compoundMass_recursion hp hf0 s,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k ↦ (a * s + b * i) * f i * compoundMass p f k) s,
    hIcc (fun i ↦ (a * s + b * i) * f i * compoundMass p f (s - i)) (by simp [hf0]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-! ### The Poisson count -/

open ProbabilityTheory in
/-- **The Poisson mass function is in the `(a, b, 0)` class** with `a = 0` and `b = λ`:
`pₙ = (λ / n) pₙ₋₁`. -/
theorem isAB0_poissonMeasure (r : NNReal) :
    IsAB0 0 r (fun n ↦ (poissonMeasure r).real {n}) := by
  intro n
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ]
  push_cast
  field_simp
  ring

open ProbabilityTheory in
/-- **The compound Poisson recursion**: for a `Poisson(λ)` claim count and positive claim sizes
with mass function `f` (`f 0 = 0`), the compound mass function of the aggregate loss satisfies, for
`s ≥ 1`, `g(s) = ∑_{j=1}^{s} (λ j / s) f(j) g(s − j)`, with `g(0) = e^{-λ}`: Panjer's recursion at
`a = 0`, `b = λ`. -/
theorem compoundMass_poisson {f : ℕ → ℝ} (hf0 : f 0 = 0) (r : NNReal) {s : ℕ} (hs : 0 < s) :
    compoundMass (fun n ↦ (poissonMeasure r).real {n}) f s
      = ∑ j ∈ Finset.Icc 1 s,
          (r * j / s) * f j * compoundMass (fun n ↦ (poissonMeasure r).real {n}) f (s - j) := by
  simpa only [zero_add] using compoundMass_panjer (isAB0_poissonMeasure r) hf0 hs

open ProbabilityTheory in
/-- The compound Poisson mass at zero is `e^{-λ}`: the aggregate loss vanishes exactly when no claim
occurs. -/
theorem compoundMass_poisson_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) (r : NNReal) :
    compoundMass (fun n ↦ (poissonMeasure r).real {n}) f 0 = Real.exp (-r) := by
  simp [compoundMass_zero hf0, poissonMeasure_real_singleton]

/-! ### The law of the aggregate loss -/

section Law

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The law of a sum of `n` independent integer claims is the `n`-th power of the generating
series**: for independent `ℕ`-valued claims `Yᵢ` with mass function `f`,
`P(Y₀ + ⋯ + Yₙ₋₁ = s) = f^{*n}(s)`, the coefficient of `Xˢ` in `(∑ⱼ f(j) Xʲ)ⁿ`. By induction on
`n`: the next claim is independent of the sum so far, and the law of the sum of two independent
integer variables is the Cauchy product of the series. -/
theorem measureReal_sum_range_eq_coeff {Y : ℕ → Ω → ℕ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {f : ℕ → ℝ} (hf : ∀ i k, μ.real {ω | Y i ω = k} = f k) (n s : ℕ) :
    μ.real {ω | ∑ i ∈ range n, Y i ω = s} = coeff s ((mk f : ℝ⟦X⟧) ^ n) := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero, coeff_one]
    by_cases hs : s = 0
    · simp [hs, measureReal_def]
    · simp [hs, Ne.symm hs, measureReal_def]
  | succ n ih =>
    have hind' := hind.indepFun_sum_range_succ hY n
    have hset : {ω | ∑ i ∈ range (n + 1), Y i ω = s}
        = ⋃ p ∈ antidiagonal s,
            ({ω | ∑ i ∈ range n, Y i ω = p.1} ∩ {ω | Y n ω = p.2}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_antidiagonal,
        exists_prop]
      constructor
      · intro h
        exact ⟨(∑ i ∈ range n, Y i ω, Y n ω), by
          show ∑ i ∈ range n, Y i ω + Y n ω = s
          rw [← Finset.sum_range_succ]
          exact h, rfl, rfl⟩
      · rintro ⟨p, hp, h1, h2⟩
        rw [Finset.sum_range_succ, h1, h2]
        exact hp
    have hmeas (p : ℕ × ℕ) : MeasurableSet
        ({ω | ∑ i ∈ range n, Y i ω = p.1} ∩ {ω | Y n ω = p.2}) :=
      ((Finset.measurable_sum _ fun i _ ↦ hY i) (measurableSet_singleton p.1)).inter
        (hY n (measurableSet_singleton p.2))
    have hdisj : Set.PairwiseDisjoint (↑(antidiagonal s : Finset (ℕ × ℕ)))
        fun p : ℕ × ℕ ↦ {ω | ∑ i ∈ range n, Y i ω = p.1} ∩ {ω | Y n ω = p.2} := by
      intro p hp q hq hne
      have hp' := mem_antidiagonal.1 hp
      have hq' := mem_antidiagonal.1 hq
      refine Set.disjoint_left.2 fun ω h h' ↦ hne ?_
      have h1 : ∑ i ∈ range n, Y i ω = p.1 := h.1
      have h2 : ∑ i ∈ range n, Y i ω = q.1 := h'.1
      have h3 := h1.symm.trans h2
      exact Prod.ext h3 (by omega)
    have key (p : ℕ × ℕ) : μ.real ({ω | ∑ i ∈ range n, Y i ω = p.1} ∩ {ω | Y n ω = p.2})
        = coeff p.1 ((mk f : ℝ⟦X⟧) ^ n) * coeff p.2 (mk f : ℝ⟦X⟧) := by
      have h := hind'.measure_inter_preimage_eq_mul {p.1} {p.2} (measurableSet_singleton _)
        (measurableSet_singleton _)
      have e1 : (∑ j ∈ range n, Y j) ⁻¹' {p.1} = {ω | ∑ i ∈ range n, Y i ω = p.1} := by
        ext ω
        simp [Finset.sum_apply]
      have e2 : Y n ⁻¹' {p.2} = {ω | Y n ω = p.2} := rfl
      rw [e1, e2] at h
      rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih p.1,
        hf n p.2, coeff_mk]
    rw [hset, measureReal_biUnion_finset hdisj fun p _ ↦ hmeas p, pow_succ, coeff_mul]
    exact Finset.sum_congr rfl fun p _ ↦ key p

/-- **The law of an aggregate loss with integer claims is the compound mass function**: for a
claim count `N` independent of i.i.d. `ℕ`-valued claims `Yᵢ` with mass function `f`,
`P(∑_{i<N} Yᵢ = s) = ∑ₙ P(N = n) f^{*n}(s)`. Condition on `N`, independent of the claims, then
the law of `n` independent claims (`measureReal_sum_range_eq_coeff`). -/
theorem measureReal_sum_count_eq {N : Ω → ℕ} {Y : ℕ → Ω → ℕ} (hN : Measurable N)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hNY : IndepFun N (fun ω i ↦ Y i ω) μ) {f : ℕ → ℝ}
    (hf : ∀ i k, μ.real {ω | Y i ω = k} = f k) (s : ℕ) :
    μ.real {ω | ∑ i ∈ range (N ω), Y i ω = s}
      = compoundMass (fun n ↦ μ.real {ω | N ω = n}) f s := by
  have hset : {ω | ∑ i ∈ range (N ω), Y i ω = s}
      = ⋃ n, ({ω | N ω = n} ∩ {ω | ∑ i ∈ range n, Y i ω = s}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨N ω, rfl, h⟩
    · rintro ⟨n, hn, h⟩
      rw [hn]
      exact h
  have hSm (n : ℕ) : MeasurableSet {ω | ∑ i ∈ range n, Y i ω = s} :=
    (Finset.measurable_sum _ fun i _ ↦ hY i) (measurableSet_singleton s)
  have hmeas (n : ℕ) : MeasurableSet ({ω | N ω = n} ∩ {ω | ∑ i ∈ range n, Y i ω = s}) :=
    (hN (measurableSet_singleton n)).inter (hSm n)
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {ω | N ω = n} ∩ {ω | ∑ i ∈ range n, Y i ω = s}) :=
    fun m n hmn ↦ Set.disjoint_left.2 fun ω h h' ↦ by
      have h1 : N ω = m := h.1
      have h2 : N ω = n := h'.1
      exact hmn (h1.symm.trans h2)
  have hprod (n : ℕ) : μ ({ω | N ω = n} ∩ {ω | ∑ i ∈ range n, Y i ω = s})
      = μ {ω | N ω = n} * μ {ω | ∑ i ∈ range n, Y i ω = s} :=
    hNY.measure_inter_preimage_eq_mul {n} {x : ℕ → ℕ | ∑ i ∈ range n, x i = s}
      (measurableSet_singleton n)
      ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton s))
  unfold compoundMass
  rw [hset, measureReal_def, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _]
  refine tsum_congr fun n ↦ ?_
  rw [hprod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    measureReal_sum_range_eq_coeff hY hind hf n s]

variable {N : Ω → ℕ} {X : ℕ → Ω → ℝ}

/-- **The law of the aggregate loss is the compound mass function.** For a claim count `N`
independent of i.i.d. claims `Xᵢ` taking values in `ℕ` almost surely, with mass function
`f k = P(X₀ = k)`, the library's `compoundSum` has `P(∑_{i<N} Xᵢ = s) = ∑ₙ P(N = n) f^{*n}(s)`, for
every `s : ℕ` (`compoundMass`). No assumption on `f 0`. -/
theorem measureReal_compoundSum_eq (hN : Measurable N) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hNX : IndepFun N (fun ω i ↦ X i ω) μ) (hnat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℕ, X i ω = k) (s : ℕ) :
    μ.real {ω | compoundSum N X ω = s}
      = compoundMass (fun n ↦ μ.real {ω | N ω = n}) (fun k : ℕ ↦ μ.real {ω | X 0 ω = k}) s := by
  have hY (i : ℕ) : Measurable fun ω ↦ ⌊X i ω⌋₊ := Nat.measurable_floor.comp (hXm i)
  have hindY : iIndepFun (fun i ω ↦ ⌊X i ω⌋₊) μ :=
    hind.comp (fun _ ↦ Nat.floor) fun _ ↦ Nat.measurable_floor
  have hψ : Measurable fun (x : ℕ → ℝ) (i : ℕ) ↦ ⌊x i⌋₊ :=
    measurable_pi_iff.2 fun i ↦ Nat.measurable_floor.comp (measurable_pi_apply i)
  have hNY : IndepFun N (fun ω i ↦ ⌊X i ω⌋₊) μ :=
    hNX.comp (φ := id) (ψ := fun (x : ℕ → ℝ) (i : ℕ) ↦ ⌊x i⌋₊) measurable_id hψ
  have hfl (i : ℕ) : ∀ᵐ ω ∂μ, X i ω = (⌊X i ω⌋₊ : ℝ) := by
    filter_upwards [hnat i] with ω ⟨k, hk⟩
    rw [hk, Nat.floor_natCast]
  have hf (i : ℕ) (k : ℕ) :
      μ.real {ω | ⌊X i ω⌋₊ = k} = μ.real {ω | X 0 ω = k} := by
    have h1 : {ω | ⌊X i ω⌋₊ = k} =ᵐ[μ] {ω | X i ω = k} := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hnat i] with ω ⟨j, hj⟩
      simp [hj]
    rw [measureReal_congr h1, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal ((hid i).measure_mem_eq (measurableSet_singleton (k : ℝ)))
  have hmain := measureReal_sum_count_eq hN hY hindY hNY (fun i k ↦ hf i k) s
  rw [← hmain]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_all_iff.2 hfl] with ω hω
  show compoundSum N X ω = s ↔ ∑ i ∈ range (N ω), ⌊X i ω⌋₊ = s
  have : compoundSum N X ω = ((∑ i ∈ range (N ω), ⌊X i ω⌋₊ : ℕ) : ℝ) := by
    rw [compoundSum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  rw [this, Nat.cast_inj]

omit [IsProbabilityMeasure μ] in
/-- The mass function of the count, read off the law of `N`. -/
lemma measureReal_count_eq_map (hN : Measurable N) (n : ℕ) :
    μ.real {ω | N ω = n} = (μ.map N).real {n} := by
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (Measure.map_apply hN (measurableSet_singleton n)).symm

/-- **Panjer's recursion for the law of the aggregate loss.** Let the claim count `N` have the
`(a, b, 0)` mass function `P(N = n)`, be independent of i.i.d. claims `Xᵢ` in `ℕ` with no claim of
size `0`, and let `f j = P(X₀ = j)`. Then `g s = P(∑_{i<N} Xᵢ = s)` satisfies, for `s ≥ 1`,
`g(s) = ∑_{j=1}^{s} (a + b j / s) f(j) g(s − j)`. The corollary of `measureReal_compoundSum_eq` and
`compoundMass_panjer`. -/
theorem measureReal_compoundSum_panjer {a b : ℝ} (hN : Measurable N)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hNX : IndepFun N (fun ω i ↦ X i ω) μ) (hnat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℕ, X i ω = k)
    (hp : IsAB0 a b fun n ↦ μ.real {ω | N ω = n}) (hX0 : μ {ω | X 0 ω = 0} = 0) {s : ℕ}
    (hs : 0 < s) :
    μ.real {ω | compoundSum N X ω = s}
      = ∑ j ∈ Finset.Icc 1 s, (a + b * j / s) * μ.real {ω | X 0 ω = j}
          * μ.real {ω | compoundSum N X ω = ((s - j : ℕ) : ℝ)} := by
  have hg := measureReal_compoundSum_eq hN hXm hind hid hNX hnat
  have hf0 : (fun k : ℕ ↦ μ.real {ω | X 0 ω = k}) 0 = 0 := by
    simp [measureReal_def, hX0]
  rw [hg s]
  refine (compoundMass_panjer (f := fun k : ℕ ↦ μ.real {ω | X 0 ω = k}) hp hf0 hs).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hg (s - j)]

/-- **The compound Poisson law**: for a compound Poisson model with integer claims,
`P(∑_{i<N} Xᵢ = s) = ∑ₙ e^{-λ} λⁿ/n! · f^{*n}(s)` for every `s`. -/
theorem measureReal_compoundSum_of_isCompoundPoisson {Λ : NNReal}
    (h : IsCompoundPoisson μ Λ N X) (hN : Measurable N) (hXm : ∀ i, Measurable (X i))
    (hnat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℕ, X i ω = k) (s : ℕ) :
    μ.real {ω | compoundSum N X ω = s}
      = compoundMass (fun n ↦ (poissonMeasure Λ).real {n})
          (fun k : ℕ ↦ μ.real {ω | X 0 ω = k}) s := by
  have hp : (fun n ↦ μ.real {ω | N ω = n}) = fun n ↦ (poissonMeasure Λ).real {n} :=
    funext fun n ↦ by rw [measureReal_count_eq_map hN, h.hasLaw_N.map_eq]
  rw [← hp]
  exact measureReal_compoundSum_eq hN hXm h.iIndepFun_X h.identDistrib_X h.indepFun_N_X hnat s

/-- **The compound Poisson recursion for the law**: in the compound Poisson model with integer
claims of no size `0` and `f j = P(X₀ = j)`, `g s = P(∑_{i<N} Xᵢ = s)` satisfies
`g(s) = ∑_{j=1}^{s} (λ j / s) f(j) g(s − j)` for `s ≥ 1`. -/
theorem measureReal_compoundSum_poisson {Λ : NNReal} (h : IsCompoundPoisson μ Λ N X)
    (hN : Measurable N) (hXm : ∀ i, Measurable (X i)) (hnat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℕ, X i ω = k)
    (hX0 : μ {ω | X 0 ω = 0} = 0) {s : ℕ} (hs : 0 < s) :
    μ.real {ω | compoundSum N X ω = s}
      = ∑ j ∈ Finset.Icc 1 s, (Λ * j / s) * μ.real {ω | X 0 ω = j}
          * μ.real {ω | compoundSum N X ω = ((s - j : ℕ) : ℝ)} := by
  have hp : IsAB0 0 Λ fun n ↦ μ.real {ω | N ω = n} := by
    have : (fun n ↦ μ.real {ω | N ω = n}) = fun n ↦ (poissonMeasure Λ).real {n} :=
      funext fun n ↦ by rw [measureReal_count_eq_map hN, h.hasLaw_N.map_eq]
    rw [this]
    exact isAB0_poissonMeasure Λ
  simpa only [zero_add] using measureReal_compoundSum_panjer hN hXm h.iIndepFun_X
    h.identDistrib_X h.indepFun_N_X hnat hp hX0 hs

/-- The compound Poisson aggregate loss vanishes with probability `e^{-λ}`, when no claim has size
`0`. -/
theorem measureReal_compoundSum_poisson_zero {Λ : NNReal} (h : IsCompoundPoisson μ Λ N X)
    (hN : Measurable N) (hXm : ∀ i, Measurable (X i)) (hnat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℕ, X i ω = k)
    (hX0 : μ {ω | X 0 ω = 0} = 0) :
    μ.real {ω | compoundSum N X ω = 0} = Real.exp (-Λ) := by
  have hf0 : (fun k : ℕ ↦ μ.real {ω | X 0 ω = k}) 0 = 0 := by simp [measureReal_def, hX0]
  have := measureReal_compoundSum_of_isCompoundPoisson h hN hXm hnat 0
  rw [Nat.cast_zero] at this
  rw [this]
  exact compoundMass_poisson_zero (f := fun k : ℕ ↦ μ.real {ω | X 0 ω = k}) hf0 Λ

end Law

/-! ### The mean of Panjer's law is Wald's mean -/

/-- **Summing a recursion of Panjer's shape gives the mean.** Let `a ≥ 0` with `a 0 = 0` sum to `A`
and let the mass function `g ≥ 0` sum to `1`. If `s g(s) = Λ ∑_{j=1}^{s} a(j) g(s − j)` for `s ≥ 1`,
then `s g(s)` is the `s`-th antidiagonal term of `Λ (a * g)`, a Cauchy product, so
`∑ₛ s g(s) = Λ A`. -/
lemma hasSum_mul_of_recursion {a g : ℕ → ℝ} {A Λ : ℝ} (ha : ∀ n, 0 ≤ a n) (hg : ∀ n, 0 ≤ g n)
    (ha0 : a 0 = 0) (hA : HasSum a A) (hB : HasSum g 1)
    (hrec : ∀ s : ℕ, 0 < s → (s : ℝ) * g s = Λ * ∑ j ∈ Finset.Icc 1 s, a j * g (s - j)) :
    HasSum (fun s : ℕ ↦ (s : ℝ) * g s) (Λ * A) := by
  have hanorm : Summable fun n ↦ ‖a n‖ :=
    hA.summable.congr fun n ↦ (Real.norm_of_nonneg (ha n)).symm
  have hgnorm : Summable fun n ↦ ‖g n‖ :=
    hB.summable.congr fun n ↦ (Real.norm_of_nonneg (hg n)).symm
  have hcs : HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * g kl.2) (A * 1) := by
    have := (summable_norm_sum_mul_antidiagonal_of_summable_norm hanorm hgnorm).of_norm.hasSum
    rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hanorm hgnorm, hA.tsum_eq,
      hB.tsum_eq] at this
  have hfun : (fun s : ℕ ↦ (s : ℝ) * g s)
      = fun n ↦ Λ * ∑ kl ∈ Finset.antidiagonal n, a kl.1 * g kl.2 := by
    funext n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [ha0]
    · rw [hrec n hn]
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ a x * g y) n]
      refine Finset.sum_subset ?_ fun j hj hj' ↦ ?_
      · intro j hj
        simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
        omega
      · have : j = 0 := by
          simp only [Finset.mem_Icc, Finset.mem_range] at hj hj'
          omega
        simp [this, ha0]
  rw [hfun, show Λ * A = Λ * (A * 1) by ring]
  exact hcs.mul_left Λ

section Mean

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **A function of a variable in `ℕ` is a series over its mass function.** For a measurable
`K : Ω → ℕ` and `f : ℕ → ℝ` with `f ∘ K` integrable, `𝔼[f(K)] = ∑ₙ f(n) P(K = n)`, as a convergent
series. -/
lemma hasSum_mul_measureReal_of_measurable_nat {K : Ω → ℕ} (hK : Measurable K) {f : ℕ → ℝ}
    (hf : Integrable (fun ω ↦ f (K ω)) μ) :
    HasSum (fun n : ℕ ↦ f n * μ.real {ω | K ω = n}) (∫ ω, f (K ω) ∂μ) := by
  have hfν : Integrable f (μ.map K) :=
    (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      hK.aemeasurable).2 hf
  have hsum := hasSum_integral_measure (μ := fun a : ℕ ↦ (μ.map K) {a} • Measure.dirac a)
    (f := f) (by rwa [Measure.sum_smul_dirac])
  rw [Measure.sum_smul_dirac,
    integral_map hK.aemeasurable (measurable_of_countable f).aestronglyMeasurable] at hsum
  simp only [integral_smul_measure, integral_dirac] at hsum
  convert hsum using 2 with n
  rw [Measure.map_apply hK (measurableSet_singleton n), smul_eq_mul, mul_comm, measureReal_def]
  rfl

/-- **The same for a real variable in `ℕ` almost surely**, the mass function read at `Y = n`. -/
lemma hasSum_mul_measureReal_of_ae_nat {Y : Ω → ℝ} (hY : Measurable Y)
    (hnat : ∀ᵐ ω ∂μ, ∃ k : ℕ, Y ω = k) {f : ℕ → ℝ}
    (hf : Integrable (fun ω ↦ f ⌊Y ω⌋₊) μ) :
    HasSum (fun n : ℕ ↦ f n * μ.real {ω | Y ω = n}) (∫ ω, f ⌊Y ω⌋₊ ∂μ) := by
  have hset (n : ℕ) : μ.real {ω | ⌊Y ω⌋₊ = n} = μ.real {ω | Y ω = n} :=
    measureReal_congr (Filter.eventuallyEqSet_iff.2 (by
      filter_upwards [hnat] with ω ⟨k, hk⟩
      simp [hk]))
  simpa only [hset] using hasSum_mul_measureReal_of_measurable_nat
    (K := fun ω ↦ ⌊Y ω⌋₊) (Nat.measurable_floor.comp hY) hf

/-- **The mean of a variable in `ℕ` is the first moment of its mass function**:
`𝔼[Y] = ∑ₙ n P(Y = n)` for an integrable `Y` with values in `ℕ` almost surely. -/
lemma hasSum_natCast_mul_measureReal {Y : Ω → ℝ} (hY : Measurable Y)
    (hnat : ∀ᵐ ω ∂μ, ∃ k : ℕ, Y ω = k) (hint : Integrable Y μ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | Y ω = n}) (∫ ω, Y ω ∂μ) := by
  have hfl : (fun ω ↦ ((⌊Y ω⌋₊ : ℕ) : ℝ)) =ᵐ[μ] Y := by
    filter_upwards [hnat] with ω ⟨k, hk⟩
    simp [hk]
  have := hasSum_mul_measureReal_of_ae_nat hY hnat (f := fun n : ℕ ↦ (n : ℝ)) (hint.congr hfl.symm)
  rwa [integral_congr_ae hfl] at this

variable {N : Ω → ℕ} {X : ℕ → Ω → ℝ}

/-- **The mean of Panjer's law is Wald's mean.** In the compound Poisson model with integrable
claims in `ℕ` of no size `0`, the aggregate loss has `𝔼[∑_{i<N} Xᵢ] = ∑ₛ s P(∑_{i<N} Xᵢ = s)`: the
mean of its mass function. Summing the compound Poisson recursion
`s g(s) = Λ ∑_{j=1}^{s} j f(j) g(s − j)` (`measureReal_compoundSum_poisson`) over `s` is a Cauchy
product, so the series is `Λ ∑ⱼ j f(j) = Λ 𝔼[X₀]`; Wald's identity
(`IsCompoundPoisson.integral_compoundSum`) says that this is `𝔼[∑_{i<N} Xᵢ]`. -/
theorem hasSum_mul_measureReal_compoundSum_poisson {Λ : NNReal} (h : IsCompoundPoisson μ Λ N X)
    (hN : Measurable N) (hXm : ∀ i, Measurable (X i)) (hnat : ∀ i, ∀ᵐ ω ∂μ, ∃ k : ℕ, X i ω = k)
    (hX0 : μ {ω | X 0 ω = 0} = 0) (hX : Integrable (X 0) μ) :
    HasSum (fun s : ℕ ↦ (s : ℝ) * μ.real {ω | compoundSum N X ω = s})
      (∫ ω, compoundSum N X ω ∂μ) := by
  have hfl (i : ℕ) : ∀ᵐ ω ∂μ, X i ω = (⌊X i ω⌋₊ : ℝ) := by
    filter_upwards [hnat i] with ω ⟨k, hk⟩
    rw [hk, Nat.floor_natCast]
  have hSnat : ∀ᵐ ω ∂μ, ∃ k : ℕ, compoundSum N X ω = k := by
    filter_upwards [ae_all_iff.2 hfl] with ω hω
    refine ⟨∑ i ∈ Finset.range (N ω), ⌊X i ω⌋₊, ?_⟩
    rw [compoundSum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  have hSm : Measurable (compoundSum N X) :=
    measurable_sum_range_prod.comp (hN.prodMk (measurable_pi_iff.2 hXm))
  have hmass : HasSum (fun s : ℕ ↦ μ.real {ω | compoundSum N X ω = s}) 1 := by
    simpa [integral_const] using hasSum_mul_measureReal_of_ae_nat hSm hSnat
      (f := fun _ ↦ (1 : ℝ)) (integrable_const _)
  rw [h.integral_compoundSum hX]
  refine hasSum_mul_of_recursion (a := fun j : ℕ ↦ (j : ℝ) * μ.real {ω | X 0 ω = j})
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    (by simp) (hasSum_natCast_mul_measureReal (hXm 0) (hnat 0) hX) hmass fun s hs ↦ ?_
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  rw [measureReal_compoundSum_poisson h hN hXm hnat hX0 hs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp <;> ring

end Mean

end MathFin
