/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Jumps.CompoundSum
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
`(a, b, 0)` class, `pₙ = (a + b/n) pₙ₋₁` for `n ≥ 1`, which holds for the Poisson, binomial and
negative binomial laws:

  `g(s) = ∑_{j=1}^{s} (a + b j / s) f(j) g(s − j)`, `g(0) = p₀`.

The convolution power `f^{*n}(s)` is the coefficient of `Xˢ` in `(∑ⱼ f(j) Xʲ)ⁿ`
(`compoundMass`). The proof is the one by generating functions. For the truncation
`G_M = ∑_{n ≤ M} pₙ Fⁿ` of the generating series `G = ∑ pₙ Fⁿ` of `g`, with `F = ∑ f(j) Xʲ`,
the `(a, b, 0)` relation gives the identity `(1 − aF) G_M' = (a + b) F' G_M` up to a multiple of
`F^M F'`, which has no coefficient below degree `M` when `f(0) = 0`
(`derivation_key`); the coefficient of `X^{s}` of its product with `X` is the recursion
(`compoundMass_recursion`).

The severities are positive, `f(0) = 0`, the form in which the recursion has no `g(s)` on its right
hand side. The `(a, b, 0)` class is the relation on the mass function `p`; `IsAB0` does not ask
that `p` sums to one, the relation holds for the Poisson law (`isAB0_poissonMeasure`, `a = 0`,
`b = λ`), and the binomial and negative binomial laws satisfy it with their own `a, b`.

## Main definitions

* `IsAB0`: the `(a, b, 0)` relation `p (n + 1) = (a + b / (n + 1)) * p n` of a mass function.
* `compoundMass`: the mass function `g(s) = ∑ₙ pₙ f^{*n}(s)` of the compound distribution.

## Main results

* `compoundMass_recursion`: `s · g(s) = ∑_{i + j = s} (a s + b i) f(i) g(j)`, for `f(0) = 0`.
* `compoundMass_panjer`: Panjer's recursion `g(s) = ∑_{j=1}^{s} (a + b j / s) f(j) g(s − j)`.
* `compoundMass_zero`: `g(0) = p₀`.
* `isAB0_poissonMeasure`: the Poisson mass function is `(0, λ, 0)`.
* `compoundMass_poisson`, `compoundMass_poisson_zero`: the compound Poisson recursion.
* `measureReal_compoundSum_eq_zero`, `measureReal_compoundSum_eq_zero_of_isCompoundPoisson`: the
  probability that the library's `compoundSum` vanishes is `g(0)`, `e^{-λ}` for a Poisson count.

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
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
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

/-! ### The aggregate loss -/

section CompoundSum

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : Ω → ℕ} {X : ℕ → Ω → ℝ}

/-- With every claim at least `1`, the aggregate loss `∑_{i<N} Xᵢ` is zero exactly when there is no
claim. -/
lemma compoundSum_eq_zero_iff {ω : Ω} (hω : ∀ i, 1 ≤ X i ω) :
    compoundSum N X ω = 0 ↔ N ω = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [compoundSum, h]⟩
  by_contra hn
  have : 0 < ∑ i ∈ range (N ω), X i ω :=
    Finset.sum_pos (fun i _ ↦ by linarith [hω i]) (Finset.nonempty_range_iff.2 hn)
  exact this.ne' h

/-- **The aggregate loss vanishes with probability `g(0)`**: for a claim count `N` and claims `Xᵢ`
that are almost surely at least `1` (the least positive integer size), the probability of no
aggregate loss is the compound mass at `0`, `g(0) = p₀` (`compoundMass_zero`), whatever the
claim-size mass function `f` with `f(0) = 0`. This is the `s = 0` case of "`g` is the law of
`∑_{i<N} Xᵢ`", the library's `compoundSum`; the case `s > 0` is not proved here. -/
theorem measureReal_compoundSum_eq_zero (hN : AEMeasurable N μ) (hX : ∀ i, ∀ᵐ ω ∂μ, 1 ≤ X i ω)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    μ.real {ω | compoundSum N X ω = 0}
      = compoundMass (fun n ↦ (μ.map N).real {n}) f 0 := by
  rw [compoundMass_zero hf0]
  show μ.real {ω | compoundSum N X ω = 0} = (μ.map N).real {0}
  rw [measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hN (measurableSet_singleton 0)]
  refine congrArg ENNReal.toReal (measure_congr (Filter.eventuallyEqSet_iff.2 ?_))
  filter_upwards [ae_all_iff.2 hX] with ω hω
  exact compoundSum_eq_zero_iff hω

/-- **No aggregate loss in the compound Poisson model**: for a `Poisson(Λ)` claim count and claims
almost surely at least `1`, `P(∑_{i<N} Xᵢ = 0) = e^{-Λ}`. -/
theorem measureReal_compoundSum_eq_zero_of_isCompoundPoisson {Λ : NNReal}
    (h : IsCompoundPoisson μ Λ N X) (hX : ∀ i, ∀ᵐ ω ∂μ, 1 ≤ X i ω) :
    μ.real {ω | compoundSum N X ω = 0} = Real.exp (-Λ) := by
  rw [measureReal_compoundSum_eq_zero h.hasLaw_N.aemeasurable hX (f := fun _ ↦ 0) rfl,
    h.hasLaw_N.map_eq]
  exact compoundMass_poisson_zero rfl Λ

end CompoundSum

end MathFin
