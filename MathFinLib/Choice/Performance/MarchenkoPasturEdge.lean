/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.Equicorrelation
public import MathFinLib.Probability.Analysis.SqrtProductIntegral
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Marchenko-Pastur law and its support edges

For an `N × T` matrix of independent entries with mean `0` and variance `σ²`, the sample
covariance `S = X Xᵀ / T` has, as `N, T → ∞` with aspect ratio `c = N/T` held fixed, an
eigenvalue distribution converging to the Marchenko-Pastur law, supported on the interval
with endpoints `λ₊, λ₋ = σ²(1 ± √c)²` (with an atom of mass `1 − 1/c` at `0` when `c > 1`)
— Marchenko & Pastur (1967); Bai & Silverstein (2010), ch. 3. López de Prado
(*Machine Learning for Asset Managers*, ch. 2, Snippet 2.1) uses exactly these endpoints,
in the reciprocal parameter `q = T/N`, as the cut `eMax = σ²(1 + 1/√q)²` separating noise
eigenvalues from signal when denoising a correlation matrix.

This file defines the two edges as functions `mpUpperEdge σ c = σ²(1 + √c)²` and
`mpLowerEdge σ c = σ²(1 − √c)²`, builds the law on them as the measure `mpMeasure σ c` (the atom
plus the density `√((λ₊ − x)(x − λ₋)) / (2πσ²cx)`), and proves that for `σ ≠ 0` and `c > 0` it is
a probability measure on `[0, ∞)` whose support is `[λ₋, λ₊]` (`c ≤ 1`) or `{0} ∪ [λ₋, λ₊]`
(`c > 1`), with mean `σ²`. It also proves the algebraic, ordering, scaling and limiting
facts about the closed forms that the denoising cut uses: the support width `4σ²√c`, the
sandwich `λ₋ ≤ σ² ≤ λ₊` (for `c ≤ 1` on the left), strict monotonicity of the upper edge
in `c`, homogeneity `λ±(kσ, c) = k²λ±(σ, c)`, the limits `λ±(σ, c) → σ²` as `c → 0⁺`
(the bulk collapses to the variance when `T ≫ N`), `λ₋(σ, c) → 0` as `c → 1` (the bulk
reaches zero at the rank boundary `N = T`), `λ₊(σ, c) → ∞`, and the de Prado
parameterization `λ₊(σ, 1/q) = σ²(1 + 1/√q)²`.

The edges meet the matrices the denoising cut is applied to through the spectrum's mean: the
eigenvalues of a unit-diagonal Hermitian matrix (a correlation matrix, e.g. an equicorrelation
matrix) sum to its dimension, so their average is `1 = σ²`, which lies in
`[mpLowerEdge 1 c, mpUpperEdge 1 c]` for every aspect ratio `c ≤ 1` and is the point both edges
collapse to as `c → 0⁺`.

The convergence of the empirical spectral distribution of a sample covariance matrix to this law
(the Marchenko-Pastur theorem) is not proved, and no random matrix or sample covariance matrix
appears. The aspect ratio `c` is `N/T`; `Real.sqrt` is total (zero on negatives), so the edges are
defined on all of `ℝ`. Outside `c > 0`, `σ ≠ 0` the formula `mpMeasure` is not claimed to be the
law: at `c = 0` it is the point mass at `0`.

## Main definitions

* `mpUpperEdge`: the upper support edge `σ²(1 + √c)²`.
* `mpLowerEdge`: the lower support edge `σ²(1 − √c)²`.
* `mpDensity`: the density of the continuous part.
* `mpMeasure`: the Marchenko-Pastur law.

## Main results

* `isProbabilityMeasure_mpMeasure`: the law has total mass `1`; the density part has mass
  `min 1 c⁻¹` (`lintegral_mpDensity`).
* `mpMeasure_Iio_zero`, `mpMeasure_singleton_zero`: no mass below `0`, and mass
  `ENNReal.ofReal (1 − c⁻¹)` at `0`.
* `support_mpMeasure_of_le_one`, `support_mpMeasure_of_one_lt`: the support.
* `isGreatest_support_mpMeasure`, `isLeast_support_mpMeasure`,
  `isLeast_support_mpMeasure_diff_zero`: the edges are the endpoints.
* `integral_id_mpMeasure`: the mean is `σ²`.
* `integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix`: at `σ = 1` the mean is the
  average eigenvalue of an equicorrelation matrix.
* `mpUpperEdge_sub_mpLowerEdge`: the support width `λ₊ − λ₋ = 4σ²√c`.
* `mpLowerEdge_le_mpUpperEdge`: `λ₋ ≤ λ₊` for every `σ`, `c`.
* `le_mpUpperEdge`: `σ² ≤ λ₊` for every `σ`, `c`.
* `mpUpperEdge_eq_variance_iff`: for `c ≥ 0`, `λ₊ = σ²` iff `σ = 0` or `c = 0`.
* `mpLowerEdge_le_variance_of_le_one`: for `c ≤ 1`, `λ₋ ≤ σ²` (with `le_mpUpperEdge`, the
  sandwich `λ₋ ≤ σ² ≤ λ₊` of the `N ≤ T` regime).
* `mpLowerEdge_eq_zero_iff`: for `0 < σ`, `λ₋ = 0` iff `c = 1`, the rank boundary.
* `mpUpperEdge_mul_mpLowerEdge`: `λ₊λ₋ = σ⁴(1 − c)²` for `c ≥ 0`.
* `mpUpperEdge_lt_of_lt`: the upper edge is strictly increasing in `c` for `0 < σ`.
* `continuous_mpUpperEdge`, `continuous_mpLowerEdge`: both edge maps are continuous
  (`Real.sqrt` is total).
* `tendsto_mpUpperEdge_zero`, `tendsto_mpLowerEdge_zero`: both edges tend to `σ²` as
  `c → 0⁺`.
* `tendsto_mpLowerEdge_one`: the lower edge tends to `0` as `c → 1`.
* `tendsto_mpUpperEdge_atTop`: the upper edge diverges for `0 < σ`.
* `mpUpperEdge_inv`, `mpLowerEdge_inv`: the de Prado form `λ±(σ, q⁻¹) = σ²(1 ± (√q)⁻¹)²`.
* `mpUpperEdge_const_mul`, `mpLowerEdge_const_mul`: `λ±(kσ, c) = k²λ±(σ, c)`.
* `sum_eigenvalues_eq_card`, `average_eigenvalue_mem_Icc_mpEdges`,
  `sum_eigenvalues_equicorrelationMatrix`: the eigenvalues of a unit-diagonal Hermitian matrix sum
  to its dimension, so their average `1` lies in `[λ₋(1, c), λ₊(1, c)]` for `c ≤ 1` (only the mean
  of the spectrum, not each eigenvalue).
* `trace_equicorrelationMatrix_eq_card`: an equicorrelation matrix
  (`Choice/Portfolio/Equicorrelation.lean`) has trace its dimension.

## References

* [Marchenko and Pastur, *Distribution of eigenvalues for some sets of random
matrices*][MarchenkoPastur1967]
* [Bai and Silverstein, *Spectral Analysis of Large Dimensional Random
Matrices*][BaiSilverstein2010], ch. 3
* [López de Prado, *Machine Learning for Asset Managers*][LopezDePrado2020], ch. 2, Snippet 2.1
* [*QRM Exercise Book*][QRMExerciseBook], Ex. 6.16 (the equal-weight diversification floor the
  benchmark snippet composes with the sandwich)

## Tags

Marchenko-Pastur, random matrix, sample covariance, eigenvalue, denoising, aspect ratio,
MSC 60B20, MSC 91G10, JEL C58, JEL G11
-/

@[expose] public section

namespace MathFinLib

open scoped Topology Real
open Filter MeasureTheory Set Real

/-- The upper support edge of the Marchenko-Pastur law: `λ₊ = σ²(1 + √c)²`, where `σ²` is the
entry variance and `c` the aspect ratio `N/T`. This is the closed form of the support
endpoint; the convergence of the empirical spectrum to the law is not proved here. -/
noncomputable def mpUpperEdge (σ c : ℝ) : ℝ := σ ^ 2 * (1 + √c) ^ 2

/-- The lower support edge of the Marchenko-Pastur law: `λ₋ = σ²(1 − √c)²`, where `σ²` is
the entry variance and `c` the aspect ratio `N/T`. -/
noncomputable def mpLowerEdge (σ c : ℝ) : ℝ := σ ^ 2 * (1 - √c) ^ 2

/-! ### The support interval -/

/-- The Marchenko-Pastur support width: `λ₊ − λ₋ = 4σ²√c`. -/
theorem mpUpperEdge_sub_mpLowerEdge (σ c : ℝ) :
    mpUpperEdge σ c - mpLowerEdge σ c = 4 * σ ^ 2 * √c := by
  have h : (1 + √c) ^ 2 - (1 - √c) ^ 2 = 4 * √c := by ring
  rw [mpUpperEdge, mpLowerEdge, ← mul_sub, h]
  ring

/-- The edges are ordered: `λ₋ ≤ λ₊`. -/
theorem mpLowerEdge_le_mpUpperEdge (σ c : ℝ) : mpLowerEdge σ c ≤ mpUpperEdge σ c :=
  sub_nonneg.mp <| by
    rw [mpUpperEdge_sub_mpLowerEdge]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg c)

/-- The upper edge dominates the variance: `σ² ≤ λ₊`. -/
theorem le_mpUpperEdge (σ c : ℝ) : σ ^ 2 ≤ mpUpperEdge σ c := by
  have hsn : 0 ≤ √c := Real.sqrt_nonneg c
  have h : (1 : ℝ) ^ 2 ≤ (1 + √c) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith
  simpa only [mpUpperEdge, mul_one, one_pow] using mul_le_mul_of_nonneg_left h (sq_nonneg σ)

/-- The upper edge equals the variance only in the degenerate cases `σ = 0` or `c = 0`
(no estimation noise). -/
theorem mpUpperEdge_eq_variance_iff (σ c : ℝ) (hc : 0 ≤ c) :
    mpUpperEdge σ c = σ ^ 2 ↔ σ = 0 ∨ c = 0 := by
  rw [mpUpperEdge]
  constructor
  · intro h
    have h2 : σ ^ 2 * ((1 + √c) ^ 2 - 1) = 0 := by
      rw [mul_sub, mul_one]
      linarith
    rcases mul_eq_zero.mp h2 with h3 | h4
    · exact Or.inl (sq_eq_zero_iff.mp h3)
    · refine Or.inr ?_
      have hexp : (1 + √c) ^ 2 - 1 = √c * (2 + √c) := by ring
      rw [hexp] at h4
      rcases mul_eq_zero.mp h4 with h5 | h6
      · exact le_antisymm (Real.sqrt_eq_zero'.mp h5) hc
      · exact absurd h6 (by have := Real.sqrt_nonneg c; linarith)
  · rintro (h | h)
    · rw [h]; simp
    · rw [h, Real.sqrt_zero]; norm_num

/-- In the `N ≤ T` regime the variance sits in the support interval: `λ₋ ≤ σ²`. Together
with `le_mpUpperEdge` this is the sandwich `λ₋ ≤ σ² ≤ λ₊`. -/
theorem mpLowerEdge_le_variance_of_le_one (σ c : ℝ) (hc : c ≤ 1) :
    mpLowerEdge σ c ≤ σ ^ 2 := by
  have hsn : 0 ≤ √c := Real.sqrt_nonneg c
  have hs : √c ≤ 1 := by simpa using Real.sqrt_le_sqrt hc
  have h : (1 - √c) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith
  simpa only [mpLowerEdge, mul_one, one_pow] using mul_le_mul_of_nonneg_left h (sq_nonneg σ)

/-- For a nonzero variance the lower edge is zero exactly at the rank boundary `N = T`. -/
theorem mpLowerEdge_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    mpLowerEdge σ c = 0 ↔ c = 1 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [mpLowerEdge, mul_eq_zero, or_iff_right hσ2, sq_eq_zero_iff, sub_eq_zero, eq_comm,
    Real.sqrt_eq_one]

/-- The product of the edges: `λ₊λ₋ = σ⁴(1 − c)²` for `c ≥ 0`. -/
theorem mpUpperEdge_mul_mpLowerEdge (σ c : ℝ) (hc : 0 ≤ c) :
    mpUpperEdge σ c * mpLowerEdge σ c = σ ^ 4 * (1 - c) ^ 2 := by
  have h5 : (1 + √c) * (1 - √c) = 1 - (√c) ^ 2 := by ring
  have key : (1 + √c) ^ 2 * (1 - √c) ^ 2 = (1 - c) ^ 2 := by
    rw [← mul_pow, h5, Real.sq_sqrt hc]
  rw [mpUpperEdge, mpLowerEdge, ← key]
  ring

/-! ### Continuity and limits -/

/-- The upper edge is continuous in the aspect ratio (`Real.sqrt` is total, so no domain
restriction is needed). -/
theorem continuous_mpUpperEdge (σ : ℝ) : Continuous (mpUpperEdge σ) := by
  unfold mpUpperEdge
  exact continuous_const.mul ((continuous_const.add Real.continuous_sqrt).pow 2)

/-- The lower edge is continuous in the aspect ratio. -/
theorem continuous_mpLowerEdge (σ : ℝ) : Continuous (mpLowerEdge σ) := by
  unfold mpLowerEdge
  exact continuous_const.mul ((continuous_const.sub Real.continuous_sqrt).pow 2)

/-- The upper edge is strictly increasing in the aspect ratio for `0 < σ`: more instruments
per observation pushes the top of the noise bulk up. -/
theorem mpUpperEdge_lt_of_lt {σ : ℝ} (hσ : 0 < σ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (h : c₁ < c₂) :
    mpUpperEdge σ c₁ < mpUpperEdge σ c₂ := by
  have hs : √c₁ < √c₂ := Real.sqrt_lt_sqrt hc₁ h
  have key : (1 + √c₂) ^ 2 - (1 + √c₁) ^ 2 = (√c₂ - √c₁) * (2 + √c₁ + √c₂) := by ring
  have hpos2 : 0 < 2 + √c₁ + √c₂ := by
    have h1 := Real.sqrt_nonneg c₁
    have h2 := Real.sqrt_nonneg c₂
    linarith
  rw [mpUpperEdge, mpUpperEdge, ← sub_pos, ← mul_sub, key]
  exact mul_pos (sq_pos_of_ne_zero hσ.ne') (mul_pos (sub_pos.2 hs) hpos2)

/-- The top of the bulk collapses to the variance as the aspect ratio tends to `0⁺`:
`λ₊ → σ²` when `T ≫ N`. -/
theorem tendsto_mpUpperEdge_zero (σ : ℝ) :
    Tendsto (mpUpperEdge σ) (𝓝[>] 0) (𝓝 (σ ^ 2)) := by
  have hval : mpUpperEdge σ 0 = σ ^ 2 := by simp [mpUpperEdge, Real.sqrt_zero]
  simpa only [hval] using
    ((continuous_mpUpperEdge σ).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- The bottom of the bulk collapses to the variance as the aspect ratio tends to `0⁺`:
`λ₋ → σ²` when `T ≫ N`. -/
theorem tendsto_mpLowerEdge_zero (σ : ℝ) :
    Tendsto (mpLowerEdge σ) (𝓝[>] 0) (𝓝 (σ ^ 2)) := by
  have hval : mpLowerEdge σ 0 = σ ^ 2 := by simp [mpLowerEdge, Real.sqrt_zero]
  simpa only [hval] using
    ((continuous_mpLowerEdge σ).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- The lower edge reaches zero at the rank boundary: `λ₋ → 0` as `c → 1`. -/
theorem tendsto_mpLowerEdge_one (σ : ℝ) : Tendsto (mpLowerEdge σ) (𝓝 1) (𝓝 0) := by
  have hval : mpLowerEdge σ 1 = 0 := by simp [mpLowerEdge, Real.sqrt_one]
  simpa only [hval] using (continuous_mpLowerEdge σ).continuousAt (x := 1) |>.tendsto

/-- The upper edge diverges for `0 < σ`: as `c → ∞` the top of the noise bulk escapes. -/
theorem tendsto_mpUpperEdge_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (mpUpperEdge σ) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
    tendsto_atTop_mono (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ 1 + x)
      (fun x ↦ by linarith) tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ 2) atTop atTop := h1.atTop_pow₀ two_ne_zero
  have h3 : Tendsto (fun x : ℝ ↦ σ ^ 2 * (1 + x) ^ 2) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity)).mpr h2
  exact h3.comp Real.tendsto_sqrt_atTop

/-! ### The de Prado parameterization and variance scaling -/

/-- The upper edge in López de Prado's reciprocal parameter `q = T/N`: with `c = q⁻¹` the
edge is `σ²(1 + (√q)⁻¹)²`, the `eMax` of Snippet 2.1 of *Machine Learning for Asset
Managers*. -/
theorem mpUpperEdge_inv (σ q : ℝ) :
    mpUpperEdge σ q⁻¹ = σ ^ 2 * (1 + (√q)⁻¹) ^ 2 := by
  rw [mpUpperEdge, Real.sqrt_inv]

/-- The lower edge in López de Prado's reciprocal parameter `q = T/N`: the `eMin` of
Snippet 2.1. -/
theorem mpLowerEdge_inv (σ q : ℝ) :
    mpLowerEdge σ q⁻¹ = σ ^ 2 * (1 - (√q)⁻¹) ^ 2 := by
  rw [mpLowerEdge, Real.sqrt_inv]

/-- The edges are quadratic in the volatility scale: `λ₊(kσ, c) = k²λ₊(σ, c)`. -/
theorem mpUpperEdge_const_mul (k σ c : ℝ) :
    mpUpperEdge (k * σ) c = k ^ 2 * mpUpperEdge σ c := by
  rw [mpUpperEdge, mpUpperEdge]
  ring

/-- The lower edge scales the same way: `λ₋(kσ, c) = k²λ₋(σ, c)`. -/
theorem mpLowerEdge_const_mul (k σ c : ℝ) :
    mpLowerEdge (k * σ) c = k ^ 2 * mpLowerEdge σ c := by
  rw [mpLowerEdge, mpLowerEdge]
  ring

/-! ### The average eigenvalue of a correlation matrix -/

/-- An equicorrelation matrix has `1` on the diagonal, so its trace is the number of assets. -/
theorem trace_equicorrelationMatrix_eq_card (n : Type*) [Fintype n] [DecidableEq n] (ρ : ℝ) :
    (equicorrelationMatrix n ρ).trace = (Fintype.card n : ℝ) := by
  simp [Matrix.trace, Matrix.diag, equicorrelationMatrix]

/-- **The spectrum of a correlation matrix averages to `1`.** The eigenvalues of a real symmetric
matrix with unit diagonal sum to its trace, the number of assets. -/
theorem sum_eigenvalues_eq_card {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 1) :
    ∑ i, hA.eigenvalues i = Fintype.card n := by
  have h := hA.trace_eq_sum_eigenvalues
  simpa [Matrix.trace, hdiag] using h.symm

/-- **The average eigenvalue of a correlation matrix lies in the Marchenko–Pastur support** for
every aspect ratio `c ≤ 1`: it is `1 = σ²`, the entry variance, which the edges sandwich
(`mpLowerEdge_le_variance_of_le_one`, `le_mpUpperEdge`). Unlike
`trace_equicorrelationMatrix_eq_card` this is a statement about the matrix's eigenvalues, though it
is still only about their mean: nothing says the individual eigenvalues of a sample correlation
matrix fall in the support. -/
theorem average_eigenvalue_mem_Icc_mpEdges {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 1) {c : ℝ} (hc : c ≤ 1) :
    (∑ i, hA.eigenvalues i) / Fintype.card n ∈ Set.Icc (mpLowerEdge 1 c) (mpUpperEdge 1 c) := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_eigenvalues_eq_card hA hdiag, div_self hcard]
  exact ⟨by simpa using mpLowerEdge_le_variance_of_le_one 1 c hc, by simpa using le_mpUpperEdge 1 c⟩

/-- The equicorrelation matrix instance: its eigenvalues average to `1`. -/
theorem sum_eigenvalues_equicorrelationMatrix (n : Type*) [Fintype n] [DecidableEq n] (ρ : ℝ) :
    ∑ i, (isHermitian_equicorrelationMatrix (n := n) (ρ := ρ)).eigenvalues i
      = Fintype.card n :=
  sum_eigenvalues_eq_card _ fun i ↦ by simp [equicorrelationMatrix]

/-! ### The law -/

/-- The density of the continuous part of the Marchenko-Pastur law,
`√((λ₊ − x)(x − λ₋)) / (2πσ²cx)`. It vanishes outside the edges with no indicator, because `√` of a
negative number is `0`. -/
noncomputable def mpDensity (σ c x : ℝ) : ℝ :=
  √((mpUpperEdge σ c - x) * (x - mpLowerEdge σ c)) / (2 * π * σ ^ 2 * c * x)

/-- **The Marchenko-Pastur law** of entry variance `σ²` and aspect ratio `c`: the density
`mpDensity` plus an atom of mass `1 − c⁻¹` at `0`. The atom is nothing when `0 < c ≤ 1`, since
`ENNReal.ofReal` of a nonpositive number is `0`. It is a probability measure for `σ ≠ 0` and
`0 < c` (`isProbabilityMeasure_mpMeasure`). -/
noncomputable def mpMeasure (σ c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - c⁻¹) • Measure.dirac 0 +
    volume.withDensity fun x ↦ ENNReal.ofReal (mpDensity σ c x)

theorem measurable_mpDensity (σ c : ℝ) : Measurable (mpDensity σ c) := by
  unfold mpDensity
  fun_prop

theorem mpLowerEdge_nonneg (σ c : ℝ) : 0 ≤ mpLowerEdge σ c :=
  mul_nonneg (sq_nonneg σ) (sq_nonneg _)

theorem mpLowerEdge_lt_mpUpperEdge {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) :
    mpLowerEdge σ c < mpUpperEdge σ c := by
  have := sqrt_pos.2 hc
  rw [← sub_pos, mpUpperEdge_sub_mpLowerEdge]
  positivity

/-- The density vanishes outside the edges. -/
theorem mpDensity_of_notMem_Icc {σ c x : ℝ} (hx : x ∉ Icc (mpLowerEdge σ c) (mpUpperEdge σ c)) :
    mpDensity σ c x = 0 := by
  have h := mpLowerEdge_le_mpUpperEdge σ c
  rw [mpDensity, sqrt_eq_zero'.2, zero_div]
  rcases not_and_or.1 hx with hx | hx <;> rw [not_le] at hx
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem mpDensity_nonneg (σ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ mpDensity σ c x := by
  by_cases hx : x ∈ Icc (mpLowerEdge σ c) (mpUpperEdge σ c)
  · have : 0 ≤ x := (mpLowerEdge_nonneg σ c).trans hx.1
    exact div_nonneg (sqrt_nonneg _) (by positivity)
  · exact (mpDensity_of_notMem_Icc hx).ge

private theorem mpDensity_eq_const_mul (σ c : ℝ) :
    mpDensity σ c = fun x ↦ (2 * π * σ ^ 2 * c)⁻¹ *
      (√((mpUpperEdge σ c - x) * (x - mpLowerEdge σ c)) / x) := by
  ext x
  rw [mpDensity]
  ring

theorem integrable_mpDensity (σ c : ℝ) : Integrable (mpDensity σ c) := by
  have h := mpLowerEdge_le_mpUpperEdge σ c
  refine (integrableOn_iff_integrable_of_support_subset
    (s := Icc (mpLowerEdge σ c) (mpUpperEdge σ c))
    (Function.support_subset_iff'.2 fun x hx ↦ mpDensity_of_notMem_Icc hx)).1 ?_
  rw [mpDensity_eq_const_mul, integrableOn_Icc_iff_integrableOn_Ioc]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1
    (intervalIntegrable_sqrt_sub_mul_sub_div (mpLowerEdge_nonneg σ c) h)).const_mul _

/-- An integral over `ℝ` of a function vanishing outside the edges is the integral between them. -/
private theorem integral_eq_intervalIntegral_mpEdges {σ c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∉ Icc (mpLowerEdge σ c) (mpUpperEdge σ c), f x = 0) :
    ∫ x, f x = ∫ x in mpLowerEdge σ c..mpUpperEdge σ c, f x := by
  rw [intervalIntegral.integral_of_le (mpLowerEdge_le_mpUpperEdge σ c),
    ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero hf]

/-- The continuous part of the law has mass `min 1 c⁻¹`: the normalisation integral. -/
theorem lintegral_mpDensity {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (mpDensity σ c x) = ENNReal.ofReal (min 1 c⁻¹) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mpDensity σ c)
    (ae_of_all _ (mpDensity_nonneg σ hc.le)),
    integral_eq_intervalIntegral_mpEdges fun x hx ↦ mpDensity_of_notMem_Icc hx,
    mpDensity_eq_const_mul, intervalIntegral.integral_const_mul,
    integral_sqrt_sub_mul_sub_div (mpLowerEdge_nonneg σ c) (mpLowerEdge_le_mpUpperEdge σ c)]
  congr 1
  have hU : √(mpUpperEdge σ c) = |σ| * (1 + √c) := by
    rw [mpUpperEdge, sqrt_mul (sq_nonneg σ), sqrt_sq_eq_abs,
      sqrt_sq (add_nonneg zero_le_one (sqrt_nonneg c))]
  have hL : √(mpLowerEdge σ c) = |σ| * |1 - √c| := by
    rw [mpLowerEdge, sqrt_mul (sq_nonneg σ), sqrt_sq_eq_abs, sqrt_sq_eq_abs]
  rw [hU, hL, ← mul_sub, mul_pow, sq_abs]
  have hs := sq_sqrt hc.le
  rcases le_total c 1 with h | h
  · have h1 : √c ≤ 1 := sqrt_le_one.2 h
    rw [abs_of_nonneg (sub_nonneg.2 h1), min_eq_left ((one_le_inv₀ hc).2 h),
      show 1 + √c - (1 - √c) = 2 * √c by ring, mul_pow, hs]
    field_simp
  · have h1 : 1 ≤ √c := one_le_sqrt.2 h
    rw [abs_of_nonpos (sub_nonpos.2 h1), min_eq_right (inv_le_one_of_one_le₀ h),
      show 1 + √c - -(1 - √c) = 2 by ring]
    field_simp

/-- **The Marchenko-Pastur law is a probability measure.** -/
theorem isProbabilityMeasure_mpMeasure {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) :
    IsProbabilityMeasure (mpMeasure σ c) := by
  constructor
  rw [mpMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_mpDensity hσ hc]
  rcases le_total c 1 with h | h
  · have := (one_le_inv₀ hc).2 h
    rw [ENNReal.ofReal_of_nonpos (by linarith), min_eq_left this, zero_add, ENNReal.ofReal_one]
  · have := inv_le_one_of_one_le₀ h
    rw [min_eq_right this, ← ENNReal.ofReal_add (by linarith) (inv_nonneg.2 hc.le),
      sub_add_cancel, ENNReal.ofReal_one]

/-- The law lives on `[0, ∞)`. -/
theorem mpMeasure_Iio_zero (σ c : ℝ) : mpMeasure σ c (Iio 0) = 0 := by
  have h : ∀ x ∈ Iio (0 : ℝ), ENNReal.ofReal (mpDensity σ c x) = 0 := fun x hx ↦ by
    rw [mpDensity_of_notMem_Icc fun h ↦ (not_lt.2 ((mpLowerEdge_nonneg σ c).trans h.1)) hx,
      ENNReal.ofReal_zero]
  simp [mpMeasure, withDensity_apply _ measurableSet_Iio,
    setLIntegral_congr_fun measurableSet_Iio h]

/-- The mass at `0` is `ENNReal.ofReal (1 − c⁻¹)`: that is `1 − 1/c` for `c ≥ 1`, and nothing for
`0 < c ≤ 1`. -/
theorem mpMeasure_singleton_zero (σ c : ℝ) :
    mpMeasure σ c {0} = ENNReal.ofReal (1 - c⁻¹) := by
  simp [mpMeasure]

/-! ### The support -/

private theorem support_withDensity_mpDensity {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (mpDensity σ c x)).support
      = Icc (mpLowerEdge σ c) (mpUpperEdge σ c) := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_Icc ?_) ?_
  · rw [mem_ae_iff, withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ by
      simp [mpDensity_of_notMem_Icc hx]
  rw [← closure_Ioo (mpLowerEdge_lt_mpUpperEdge hσ hc).ne]
  refine closure_minimal (fun x hx ↦ ?_) Measure.isClosed_support
  refine (Measure.mem_support_iff_forall x).2 fun U hU ↦ pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [withDensity_apply_eq_zero (measurable_mpDensity σ c).ennreal_ofReal] at h0
  refine (Measure.measure_pos_of_mem_nhds volume (Filter.inter_mem hU (Ioo_mem_nhds hx.1 hx.2))).ne'
    (measure_mono_null (fun y (hy : y ∈ U ∩ Ioo (mpLowerEdge σ c) (mpUpperEdge σ c)) ↦
      show ENNReal.ofReal (mpDensity σ c y) ≠ 0 ∧ y ∈ U from ⟨?_, hy.1⟩) h0)
  replace hy := hy.2
  have hy0 : 0 < y := (mpLowerEdge_nonneg σ c).trans_lt hy.1
  have hP : 0 < (mpUpperEdge σ c - y) * (y - mpLowerEdge σ c) :=
    mul_pos (sub_pos.2 hy.2) (sub_pos.2 hy.1)
  have : 0 < mpDensity σ c y := div_pos (sqrt_pos.2 hP) (by positivity)
  exact (ENNReal.ofReal_pos.2 this).ne'

/-- For `c ≤ 1`, the boundary `c = 1` included, the support of the law is `[λ₋, λ₊]`. -/
theorem support_mpMeasure_of_le_one {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) (hc1 : c ≤ 1) :
    (mpMeasure σ c).support = Icc (mpLowerEdge σ c) (mpUpperEdge σ c) := by
  have := (one_le_inv₀ hc).2 hc1
  rw [mpMeasure, ENNReal.ofReal_of_nonpos (by linarith), zero_smul, zero_add,
    support_withDensity_mpDensity hσ hc]

/-- For `c > 1` the support of the law is `{0} ∪ [λ₋, λ₊]`. -/
theorem support_mpMeasure_of_one_lt {σ c : ℝ} (hσ : σ ≠ 0) (hc : 1 < c) :
    (mpMeasure σ c).support = insert 0 (Icc (mpLowerEdge σ c) (mpUpperEdge σ c)) := by
  have hk : ENNReal.ofReal (1 - c⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (sub_pos.2 (inv_lt_one_of_one_lt₀ hc))).ne'
  have hdirac : (Measure.dirac (0 : ℝ)).support = {0} := by
    ext x
    rw [Measure.mem_support_iff_forall, mem_singleton_iff]
    refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun h U hU ↦ ?_⟩
    · simpa using h {0}ᶜ (isOpen_compl_singleton.mem_nhds hx)
    · simp [Measure.dirac_apply_of_mem (mem_of_mem_nhds (h ▸ hU))]
  have hatom : (ENNReal.ofReal (1 - c⁻¹) • Measure.dirac (0 : ℝ)).support = {0} := by
    rw [← hdirac]
    exact Subset.antisymm (Measure.smul_absolutelyContinuous.support_mono)
      (Measure.absolutelyContinuous_smul hk).support_mono
  rw [mpMeasure, Measure.support_add, hatom,
    support_withDensity_mpDensity hσ (zero_lt_one.trans hc), singleton_union]

/-- For every `c > 0` the upper edge is the largest point of the support. -/
theorem isGreatest_support_mpMeasure {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) :
    IsGreatest (mpMeasure σ c).support (mpUpperEdge σ c) := by
  have h := isGreatest_Icc (mpLowerEdge_le_mpUpperEdge σ c)
  rcases le_or_gt c 1 with hc1 | hc1
  · rwa [support_mpMeasure_of_le_one hσ hc hc1]
  rw [support_mpMeasure_of_one_lt hσ hc1]
  have h0 : 0 ≤ mpUpperEdge σ c := (sq_nonneg σ).trans (le_mpUpperEdge σ c)
  simpa only [max_eq_right h0] using h.insert 0

/-- For `c ≤ 1` the lower edge is the smallest point of the support. -/
theorem isLeast_support_mpMeasure {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) (hc1 : c ≤ 1) :
    IsLeast (mpMeasure σ c).support (mpLowerEdge σ c) := by
  rw [support_mpMeasure_of_le_one hσ hc hc1]
  exact isLeast_Icc (mpLowerEdge_le_mpUpperEdge σ c)

/-- Away from the rank boundary `c = 1`, the lower edge is the smallest nonzero point of the
support. -/
theorem isLeast_support_mpMeasure_diff_zero {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) (hc1 : c ≠ 1) :
    IsLeast ((mpMeasure σ c).support \ {0}) (mpLowerEdge σ c) := by
  have hL : 0 < mpLowerEdge σ c := (mpLowerEdge_nonneg σ c).lt_of_ne' fun h ↦
    hc1 ((mpLowerEdge_eq_zero_iff (abs_pos.2 hσ) c).1
      (by simpa only [mpLowerEdge, sq_abs] using h))
  have h0 : (0 : ℝ) ∉ Icc (mpLowerEdge σ c) (mpUpperEdge σ c) := fun h ↦ (not_le.2 hL) h.1
  have hs : (mpMeasure σ c).support \ {0} = Icc (mpLowerEdge σ c) (mpUpperEdge σ c) := by
    rcases le_or_gt c 1 with h | h
    · rw [support_mpMeasure_of_le_one hσ hc h, sdiff_singleton_eq_self h0]
    · rw [support_mpMeasure_of_one_lt hσ h, insert_sdiff_self_of_notMem h0]
  rw [hs]
  exact isLeast_Icc (mpLowerEdge_le_mpUpperEdge σ c)

/-! ### The mean -/

/-- **The mean of the Marchenko-Pastur law is the entry variance** `σ²`, for every aspect
ratio. -/
theorem integral_id_mpMeasure {σ c : ℝ} (hσ : σ ≠ 0) (hc : 0 < c) :
    ∫ x, x ∂mpMeasure σ c = σ ^ 2 := by
  have h := mpLowerEdge_le_mpUpperEdge σ c
  have hmul : ∀ x, mpDensity σ c x * x = (2 * π * σ ^ 2 * c)⁻¹ *
      √((mpUpperEdge σ c - x) * (x - mpLowerEdge σ c)) := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [sqrt_eq_zero'.2, mul_zero, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [mpLowerEdge_nonneg σ c])
        (by linarith [mpLowerEdge_nonneg σ c])
    · rw [mpDensity]
      field_simp
  have hm : Measurable fun x ↦ ENNReal.ofReal (mpDensity σ c x) :=
    (measurable_mpDensity σ c).ennreal_ofReal
  have hsm : ∀ x, (ENNReal.ofReal (mpDensity σ c x)).toReal • x = mpDensity σ c x * x :=
    fun x ↦ by rw [ENNReal.toReal_ofReal (mpDensity_nonneg σ hc.le x), smul_eq_mul]
  have hdens : Integrable id (volume.withDensity fun x ↦ ENNReal.ofReal (mpDensity σ c x)) := by
    rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [id_eq, hsm, hmul]
    refine ((Continuous.integrableOn_Icc (a := mpLowerEdge σ c) (b := mpUpperEdge σ c)
      (by fun_prop)).integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_).const_mul _
    rw [sqrt_eq_zero'.2]
    rcases not_and_or.1 hx with hx | hx <;> rw [not_le] at hx
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hatom : Integrable id (ENNReal.ofReal (1 - c⁻¹) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [mpMeasure, integral_add_measure (f := fun x : ℝ ↦ x) hatom hdens, integral_smul_measure,
    integral_dirac, smul_zero, zero_add,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [hsm]
  rw [integral_eq_intervalIntegral_mpEdges fun x hx ↦ by
    rw [mpDensity_of_notMem_Icc hx, zero_mul]]
  simp only [hmul]
  rw [intervalIntegral.integral_const_mul, integral_sqrt_sub_mul_sub h,
    mpUpperEdge_sub_mpLowerEdge, mul_pow, sq_sqrt hc.le]
  field_simp
  ring

/-- **The first moment of the law is the first spectral moment of a correlation matrix**, here an
equicorrelation matrix of any nonzero size: both are `1`, for every aspect ratio `c > 0`. Only the
means agree; the eigenvalues of this matrix are not distributed by the law. -/
theorem integral_id_mpMeasure_eq_average_eigenvalue_equicorrelationMatrix
    (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] (ρ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x, x ∂mpMeasure 1 c =
      (∑ i, (isHermitian_equicorrelationMatrix (n := n) (ρ := ρ)).eigenvalues i)
        / Fintype.card n := by
  rw [integral_id_mpMeasure one_ne_zero hc, sum_eigenvalues_equicorrelationMatrix,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_pow]

end MathFinLib
