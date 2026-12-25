/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Fourier.SignedStepTaylor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Moments.Variance

/-!
# Lindeberg's central limit theorem

For each `n` let `X n k`, `k ∈ ι n`, be finitely many independent square-integrable variables on a
probability space which may change with `n`. If the sums of the means tend to `m`, the sums of the
variances tend to `v`, and for each `ε > 0` the part of the variances which comes from the
deviations larger than `ε`,

  `∑ k, E[(X n k - E X n k)²; |X n k - E X n k| > ε]`,

tends to zero, then the row sums converge in law to the normal law with mean `m` and variance `v`.
The variables of a row need not have the same law. The case `v = 0` is allowed.

Mathlib's central limit theorem for independent variables with one law and a second moment,
`tendstoInDistribution_inv_sqrt_mul_sum_sub`, is the case of the rows `(X k - E[X k]) / √n` with
`k < n`.

The proof compares characteristic functions. The product of the characteristic functions of a row
differs from that of normal variables with the same variances by at most the sum of the
differences (`norm_finsetProd_sub_finsetProd_le`), and each difference is bounded by the second
Taylor remainder of `exp (i x)`, which is at most `|x|³ / 6` and at most `x²`
(`Complex.norm_exp_ofReal_mul_I_sub_sum_le`).

## Main results

* `norm_charFun_map_sub_le`: the characteristic function of a centred square-integrable variable up
  to second order, with an explicit error.
* `tendstoInDistribution_sum_of_lindeberg`: Lindeberg's theorem.
* `tendsto_mul_setIntegral_sq_of_abs_le`: variables bounded by constants which tend to zero satisfy
  the condition of Lindeberg, with any weights.

## References

* [R. Durrett, *Probability: Theory and Examples*][Durrett2019], Theorem 3.4.10

## Tags

central limit theorem, Lindeberg condition, triangular array, characteristic function, MSC 60F05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Nat

namespace MathFinLib

section Step

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- **The characteristic function of a centred square-integrable variable to second order.** The
error is bounded by the variance times `|t|³ δ` and `t²` times the part of the second moment which
comes from the values larger than `δ`, for each `δ ≥ 0`. -/
theorem norm_charFun_map_sub_le (hX : MemLp X 2 P) (h0 : P[X] = 0) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖charFun (P.map X) t - (1 - t ^ 2 * Var[X; P] / 2 : ℝ)‖
      ≤ |t| ^ 3 * δ * Var[X; P] + t ^ 2 * ∫ ω in {ω | δ < |X ω|}, X ω ^ 2 ∂P := by
  have hm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hsq : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hs : NullMeasurableSet {ω | δ < |X ω|} P :=
    nullMeasurableSet_lt aemeasurable_const hm.norm
  have hv : Var[X; P] = ∫ ω, X ω ^ 2 ∂P := variance_of_integral_eq_zero hm h0
  set R : Ω → ℂ := fun ω ↦ Complex.exp ((t * X ω : ℝ) * Complex.I) -
    ∑ m ∈ Finset.range 3, (((t * X ω : ℝ) : ℂ) * Complex.I) ^ m / (m ! : ℂ) with hR
  have h1 : charFun (P.map X) t - (1 - t ^ 2 * Var[X; P] / 2 : ℝ) = ∫ ω, R ω ∂P := by
    have h2 (ω : Ω) : R ω = Complex.exp ((t * X ω : ℝ) * Complex.I) -
        (((1 - t ^ 2 / 2 * X ω ^ 2 : ℝ) : ℂ) + ((t * X ω : ℝ) : ℂ) * Complex.I) := by
      simp only [hR, Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, Complex.I_sq,
        Nat.factorial]
      push_cast
      ring
    have h3 : Integrable (fun ω ↦ Complex.exp ((t * X ω : ℝ) * Complex.I)) P :=
      Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦
        (Complex.norm_exp_ofReal_mul_I _).le)
    have h4 : Integrable (fun ω ↦ 1 - t ^ 2 / 2 * X ω ^ 2) P :=
      (integrable_const _).sub (hsq.const_mul _)
    have h5 : Integrable (fun ω ↦ t * X ω) P := (hX.integrable one_le_two).const_mul t
    have h6 : Integrable (fun ω ↦ ((t * X ω : ℝ) : ℂ) * Complex.I) P := h5.ofReal.mul_const _
    have h7 : Integrable (fun ω ↦ ((1 - t ^ 2 / 2 * X ω ^ 2 : ℝ) : ℂ)) P := h4.ofReal
    have h8 : Integrable (fun ω ↦ ((1 - t ^ 2 / 2 * X ω ^ 2 : ℝ) : ℂ)
      + ((t * X ω : ℝ) : ℂ) * Complex.I) P := h7.add h6
    simp_rw [h2]
    rw [integral_sub h3 h8, integral_add h7 h6, integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, integral_const_mul, h0,
      integral_sub (integrable_const _) (hsq.const_mul _), integral_const_mul, ← hv,
      charFun_apply_real, integral_map hm (by fun_prop)]
    simp
    ring
  have h2 : ∫ ω in {ω | δ < |X ω|}, X ω ^ 2 ∂P
      = ∫ ω, {ω | δ < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P := (integral_indicator₀ hs).symm
  have h3 := (hsq.indicator₀ hs)
  rw [h1, hv, h2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hsq.const_mul _) (h3.const_mul _)]
  refine norm_integral_le_of_norm_le ((hsq.const_mul _).add (h3.const_mul _))
    (.of_forall fun ω ↦ ?_)
  rcases le_or_gt |X ω| δ with h4 | h4
  · have h5 := Complex.norm_exp_ofReal_mul_I_sub_sum_le (t * X ω) 3
    rw [Set.indicator_of_notMem (by simpa using h4), mul_zero, add_zero]
    calc ‖R ω‖ ≤ |t * X ω| ^ 3 / 3 ! := h5
      _ ≤ |t * X ω| ^ 3 := div_le_self (by positivity) (by simp [Nat.factorial])
      _ = |t| ^ 3 * |X ω| * X ω ^ 2 := by rw [abs_mul, ← sq_abs (X ω)]; ring
      _ ≤ |t| ^ 3 * δ * X ω ^ 2 := by gcongr
  · have h5 := Complex.norm_exp_ofReal_mul_I_sub_sum_le (t * X ω) 2
    rw [Set.indicator_of_mem (by simpa using h4)]
    have h6 : ‖(((t * X ω : ℝ) : ℂ) * Complex.I) ^ 2 / (2 ! : ℂ)‖ = (t * X ω) ^ 2 / 2 := by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, mul_one,
        Real.norm_eq_abs, sq_abs]
      simp [Nat.factorial]
    calc ‖R ω‖ ≤ |t * X ω| ^ 2 / 2 ! + (t * X ω) ^ 2 / 2 := by
          rw [hR, ← h6]
          simp only [Finset.sum_range_succ _ 2, ← sub_sub]
          exact (norm_sub_le _ _).trans (add_le_add h5 le_rfl)
      _ = t ^ 2 * X ω ^ 2 := by rw [sq_abs]; simp [Nat.factorial]; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Step

/-- **Lindeberg's central limit theorem.** For each `n` let `X n k`, with `k` in a finite type, be
independent square-integrable variables. Suppose that the sums of the means tend to `m`, the sums of
the variances tend to `v`, and for each `ε > 0` the sums of
`E[(X n k - E X n k)²; |X n k - E X n k| > ε]` tend to zero. Then the row sums converge in
distribution to a normal variable with mean `m` and variance `v`. The probability space may change
with `n`. -/
theorem tendstoInDistribution_sum_of_lindeberg {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {X : ∀ n, ι n → Ω n → ℝ} {Z : Ω' → ℝ} {m : ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal m v) P') (hindep : ∀ n, iIndepFun (X n) (P n))
    (h2 : ∀ n k, MemLp (X n k) 2 (P n))
    (hmean : Tendsto (fun n ↦ ∑ k, (P n)[X n k]) atTop (𝓝 m))
    (hvar : Tendsto (fun n ↦ ∑ k, Var[X n k; P n]) atTop (𝓝 v))
    (hlind : ∀ ε > 0, Tendsto (fun n ↦ ∑ k, ∫ ω in {ω | ε < |X n k ω - (P n)[X n k]|},
      (X n k ω - (P n)[X n k]) ^ 2 ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ ∑ k, X n k ω) atTop Z P P' := by
  have hm n k : AEMeasurable (X n k) (P n) := (h2 n k).aestronglyMeasurable.aemeasurable
  -- the centred variables
  set Y : ∀ n, ι n → Ω n → ℝ := fun n k ω ↦ X n k ω - (P n)[X n k] with hY
  have hYm n k : AEMeasurable (Y n k) (P n) := (hm n k).sub_const _
  have hY2 n k : MemLp (Y n k) 2 (P n) := (h2 n k).sub (memLp_const _)
  have hY0 n k : (P n)[Y n k] = 0 := by
    simp [hY, integral_sub ((h2 n k).integrable one_le_two) (integrable_const _)]
  have hYv n k : Var[Y n k; P n] = Var[X n k; P n] :=
    variance_sub_const (h2 n k).aestronglyMeasurable _
  have hYi n : iIndepFun (Y n) (P n) :=
    (hindep n).comp (fun k (x : ℝ) ↦ x - ∫ ω, X n k ω ∂P n) fun k ↦ by fun_prop
  set V : ℕ → ℝ := fun n ↦ ∑ k, Var[X n k; P n] with hV
  set L : ℝ → ℕ → ℝ := fun δ n ↦ ∑ k, ∫ ω in {ω | δ < |Y n k ω|}, Y n k ω ^ 2 ∂P n with hL
  have hV0 n : 0 ≤ V n := Finset.sum_nonneg fun k _ ↦ variance_nonneg _ _
  have hl0 δ n k : 0 ≤ ∫ ω in {ω | δ < |Y n k ω|}, Y n k ω ^ 2 ∂P n :=
    integral_nonneg fun ω ↦ sq_nonneg _
  -- the variance of one variable is small
  have hvar1 {δ : ℝ} n k : Var[X n k; P n] ≤ δ ^ 2 + L δ n := by
    have h3 : NullMeasurableSet {ω | δ < |Y n k ω|} (P n) :=
      nullMeasurableSet_lt aemeasurable_const (hYm n k).norm
    have h4 := (hY2 n k).integrable_sq
    have h5 : ∫ ω in {ω | δ < |Y n k ω|}, Y n k ω ^ 2 ∂P n ≤ L δ n :=
      Finset.single_le_sum (f := fun k ↦ ∫ ω in {ω | δ < |Y n k ω|}, Y n k ω ^ 2 ∂P n)
        (fun k _ ↦ hl0 δ n k) (Finset.mem_univ k)
    rw [← hYv, variance_of_integral_eq_zero (hYm n k) (hY0 n k)]
    refine le_trans ?_ (add_le_add le_rfl h5)
    rw [← integral_indicator₀ h3]
    calc ∫ ω, Y n k ω ^ 2 ∂P n
        ≤ ∫ ω, (δ ^ 2 + {ω | δ < |Y n k ω|}.indicator (fun ω ↦ Y n k ω ^ 2) ω) ∂P n := by
          refine integral_mono h4 ((integrable_const _).add (h4.indicator₀ h3)) fun ω ↦ ?_
          rcases le_or_gt |Y n k ω| δ with h6 | h6
          · simpa [Set.indicator, not_lt.2 h6] using sq_le_sq' (neg_le_of_abs_le h6)
              (le_of_abs_le h6)
          · simpa [Set.indicator, h6] using sq_nonneg δ
      _ = _ := by rw [integral_add (integrable_const _) (h4.indicator₀ h3)]; simp
  -- comparison with the normal characteristic function
  have hcomp (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) n :
      ‖charFun ((P n).map fun ω ↦ ∑ k, Y n k ω) t - Complex.exp (-(V n * t ^ 2 / 2 : ℝ))‖
        ≤ |t| ^ 3 * δ * V n + t ^ 2 * L δ n + t ^ 4 / 8 * (δ ^ 2 + L δ n) * V n := by
    have h3 : Complex.exp (-(V n * t ^ 2 / 2 : ℝ))
        = ∏ k, Complex.exp (-(t ^ 2 * Var[X n k; P n] / 2 : ℝ)) := by
      rw [← Complex.exp_sum]
      congr 1
      simp only [hV]
      push_cast
      rw [Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
      simp_rw [mul_comm]
    have h4 k : ‖Complex.exp (-(t ^ 2 * Var[X n k; P n] / 2 : ℝ))‖ ≤ 1 := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      have := variance_nonneg (X n k) (P n)
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h5 k : ‖charFun ((P n).map (Y n k)) t - Complex.exp (-(t ^ 2 * Var[X n k; P n] / 2 : ℝ))‖
        ≤ |t| ^ 3 * δ * Var[X n k; P n]
          + t ^ 2 * ∫ ω in {ω | δ < |Y n k ω|}, Y n k ω ^ 2 ∂P n
          + t ^ 4 / 8 * (δ ^ 2 + L δ n) * Var[X n k; P n] := by
      have h6 := norm_charFun_map_sub_le (hY2 n k) (hY0 n k) t hδ
      rw [hYv] at h6
      have h7 : 0 ≤ Var[X n k; P n] := variance_nonneg _ _
      have h8 := Real.exp_neg_sub_one_sub_le_sq_div_two
        (d := t ^ 2 * Var[X n k; P n] / 2) (by positivity)
      have h9 : ‖((1 - t ^ 2 * Var[X n k; P n] / 2 : ℝ) : ℂ)
          - Complex.exp (-(t ^ 2 * Var[X n k; P n] / 2 : ℝ))‖
          ≤ t ^ 4 / 8 * (δ ^ 2 + L δ n) * Var[X n k; P n] := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h8.1]
        calc _ ≤ (t ^ 2 * Var[X n k; P n] / 2) ^ 2 / 2 := h8.2
          _ = t ^ 4 / 8 * Var[X n k; P n] * Var[X n k; P n] := by ring
          _ ≤ _ := by gcongr; exact hvar1 n k
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add h6 h9
    rw [(hYi n).charFun_map_fun_sum_eq_prod (hYm n), Finset.prod_apply, h3]
    refine (norm_finsetProd_sub_finsetProd_le _ (fun k _ ↦ ?_) fun k _ ↦ h4 k).trans
      ((Finset.sum_le_sum fun k _ ↦ h5 k).trans_eq ?_)
    · exact norm_charFun_le_one t
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hV, hL]
  -- the limit for the centred sums
  have hlim (t : ℝ) : Tendsto (fun n ↦ charFun ((P n).map fun ω ↦ ∑ k, Y n k ω) t) atTop
      (𝓝 (Complex.exp (-(v * t ^ 2 / 2 : ℝ)))) := by
    have h3 : Tendsto (fun n ↦ Complex.exp (-(V n * t ^ 2 / 2 : ℝ))) atTop
        (𝓝 (Complex.exp (-(v * t ^ 2 / 2 : ℝ)))) := by
      have : Continuous fun x : ℝ ↦ Complex.exp (-(x * t ^ 2 / 2 : ℝ)) := by fun_prop
      exact (this.tendsto _).comp hvar
    suffices h4 : Tendsto (fun n ↦ charFun ((P n).map fun ω ↦ ∑ k, Y n k ω) t
        - Complex.exp (-(V n * t ^ 2 / 2 : ℝ))) atTop (𝓝 0) by simpa using h4.add h3
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set A : ℝ := |t| ^ 3 * (v + 1) + t ^ 4 / 8 * (v + 1) with hA
    have hA0 : 0 ≤ A := by positivity
    set δ : ℝ := min 1 (ε / (2 * (A + 1))) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδA : δ * A < ε / 2 := by
      have h4 : δ * (2 * (A + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    have h4 : Tendsto (fun n ↦ (t ^ 2 + t ^ 4 / 8 * (v + 1)) * L δ n) atTop (𝓝 0) := by
      simpa using (hlind δ hδ0).const_mul (t ^ 2 + t ^ 4 / 8 * (v + 1))
    filter_upwards [h4.eventually_lt_const (half_pos hε),
      hvar.eventually_lt_const (lt_add_one (v : ℝ))] with n h5 h6
    have hL0 : 0 ≤ L δ n := Finset.sum_nonneg fun k _ ↦ hl0 δ n k
    rw [dist_zero_right]
    calc _ ≤ _ := hcomp t hδ0.le n
      _ ≤ |t| ^ 3 * δ * (v + 1) + t ^ 2 * L δ n + t ^ 4 / 8 * (δ * 1 + L δ n) * (v + 1) := by
        have h7 : δ ^ 2 ≤ δ * 1 := by rw [sq]; gcongr
        have h8 : V n ≤ v + 1 := h6.le
        gcongr
        exact hV0 n
      _ = δ * A + (t ^ 2 + t ^ 4 / 8 * (v + 1)) * L δ n := by rw [hA]; ring
      _ < ε := by linarith
  refine .of_tendsto_charFun (fun n ↦ by fun_prop) hZ.aemeasurable fun t ↦ ?_
  have h3 n : charFun ((P n).map fun ω ↦ ∑ k, X n k ω) t
      = charFun ((P n).map fun ω ↦ ∑ k, Y n k ω) t
        * Complex.exp (t * (∑ k, (P n)[X n k] : ℝ) * Complex.I) := by
    have h4 : (fun ω ↦ ∑ k, X n k ω)
        = (fun x ↦ x + ∑ k, (P n)[X n k]) ∘ fun ω ↦ ∑ k, Y n k ω := by
      funext ω
      simp [hY]
    rw [h4, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop),
      charFun_map_add_const]
    simp
  have h4 : Continuous fun x : ℝ ↦ Complex.exp (t * (x : ℝ) * Complex.I) := by fun_prop
  rw [hZ.map_eq, charFun_gaussianReal]
  simp_rw [h3]
  have h5 := (hlim t).mul ((h4.tendsto m).comp hmean)
  rw [← Complex.exp_add, neg_add_eq_sub] at h5
  simpa using h5

/-- **Small steps satisfy the condition of Lindeberg.** If `|X n| ≤ c n` with constants `c n` which
tend to zero, then for each `ε > 0` the part of the variance of `X n` which comes from the
deviations larger than `ε` is zero for large `n`. So it tends to zero with any weights `a n`. -/
theorem tendsto_mul_setIntegral_sq_of_abs_le {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℕ → ℝ}
    (hX : ∀ n ω, |X n ω| ≤ c n) (hc : Tendsto c atTop (𝓝 0)) (a : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ a n * ∫ ω in {ω | ε < |X n ω - (P n)[X n]|}, (X n ω - (P n)[X n]) ^ 2 ∂P n)
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have h1 : Tendsto (fun n ↦ 2 * c n) atTop (𝓝 0) := by simpa using hc.const_mul 2
  filter_upwards [h1.eventually_lt_const hε] with n hn
  have h2 : |(P n)[X n]| ≤ c n := by
    have h3 := norm_integral_le_of_norm_le_const (μ := P n) (f := X n) (.of_forall (hX n))
    rwa [probReal_univ, mul_one] at h3
  have h3 : {ω | ε < |X n ω - (P n)[X n]|} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq] at hω
    linarith [abs_sub (X n ω) (P n)[X n], hX n ω]
  rw [h3, setIntegral_empty, mul_zero]

end MathFinLib
