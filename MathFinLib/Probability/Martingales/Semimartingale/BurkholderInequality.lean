/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Discrete.MartingaleTransform
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralOperator
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegrator

/-!
# Burkholder's weak-type inequality for stochastic integrals

Let `M` be a martingale and `H` predictable with `|H| ≤ c`. Then for every `r`

`r P(sup_{t ≤ T} |∫₀ᵗ H dM| ≥ r) ≤ 2 c E|M_T - M_0|`.

The martingale is only integrable and its paths may jump. The integral is taken as given, as an
integral operator of `M` for the filtration. The right side depends on `H` only through its bound. In discrete time this is Theorem 2.3 of Burkholder's *Sharp
inequalities* with `p = 1`, for real martingales. The paper states that the constant `2` is the best
one, which is not proved here. It has `E|f_N|` on the right side, because the first value of `f`
counts as a difference there.

**Discrete time.** For a martingale `f` and a predictable `|v| ≤ 1` the proof uses Burkholder's
function `U(x, y) = y² - x²` for `|x| + |y| ≤ 1` and `U(x, y) = 1 - 2 |x|` otherwise. It lies below
the plane given by its slopes along each step `(h, k)` with `|k| ≤ |h|`, so the mean of `U` at
`f_n - f_0` and the transform does not grow. The integrand is switched off once the transform has
reached the level `r`, so the maximum is replaced by the last value.

**Continuous time.** On a grid that contains the times at which it can change, a simple integrand
gives a discrete transform. The grid may contain any finite set of further times, which gives the
supremum. A bounded predictable `H` is a limit of simple integrands with the same bound, and the
integrals converge uniformly on `[0, T]` in probability.

## Main results

* `mul_measure_le_martingaleTransform_le`: the inequality in discrete time.
* `mul_measure_supUpTo_simpleInt_le`: the inequality for simple integrands.
* `IsIntegralOperator.mul_measure_supUpTo_le`: the inequality for bounded predictable integrands.

## References

* [D. L. Burkholder, *Martingale transforms*][Burkholder1966]
* [D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*][Burkholder1988],
  Theorem 2.3

## Tags

martingale transform, stochastic integral, weak-type inequality, maximal inequality, Burkholder's
function, càdlàg martingale, jumps, MSC 60G42, MSC 60G44, MSC 60H05, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Burkholder's function -/

/-- Burkholder's function: `y² - x²` on the square `|x| + |y| ≤ 1`, and `1 - 2 |x|` outside. -/
private noncomputable def burkholderFun (x y : ℝ) : ℝ :=
  if |x| + |y| ≤ 1 then y ^ 2 - x ^ 2 else 1 - 2 * |x|

/-- A slope of Burkholder's function in the first variable. -/
private noncomputable def slopeFst (x y : ℝ) : ℝ :=
  if |x| + |y| ≤ 1 then -2 * x else if 0 ≤ x then -2 else 2

/-- A slope of Burkholder's function in the second variable. -/
private noncomputable def slopeSnd (x y : ℝ) : ℝ := if |x| + |y| ≤ 1 then 2 * y else 0

private theorem abs_slopeFst_le (x y : ℝ) : |slopeFst x y| ≤ 2 := by
  unfold slopeFst
  split_ifs with h h'
  · rw [abs_mul, abs_neg, abs_two]
    linarith [abs_nonneg y]
  · simp
  · simp

private theorem abs_slopeSnd_le (x y : ℝ) : |slopeSnd x y| ≤ 2 := by
  unfold slopeSnd
  split_ifs with h
  · rw [abs_mul, abs_two]
    linarith [abs_nonneg x]
  · simp

/-- Outside the square Burkholder's function is the larger formula. -/
private theorem burkholderFun_le (x y : ℝ) : burkholderFun x y ≤ 1 - 2 * |x| := by
  unfold burkholderFun
  split_ifs with h
  · have h1 : |y| ^ 2 ≤ (1 - |x|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg y) (by linarith) 2
    rw [sq_abs] at h1
    nlinarith [sq_abs x]
  · exact le_rfl

private theorem neg_two_mul_abs_le (x y : ℝ) : -2 * |x| ≤ burkholderFun x y := by
  unfold burkholderFun
  split_ifs with h
  · nlinarith [sq_abs x, abs_nonneg x, abs_nonneg y, sq_nonneg y]
  · linarith

private theorem one_sub_two_mul_abs_le {x y : ℝ} (hy : 1 ≤ |y|) :
    1 - 2 * |x| ≤ burkholderFun x y := by
  unfold burkholderFun
  split_ifs with h
  · have hx : |x| = 0 := le_antisymm (by linarith) (abs_nonneg x)
    have h1 : (1 : ℝ) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ zero_le_one hy 2
    rw [sq_abs] at h1
    rw [hx, abs_eq_zero.1 hx]
    linarith
  · exact le_rfl

private theorem abs_burkholderFun_le (x y : ℝ) : |burkholderFun x y| ≤ 1 + 2 * |x| :=
  abs_le.2 ⟨by linarith [neg_two_mul_abs_le x y], by
    linarith [burkholderFun_le x y, abs_nonneg x]⟩

/-- **The step inequality**: along a step `(h, k)` with `|k| ≤ |h|` Burkholder's function lies below
the plane given by its two slopes. -/
private theorem burkholderFun_add_le (x y : ℝ) {h k : ℝ} (hk : |k| ≤ |h|) :
    burkholderFun (x + h) (y + k) ≤ burkholderFun x y + slopeFst x y * h + slopeSnd x y * k := by
  by_cases hin : |x| + |y| ≤ 1
  · have hkh : k ^ 2 ≤ h ^ 2 := sq_le_sq.2 hk
    simp only [slopeFst, slopeSnd, burkholderFun, ite_eq_left hin]
    split_ifs with hin'
    · nlinarith
    · -- the new point is outside the square
      set X := x + h with hX
      set Y := y + k with hY
      have key : (1 - |X|) ^ 2 ≤ Y ^ 2 + h ^ 2 - k ^ 2 := by
        rcases le_or_gt |X| 1 with h1 | h1
        · have : (1 - |X|) ^ 2 ≤ |Y| ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          rw [sq_abs] at this
          linarith
        · have hh : |X| - |x| ≤ |h| := by
            have := abs_add_le x h
            linarith
          have h2 : (|X| - 1) ^ 2 ≤ (|h| - |y|) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          have h3 : -(|y| * |h|) ≤ y * k := by
            have h4 : |y * k| ≤ |y| * |h| := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left hk (abs_nonneg y)
            linarith [neg_abs_le (y * k)]
          have h5 : Y ^ 2 + h ^ 2 - k ^ 2 = y ^ 2 + 2 * (y * k) + h ^ 2 := by rw [hY]; ring
          have h6 : (|h| - |y|) ^ 2 = h ^ 2 - 2 * (|y| * |h|) + y ^ 2 := by
            rw [sub_sq, sq_abs, sq_abs]; ring
          have h7 : (1 - |X|) ^ 2 = (|X| - 1) ^ 2 := by ring
          rw [h7, h5]
          linarith
      have h8 : (1 - |X|) ^ 2 = 1 - 2 * |X| + X ^ 2 := by rw [sub_sq, sq_abs]; ring
      have h9 : y ^ 2 - x ^ 2 + -2 * x * h + 2 * y * k = Y ^ 2 - X ^ 2 + h ^ 2 - k ^ 2 := by
        rw [hX, hY]; ring
      rw [h9]
      linarith
  · refine (burkholderFun_le _ _).trans ?_
    simp only [slopeFst, slopeSnd, burkholderFun, ite_eq_right hin]
    split_ifs with hx
    · rw [abs_of_nonneg hx]
      linarith [le_abs_self (x + h)]
    · rw [abs_of_neg (not_le.1 hx)]
      linarith [neg_le_abs (x + h)]

private theorem measurable_burkholderFun : Measurable fun z : ℝ × ℝ ↦ burkholderFun z.1 z.2 :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

private theorem measurable_slopeFst : Measurable fun z : ℝ × ℝ ↦ slopeFst z.1 z.2 :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
      measurable_const)

private theorem measurable_slopeSnd : Measurable fun z : ℝ × ℝ ↦ slopeSnd z.1 z.2 :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

/-! ### Discrete time -/

section Discrete

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℕ mΩ}
  {f v : ℕ → Ω → ℝ} [IsFiniteMeasure P]

/-- The mean of Burkholder's function does not grow along a martingale from `0` and its transform
by a predictable `|w| ≤ 1`. -/
private theorem integral_burkholderFun_le (hf : Martingale f 𝓖 P) (hf0 : f 0 = 0) {w : ℕ → Ω → ℝ}
    (hw : ∀ n, StronglyMeasurable[𝓖 n] (w (n + 1))) (hw1 : ∀ n ω, |w n ω| ≤ 1) (N : ℕ) :
    ∫ ω, burkholderFun (f N ω)
      (∑ k ∈ Finset.range N, w (k + 1) ω * (f (k + 1) ω - f k ω)) ∂P ≤ 0 := by
  set g : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, w (k + 1) ω * (f (k + 1) ω - f k ω) with hg
  have hpair (n : ℕ) : Measurable[𝓖 n] fun ω ↦ (f n ω, g n ω) :=
    (hf.stronglyAdapted n).measurable.prodMk
      (stronglyAdapted_transform hf.stronglyAdapted hw n).measurable
  have hUi (n : ℕ) : Integrable (fun ω ↦ burkholderFun (f n ω) (g n ω)) P := by
    refine ((integrable_const (1 : ℝ)).add ((hf.integrable n).abs.const_mul 2)).mono'
      ((measurable_burkholderFun.comp (hpair n)).mono (𝓖.le n) le_rfl).aestronglyMeasurable
      (.of_forall fun ω ↦ abs_burkholderFun_le _ _)
  induction N with
  | zero => simp [hf0, burkholderFun]
  | succ n ih =>
    set φ : Ω → ℝ := fun ω ↦ slopeFst (f n ω) (g n ω) + slopeSnd (f n ω) (g n ω) * w (n + 1) ω
    have hφm : StronglyMeasurable[𝓖 n] φ :=
      (measurable_slopeFst.comp (hpair n)).stronglyMeasurable.add
        ((measurable_slopeSnd.comp (hpair n)).stronglyMeasurable.mul (hw n))
    have hφb (ω : Ω) : |φ ω| ≤ 4 := by
      have h1 := abs_slopeFst_le (f n ω) (g n ω)
      have h2 := mul_le_mul (abs_slopeSnd_le (f n ω) (g n ω)) (hw1 (n + 1) ω) (abs_nonneg _)
        zero_le_two
      rw [← abs_mul] at h2
      exact (abs_add_le _ _).trans (by linarith)
    have hφ0 := LevyQuadraticSums.integral_mul_increment_eq_zero hf n.le_succ hφm hφb
    have hφi : Integrable (fun ω ↦ φ ω * (f (n + 1) ω - f n ω)) P :=
      ((hf.integrable (n + 1)).sub (hf.integrable n)).bdd_mul
        (hφm.mono (𝓖.le n)).aestronglyMeasurable (.of_forall hφb)
    calc ∫ ω, burkholderFun (f (n + 1) ω) (g (n + 1) ω) ∂P
        ≤ ∫ ω, (burkholderFun (f n ω) (g n ω) + φ ω * (f (n + 1) ω - f n ω)) ∂P := by
          refine integral_mono (hUi (n + 1)) ((hUi n).add hφi) fun ω ↦ ?_
          have h := burkholderFun_add_le (f n ω) (g n ω) (h := f (n + 1) ω - f n ω)
            (k := w (n + 1) ω * (f (n + 1) ω - f n ω)) (by
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (hw1 _ _))
          have e : g (n + 1) ω = g n ω + w (n + 1) ω * (f (n + 1) ω - f n ω) :=
            Finset.sum_range_succ _ _
          rw [add_sub_cancel, ← e] at h
          refine h.trans_eq ?_
          simp only [φ]
          ring
      _ ≤ 0 := by
          rw [integral_add (hUi n) hφi, hφ0, add_zero]
          exact ih

/-- **Burkholder's weak-type inequality** in discrete time: for a martingale `f` and a predictable
`|v| ≤ 1`, `r P(max_{n ≤ N} |∑_{k < n} v_{k+1} (f_{k+1} - f_k)| ≥ r) ≤ 2 E|f_N - f_0|`. -/
theorem mul_measure_le_martingaleTransform_le (hf : Martingale f 𝓖 P)
    (hv : ∀ n, StronglyMeasurable[𝓖 n] (v (n + 1))) (hv1 : ∀ n ω, |v n ω| ≤ 1) (N : ℕ)
    {r : ℝ≥0∞} : r * P {ω | ∃ n ≤ N, r ≤ ‖martingaleTransform v f n ω‖ₑ}
      ≤ 2 * ∫⁻ ω, ‖f N ω - f 0 ω‖ₑ ∂P := by
  simp only [martingaleTransform_real]
  -- the inequality at the level `1`, for a martingale from `0`
  have key {f : ℕ → Ω → ℝ} (hf : Martingale f 𝓖 P) (hf0 : f 0 = 0) :
      P {ω | ∃ n ≤ N, 1 ≤ |∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω)|}
        ≤ 2 * ∫⁻ ω, ‖f N ω‖ₑ ∂P := by
    obtain ⟨w, hwm, hwv, hw⟩ := exists_stopped_transform hf.stronglyAdapted hv 1 N
    set g : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N, w (k + 1) ω * (f (k + 1) ω - f k ω) with hg
    have hgm : StronglyMeasurable g :=
      (stronglyAdapted_transform hf.stronglyAdapted hwm N).mono (𝓖.le N)
    set A : Set Ω := {ω | 1 ≤ |g ω|} with hA
    have hAm : MeasurableSet A := measurableSet_le measurable_const hgm.norm.measurable
    have hfi : Integrable (fun ω ↦ 2 * |f N ω|) P := (hf.integrable N).abs.const_mul 2
    have hgi := integral_burkholderFun_le hf hf0 hwm (fun n ω ↦ (hwv n ω).trans (hv1 n ω)) N
    have hUi : Integrable (fun ω ↦ burkholderFun (f N ω) (g ω)) P :=
      ((integrable_const (1 : ℝ)).add hfi).mono'
        (measurable_burkholderFun.comp
          (((hf.stronglyAdapted N).mono (𝓖.le N)).measurable.prodMk
            hgm.measurable)).aestronglyMeasurable
        (.of_forall fun ω ↦ abs_burkholderFun_le _ _)
    have hreal : P.real A ≤ ∫ ω, 2 * |f N ω| ∂P := by
      have h1 : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω - 2 * |f N ω|) ∂P ≤ 0 := by
        refine (integral_mono (((integrable_const 1).indicator hAm).sub hfi) hUi
          fun ω ↦ ?_).trans hgi
        by_cases h : ω ∈ A
        · rw [Pi.sub_apply, indicator_of_mem h]
          exact one_sub_two_mul_abs_le h
        · rw [Pi.sub_apply, indicator_of_notMem h]
          linarith [neg_two_mul_abs_le (f N ω) (g ω)]
      rw [integral_sub ((integrable_const 1).indicator hAm) hfi, integral_indicator_const _ hAm,
        smul_eq_mul, mul_one] at h1
      linarith
    calc P {ω | ∃ n ≤ N, 1 ≤ |∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω)|}
        ≤ P A := measure_mono hw
      _ = ENNReal.ofReal (P.real A) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (∫ ω, 2 * |f N ω| ∂P) := ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ∫⁻ ω, ‖f N ω‖ₑ ∂P := by
          rw [integral_const_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          congr 1
          exact ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable N)
  rcases eq_or_ne r ∞ with rfl | hr
  · simp
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  lift r to ℝ≥0 using hr
  have hr0' : r ≠ 0 := by simpa using hr0
  have hpos : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr0')
  -- divide the martingale by `r` and let it start from `0`
  set h : ℕ → Ω → ℝ := fun n ω ↦ (r : ℝ)⁻¹ * (f n ω - f 0 ω) with hh
  have hhm : Martingale h 𝓖 P := by
    have h1 : Martingale (fun (_ : ℕ) ω ↦ f 0 ω) 𝓖 P :=
      martingale_const_fun 𝓖 P (hf.stronglyAdapted 0) (hf.integrable 0)
    exact (hf.sub h1).smul (r : ℝ)⁻¹
  have h1 := key hhm (by ext ω; simp [hh])
  have hsum (n : ℕ) (ω : Ω) : ∑ k ∈ Finset.range n, v (k + 1) ω * (h (k + 1) ω - h k ω)
      = (r : ℝ)⁻¹ * ∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [hh]; ring
  have hset : {ω | ∃ n ≤ N, (r : ℝ≥0∞) ≤
        ‖∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω)‖ₑ}
      = {ω | ∃ n ≤ N, 1 ≤ |∑ k ∈ Finset.range n, v (k + 1) ω * (h (k + 1) ω - h k ω)|} := by
    ext ω
    simp only [mem_ofPred_eq, hsum, abs_mul, abs_inv, NNReal.abs_eq]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    rw [inv_mul_eq_div, one_le_div hpos, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nnNorm, Real.norm_eq_abs]
  have hlint : ∫⁻ ω, ‖h N ω‖ₑ ∂P = (r : ℝ≥0∞)⁻¹ * ∫⁻ ω, ‖f N ω - f 0 ω‖ₑ ∂P := by
    rw [← lintegral_const_mul' _ _ (by simpa using hr0')]
    refine lintegral_congr fun ω ↦ ?_
    simp only [hh]
    rw [eNorm_mul, eNorm_inv hpos.ne', Real.eNorm_eq_ofReal hpos.le, ENNReal.ofReal_coe_nnreal]
  rw [hset]
  calc (r : ℝ≥0∞) * P _ ≤ r * (2 * ∫⁻ ω, ‖h N ω‖ₑ ∂P) := by gcongr
    _ = 2 * ∫⁻ ω, ‖f N ω - f 0 ω‖ₑ ∂P := by
        rw [hlint, mul_left_comm, ← mul_assoc (r : ℝ≥0∞), ENNReal.mul_inv_cancel hr0
          ENNReal.coe_ne_top, one_mul]

end Discrete

/-! ### Simple integrands -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-- **Burkholder's inequality for simple integrands** against a right-continuous martingale: if
`|V| ≤ c`, then `r P(sup_{t ≤ T} |∫₀ᵗ V dM| ≥ r) ≤ 2 c E|M_T - M_0|`. -/
theorem mul_measure_supUpTo_simpleInt_le [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (M · ω)) (V : SimpleProcess ℝ 𝓕) {c : ℝ≥0}
    (hV : ∀ t ω, |V t ω| ≤ c) (T : ℝ≥0) {r : ℝ≥0∞} :
    r * P {ω | r ≤ supUpTo T (simpleInt V M) ω} ≤ 2 * c * ∫⁻ ω, ‖M T ω - M 0 ω‖ₑ ∂P := by
  classical
  set Y := simpleInt V M with hY
  set C : ℝ≥0∞ := 2 * c * ∫⁻ ω, ‖M T ω - M 0 ω‖ₑ ∂P with hC
  -- the inequality on a finite set of times
  have hfin (D : Finset ℝ≥0) (r : ℝ≥0∞) : r * P {ω | ∃ s ∈ D, s ≤ T ∧ r ≤ ‖Y s ω‖ₑ} ≤ C := by
    obtain ⟨t, N, h⟩ := exists_isGrid (endpoints V ∪ D) T
    have hE : endpoints V ⊆ endpoints V ∪ D := Finset.subset_union_left
    have hf : Martingale (fun n ↦ (c : ℝ) • M (t n)) (𝓕.indexComap h.mono) P :=
      (hM.indexComap h.mono).smul (c : ℝ)
    have hv1 (n : ℕ) (ω : Ω) : |V (t n) ω / c| ≤ 1 := by
      rw [abs_div, NNReal.abs_eq]
      exact div_le_one_of_le₀ (hV _ _) c.2
    have key := mul_measure_le_martingaleTransform_le hf (v := fun n ω ↦ V (t n) ω / c)
      (fun n ↦ ((h.stronglyMeasurable hE n).measurable.div_const (c : ℝ)).stronglyMeasurable)
      hv1 N (r := r)
    have hsum (n : ℕ) (ω : Ω) : ∑ k ∈ Finset.range n, V (t (k + 1)) ω / c
        * (((c : ℝ) • M (t (k + 1))) ω - ((c : ℝ) • M (t k)) ω) = Y (t n) ω := by
      rw [hY, h.simpleInt_eq hE]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases eq_or_ne c 0 with rfl | h0
      · have h1 : V (t (k + 1)) ω = 0 := abs_eq_zero.1 (le_antisymm (hV _ _) (abs_nonneg _))
        simp [h1]
      · have h1 : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 h0
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
    have hint : ∫⁻ ω, ‖((c : ℝ) • M (t N)) ω - ((c : ℝ) • M (t 0)) ω‖ₑ ∂P
        = c * ∫⁻ ω, ‖M T ω - M 0 ω‖ₑ ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, h.zero, h.eq_of_le N le_rfl]
      refine lintegral_congr fun ω ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, eNorm_mul, Real.eNorm_eq_ofReal c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [hint, ← mul_assoc] at key
    refine le_trans ?_ key
    gcongr
    rintro ⟨s, hs, hsT, hr⟩
    obtain ⟨n, hn, rfl⟩ := h.exists_eq (Finset.mem_union_right _ hs) hsT
    exact ⟨n, hn, by rwa [martingaleTransform_real, hsum]⟩
  have hlt (r : ℝ≥0∞) : r * P {ω | r < supUpTo T Y ω} ≤ C := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    rcases eq_or_ne r ∞ with rfl | hr
    · simp
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hr0) (.inl hr)]
    refine measure_lt_supUpTo_le (fun ω ↦ isRightContinuous_simpleInt V (hc ω)) fun D ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (.inl hr0) (.inl hr), mul_comm]
    refine le_trans ?_ (hfin D r)
    gcongr
    exact fun h ↦ h.le
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_
  calc a * b ≤ a * P {ω | a < supUpTo T Y ω} := by
        gcongr
        exact hb.le.trans (measure_mono fun ω hω ↦ ha.trans_le hω)
    _ ≤ C := hlt a

/-! ### Bounded predictable integrands -/

/-- **Burkholder's inequality for stochastic integrals.** Let `M` be a càdlàg martingale for a
finite measure, with an integral operator `I`, and `H` predictable with `|H| ≤ c`. Then
`r P(sup_{t ≤ T} |∫₀ᵗ H dM| ≥ r) ≤ 2 c E|M_T - M_0|` for every `r`. -/
theorem IsIntegralOperator.mul_measure_supUpTo_le [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P M I) (hM : Martingale M 𝓕 P) (hc : ∀ ω, IsCadlag (M · ω))
    (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ≥0} (hb : ∀ z, |H z| ≤ c) (T : ℝ≥0)
    {r : ℝ≥0∞} :
    r * P {ω | r ≤ supUpTo T (I H) ω} ≤ 2 * c * ∫⁻ ω, ‖M T ω - M 0 ω‖ₑ ∂P := by
  obtain ⟨ν, hν⟩ := (isIntegrator_of_isLocalMartingale (Locally.of_prop ⟨hM, hc⟩)
    hM.stronglyAdapted hc).exists_control
  have := (hν 0).finite
  obtain ⟨V, hV, hV0⟩ := exists_seq_simpleProcess ν hH hb
  have hlim := hI.isBoundedIntegralOperator.tendstoUcp_simpleInt hν hH ⟨c, hb⟩ hV hV0
  -- for `a < r` the distance `r - a` leaves room for the error of the approximation
  refine ENNReal.mul_le_of_forall_lt fun a ha b hbP ↦ (mul_le_mul_right hbP.le a).trans ?_
  have hsub (n : ℕ) : {ω | r ≤ supUpTo T (I H) ω} ⊆ {ω | a ≤ supUpTo T (simpleInt (V n) M) ω}
      ∪ {ω | r - a ≤ supUpTo T (simpleInt (V n) M - I H) ω} := fun ω hω ↦ by
    by_contra h
    rw [mem_union, not_or] at h
    have h1 := ENNReal.add_lt_add (not_le.1 h.1) (not_le.1 h.2)
    rw [add_tsub_cancel_of_le ha.le] at h1
    refine absurd ((show r ≤ _ from hω).trans (supUpTo_le_iff.2 fun t ht ↦ ?_)) (not_le.2 h1)
    rw [← sub_sub_cancel (simpleInt (V n) M t ω) (I H t ω)]
    exact eNorm_sub_le.trans (add_le_add (enorm_le_supUpTo _ ht ω)
      (enorm_le_supUpTo (simpleInt (V n) M - I H) ht ω))
  have h0 := (ENNReal.Tendsto.const_mul (hlim T (r - a) (tsub_pos_of_lt ha))
    (.inr (ha.trans_le le_top).ne)).const_add (2 * c * ∫⁻ ω, ‖M T ω - M 0 ω‖ₑ ∂P)
  rw [mul_zero, add_zero] at h0
  refine ge_of_tendsto' h0 fun n ↦ ?_
  calc a * P {ω | r ≤ supUpTo T (I H) ω}
      ≤ a * (P {ω | a ≤ supUpTo T (simpleInt (V n) M) ω}
          + P {ω | r - a ≤ supUpTo T (simpleInt (V n) M - I H) ω}) :=
        mul_le_mul_right ((measure_mono (hsub n)).trans (measure_union_le _ _)) a
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_measure_supUpTo_simpleInt_le hM
          (fun ω ↦ (hc ω).isRightContinuous) (V n) (hV n) T) le_rfl

end MathFinLib
