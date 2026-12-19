/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.ArrivalCone
public import MathFinLib.Probability.Laws.ExpMin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential

/-!
# Partial sums of i.i.d. exponentials on separated windows

For i.i.d. `Exp(r)` variables `T₀, …, T_n` the partial sums `Sᵢ = T₀ + ⋯ + Tᵢ` fall in a box of
separated windows `(aᵢ, bᵢ]` with probability

`rⁿ · ∏_{i<n} (bᵢ − aᵢ) · (e^{−r a_n} − e^{−r b_n})`,

the value of the density `rⁿ⁺¹ e^{−r s_n}` of `(S₀, …, S_n)` on the box. The proof peels off the
last variable (`lintegral_pi_succ`), reduces to a *tilted* integral
`E[1{S ∈ box} e^{r (T₀ + ⋯ + T_{n-1})}] = rⁿ ∏ (bᵢ − aᵢ)`, where the weight `e^{r t}` cancels the
exponential density of the last variable, and iterates.

The partial-sum map is the linear map of the lower-triangular matrix of ones, invertible with
determinant `1`; its inverse `diffs` recovers the variables from the sums.

## Main definitions

* `MathFinLib.cumsum`: the partial sums `t ↦ (t₀ + ⋯ + tᵢ)ᵢ` of a vector.
* `MathFinLib.diffs`: its inverse, the successive differences.

## Main results

* `MathFinLib.pi_expMeasure_cumsum_windowBox`: the probability that the partial sums of `n + 1`
  i.i.d.
  `Exp(r)` variables fall in a separated box.
* `MathFinLib.pi_expMeasure_cumsum_mem_arrivalCone`: the partial sums lie in the arrival cone almost
  surely.
* `MathFinLib.map_diffs_map_cumsum`: `diffs` undoes `cumsum` on the level of measures.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 3.3.6

## Tags

exponential distribution, partial sums, arrival times, Erlang distribution, interarrival times,
MSC 60E05, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

variable {n : ℕ}

/-- The lower-triangular matrix of ones, `1` at `(i, j)` when `j ≤ i`. -/
def cumsumMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- **Partial sums**: `cumsum t i = t₀ + ⋯ + tᵢ`. -/
def cumsum (t : Fin n → ℝ) : Fin n → ℝ := Matrix.mulVec (cumsumMatrix n) t

lemma cumsum_apply (t : Fin n → ℝ) (i : Fin n) : cumsum t i = ∑ j, if j ≤ i then t j else 0 := by
  simp [cumsum, cumsumMatrix, Matrix.mulVec, dotProduct, ite_mul]

lemma continuous_cumsum : Continuous (cumsum : (Fin n → ℝ) → Fin n → ℝ) :=
  continuous_const.matrix_mulVec continuous_id

lemma measurable_cumsum : Measurable (cumsum : (Fin n → ℝ) → Fin n → ℝ) :=
  continuous_cumsum.measurable

lemma measurable_sum_apply : Measurable (fun y : Fin n → ℝ ↦ ∑ j, y j) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j

lemma cumsum_castSucc (t : Fin (n + 1) → ℝ) (i : Fin n) :
    cumsum t i.castSucc = cumsum (fun j : Fin n ↦ t j.castSucc) i := by
  rw [cumsum_apply, cumsum_apply, Fin.sum_univ_castSucc]
  have : ¬ Fin.last n ≤ i.castSucc := not_le.2 (Fin.castSucc_lt_last i)
  simp [this]

lemma cumsum_last (t : Fin (n + 1) → ℝ) :
    cumsum t (Fin.last n) = ∑ j : Fin n, t j.castSucc + t (Fin.last n) := by
  rw [cumsum_apply, Fin.sum_univ_castSucc]
  simp [Fin.le_last]

lemma sum_eq_cumsum_last (y : Fin (n + 1) → ℝ) : ∑ j, y j = cumsum y (Fin.last n) := by
  rw [cumsum_apply]
  simp [Fin.le_last]

/-- Partial sums of positive numbers lie in the arrival cone. -/
lemma cumsum_mem_arrivalCone {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) : cumsum t ∈ arrivalCone n := by
  have hnn (i : Fin n) : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (if k ≤ i then t k else 0) :=
    fun k _ ↦ by split_ifs; exacts [(ht k).le, le_rfl]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [cumsum_apply]
    have h := Finset.single_le_sum (f := fun k ↦ if k ≤ i then t k else (0 : ℝ)) (hnn i)
      (Finset.mem_univ i)
    rw [if_pos le_rfl] at h
    exact (ht i).trans_le h
  · rw [cumsum_apply, cumsum_apply]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hk : k ≤ i
      · have hk' : k ≤ j := hk.trans hij.le
        simp [hk, hk']
      · rw [if_neg hk]
        split_ifs
        exacts [(ht k).le, le_rfl]
    · rw [if_neg (not_le.2 hij), if_pos le_rfl]
      exact ht j

lemma IsSeparated.castSucc {a b : Fin (n + 1) → ℝ} (h : IsSeparated a b) :
    IsSeparated (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc) :=
  ⟨fun i ↦ h.1 _, fun i ↦ h.2.1 _, fun i j hij ↦ h.2.2 _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)⟩

/-- On a box of separated windows for the first `n` partial sums, the total `T₀ + ⋯ + T_{n-1}`
ends before the next window begins. -/
lemma sum_le_of_cumsum_mem {a b : Fin (n + 1) → ℝ} (hab : IsSeparated a b) {y : Fin n → ℝ}
    (hy : cumsum y ∈ windowBox (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc)) :
    ∑ j, y j ≤ a (Fin.last n) := by
  cases n with
  | zero => simpa using hab.1 (Fin.last 0)
  | succ k =>
    rw [sum_eq_cumsum_last]
    exact (hy (Fin.last k)).2.trans (hab.2.2 _ _ (Fin.castSucc_lt_last _))

/-! ### Splitting off the last coordinate -/

/-- **Peeling the last variable of a product measure** off a lintegral. -/
lemma lintegral_pi_succ {μ : Measure ℝ} [SigmaFinite μ] (F : (Fin n → ℝ) × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ t, F (fun j ↦ t j.castSucc, t (Fin.last n)) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)
      = ∫⁻ y, ∫⁻ x, F (y, x) ∂μ ∂Measure.pi (fun _ : Fin n ↦ μ) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)
  have hval : ∀ t : Fin (n + 1) → ℝ,
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) t
        = (t (Fin.last n), fun j ↦ t j.castSucc) := by
    intro t
    refine Prod.ext (by first | rfl | simp) ?_
    funext j
    first
      | (show t ((Fin.last n).succAbove j) = t j.castSucc
         rw [Fin.succAbove_last])
      | simp [Fin.succAbove_last]
  calc ∫⁻ t, F (fun j ↦ t j.castSucc, t (Fin.last n)) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)
      = ∫⁻ t, (fun z : ℝ × (Fin n → ℝ) ↦ F (z.2, z.1))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) t)
          ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
        simp only [hval]
    _ = ∫⁻ z, F (z.2, z.1) ∂μ.prod (Measure.pi fun _ : Fin n ↦ μ) :=
        hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
          (fun z : ℝ × (Fin n → ℝ) ↦ F (z.2, z.1))
    _ = ∫⁻ y, ∫⁻ x, F (y, x) ∂μ ∂Measure.pi (fun _ : Fin n ↦ μ) :=
        lintegral_prod_symm' _ (hF.comp measurable_swap)

/-! ### Exponential integrals over windows -/

/-- `Exp(r)` of a window `(c, d]` with `0 ≤ c`. -/
lemma expMeasure_Ioc {r : ℝ} (hr : 0 < r) {c d : ℝ} (hc : 0 ≤ c) :
    expMeasure r (Ioc c d) = ENNReal.ofReal (rexp (-(r * c)) - rexp (-(r * d))) := by
  have := isProbabilityMeasure_expMeasure hr
  rcases le_or_gt d c with hdc | hcd
  · rw [Ioc_eq_empty (not_lt.2 hdc), measure_empty]
    symm
    rw [ENNReal.ofReal_eq_zero]
    have h1 : r * d ≤ r * c := mul_le_mul_of_nonneg_left hdc hr.le
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    linarith
  · have hd : 0 ≤ d := hc.trans hcd.le
    have hq : 0 ≤ 1 - rexp (-(r * c)) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le hc)))
    have hIoc : Ioc c d = Iic d \ Iic c := by
      ext x
      simp [and_comm]
    rw [hIoc, measure_diff (Iic_subset_Iic.2 hcd.le)
      measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), expMeasure_Iic r hr hd,
      expMeasure_Iic r hr hc, ← ENNReal.ofReal_sub _ hq]
    congr 1
    ring

/-- **The exponential tilt cancels the exponential density**: on a window `(c, d]` beyond `0`,
`∫ e^{r x} dExp(r)(x) = r (d − c)`, the Lebesgue measure of the window times `r`. -/
lemma lintegral_Ioc_exp_expMeasure {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    ∫⁻ x in Ioc c d, ENNReal.ofReal (rexp (r * x)) ∂expMeasure r
      = ENNReal.ofReal (r * (d - c)) := by
  have hexp : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hw : Measurable fun x : ℝ ↦ ENNReal.ofReal (rexp (r * x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  rw [← lintegral_indicator measurableSet_Ioc, hexp,
    lintegral_withDensity_eq_lintegral_mul _ hpdf (hw.indicator measurableSet_Ioc)]
  have key : ∀ x, (exponentialPDF r * (Ioc c d).indicator fun x ↦ ENNReal.ofReal (rexp (r * x))) x
      = (Ioc c d).indicator (fun _ ↦ ENNReal.ofReal r) x := by
    intro x
    by_cases hx : x ∈ Ioc c d
    · simp only [Pi.mul_apply, indicator_of_mem hx]
      rw [exponentialPDF_of_nonneg (hc.trans hx.1.le), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      simp
    · simp [indicator_of_notMem hx]
  rw [lintegral_congr key, lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul hr.le]

/-! ### The last window -/

/-- **The last window in pair coordinates**: for `(y, x)` with `y` the first `n` variables and `x`
the last one, the first `n` partial sums lie in the first `n` windows and the last partial sum
`y₀ + ⋯ + y_{n-1} + x` lies in the last window. -/
def lastWindow (a b : Fin (n + 1) → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | cumsum p.1 ∈ windowBox (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc)} ∩
    ({p | a (Fin.last n) < ∑ j, p.1 j + p.2} ∩ {p | ∑ j, p.1 j + p.2 ≤ b (Fin.last n)})

lemma cumsum_mem_windowBox_iff (a b : Fin (n + 1) → ℝ) (t : Fin (n + 1) → ℝ) :
    cumsum t ∈ windowBox a b ↔
      (fun j : Fin n ↦ t j.castSucc, t (Fin.last n)) ∈ lastWindow a b := by
  simp only [windowBox, lastWindow, Set.mem_inter_iff, Set.mem_setOf_eq, Fin.forall_fin_succ',
    cumsum_castSucc, cumsum_last]

lemma measurableSet_lastWindow (a b : Fin (n + 1) → ℝ) : MeasurableSet (lastWindow a b) := by
  have hs : Measurable fun p : (Fin n → ℝ) × ℝ ↦ ∑ j, p.1 j + p.2 :=
    (measurable_sum_apply.comp measurable_fst).add measurable_snd
  exact ((measurable_cumsum.comp measurable_fst) (measurableSet_windowBox _ _)).inter
    ((measurableSet_lt measurable_const hs).inter (measurableSet_le hs measurable_const))

/-- **The slice of the last window**: integrating a product weight over the last variable. -/
lemma lintegral_lastWindow_slice {a b : Fin (n + 1) → ℝ} (G : (Fin n → ℝ) → ℝ≥0∞)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (μ : Measure ℝ) (y : Fin n → ℝ) :
    ∫⁻ x, (lastWindow a b).indicator (fun p ↦ G p.1 * g p.2) (y, x) ∂μ
      = (cumsum ⁻¹' windowBox (fun i : Fin n ↦ a i.castSucc)
            (fun i : Fin n ↦ b i.castSucc)).indicator G y
        * ∫⁻ x in Ioc (a (Fin.last n) - ∑ j, y j) (b (Fin.last n) - ∑ j, y j), g x ∂μ := by
  by_cases hy : cumsum y ∈ windowBox (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc)
  · have hset : ∀ x, (y, x) ∈ lastWindow a b ↔
        x ∈ Ioc (a (Fin.last n) - ∑ j, y j) (b (Fin.last n) - ∑ j, y j) := by
      intro x
      simp only [lastWindow, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioc, hy, true_and]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [indicator_of_mem (Set.mem_preimage.2 hy),
      ← lintegral_indicator (measurableSet_Ioc (a := a (Fin.last n) - ∑ j, y j)
        (b := b (Fin.last n) - ∑ j, y j)),
      ← lintegral_const_mul (G y) (hg.indicator (measurableSet_Ioc (a := a (Fin.last n) - ∑ j, y j)
        (b := b (Fin.last n) - ∑ j, y j)))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Ioc (a (Fin.last n) - ∑ j, y j) (b (Fin.last n) - ∑ j, y j)
    · rw [indicator_of_mem ((hset x).2 hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h ↦ hx ((hset x).1 h)), indicator_of_notMem hx, mul_zero]
  · have h0 : ∀ x, (lastWindow a b).indicator (fun p ↦ G p.1 * g p.2) (y, x) = 0 :=
      fun x ↦ indicator_of_notMem (show (y, x) ∉ lastWindow a b from fun h ↦ hy h.1) _
    rw [indicator_of_notMem (show y ∉ cumsum ⁻¹' windowBox (fun i : Fin n ↦ a i.castSucc)
      (fun i : Fin n ↦ b i.castSucc) from hy), zero_mul, lintegral_congr h0, lintegral_zero]

/-! ### The tilted integral and the box probability -/

lemma measurable_tilt (r : ℝ) :
    Measurable fun y : Fin n → ℝ ↦ ENNReal.ofReal (rexp (r * ∑ j, y j)) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
    measurable_sum_apply))

/-- **The tilted box integral**: `E[1{S ∈ box} · e^{r (T₀ + ⋯ + T_{n-1})}] = rⁿ ∏ (bᵢ − aᵢ)`, for
i.i.d. `Exp(r)` variables `T` with partial sums `S`. -/
theorem lintegral_tilt {r : ℝ} (hr : 0 < r) :
    ∀ (n : ℕ) (a b : Fin n → ℝ), IsSeparated a b →
      ∫⁻ y, (cumsum ⁻¹' windowBox a b).indicator
          (fun y : Fin n → ℝ ↦ ENNReal.ofReal (rexp (r * ∑ j, y j))) y
          ∂Measure.pi (fun _ : Fin n ↦ expMeasure r)
        = ENNReal.ofReal (r ^ n * ∏ i, (b i - a i)) := by
  haveI := isProbabilityMeasure_expMeasure hr
  intro n
  induction n with
  | zero =>
    intro a b hab
    have hset : cumsum ⁻¹' windowBox a b = Set.univ := by
      ext y
      simp [windowBox]
    rw [hset, Set.indicator_univ]
    simp
  | succ n ih =>
    intro a b hab
    have hmeas : Measurable ((lastWindow a b).indicator fun p : (Fin n → ℝ) × ℝ ↦
        ENNReal.ofReal (rexp (r * ∑ j, p.1 j)) * ENNReal.ofReal (rexp (r * p.2))) :=
      (((measurable_tilt r).comp measurable_fst).mul
        ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul measurable_snd))))).indicator (measurableSet_lastWindow a b)
    have h1 : ∀ t : Fin (n + 1) → ℝ, (cumsum ⁻¹' windowBox a b).indicator
        (fun y : Fin (n + 1) → ℝ ↦ ENNReal.ofReal (rexp (r * ∑ j, y j))) t
        = (lastWindow a b).indicator (fun p : (Fin n → ℝ) × ℝ ↦
            ENNReal.ofReal (rexp (r * ∑ j, p.1 j)) * ENNReal.ofReal (rexp (r * p.2)))
          (fun j ↦ t j.castSucc, t (Fin.last n)) := by
      intro t
      by_cases ht : cumsum t ∈ windowBox a b
      · have ht' := (cumsum_mem_windowBox_iff a b t).1 ht
        rw [Set.indicator_of_mem (Set.mem_preimage.2 ht), Set.indicator_of_mem ht']
        show ENNReal.ofReal (rexp (r * ∑ j, t j)) = ENNReal.ofReal (rexp (r * ∑ j : Fin n,
          t j.castSucc)) * ENNReal.ofReal (rexp (r * t (Fin.last n)))
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_univ_castSucc]
        congr 2
        ring
      · rw [Set.indicator_of_notMem (show t ∉ cumsum ⁻¹' windowBox a b from ht),
          Set.indicator_of_notMem (fun h ↦ ht ((cumsum_mem_windowBox_iff a b t).2 h))]
    have h2 : ∀ y : Fin n → ℝ, ∫⁻ x, (lastWindow a b).indicator
        (fun p : (Fin n → ℝ) × ℝ ↦ ENNReal.ofReal (rexp (r * ∑ j, p.1 j))
          * ENNReal.ofReal (rexp (r * p.2))) (y, x) ∂expMeasure r
        = ENNReal.ofReal (r * (b (Fin.last n) - a (Fin.last n))) *
          (cumsum ⁻¹' windowBox (fun i : Fin n ↦ a i.castSucc)
            (fun i : Fin n ↦ b i.castSucc)).indicator
            (fun y : Fin n → ℝ ↦ ENNReal.ofReal (rexp (r * ∑ j, y j))) y := by
      intro y
      rw [lintegral_lastWindow_slice (fun y : Fin n → ℝ ↦ ENNReal.ofReal (rexp (r * ∑ j, y j)))
        (g := fun x ↦ ENNReal.ofReal (rexp (r * x))) (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul measurable_id))) (expMeasure r) y]
      by_cases hy : cumsum y ∈ windowBox (fun i : Fin n ↦ a i.castSucc)
          (fun i : Fin n ↦ b i.castSucc)
      · have hc : 0 ≤ a (Fin.last n) - ∑ j, y j := sub_nonneg.2 (sum_le_of_cumsum_mem hab hy)
        rw [lintegral_Ioc_exp_expMeasure hr hc,
          show r * (b (Fin.last n) - ∑ j, y j - (a (Fin.last n) - ∑ j, y j))
            = r * (b (Fin.last n) - a (Fin.last n)) by ring]
        exact mul_comm _ _
      · rw [Set.indicator_of_notMem (show y ∉ cumsum ⁻¹' windowBox (fun i : Fin n ↦ a i.castSucc)
          (fun i : Fin n ↦ b i.castSucc) from hy), zero_mul, mul_zero]
    rw [lintegral_congr h1, lintegral_pi_succ _ hmeas, lintegral_congr h2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih _ _ hab.castSucc,
      ← ENNReal.ofReal_mul (mul_nonneg hr.le (sub_nonneg.2 (hab.2.1 _).le)),
      Fin.prod_univ_castSucc]
    congr 1
    ring

/-- **The box probability of the partial sums of i.i.d. exponentials.** For separated windows
`(aᵢ, bᵢ]`, `i = 0, …, n`, the partial sums `S₀, …, S_n` of `n + 1` i.i.d. `Exp(r)` variables fall
in all of them with probability `rⁿ ∏_{i<n}(bᵢ − aᵢ) · (e^{−r a_n} − e^{−r b_n})`. -/
theorem pi_expMeasure_cumsum_windowBox {r : ℝ} (hr : 0 < r) (n : ℕ) {a b : Fin (n + 1) → ℝ}
    (hab : IsSeparated a b) :
    Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure r) (cumsum ⁻¹' windowBox a b)
      = ENNReal.ofReal (r ^ n * (∏ i : Fin n, (b i.castSucc - a i.castSucc)) *
          (rexp (-(r * a (Fin.last n))) - rexp (-(r * b (Fin.last n))))) := by
  haveI := isProbabilityMeasure_expMeasure hr
  have hK : 0 ≤ rexp (-(r * a (Fin.last n))) - rexp (-(r * b (Fin.last n))) :=
    sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (hab.2.1 _).le hr.le)))
  have hmeas : Measurable ((lastWindow a b).indicator fun p : (Fin n → ℝ) × ℝ ↦ (1 : ℝ≥0∞) * 1) :=
    Measurable.indicator measurable_const (measurableSet_lastWindow a b)
  have h1 : ∀ t : Fin (n + 1) → ℝ, (cumsum ⁻¹' windowBox a b).indicator
      (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) t
      = (lastWindow a b).indicator (fun p : (Fin n → ℝ) × ℝ ↦ (1 : ℝ≥0∞) * 1)
          (fun j ↦ t j.castSucc, t (Fin.last n)) := by
    intro t
    by_cases ht : cumsum t ∈ windowBox a b
    · have ht' := (cumsum_mem_windowBox_iff a b t).1 ht
      rw [Set.indicator_of_mem (Set.mem_preimage.2 ht), Set.indicator_of_mem ht']
      simp
    · rw [Set.indicator_of_notMem (show t ∉ cumsum ⁻¹' windowBox a b from ht),
        Set.indicator_of_notMem (fun h ↦ ht ((cumsum_mem_windowBox_iff a b t).2 h))]
  have h2 : ∀ y : Fin n → ℝ, ∫⁻ x, (lastWindow a b).indicator
      (fun p : (Fin n → ℝ) × ℝ ↦ (1 : ℝ≥0∞) * 1) (y, x) ∂expMeasure r
      = ENNReal.ofReal (rexp (-(r * a (Fin.last n))) - rexp (-(r * b (Fin.last n)))) *
        (cumsum ⁻¹' windowBox (fun i : Fin n ↦ a i.castSucc)
            (fun i : Fin n ↦ b i.castSucc)).indicator
          (fun y : Fin n → ℝ ↦ ENNReal.ofReal (rexp (r * ∑ j, y j))) y := by
    intro y
    rw [lintegral_lastWindow_slice (fun _ : Fin n → ℝ ↦ (1 : ℝ≥0∞)) (g := fun _ ↦ (1 : ℝ≥0∞))
      measurable_const (expMeasure r) y]
    by_cases hy : cumsum y ∈ windowBox (fun i : Fin n ↦ a i.castSucc)
        (fun i : Fin n ↦ b i.castSucc)
    · have hc : 0 ≤ a (Fin.last n) - ∑ j, y j := sub_nonneg.2 (sum_le_of_cumsum_mem hab hy)
      have e1 : rexp (-(r * (a (Fin.last n) - ∑ j, y j))) =
          rexp (-(r * a (Fin.last n))) * rexp (r * ∑ j, y j) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have e2 : rexp (-(r * (b (Fin.last n) - ∑ j, y j))) =
          rexp (-(r * b (Fin.last n))) * rexp (r * ∑ j, y j) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Set.indicator_of_mem (Set.mem_preimage.2 hy),
        Set.indicator_of_mem (Set.mem_preimage.2 hy),
        setLIntegral_one, expMeasure_Ioc hr hc, one_mul, e1, e2, ← sub_mul,
        ENNReal.ofReal_mul hK]
    · rw [Set.indicator_of_notMem (show y ∉ cumsum ⁻¹' windowBox (fun i : Fin n ↦ a i.castSucc)
        (fun i : Fin n ↦ b i.castSucc) from hy), Set.indicator_of_notMem (show y ∉ cumsum ⁻¹'
        windowBox (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc) from hy),
        zero_mul, mul_zero]
  rw [← lintegral_indicator_one (measurable_cumsum (measurableSet_windowBox a b))]
  rw [lintegral_congr h1, lintegral_pi_succ _ hmeas, lintegral_congr h2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tilt hr n _ _ hab.castSucc,
    ← ENNReal.ofReal_mul hK]
  congr 1
  ring

/-- **The partial sums of i.i.d. exponentials lie in the arrival cone almost surely.** -/
theorem pi_expMeasure_cumsum_mem_arrivalCone {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ expMeasure r) (cumsum ⁻¹' arrivalCone n) = 1 := by
  haveI := isProbabilityMeasure_expMeasure hr
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞)
      = Measure.pi (fun _ : Fin n ↦ expMeasure r) (Set.univ.pi fun _ ↦ Ioi (0 : ℝ)) := by
        rw [Measure.pi_pi]
        simp [expMeasure_Ioi r hr le_rfl]
    _ ≤ _ := measure_mono fun t ht ↦ cumsum_mem_arrivalCone fun i ↦ ht i (mem_univ i)

/-- **Telescoping**: the partial sums of the successive differences of a sequence `g` are
`g (i + 1) − g 0`. -/
lemma cumsum_telescope (g : ℕ → ℝ) (m : ℕ) (i : Fin (m + 1)) :
    cumsum (fun j : Fin (m + 1) ↦ g (j + 1) - g j) i = g (i + 1) - g 0 := by
  have hi := i.is_lt
  rw [cumsum_apply]
  calc ∑ j : Fin (m + 1), (if j ≤ i then g (j + 1) - g j else 0)
      = ∑ j : Fin (m + 1), (fun k : ℕ ↦ if k ≤ (i : ℕ) then g (k + 1) - g k else 0) j :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.le_def]
    _ = ∑ k ∈ Finset.range (m + 1), (if k ≤ (i : ℕ) then g (k + 1) - g k else 0) :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k ≤ (i : ℕ) then g (k + 1) - g k else 0) (m + 1)
    _ = ∑ k ∈ Finset.range ((i : ℕ) + 1), (g (k + 1) - g k) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
    _ = g (i + 1) - g 0 := Finset.sum_range_sub (fun k ↦ g k) _

/-! ### Inverting the partial sums -/

lemma det_cumsumMatrix (n : ℕ) : (cumsumMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ ?_]
  · simp [cumsumMatrix]
  · intro i j hij
    have hij' : i < j := hij
    simp only [cumsumMatrix, Matrix.of_apply]
    exact if_neg (not_le.2 hij')

/-- **Successive differences**, the inverse of `cumsum`. -/
noncomputable def diffs (s : Fin n → ℝ) : Fin n → ℝ := Matrix.mulVec (cumsumMatrix n)⁻¹ s

lemma diffs_cumsum (t : Fin n → ℝ) : diffs (cumsum t) = t := by
  have hu : IsUnit (cumsumMatrix n).det := by
    rw [det_cumsumMatrix]
    exact isUnit_one
  simp [diffs, cumsum, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]

lemma measurable_diffs : Measurable (diffs : (Fin n → ℝ) → Fin n → ℝ) :=
  (continuous_const.matrix_mulVec continuous_id).measurable

/-- **`diffs` undoes `cumsum` on measures.** -/
lemma map_diffs_map_cumsum (ρ : Measure (Fin n → ℝ)) : (ρ.map cumsum).map diffs = ρ := by
  rw [Measure.map_map measurable_diffs measurable_cumsum]
  have : (diffs : (Fin n → ℝ) → Fin n → ℝ) ∘ cumsum = id := funext diffs_cumsum
  rw [this, Measure.map_id]

end MathFinLib
