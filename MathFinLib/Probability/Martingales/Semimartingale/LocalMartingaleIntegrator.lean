/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Discrete.MartingaleTransform
public import MathFinLib.Probability.Martingales.LevyQuadraticSums
public import MathFinLib.Probability.Martingales.Semimartingale.Integrator
public import MathFinLib.Probability.Martingales.Semimartingale.SubmartingaleDoleans

/-!
# Local martingales are integrators

Let `M` be an adapted càdlàg local martingale for a finite measure. Then `M` has a control measure
on each `[0, T]`, so it is an integrator (`IsIntegrator`). Neither the filtration nor the jumps of
`M` are restricted, and `M` is not split into a locally square integrable part and a part of finite
variation.

For a martingale `M` with right-continuous paths, `√(1 + M²)` is a nonnegative submartingale, and
its Doléans measure (`exists_doleans_measure`) controls `M`. On a grid the elementary integral is a
transform of a discrete martingale. For `|V| ≤ c` the probability that `|∫ V dM|` exceeds `r` on
`[0, T]` is at most the probability that `|M|` exceeds `K` there, plus a constant times `∫ |V| dν`
(`mul_measureReal_le_sum_sqrt`). First `K` is chosen large and then `∫ |V| dν` small. The proof
compares, for one step of the grid, the gaps between `√(1 + x²)` and its tangents at the martingale
and at its transform. The integrand is switched off once the transform has reached the level `r`, so
its maximum is replaced by its last value. The property is local, which gives the result for local
martingales.

## Main results

* `convexOn_sqrt_one_add_sq`, `submartingale_sqrt_one_add_sq`: the function `√(1 + x²)` is convex,
  and `√(1 + M²)` is a submartingale.
* `exists_stopped_transform`: the integrand of a discrete transform can be switched off at a level.
* `mul_measureReal_le_sum_sqrt`: a maximal inequality for transforms of a discrete martingale.
* `isControlMeasure_of_martingale`: the Doléans measure of `√(1 + M²)` controls `M`.
* `isIntegrator_of_isLocalMartingale`: an adapted càdlàg local martingale is an integrator.

## References

* [K. Bichteler, *Stochastic Integration and Lᵖ-Theory of Semimartingales*][Bichteler1981]
* [M. Métivier and J. Pellaumail, *Mesures stochastiques à valeurs dans des espaces
  L⁰*][MetivierPellaumail1977]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III

## Tags

local martingale, integrator, control measure, Doléans measure, martingale transform, maximal
inequality, càdlàg process, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### The function `√(1 + x²)` -/

/-- The gap at `y` between the function `√(1 + x²)` and its tangent at `x`. -/
private noncomputable def sqrtGap (x y : ℝ) : ℝ :=
  √(1 + y ^ 2) - √(1 + x ^ 2) - x / √(1 + x ^ 2) * (y - x)

/-- The function `√(1 + x²)` is `1`-Lipschitz. -/
theorem abs_sqrt_one_add_sq_sub_le (x y : ℝ) : |√(1 + y ^ 2) - √(1 + x ^ 2)| ≤ |y - x| := by
  have ha : 1 ≤ √(1 + y ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg y))
  have hb : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg x))
  have h : (√(1 + y ^ 2) - √(1 + x ^ 2)) * (√(1 + y ^ 2) + √(1 + x ^ 2)) = (y - x) * (y + x) := by
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2)
      - Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
  have hyx : |y + x| ≤ √(1 + y ^ 2) + √(1 + x ^ 2) := (abs_add_le y x).trans (add_le_add
    (Real.abs_le_sqrt (by linarith)) (Real.abs_le_sqrt (by linarith)))
  have h1 := congrArg abs h
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < √(1 + y ^ 2) + √(1 + x ^ 2))] at h1
  refine le_of_mul_le_mul_right (h1.trans_le ?_)
    (by linarith : (0 : ℝ) < √(1 + y ^ 2) + √(1 + x ^ 2))
  gcongr

/-- The gap is `(y - x)²` divided by an explicit positive number, which has simple bounds. -/
private lemma sqrtGap_mul (x y : ℝ) : 2 ≤ √(1 + y ^ 2) * √(1 + x ^ 2) + 1 + x * y ∧
    √(1 + y ^ 2) * √(1 + x ^ 2) + 1 + x * y ≤ 2 * (√(1 + y ^ 2) * √(1 + x ^ 2)) ∧
    sqrtGap x y * (√(1 + x ^ 2) * (√(1 + y ^ 2) * √(1 + x ^ 2) + 1 + x * y)) = (y - x) ^ 2 := by
  have ha : 1 ≤ √(1 + y ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg y))
  have hb : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg x))
  have ha2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2)
  have hb2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
  rw [sqrtGap]
  set a := √(1 + y ^ 2)
  set b := √(1 + x ^ 2)
  have hab : (a * b) ^ 2 = (1 + y ^ 2) * (1 + x ^ 2) := by rw [mul_pow, ha2, hb2]
  have hab0 : 0 ≤ a * b := by positivity
  have h1 : 1 - x * y ≤ a * b :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x + y)]) hab0)
  have h2 : 1 + x * y ≤ a * b :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x - y)]) hab0)
  refine ⟨by linarith, by linarith, ?_⟩
  have hb0 : b ≠ 0 := by positivity
  field_simp
  have h3 : a * b - b ^ 2 - x * (y - x) = a * b - (1 + x * y) := by rw [hb2]; ring
  linear_combination (a * b + 1 + x * y) * h3 + hab

private lemma sqrtGap_nonneg (x y : ℝ) : 0 ≤ sqrtGap x y := by
  obtain ⟨h1, -, h3⟩ := sqrtGap_mul x y
  have hb : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg x))
  exact nonneg_of_mul_nonneg_left (h3 ▸ sq_nonneg (y - x)) (by positivity)

/-- The function `√(1 + x²)` is convex. -/
theorem convexOn_sqrt_one_add_sq : ConvexOn ℝ Set.univ fun x : ℝ ↦ √(1 + x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := mul_nonneg ha (sqrtGap_nonneg (a • x + b • y) x)
  have h2 := mul_nonneg hb (sqrtGap_nonneg (a • x + b • y) y)
  simp only [sqrtGap, smul_eq_mul] at h1 h2 ⊢
  set z := a * x + b * y with hz
  have h3 : a * (x - z) + b * (y - z) = 0 := by linear_combination -hz - z * hab
  have h4 : a * √(1 + z ^ 2) + b * √(1 + z ^ 2) = √(1 + z ^ 2) := by rw [← add_mul, hab, one_mul]
  linear_combination h1 + h2 - z / √(1 + z ^ 2) * h3 - h4

private lemma sqrtGap_le_half_sq (x y : ℝ) : sqrtGap x y ≤ (y - x) ^ 2 / 2 := by
  obtain ⟨h1, -, h3⟩ := sqrtGap_mul x y
  have hb : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg x))
  have h4 := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hb
    (by linarith : 1 ≤ (√(1 + y ^ 2) * √(1 + x ^ 2) + 1 + x * y) / 2)) (sqrtGap_nonneg x y)
  linarith

private lemma sqrtGap_le_two_mul_abs (x y : ℝ) : sqrtGap x y ≤ 2 * |y - x| := by
  have h1 := (le_abs_self _).trans (abs_sqrt_one_add_sq_sub_le x y)
  have h2 : -(x / √(1 + x ^ 2) * (y - x)) ≤ |y - x| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, ← Real.sin_arctan]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [sqrtGap]
  linarith

private lemma sq_le_mul_sqrtGap {x B : ℝ} (hB : √(1 + x ^ 2) ≤ B) (y : ℝ) :
    (y - x) ^ 2 ≤ 2 * B ^ 2 * (B + |y - x|) * sqrtGap x y := by
  obtain ⟨-, h2, h3⟩ := sqrtGap_mul x y
  have hb : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg x))
  have ha : 1 ≤ √(1 + y ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg y))
  have hab : √(1 + y ^ 2) ≤ B + |y - x| := by
    linarith [(le_abs_self _).trans (abs_sqrt_one_add_sq_sub_le x y)]
  rw [← h3, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sqrtGap_nonneg x y)
  calc √(1 + x ^ 2) * (√(1 + y ^ 2) * √(1 + x ^ 2) + 1 + x * y)
      ≤ √(1 + x ^ 2) * (2 * (√(1 + y ^ 2) * √(1 + x ^ 2))) := by gcongr
    _ = 2 * √(1 + x ^ 2) ^ 2 * √(1 + y ^ 2) := by ring
    _ ≤ 2 * B ^ 2 * (B + |y - x|) := by gcongr

/-- **The gaps at two points compare.** If `√(1 + x²) ≤ B` and `|v| ≤ c`, then the gap over a step
`v d` from any point `y` is at most a constant times `|v|` times the gap over the step `d` from
`x`. -/
private lemma sqrtGap_mul_le {x B c v : ℝ} (hB : √(1 + x ^ 2) ≤ B) (hv : |v| ≤ c) (hc : 1 ≤ c)
    (y d : ℝ) : sqrtGap y (y + v * d) ≤ 5 * c * B ^ 3 * (|v| * sqrtGap x (x + d)) := by
  have hB1 : 1 ≤ B := (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg x))).trans hB
  have h1 := sq_le_mul_sqrtGap hB (x + d)
  have h2 := sqrtGap_le_half_sq y (y + v * d)
  have h3 := sqrtGap_le_two_mul_abs y (y + v * d)
  rw [add_sub_cancel_left] at h1 h2 h3
  rw [abs_mul] at h3
  have hv0 := abs_nonneg v
  have hd0 := abs_nonneg d
  have hpos : 0 < B + |d| := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  have h4 : B * sqrtGap y (y + v * d) ≤ B * c * |v| * d ^ 2 / 2 := by
    have : v ^ 2 ≤ c * |v| := by
      rw [← sq_abs, sq]
      gcongr
    calc B * sqrtGap y (y + v * d) ≤ B * ((v * d) ^ 2 / 2) := by gcongr
      _ = B * (v ^ 2 * d ^ 2) / 2 := by ring
      _ ≤ B * (c * |v| * d ^ 2) / 2 := by gcongr
      _ = _ := by ring
  have h5 : |d| * sqrtGap y (y + v * d) ≤ 2 * (B * c * |v| * d ^ 2) := by
    have h6 : 1 ≤ B * c := one_le_mul_of_one_le_of_one_le hB1 hc
    calc |d| * sqrtGap y (y + v * d) ≤ |d| * (2 * (|v| * |d|)) := by gcongr
      _ = 1 * (2 * (|v| * d ^ 2)) := by rw [← sq_abs d]; ring
      _ ≤ B * c * (2 * (|v| * d ^ 2)) := by gcongr
      _ = _ := by ring
  calc (B + |d|) * sqrtGap y (y + v * d) ≤ 5 / 2 * (B * c * |v|) * d ^ 2 := by linarith
    _ ≤ 5 / 2 * (B * c * |v|) * (2 * B ^ 2 * (B + |d|) * sqrtGap x (x + d)) := by gcongr
    _ = _ := by ring

/-! ### Transforms of a discrete martingale -/

section Discrete

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℕ mΩ}
  {f v : ℕ → Ω → ℝ}

/-- **Switching the integrand off.** For an adapted `f` and a predictable `v` there is a predictable
`w` with `|w| ≤ |v|` such that, if one of the first `N` values of the transform of `f` by `v` has
absolute value at least `r`, then so has the `N`-th value of the transform by `w`. -/
theorem exists_stopped_transform (hf : StronglyAdapted 𝓖 f)
    (hv : ∀ n, StronglyMeasurable[𝓖 n] (v (n + 1))) (r : ℝ) (N : ℕ) :
    ∃ w : ℕ → Ω → ℝ, (∀ n, StronglyMeasurable[𝓖 n] (w (n + 1))) ∧ (∀ n ω, |w n ω| ≤ |v n ω|) ∧
      ∀ ω, (∃ n ≤ N, r ≤ |∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω)|) →
        r ≤ |∑ k ∈ Finset.range N, w (k + 1) ω * (f (k + 1) ω - f k ω)| := by
  classical
  set g : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω) with hg
  -- the event that the transform has not reached the level `r` up to `n`
  set S : ℕ → Set Ω := fun n ↦ {ω | ∀ j ≤ n, |g j ω| < r} with hS
  have hSm (n : ℕ) : MeasurableSet[𝓖 n] (S n) := by
    have e : S n = ⋂ j ∈ Finset.range (n + 1), {ω | |g j ω| < r} := by
      ext ω
      simp [hS]
    rw [e]
    exact Finset.measurableSet_biInter _ fun j hj ↦
      𝓖.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _
        (measurableSet_lt (stronglyAdapted_transform hf hv j).norm.measurable measurable_const)
  set w : ℕ → Ω → ℝ := fun n ↦ (S (n - 1)).indicator (v n) with hw
  set g' : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, w (k + 1) ω * (f (k + 1) ω - f k ω)
    with hg'
  have hstop (ω : Ω) (n : ℕ) : (ω ∈ S n → g' n ω = g n ω) ∧ (ω ∉ S n → r ≤ |g' n ω|) := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ by simp [hg, hg'], fun h ↦ ?_⟩
      by_contra h0
      refine h fun j hj ↦ ?_
      simpa [hg, hg', Nat.le_zero.1 hj] using h0
    | succ n ih =>
      have e : g' (n + 1) ω = g' n ω + w (n + 1) ω * (f (n + 1) ω - f n ω) :=
        Finset.sum_range_succ _ _
      have e' : g (n + 1) ω = g n ω + v (n + 1) ω * (f (n + 1) ω - f n ω) :=
        Finset.sum_range_succ _ _
      by_cases h : ω ∈ S n
      · have h1 : g' (n + 1) ω = g (n + 1) ω := by
          rw [e, e', ih.1 h, hw]
          simp only [Nat.add_sub_cancel, indicator_of_mem h]
        refine ⟨fun _ ↦ h1, fun h2 ↦ ?_⟩
        rw [h1]
        by_contra h3
        refine h2 fun j hj ↦ ?_
        rcases Nat.le_succ_iff.1 hj with h4 | rfl
        · exact h j h4
        · exact not_le.1 h3
      · have h1 : g' (n + 1) ω = g' n ω := by
          rw [e, hw]
          simp only [Nat.add_sub_cancel, indicator_of_notMem h, zero_mul, add_zero]
        rw [h1]
        exact ⟨fun h2 ↦ absurd (fun j hj ↦ h2 j (hj.trans n.le_succ)) h, fun _ ↦ ih.2 h⟩
  refine ⟨w, fun n ↦ (hv n).indicator (hSm n), fun n ω ↦ norm_indicator_le_norm_self (v n) ω,
    fun ω ⟨n, hn, h⟩ ↦ (hstop ω N).2 fun hω ↦ ?_⟩
  exact absurd (hω n hn) (not_lt.2 h)

variable [IsFiniteMeasure P]

/-- If `h` is integrable for a finite measure, then so is `√(1 + h²)`. -/
theorem integrable_sqrt_one_add_sq {h : Ω → ℝ} (hh : Integrable h P) :
    Integrable (fun ω ↦ √(1 + h ω ^ 2)) P := by
  refine ((integrable_const (1 : ℝ)).add hh.abs).mono'
    ((by fun_prop : Continuous fun x : ℝ ↦ √(1 + x ^ 2)).comp_aestronglyMeasurable
      hh.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simpa [add_comm] using (abs_le.1 (abs_sqrt_one_add_sq_sub_le 0 (h ω))).2

/-- **Transforms are controlled by the growth of `√(1 + f²)`.** Let `f` be a martingale for a finite
measure, `v` predictable with `|v| ≤ c`, `1 ≤ c`, and `0 ≤ r`. Let `p` be the measure of the event
that `|f_k| ≤ K` for all `k < N` while `|∑_{k < n} v_{k+1} (f_{k+1} - f_k)| ≥ r` for some `n ≤ N`.
Then `(√(1 + r²) - 1) p` is at most `5 c √(1 + K²)³` times the mean of
`∑_{k < N} |v_{k+1}| (√(1 + f_{k+1}²) - √(1 + f_k²))`. -/
theorem mul_measureReal_le_sum_sqrt (hf : Martingale f 𝓖 P)
    (hv : ∀ n, StronglyMeasurable[𝓖 n] (v (n + 1))) {c : ℝ} (hc : 1 ≤ c)
    (hvc : ∀ n ω, |v n ω| ≤ c) (K : ℝ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (√(1 + r ^ 2) - 1) * P.real {ω | (∀ k < N, |f k ω| ≤ K) ∧ ∃ n ≤ N,
        r ≤ |∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω)|}
      ≤ 5 * c * √(1 + K ^ 2) ^ 3 * ∫ ω, ∑ k ∈ Finset.range N,
          |v (k + 1) ω| * (√(1 + f (k + 1) ω ^ 2) - √(1 + f k ω ^ 2)) ∂P := by
  -- the integrand is set to `0` where `|f| > K`
  set u : ℕ → Ω → ℝ := fun n ↦ {ω | |f (n - 1) ω| ≤ K}.indicator (v n) with hu
  have hum (n : ℕ) : StronglyMeasurable[𝓖 n] (u (n + 1)) :=
    (hv n).indicator ((hf.stronglyAdapted n).norm.measurable measurableSet_Iic)
  obtain ⟨w, hwm, hwu, hw⟩ := exists_stopped_transform hf.stronglyAdapted hum r N
  have hwv (n : ℕ) (ω : Ω) : |w n ω| ≤ |v n ω| :=
    (hwu n ω).trans (norm_indicator_le_norm_self (v n) ω)
  set B := √(1 + K ^ 2) with hB
  set C := 5 * c * B ^ 3 with hC
  set g : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, w (k + 1) ω * (f (k + 1) ω - f k ω) with hg
  have hgm (n : ℕ) : StronglyMeasurable[𝓖 n] (g n) :=
    stronglyAdapted_transform hf.stronglyAdapted hwm n
  have hφc : Continuous fun x : ℝ ↦ √(1 + x ^ 2) := by fun_prop
  have hψc : Continuous fun x : ℝ ↦ x / √(1 + x ^ 2) :=
    continuous_id.div hφc fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hΔ (n : ℕ) : Integrable (fun ω ↦ f (n + 1) ω - f n ω) P :=
    (hf.integrable _).sub (hf.integrable _)
  have hgi (n : ℕ) : Integrable (g n) P := integrable_finsetSum _ fun k _ ↦
    (hΔ k).bdd_mul ((hwm k).mono (𝓖.le k)).aestronglyMeasurable
      (.of_forall fun ω ↦ (hwv _ ω).trans (hvc _ ω))
  have hφf (n : ℕ) := integrable_sqrt_one_add_sq (hf.integrable n)
  have hφg (n : ℕ) := integrable_sqrt_one_add_sq (hgi n)
  have hsi (k : ℕ) : Integrable
      (fun ω ↦ |v (k + 1) ω| * (√(1 + f (k + 1) ω ^ 2) - √(1 + f k ω ^ 2))) P :=
    ((hφf _).sub (hφf _)).bdd_mul (c := c)
      ((hv k).mono (𝓖.le k)).norm.aestronglyMeasurable
      (.of_forall fun ω ↦ (abs_abs _).trans_le (hvc _ ω))
  have key (n : ℕ) : ∫ ω, √(1 + g n ω ^ 2) ∂P ≤ P.real univ + C * ∫ ω, ∑ k ∈ Finset.range n,
      |v (k + 1) ω| * (√(1 + f (k + 1) ω ^ 2) - √(1 + f k ω ^ 2)) ∂P := by
    induction n with
    | zero => simp [hg]
    | succ n ih =>
      -- the weight of the increment, which has mean zero
      set Z : Ω → ℝ := fun ω ↦ g n ω / √(1 + g n ω ^ 2) * w (n + 1) ω
        - C * |v (n + 1) ω| * (f n ω / √(1 + f n ω ^ 2)) with hZ
      have hZm : StronglyMeasurable[𝓖 n] Z :=
        ((hψc.comp_stronglyMeasurable (hgm n)).mul (hwm n)).sub
          (((hv n).norm.const_mul C).mul
            (hψc.comp_stronglyMeasurable (hf.stronglyAdapted n)))
      have hZb (ω : Ω) : |Z ω| ≤ c + |C| * c := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, ← Real.sin_arctan]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
            ((hwv _ ω).trans (hvc _ ω))
        · rw [abs_mul, abs_mul, abs_abs, ← Real.sin_arctan]
          exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
            (mul_le_mul_of_nonneg_left (hvc _ ω) (abs_nonneg _))
      have hZ0 := LevyQuadraticSums.integral_mul_increment_eq_zero hf n.le_succ hZm hZb
      have hZi : Integrable (fun ω ↦ Z ω * (f (n + 1) ω - f n ω)) P :=
        (hΔ n).bdd_mul (hZm.mono (𝓖.le n)).aestronglyMeasurable (.of_forall hZb)
      have hstep (ω : Ω) : √(1 + g (n + 1) ω ^ 2) ≤ √(1 + g n ω ^ 2)
          + Z ω * (f (n + 1) ω - f n ω)
          + C * (|v (n + 1) ω| * (√(1 + f (n + 1) ω ^ 2) - √(1 + f n ω ^ 2))) := by
        have e : g (n + 1) ω = g n ω + w (n + 1) ω * (f (n + 1) ω - f n ω) :=
          Finset.sum_range_succ _ _
        have hgap : sqrtGap (g n ω) (g (n + 1) ω)
            ≤ C * (|v (n + 1) ω| * sqrtGap (f n ω) (f (n + 1) ω)) := by
          rw [e]
          by_cases h0 : |f n ω| ≤ K
          swap
          · have h1 : w (n + 1) ω = 0 := abs_eq_zero.1 (le_antisymm ((hwu _ ω).trans_eq (by
              rw [hu, abs_eq_zero]
              exact indicator_of_notMem h0 _)) (abs_nonneg _))
            have h2 := sqrtGap_nonneg (f n ω) (f (n + 1) ω)
            simp only [h1, zero_mul, add_zero, sqrtGap, sub_self, mul_zero]
            rw [sqrtGap] at h2
            positivity
          · have hfB : √(1 + f n ω ^ 2) ≤ B := by
              rw [hB, ← sq_abs (f n ω)]
              gcongr
            have h1 := sqrtGap_mul_le hfB ((hwv (n + 1) ω).trans (hvc _ ω)) hc (g n ω)
              (f (n + 1) ω - f n ω)
            rw [add_sub_cancel] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hwv _ ω)
              (sqrtGap_nonneg (f n ω) (f (n + 1) ω))) (by positivity))
        simp only [sqrtGap] at hgap
        rw [e] at hgap ⊢
        simp only [hZ]
        linear_combination hgap
      have hgZ : Integrable
          (fun ω ↦ √(1 + g n ω ^ 2) + Z ω * (f (n + 1) ω - f n ω)) P := (hφg n).add hZi
      calc ∫ ω, √(1 + g (n + 1) ω ^ 2) ∂P
          ≤ ∫ ω, (√(1 + g n ω ^ 2) + Z ω * (f (n + 1) ω - f n ω)
            + C * (|v (n + 1) ω| * (√(1 + f (n + 1) ω ^ 2) - √(1 + f n ω ^ 2)))) ∂P :=
            integral_mono (hφg _) (hgZ.add ((hsi n).const_mul C)) hstep
        _ = ∫ ω, √(1 + g n ω ^ 2) ∂P
            + C * ∫ ω, |v (n + 1) ω| * (√(1 + f (n + 1) ω ^ 2) - √(1 + f n ω ^ 2)) ∂P := by
            rw [integral_add hgZ ((hsi n).const_mul C),
              integral_add (hφg n) hZi, hZ0, add_zero, integral_const_mul]
        _ ≤ _ := by
            simp only [Finset.sum_range_succ]
            rw [integral_add (integrable_finsetSum _ fun k _ ↦ hsi k) (hsi n), mul_add]
            linarith
  -- Markov's inequality for the transform by `w`
  set A : Set Ω := {ω | r ≤ |g N ω|} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const ((hgm N).mono (𝓖.le N)).norm.measurable
  have h1 : (√(1 + r ^ 2) - 1) * P.real A ≤ ∫ ω, (√(1 + g N ω ^ 2) - 1) ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hAm]
    refine integral_mono ((integrable_const _).indicator hAm)
      ((hφg N).sub (integrable_const 1)) fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, ← sq_abs (g N ω)]
      gcongr
      exact hω
    · rw [indicator_of_notMem hω, sub_nonneg]
      exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  rw [integral_sub (hφg N) (integrable_const 1), integral_const, smul_eq_mul, mul_one] at h1
  have h2 : (√(1 + r ^ 2) - 1) * P.real {ω | (∀ k < N, |f k ω| ≤ K) ∧ ∃ n ≤ N,
      r ≤ |∑ k ∈ Finset.range n, v (k + 1) ω * (f (k + 1) ω - f k ω)|}
      ≤ (√(1 + r ^ 2) - 1) * P.real A := by
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω ⟨hK, n, hn, h⟩ ↦ hw ω ⟨n, hn, ?_⟩)
      (sub_nonneg.2 (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg r))))
    refine h.trans_eq (congrArg abs (Finset.sum_congr rfl fun k hk ↦ ?_))
    rw [hu]
    simp only [Nat.add_sub_cancel]
    rw [indicator_of_mem (hK k ((Finset.mem_range.1 hk).trans_le hn))]
  linarith [key N]

end Discrete

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### Martingales -/

/-- For a martingale with right-continuous paths and a finite measure, the supremum up to `T` is
bounded in probability. -/
theorem exists_measure_lt_supUpTo_le [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (M · ω)) (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ≥0, P {ω | K < supUpTo T M ω} ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨0, le_top⟩
  set I : ℝ≥0∞ := ENNReal.ofReal (∫ ω, ‖M T ω‖ ∂P) with hI
  set K : ℝ≥0 := (I / ε).toNNReal + 1 with hK
  have hKI : I ≤ K * ε := by
    rw [← ENNReal.div_le_iff hε.ne' hε', hK, ENNReal.coe_add,
      ENNReal.coe_toNNReal (ENNReal.div_ne_top ENNReal.ofReal_ne_top hε.ne')]
    exact le_self_add
  have hset : {ω | (K : ℝ≥0∞) ≤ ⨆ i : Iic T, ENNReal.ofReal ‖M i ω‖} = {ω | K ≤ supUpTo T M ω} := by
    simp only [ofReal_norm, supUpTo]
  have h := maximal_ineq_ennreal hM.submartingale_norm (fun _ _ ↦ norm_nonneg _) K T
    fun ω ↦ (hc ω).continuous_comp continuous_norm
  rw [hset] at h
  have h1 : (K : ℝ≥0∞) * P {ω | K ≤ supUpTo T M ω} ≤ I := by
    calc (K : ℝ≥0∞) * P {ω | K ≤ supUpTo T M ω}
        = ENNReal.ofReal (K * P.real {ω | K ≤ supUpTo T M ω}) := by
          rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_measureReal]
      _ ≤ I := ENNReal.ofReal_le_ofReal (h.trans (setIntegral_le_integral
          (hM.integrable T).norm (.of_forall fun _ ↦ norm_nonneg _)))
  have hK0 : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (by positivity)
  refine ⟨K, (measure_mono fun ω hω ↦
    (show (K : ℝ≥0∞) < supUpTo T M ω from hω).le).trans
    ((ENNReal.mul_le_mul_iff_right hK0 ENNReal.coe_ne_top).1 (h1.trans hKI))⟩

section Martingale

variable [IsFiniteMeasure P] (hM : Martingale M 𝓕 P) (hc : ∀ ω, IsRightContinuous (M · ω))

include hM in
/-- For a martingale `M` and a finite measure the process `√(1 + M²)` is a submartingale. -/
theorem submartingale_sqrt_one_add_sq : Submartingale (fun t ω ↦ √(1 + M t ω ^ 2)) 𝓕 P :=
  hM.submartingale_convex_comp (φ := fun x ↦ √(1 + x ^ 2)) convexOn_sqrt_one_add_sq
    (by fun_prop) fun t ↦ integrable_sqrt_one_add_sq (hM.integrable t)

variable {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hν : @IsFiniteMeasure _ 𝓕.predictable ν)
  (h : ∀ V : SimpleProcess ℝ 𝓕,
    ∫ z, V z.1 z.2 ∂ν = ∫ ω, simpleInt V (fun t ω ↦ √(1 + M t ω ^ 2)) T ω ∂P)

include hM hc hν h

/-- **The inequality behind the control measure.** Let `M` be a martingale with right-continuous
paths and `ν` the Doléans measure of `√(1 + M²)` on `[0, T]`. For simple `V` with `|V| ≤ c`, where
`1 ≤ c`, and `r > 0`, the probability that `sup_{t ≤ T} |∫₀ᵗ V dM| > r` is at most the probability
that `sup_{t ≤ T} |M_t| > K` plus `5 c √(1 + K²)³ / (√(1 + r²) - 1)` times `∫ |V| dν`. -/
theorem measure_lt_supUpTo_simpleInt_le {c : ℝ} (hc1 : 1 ≤ c) (K : ℝ≥0) {r : ℝ} (hr : 0 < r)
    (V : SimpleProcess ℝ 𝓕) (hV : ∀ t ω, |V t ω| ≤ c) :
    P {ω | ENNReal.ofReal r < supUpTo T (simpleInt V M) ω} ≤ P {ω | K < supUpTo T M ω}
      + ENNReal.ofReal (5 * c * √(1 + (K : ℝ) ^ 2) ^ 3 / (√(1 + r ^ 2) - 1))
        * ∫⁻ z, ‖V z.1 z.2‖ₑ ∂ν := by
  classical
  set A := 5 * c * √(1 + (K : ℝ) ^ 2) ^ 3 with hA
  have hr1 : 0 < √(1 + r ^ 2) - 1 := sub_pos.2 (Real.lt_sqrt zero_le_one |>.2 (by nlinarith))
  -- `|V|` is a simple process
  obtain ⟨W, hW⟩ := exists_simpleProcess_comp V (g := fun x ↦ min |x| c)
    (measurable_id.norm.min measurable_const) (by simp; linarith) (c := c) fun x ↦ by
      rw [abs_of_nonneg (le_min (abs_nonneg x) (by linarith))]
      exact min_le_right _ _
  have hWV (t : ℝ≥0) (ω : Ω) : W t ω = |V t ω| := (hW t ω).trans (min_eq_left (hV t ω))
  have hWν : ∫⁻ z, ‖V z.1 z.2‖ₑ ∂ν = ENNReal.ofReal (∫ z, W z.1 z.2 ∂ν) := by
    have hWi : Integrable (fun z : ℝ≥0 × Ω ↦ W z.1 z.2) ν :=
      .of_bound W.isStronglyPredictable.aestronglyMeasurable c (.of_forall fun z ↦ by
        rw [hWV, Real.norm_eq_abs, abs_abs]
        exact hV _ _)
    rw [ofReal_integral_eq_lintegral_ofReal hWi (.of_forall fun z ↦ by
      exact (abs_nonneg _).trans_eq (hWV z.1 z.2).symm)]
    exact lintegral_congr fun z ↦ by rw [hWV, Real.eNorm_eq_ofReal_abs]
  refine measure_lt_supUpTo_le (fun ω ↦ isRightContinuous_simpleInt V (hc ω)) fun D ↦ ?_
  obtain ⟨t, N, hg⟩ := exists_isGrid (endpoints V ∪ endpoints W ∪ D) T
  have hVE : endpoints V ⊆ endpoints V ∪ endpoints W ∪ D :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hWE : endpoints W ⊆ endpoints V ∪ endpoints W ∪ D :=
    Finset.subset_union_right.trans Finset.subset_union_left
  set F : Set Ω := {ω | (∀ k < N, |M (t k) ω| ≤ K) ∧ ∃ n ≤ N, r ≤
    |∑ k ∈ Finset.range n, V (t (k + 1)) ω * (M (t (k + 1)) ω - M (t k) ω)|} with hF
  have hmain := mul_measureReal_le_sum_sqrt (hM.indexComap hg.mono) (v := fun n ↦ V (t n))
    (hg.stronglyMeasurable hVE) hc1 (fun n ω ↦ hV _ ω) K N hr.le
  simp only [Function.comp_apply] at hmain
  have hsum : ∫ ω, ∑ k ∈ Finset.range N, |V (t (k + 1)) ω|
      * (√(1 + M (t (k + 1)) ω ^ 2) - √(1 + M (t k) ω ^ 2)) ∂P = ∫ z, W z.1 z.2 ∂ν := by
    rw [h, ← hg.eq_of_le N le_rfl]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [hg.simpleInt_eq hWE, hWV]
  rw [hsum] at hmain
  have hPF : P F ≤ ENNReal.ofReal (A / (√(1 + r ^ 2) - 1)) * ∫⁻ z, ‖V z.1 z.2‖ₑ ∂ν := by
    rw [hWν, ← ENNReal.ofReal_mul (by positivity), ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hr1, mul_comm]
    exact hmain
  refine (measure_mono ?_).trans
    ((measure_union_le {ω | K < supUpTo T M ω} F).trans (add_le_add le_rfl hPF))
  rintro ω ⟨s, hs, hsT, hrs⟩
  by_cases hK : K < supUpTo T M ω
  · exact .inl hK
  refine .inr ⟨fun k _ ↦ ?_, ?_⟩
  · have h1 := (enorm_le_supUpTo M (hg.le k) ω).trans (not_lt.1 hK)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff K.coe_nonneg).1 h1
  · obtain ⟨n, hn, rfl⟩ := hg.exists_eq (Finset.mem_union_right _ hs) hsT
    refine ⟨n, hn, ?_⟩
    rw [Real.eNorm_eq_ofReal_abs, hg.simpleInt_eq hVE] at hrs
    exact (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top |>.1 hrs).le.trans' (by
      rw [ENNReal.toReal_ofReal hr.le])

/-- **The Doléans measure of `√(1 + M²)` controls `M`.** -/
theorem isControlMeasure_of_martingale : IsControlMeasure 𝓕 P M T ν := by
  refine ⟨hν, fun c ε hε ↦ ?_⟩
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨1, one_pos, fun _ _ _ ↦ le_top⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hr : 0 < (ε / 2).toReal := ENNReal.toReal_pos hε2.ne' (ENNReal.div_ne_top hε' two_ne_zero)
  obtain ⟨K, hK⟩ := exists_measure_lt_supUpTo_le hM hc T hε2
  set r := (ε / 2).toReal with hrdef
  set a := ENNReal.ofReal (5 * max c 1 * √(1 + (K : ℝ) ^ 2) ^ 3 / (√(1 + r ^ 2) - 1)) with ha
  refine ⟨ε / 2 / (a + 1), ENNReal.div_pos hε2.ne' (by finiteness), fun V hV hVδ ↦ ?_⟩
  have h1 := measure_lt_supUpTo_simpleInt_le hM hc hν h (le_max_right c 1) K hr V
    fun t ω ↦ (hV t ω).trans (le_max_left c 1)
  calc P {ω | ε ≤ supUpTo T (simpleInt V M) ω}
      ≤ P {ω | ENNReal.ofReal r < supUpTo T (simpleInt V M) ω} := measure_mono fun ω hω ↦ by
        rw [mem_ofPred_eq, hrdef, ENNReal.ofReal_toReal (ENNReal.div_ne_top hε' two_ne_zero)]
        exact (ENNReal.half_lt_self hε.ne' hε').trans_le hω
    _ ≤ ε / 2 + (a + 1) * (ε / 2 / (a + 1)) :=
        h1.trans (add_le_add hK (mul_le_mul' le_self_add hVδ))
    _ ≤ ε / 2 + ε / 2 := by gcongr; exact ENNReal.mul_div_le
    _ = ε := ENNReal.add_halves ε

omit hν h in
/-- **A martingale with right-continuous paths has a control measure on each `[0, T]`**, for a
finite measure and any filtration. -/
theorem exists_isControlMeasure_of_martingale (T : ℝ≥0) : ∃ ν, IsControlMeasure 𝓕 P M T ν := by
  obtain ⟨ν, hν, h⟩ := exists_doleans_measure (submartingale_sqrt_one_add_sq hM)
    (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun ω ↦ (hc ω).continuous_comp (by fun_prop : Continuous fun x : ℝ ↦ √(1 + x ^ 2))) T
  exact ⟨ν, isControlMeasure_of_martingale hM hc hν h⟩

end Martingale

/-! ### Local martingales -/

/-- A càdlàg local martingale has a control measure on each `[0, T]`, for a finite measure and any
filtration. -/
theorem exists_isControlMeasure_of_isLocalMartingale [IsFiniteMeasure P]
    (hM : IsLocalMartingale M 𝓕 P) (T : ℝ≥0) :
    ∃ ν, IsControlMeasure 𝓕 P M T ν :=
  exists_isControlMeasure_of_locally (hM.mono fun _ hY ↦
    exists_isControlMeasure_of_martingale hY.1 fun ω ↦ (hY.2 ω).isRightContinuous) T

/-- **Every adapted local martingale which is càdlàg at every path is an integrator**, for a finite
measure and any filtration. -/
theorem isIntegrator_of_isLocalMartingale [IsFiniteMeasure P] (hM : IsLocalMartingale M 𝓕 P)
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) : IsIntegrator 𝓕 P M :=
  ⟨ha, hc, exists_isControlMeasure_of_isLocalMartingale hM⟩

end MathFinLib
