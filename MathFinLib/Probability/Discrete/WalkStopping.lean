/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Discrete.DiscreteStoppingValue
public import MathFinLib.Probability.Laws.ConvolutionPower
public import MathFinLib.Probability.Laws.UniformWeakConvergence

/-!
# Optimal stopping of random walks with converging increments

A walk moves at the date `i` by an increment of law `κ i`, independent of the past, and stopping at
the date `i` in the state `x` pays `Z i x`. The value of the stopping problem is computed by the
backward recursion `V i x = max (Z i x) (∫ V (i + 1) (x + y) dκ i(y))`.

Let now the walk depend on `n`: its steps have the law `ν n` and last the time `h n → 0`, and the
walk after about `t / h n` steps has in the limit the law `μ t`. Let the reward `F t x` be bounded
and uniformly continuous, and let the values of the limit, stopped only at the dates of a grid,
converge as the mesh tends to `0`. Then the values of stopping the walks before the time `T`
converge to the same limit, uniformly in the starting point. `IndependentIncrements` identifies it
as the value of stopping the limit process at any time. Convergence of the laws of the paths does
not give this at once, because a stopping rule may use all that is known. The proof compares three
recursions.

* **The walk and the walk on a coarse grid.** Allow stopping only at the dates of a coarse grid. The
  value falls by at most `ε`, the largest expected loss from waiting until the next date of the
  grid. The losses at different dates do not add up, since the walk is stopped once.
* **One grid, `n → ∞`.** The recursion on the grid has a fixed number of steps, and in each step the
  law of the increment converges weakly. This is uniform in the state
  (`tendstoUniformly_integral_of_uniformEquicontinuous`).
* **Finer grids.** The values of the limit on the grid do not depend on `n`. So any limit of them
  as the mesh tends to `0` is the limit of the values of the walks.

The limit laws `μ t` are given by their characteristic functions `exp (t ψ ξ)`, and the walks by the
condition `(φ_{ν n}(ξ) - 1) / h n → ψ ξ`.

## Main definitions

* `walkStoppingValue κ Z m i x`: the value in the state `x` at the date `i` with `m` dates left.

## Main results

* `snellEnvelopeAux_ae_eq_walkStoppingValue`, `stoppingValue_eq_walkStoppingValue`: the recursion
  computes the Snell envelope and the stopping value of every adapted process whose increments are
  independent of the past with the laws `κ i`.
* `continuous_walkStoppingValue`: it is continuous in the state for bounded continuous rewards.
* `walkStoppingValue_convPow_le` and `walkStoppingValue_le_convPow_add`: the value on a coarse grid
  is at most the value, and at least the value minus the largest expected loss from waiting until
  the next date of the grid.
* `tendstoUniformly_walkStoppingValue`: for a fixed number of dates, weak convergence of the
  increments and uniform convergence of the rewards give uniform convergence of the values.
* `tendstoUniformly_walkStoppingValue_of_grid`: the values of the walks converge uniformly to any
  pointwise limit of the values on finer and finer grids.

## References

* [K. Amin and A. Khanna, *Convergence of American option values from discrete- to continuous-time
  financial models*][AminKhanna1994]
* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

optimal stopping, random walk, independent increments, backward recursion, Bermudan approximation,
weak convergence, triangular array, MSC 60G40, MSC 60F05, MSC 49L20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

/-- **The value of stopping a walk.** The state moves at the date `i` by an increment of law `κ i`,
and stopping there in the state `x` pays `Z i x`. `walkStoppingValue κ Z m i x` is the value in the
state `x` at the date `i` when the walk has to be stopped at the date `i + m` at the latest.

With Gaussian increments (`BlackScholes.AmericanPut.Stopping.gaussianStepLaw`) this is the Bellman
recursion of the put on a grid of dates (`brownianGridPrice`). With the two-point increments of the
Cox–Ross–Rubinstein tree it is the Bellman price `americanPrice` in the log price, after discounting
(`exp_mul_americanPrice_crr_eq_walkStoppingValue`). -/
noncomputable def walkStoppingValue (κ : ℕ → Measure ℝ) (Z : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i => Z i
  | m + 1, i => fun x ↦ max (Z i x) (∫ y, walkStoppingValue κ Z m (i + 1) (x + y) ∂κ i)

section Basic

variable {κ : ℕ → Measure ℝ} {Z Z' : ℕ → ℝ → ℝ} {C : ℝ}

/-- The value is at least the reward for stopping now. -/
theorem le_walkStoppingValue (κ : ℕ → Measure ℝ) (Z : ℕ → ℝ → ℝ) (m i : ℕ) (x : ℝ) :
    Z i x ≤ walkStoppingValue κ Z m i x := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_left _ _

/-- The value sees only the rewards from the date `i` to the date `i + m`. -/
theorem walkStoppingValue_congr {m i : ℕ} (h : ∀ j, i ≤ j → j ≤ i + m → Z j = Z' j) :
    walkStoppingValue κ Z m i = walkStoppingValue κ Z' m i := by
  induction m generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ m ih =>
    have h1 := ih (i := i + 1) fun j hj hj' ↦ h j (by omega) (by omega)
    simp only [walkStoppingValue, h i le_rfl (by omega), h1]

theorem measurable_walkStoppingValue [∀ i, SFinite (κ i)] (hZ : ∀ i, Measurable (Z i)) (m i : ℕ) :
    Measurable (walkStoppingValue κ Z m i) := by
  induction m generalizing i with
  | zero => exact hZ i
  | succ m ih =>
    exact (hZ i).max (((ih (i + 1)).comp measurable_add).stronglyMeasurable.integral_prod_right'
      (ν := κ i)).measurable

variable [∀ i, IsProbabilityMeasure (κ i)]

theorem abs_walkStoppingValue_le (hC : ∀ i x, |Z i x| ≤ C) (m i : ℕ) (x : ℝ) :
    |walkStoppingValue κ Z m i x| ≤ C := by
  induction m generalizing i x with
  | zero => exact hC i x
  | succ m ih =>
    have h1 : ‖∫ y, walkStoppingValue κ Z m (i + 1) (x + y) ∂κ i‖ ≤ C := by
      simpa using norm_integral_le_of_norm_le_const (μ := κ i)
        (f := fun y ↦ walkStoppingValue κ Z m (i + 1) (x + y)) (C := C)
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (ih (i + 1) (x + y)))
    exact abs_max_le_max_abs_abs.trans (max_le (hC i x) h1)

theorem integrable_walkStoppingValue (hZ : ∀ i, Measurable (Z i)) (hC : ∀ i x, |Z i x| ≤ C)
    (m i : ℕ) (x : ℝ) (P : Measure ℝ) [IsFiniteMeasure P] :
    Integrable (fun y ↦ walkStoppingValue κ Z m i (x + y)) P :=
  .of_bound ((measurable_walkStoppingValue hZ m i).comp
    (measurable_const_add x)).aestronglyMeasurable C
    (ae_of_all _ fun y ↦ abs_walkStoppingValue_le hC m i (x + y))

/-- A shift of the state which changes each reward by at most `ε` changes the value by at most
`ε`. -/
theorem abs_walkStoppingValue_add_sub_le (hZ : ∀ i, Measurable (Z i)) (hC : ∀ i x, |Z i x| ≤ C)
    {a ε : ℝ} (h : ∀ i x, |Z i (x + a) - Z i x| ≤ ε) (m i : ℕ) (x : ℝ) :
    |walkStoppingValue κ Z m i (x + a) - walkStoppingValue κ Z m i x| ≤ ε := by
  induction m generalizing i x with
  | zero => exact h i x
  | succ m ih =>
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h i x) ?_)
    rw [← integral_sub (integrable_walkStoppingValue hZ hC m _ _ _)
      (integrable_walkStoppingValue hZ hC m _ _ _)]
    have h1 : ∀ᵐ y ∂κ i, ‖walkStoppingValue κ Z m (i + 1) (x + a + y) -
        walkStoppingValue κ Z m (i + 1) (x + y)‖ ≤ ε :=
      ae_of_all _ fun y ↦ by rw [add_right_comm]; exact ih (i + 1) (x + y)
    simpa using norm_integral_le_of_norm_le_const h1

theorem uniformContinuous_walkStoppingValue (hZ : UniformEquicontinuous Z)
    (hC : ∀ i x, |Z i x| ≤ C) (m i : ℕ) : UniformContinuous (walkStoppingValue κ Z m i) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformEquicontinuous_iff.1 hZ (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  have h1 := abs_walkStoppingValue_add_sub_le (κ := κ) (a := a - b)
    (fun i ↦ (hZ.uniformContinuous i).continuous.measurable) hC
    (fun i x ↦ (h (x + (a - b)) x (by simpa [Real.dist_eq] using hab) i).le) m i b
  rw [add_sub_cancel] at h1
  rw [Real.dist_eq]
  linarith

/-- The value is a continuous function of the state if the rewards are bounded and continuous. -/
theorem continuous_walkStoppingValue (hZ : ∀ i, Continuous (Z i)) (hC : ∀ i x, |Z i x| ≤ C)
    (m i : ℕ) : Continuous (walkStoppingValue κ Z m i) := by
  induction m generalizing i with
  | zero => exact hZ i
  | succ m ih =>
    exact (hZ i).max (continuous_of_dominated (bound := fun _ ↦ C)
      (fun x ↦ ((ih (i + 1)).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦
        (Real.norm_eq_abs _).trans_le (abs_walkStoppingValue_le hC m (i + 1) (x + y)))
      (integrable_const C)
      (ae_of_all _ fun y ↦ (ih (i + 1)).comp (continuous_id.add continuous_const)))

section Snell

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓖 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}

/-- **The Snell recursion of a walk is the recursion in the state.** Let `Y` be adapted to a
filtration in discrete time, and let its increments have the laws `κ i` and be independent of the
past. For bounded measurable rewards `Z i`, the Snell recursion of `Z i (Y i)` at the date `i` with
`m` dates left is `walkStoppingValue κ Z m i` at `Y i`, almost surely. -/
theorem snellEnvelopeAux_ae_eq_walkStoppingValue (hY : Adapted 𝓖 Y)
    (hind : ∀ i, Indep (MeasurableSpace.comap (Y (i + 1) - Y i) inferInstance) (𝓖 i) P)
    (hlaw : ∀ i, HasLaw (Y (i + 1) - Y i) (κ i) P)
    (hZ : ∀ i, Measurable (Z i)) (hC : ∀ i x, |Z i x| ≤ C) (m i : ℕ) :
    snellEnvelopeAux P 𝓖 univ (fun i ω ↦ Z i (Y i ω)) m i
      =ᵐ[P] fun ω ↦ walkStoppingValue κ Z m i (Y i ω) := by
  induction m generalizing i with
  | zero => exact ae_eq_rfl
  | succ m ih =>
    rw [snellEnvelopeAux_succ_of_mem (mem_univ i)]
    have hV := measurable_walkStoppingValue (κ := κ) hZ m (i + 1)
    have h1 := condExp_congr_ae (m := 𝓖 i) (ih (i + 1))
    have h2 := condExp_comp_prodMk_of_indep (P := P) (𝓖.le i) (hY i) (hlaw i).aemeasurable
      (hind i) (g := fun p ↦ walkStoppingValue κ Z m (i + 1) (p.1 + p.2))
      (hV.comp measurable_add).stronglyMeasurable
      (.of_bound ((hV.comp measurable_add).comp_aemeasurable (((hY i).mono (𝓖.le i)
        le_rfl).aemeasurable.prodMk (hlaw i).aemeasurable)).aestronglyMeasurable C
        (ae_of_all _ fun ω ↦ abs_walkStoppingValue_le hC m _ _))
    simp only [Pi.sub_apply, add_sub_cancel, (hlaw i).map_eq] at h2
    filter_upwards [h1, h2] with ω h1 h2
    simp only [walkStoppingValue, h1, h2]

/-- **The recursion computes the stopping value.** Let `Y` be adapted to a filtration in discrete
time, start at `x` almost surely, and let its increments have the laws `κ i` and be independent of
the past. For bounded measurable rewards `Z i`, the value of stopping `Z i (Y i)` with the horizon
`N` is `walkStoppingValue κ Z N 0 x`. -/
theorem stoppingValue_eq_walkStoppingValue {x : ℝ} (hY : Adapted 𝓖 Y)
    (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (hind : ∀ i, Indep (MeasurableSpace.comap (Y (i + 1) - Y i) inferInstance) (𝓖 i) P)
    (hlaw : ∀ i, HasLaw (Y (i + 1) - Y i) (κ i) P)
    (hZ : ∀ i, Measurable (Z i)) (hC : ∀ i x, |Z i x| ≤ C) (N : ℕ) :
    stoppingValue P 𝓖 (fun i ω ↦ Z i (Y i ω)) N = walkStoppingValue κ Z N 0 x := by
  have hYm (i : ℕ) : Measurable (Y i) := (hY i).mono (𝓖.le i) le_rfl
  rw [stoppingValue_eq_integral_snellEnvelope (Z := fun i ω ↦ Z i (Y i ω))
    (fun i ↦ (hZ i).comp (hY i)) fun i ↦
      .of_bound ((hZ i).comp (hYm i)).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC i _)]
  have h1 : snellEnvelope P 𝓖 univ (fun i ω ↦ Z i (Y i ω)) N 0
      =ᵐ[P] fun _ ↦ walkStoppingValue κ Z N 0 x := by
    filter_upwards [snellEnvelopeAux_ae_eq_walkStoppingValue hY hind hlaw hZ hC N 0, h0]
      with ω h1 h2
    rw [← h2]
    exact h1
  rw [integral_congr_ae h1]
  simp

end Snell

end Basic

section Grid

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {Z : ℕ → ℝ → ℝ} {C ε : ℝ}

/-- **Waiting is allowed.** The expected value after `j` further steps is at most the value now. -/
theorem integral_walkStoppingValue_convPow_le (hZ : ∀ i, Measurable (Z i))
    (hC : ∀ i x, |Z i x| ≤ C) (j r l : ℕ) (x : ℝ) :
    ∫ y, walkStoppingValue (fun _ ↦ ν) Z r (l + j) (x + y) ∂convPow ν j ≤
      walkStoppingValue (fun _ ↦ ν) Z (j + r) l x := by
  induction j generalizing l x with
  | zero => simp [convPow]
  | succ j ih =>
    rw [show l + (j + 1) = l + 1 + j by omega, show j + 1 + r = j + r + 1 by omega,
      integral_convPow_succ (measurable_walkStoppingValue hZ r _) (abs_walkStoppingValue_le hC r _)]
    exact le_max_of_le_right (integral_mono
      (integrable_integral_convPow (measurable_walkStoppingValue hZ r _)
        (abs_walkStoppingValue_le hC r _) j x)
      (integrable_walkStoppingValue hZ hC _ _ x ν) fun y ↦ ih (l + 1) (x + y))

/-- **Waiting for one fixed date.** Let `W` bound the value at the date `l + j` up to `ε`, and at
each date from `l` to `l + j` let the reward be at most the expectation of `W` at the date `l + j`,
plus `ε`. Then the value at the date `l` is at most the expectation of `W` at the date `l + j`, plus
the same `ε`. -/
theorem walkStoppingValue_le_integral_convPow_add (hZ : ∀ i, Measurable (Z i))
    (hC : ∀ i x, |Z i x| ≤ C) {W : ℝ → ℝ} {D : ℝ} (hWm : Measurable W) (hWD : ∀ x, |W x| ≤ D)
    {j r l : ℕ} (hW : ∀ x, walkStoppingValue (fun _ ↦ ν) Z r (l + j) x ≤ W x + ε)
    (hwait : ∀ i ≤ j, ∀ x, Z (l + i) x ≤ ∫ y, W (x + y) ∂convPow ν (j - i) + ε) (x : ℝ) :
    walkStoppingValue (fun _ ↦ ν) Z (j + r) l x ≤ ∫ y, W (x + y) ∂convPow ν j + ε := by
  induction j generalizing l x with
  | zero => simpa [convPow] using hW x
  | succ j ih =>
    rw [show j + 1 + r = j + r + 1 by omega]
    refine max_le (by simpa using hwait 0 (by omega) x) ?_
    have h1 (y : ℝ) := ih (l := l + 1) (fun x ↦ by simpa [add_assoc, add_comm 1 j] using hW x)
      (fun i hi x ↦ by
        simpa [add_assoc, add_comm 1 i] using hwait (i + 1) (by omega) x) (x + y)
    rw [integral_convPow_succ hWm hWD]
    have h2 := integrable_integral_convPow (ν := ν) hWm hWD j x
    refine (integral_mono (integrable_walkStoppingValue hZ hC _ _ x ν)
      (h2.add (integrable_const ε)) h1).trans_eq ?_
    simp [integral_add h2 (integrable_const ε)]

variable {k : ℕ → ℕ}

/-- **Fewer dates, a smaller value.** Let `k` be a nondecreasing sequence of dates. Stopping only at
the dates `k i, …, k (i + m)` is worth at most as much as stopping at any date between them. -/
theorem walkStoppingValue_convPow_le (hk : Monotone k) (hZ : ∀ i, Measurable (Z i))
    (hC : ∀ i x, |Z i x| ≤ C) (m i : ℕ) (x : ℝ) :
    walkStoppingValue (fun i ↦ convPow ν (k (i + 1) - k i)) (fun i ↦ Z (k i)) m i x ≤
      walkStoppingValue (fun _ ↦ ν) Z (k (i + m) - k i) (k i) x := by
  induction m generalizing i x with
  | zero => exact le_walkStoppingValue _ Z _ (k i) x
  | succ m ih =>
    refine max_le (le_walkStoppingValue _ Z _ (k i) x) ?_
    rw [show i + (m + 1) = i + 1 + m by omega]
    have h1 := hk (show i ≤ i + 1 by omega)
    have h2 := hk (show i + 1 ≤ i + 1 + m by omega)
    have h3 := integral_walkStoppingValue_convPow_le (ν := ν) hZ hC (k (i + 1) - k i)
      (k (i + 1 + m) - k (i + 1)) (k i) x
    rw [show k i + (k (i + 1) - k i) = k (i + 1) by omega,
      show k (i + 1) - k i + (k (i + 1 + m) - k (i + 1)) = k (i + 1 + m) - k i by omega] at h3
    exact (integral_mono
      (integrable_walkStoppingValue (fun i ↦ hZ (k i)) (fun i ↦ hC (k i)) _ _ x _)
      (integrable_walkStoppingValue hZ hC _ _ x _) fun y ↦ ih (i + 1) (x + y)).trans h3

/-- **The loss from stopping only on a grid.** Let `k` be a nondecreasing sequence of dates, and let
waiting until the next date `k (i + 1)` cost at most `ε` in expectation. Then the value is at most
the value of stopping only at the dates `k i, …, k (i + m)`, plus `ε`. The number of dates does not
enter. -/
theorem walkStoppingValue_le_convPow_add (hk : Monotone k) (hZ : ∀ i, Measurable (Z i))
    (hC : ∀ i x, |Z i x| ≤ C) (hwait : ∀ i l, k i ≤ l → l ≤ k (i + 1) → ∀ x,
      Z l x ≤ ∫ y, Z (k (i + 1)) (x + y) ∂convPow ν (k (i + 1) - l) + ε) (m i : ℕ) (x : ℝ) :
    walkStoppingValue (fun _ ↦ ν) Z (k (i + m) - k i) (k i) x ≤
      walkStoppingValue (fun i ↦ convPow ν (k (i + 1) - k i)) (fun i ↦ Z (k i)) m i x + ε := by
  have hε : 0 ≤ ε := by simpa [convPow] using hwait 0 (k 1) (hk zero_le_one) le_rfl 0
  induction m generalizing i x with
  | zero => simpa [walkStoppingValue] using hε
  | succ m ih =>
    have h1 := hk (show i ≤ i + 1 by omega)
    have h2 := hk (show i + 1 ≤ i + 1 + m by omega)
    have hZk (i : ℕ) : Measurable (Z (k i)) := hZ (k i)
    have hCk (i : ℕ) : ∀ x, |Z (k i) x| ≤ C := hC (k i)
    have h3 := walkStoppingValue_le_integral_convPow_add (ν := ν) (ε := ε) hZ hC
      (measurable_walkStoppingValue (κ := fun i ↦ convPow ν (k (i + 1) - k i)) hZk m (i + 1))
      (abs_walkStoppingValue_le hCk m (i + 1)) (j := k (i + 1) - k i)
      (r := k (i + 1 + m) - k (i + 1)) (l := k i)
      (fun x ↦ by rw [show k i + (k (i + 1) - k i) = k (i + 1) by omega]; exact ih (i + 1) x)
      (fun j hj x ↦ by
        refine (hwait i (k i + j) (by omega) (by omega) x).trans ?_
        rw [show k (i + 1) - (k i + j) = k (i + 1) - k i - j by omega]
        gcongr ?_ + ε
        exact integral_mono (.of_bound ((hZk (i + 1)).comp
          (measurable_const_add x)).aestronglyMeasurable C (ae_of_all _ fun y ↦ hCk _ _))
          (integrable_walkStoppingValue hZk hCk _ _ x _) fun y ↦
            le_walkStoppingValue _ (fun i ↦ Z (k i)) m (i + 1) (x + y)) x
    rw [show k (i + 1) - k i + (k (i + 1 + m) - k (i + 1)) = k (i + 1 + m) - k i by omega,
      show i + 1 + m = i + (m + 1) by omega] at h3
    refine h3.trans ?_
    gcongr
    exact le_max_right _ _

end Grid

section Limit

variable {α : Type*} {l : Filter α}

/-- The translates of a uniformly continuous reward, at any dates and from any states, are uniformly
equicontinuous. -/
theorem uniformEquicontinuous_reward_add {T κ : Type*} [PseudoMetricSpace T] {F : T → ℝ → ℝ}
    (hF : UniformContinuous (Function.uncurry F)) (t : κ → T) (x : κ → ℝ) :
    UniformEquicontinuous fun k y ↦ F (t k) (x k + y) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hF ε hε
  exact ⟨δ, hδ, fun y y' hy k ↦ h (a := (t k, x k + y)) (b := (t k, x k + y'))
    (by simpa [Prod.dist_eq] using hy)⟩

/-- **A fixed number of dates.** Let the laws of the increments converge weakly at each date and the
rewards uniformly in the state. If the rewards are measurable with a common bound, and the limits
are uniformly equicontinuous, then the values converge uniformly in the state. -/
theorem tendstoUniformly_walkStoppingValue {κ : α → ℕ → ProbabilityMeasure ℝ}
    {κ₀ : ℕ → ProbabilityMeasure ℝ} (hκ : ∀ i, Tendsto (fun a ↦ κ a i) l (𝓝 (κ₀ i)))
    {Z : α → ℕ → ℝ → ℝ} {Z₀ : ℕ → ℝ → ℝ} {C : ℝ} (hZ : ∀ a i, Measurable (Z a i))
    (hC : ∀ a i x, |Z a i x| ≤ C) (hC₀ : ∀ i x, |Z₀ i x| ≤ C) (hZ₀ : UniformEquicontinuous Z₀)
    (hlim : ∀ i, TendstoUniformly (fun a ↦ Z a i) (Z₀ i) l) (m i : ℕ) :
    TendstoUniformly (fun a ↦ walkStoppingValue (fun i ↦ (κ a i : Measure ℝ)) (Z a) m i)
      (walkStoppingValue (fun i ↦ (κ₀ i : Measure ℝ)) Z₀ m i) l := by
  induction m generalizing i with
  | zero => exact hlim i
  | succ m ih =>
    set V := walkStoppingValue (fun i ↦ (κ₀ i : Measure ℝ)) Z₀ m (i + 1) with hV
    have hVc : UniformContinuous V := uniformContinuous_walkStoppingValue hZ₀ hC₀ m (i + 1)
    have hVb : ∀ x, |V x| ≤ C := abs_walkStoppingValue_le hC₀ m (i + 1)
    have hVt : UniformEquicontinuous fun x y : ℝ ↦ V (x + y) :=
      uniformEquicontinuous_reward_add (F := fun _ : Unit ↦ V) (hVc.comp uniformContinuous_snd)
        (fun _ ↦ ()) fun x ↦ x
    have h1 := tendstoUniformly_integral_of_uniformEquicontinuous (hκ i) hVt fun x y ↦ hVb (x + y)
    rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 (ε / 2) (by positivity), Metric.tendstoUniformly_iff.1 (hlim i) ε hε,
      Metric.tendstoUniformly_iff.1 (ih (i + 1)) (ε / 2) (by positivity)] with a h1 h2 h3 x
    have h4 := integrable_walkStoppingValue (κ := fun i ↦ (κ a i : Measure ℝ)) (hZ a) (hC a) m
      (i + 1) x (κ a i : Measure ℝ)
    have h5 : Integrable (fun y ↦ V (x + y)) (κ a i : Measure ℝ) :=
      .of_bound (hVc.continuous.comp (continuous_const_add x)).aestronglyMeasurable C
        (ae_of_all _ fun y ↦ hVb _)
    have h6 : ∀ᵐ y ∂(κ a i : Measure ℝ), ‖V (x + y) -
        walkStoppingValue (fun i ↦ (κ a i : Measure ℝ)) (Z a) m (i + 1) (x + y)‖ ≤ ε / 2 :=
      ae_of_all _ fun y ↦ (h3 (x + y)).le
    have h7 := norm_integral_le_of_norm_le_const h6
    rw [integral_sub h5 h4] at h7
    simp only [probReal_univ, mul_one] at h7
    have h8 := h1 x
    rw [Real.dist_eq] at h8 ⊢
    rw [Real.norm_eq_abs] at h7
    refine (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt (h2 x) ?_)
    exact (abs_sub_le _ (∫ y, V (x + y) ∂(κ a i : Measure ℝ)) _).trans_lt (by linarith)

end Limit

section Convergence

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ν : ι → Measure ℝ}
  [∀ n, IsProbabilityMeasure (ν n)] {μ : ℝ≥0 → Measure ℝ} [∀ t, IsProbabilityMeasure (μ t)]
  {ψ : ℝ → ℂ} {h : ι → ℝ≥0} {F : ℝ≥0 → ℝ → ℝ} {C : ℝ}

/-- Over a short time the walks lose little by waiting, uniformly in the state and the date. -/
private lemma exists_le_integral_convPow_add
    (hμ : ∀ t ξ, charFun (μ t) ξ = Complex.exp (t * ψ ξ)) (hpos : ∀ᶠ n in l, 0 < h n)
    (h0 : Tendsto h l (𝓝 0))
    (hν : ∀ ξ, Tendsto (fun n ↦ (charFun (ν n) ξ - 1) / (h n : ℂ)) l (𝓝 (ψ ξ)))
    (hF : UniformContinuous (Function.uncurry F)) (hC : ∀ t x, |F t x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n in l, ∀ j i : ℕ, j * h n ≤ δ → ∀ x,
      F (i * h n) x ≤ ∫ y, F ((i + j : ℕ) * h n) (x + y) ∂convPow (ν n) j + ε := by
  have hμ0 : μ 0 = Measure.dirac 0 := Measure.ext_of_charFun (funext fun ξ ↦ by simp [hμ 0 ξ])
  have hc := tendsto_comap (f := fun p : ι × ℕ ↦ (p.1, (p.2 : ℝ≥0) * h p.1)) (x := l ×ˢ 𝓝 0)
  have hfst := tendsto_fst.comp hc
  have hsnd := tendsto_snd.comp hc
  have h1 := tendsto_convPow_of_tendsto_charFun (ν := fun p : ι × ℕ ↦ ν p.1)
    (h := fun p ↦ h p.1) (j := Prod.snd) hμ (hfst.eventually hpos) (h0.comp hfst)
    (fun ξ ↦ (hν ξ).comp hfst) hsnd
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1 hF (ε / 2) (by positivity)
  have hFe : UniformEquicontinuous fun (q : ℝ≥0 × ℝ) y ↦ F q.1 (q.2 + y) :=
    uniformEquicontinuous_reward_add hF Prod.fst Prod.snd
  have h2 := (Metric.tendstoUniformly_iff.1 (tendstoUniformly_integral_of_uniformEquicontinuous h1
    hFe fun q y ↦ hC _ _) (ε / 2) (by positivity)).and (Metric.tendsto_nhds.1 hsnd η hη)
  rw [eventually_comap, eventually_prod_iff] at h2
  obtain ⟨pa, hpa, pb, hpb, h3⟩ := h2
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨(δ / 2).toNNReal, Real.toNNReal_pos.2 (half_pos hδ), ?_⟩
  filter_upwards [hpa] with n hn j i hj x
  have h5 : (j : ℝ) * h n ≤ δ / 2 := by
    simpa [(half_pos hδ).le] using NNReal.coe_le_coe.2 hj
  obtain ⟨h6, h7⟩ := h3 hn (h4 (y := j * h n) (by
    rw [NNReal.dist_eq]; push_cast; rw [sub_zero, abs_of_nonneg (by positivity)]; linarith))
    (n, j) rfl
  have h8 := h6 ((i + j : ℕ) * h n, x)
  have h9 := hη' (a := (i * h n, x)) (b := ((i + j : ℕ) * h n, x)) (by
    rw [Prod.dist_eq, dist_self, NNReal.dist_eq]
    have h7' : |(j : ℝ) * h n| < η := by simpa [NNReal.dist_eq] using h7
    refine max_lt ?_ hη
    push_cast
    rwa [show (i : ℝ) * h n - (i + j) * h n = -(j * h n) by ring, abs_neg])
  simp only [ProbabilityMeasure.coe_mk, hμ0, integral_dirac, add_zero, Real.dist_eq,
    Function.uncurry_apply_pair] at h8 h9
  linarith [(abs_lt.1 h8).2, (abs_lt.1 h9).2]

/-- For a grid of small mesh, the values of the walks are in the end close to the value of the limit
on the grid. -/
private lemma exists_abs_walkStoppingValue_sub_le
    (hμ : ∀ t ξ, charFun (μ t) ξ = Complex.exp (t * ψ ξ)) (hpos : ∀ᶠ n in l, 0 < h n)
    (h0 : Tendsto h l (𝓝 0))
    (hν : ∀ ξ, Tendsto (fun n ↦ (charFun (ν n) ξ - 1) / (h n : ℂ)) l (𝓝 (ψ ξ)))
    (hF : UniformContinuous (Function.uncurry F)) (hC : ∀ t x, |F t x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (s : ℕ → ℝ≥0) (m : ℕ), Monotone s → s 0 = 0 →
      (∀ i, s (i + 1) - s i ≤ δ) → ∀ᶠ n in l, ∀ x,
        |walkStoppingValue (fun _ ↦ ν n) (fun i ↦ F (i * h n)) ⌊s m / h n⌋₊ 0 x -
          walkStoppingValue (fun i ↦ μ (s (i + 1) - s i)) (fun i ↦ F (s i)) m 0 x| ≤ ε := by
  obtain ⟨δ, hδ, hw⟩ := exists_le_integral_convPow_add hμ hpos h0 hν hF hC (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun s m hs hs0 hmesh ↦ ?_⟩
  set k : ι → ℕ → ℕ := fun n i ↦ ⌊s i / h n⌋₊ with hk
  have hle {n : ι} (hn : 0 < h n) (i : ℕ) : (k n i : ℝ≥0) * h n ≤ s i :=
    (le_div_iff₀ hn).1 (Nat.floor_le zero_le)
  have hlt {n : ι} (hn : 0 < h n) (i : ℕ) : s i ≤ k n i * h n + h n := by
    have := ((div_lt_iff₀ hn).1 (Nat.lt_floor_add_one (s i / h n))).le
    rwa [add_mul, one_mul] at this
  have hkt (i : ℕ) : Tendsto (fun n ↦ (k n i : ℝ≥0) * h n) l (𝓝 (s i)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n ↦ s i - h n)
      (by simpa using tendsto_const_nhds.sub h0) tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos] with n hn using tsub_le_iff_right.2 (hlt hn i)
    · filter_upwards [hpos] with n hn using hle hn i
  have hkm (n : ι) : Monotone (k n) := fun i j hij ↦
    Nat.floor_le_floor (div_le_div_of_nonneg_right (hs hij) zero_le)
  have hFm (t : ℝ≥0) : Measurable (F t) :=
    (hF.continuous.comp (Continuous.prodMk_right t)).measurable
  have hκ (i : ℕ) : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨convPow (ν n) (k n (i + 1) - k n i), inferInstance⟩) l
      (𝓝 ⟨μ (s (i + 1) - s i), inferInstance⟩) := by
    refine tendsto_convPow_of_tendsto_charFun hμ hpos h0 hν ?_
    simp only [Nat.cast_tsub, tsub_mul]
    exact (hkt (i + 1)).sub (hkt i)
  have hcoarse := tendstoUniformly_walkStoppingValue hκ (Z := fun n i ↦ F (k n i * h n))
    (Z₀ := fun i ↦ F (s i)) (fun n i ↦ hFm _) (fun n i x ↦ hC _ x) (fun i x ↦ hC _ x)
    (by simpa only [zero_add] using uniformEquicontinuous_reward_add hF s fun _ ↦ 0) (fun i ↦ by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨δ, hδ, h'⟩ := Metric.uniformContinuous_iff.1 hF ε hε
      filter_upwards [Metric.tendsto_nhds.1 (hkt i) δ hδ] with n hn x
      exact h' (a := (s i, x)) (b := (k n i * h n, x))
        (by simpa [Prod.dist_eq, dist_comm] using hn)) m 0
  filter_upwards [hw, hpos, h0.eventually_le_const (half_pos hδ),
    Metric.tendstoUniformly_iff.1 hcoarse (ε / 2) (half_pos hε)] with n hw hn hhn hc x
  have hZm (i : ℕ) : Measurable fun x ↦ F (i * h n) x := hFm _
  have hZC (i : ℕ) (x : ℝ) : |F (i * h n) x| ≤ C := hC _ x
  have hk0 : k n 0 = 0 := by simp [hk, hs0]
  have h1 := walkStoppingValue_convPow_le (ν := ν n) (hkm n) hZm hZC m 0 x
  have h2 := walkStoppingValue_le_convPow_add (ν := ν n) (ε := ε / 2) (hkm n) hZm hZC
    (fun i j hj hj' x ↦ by
      have h3 := hw (k n (i + 1) - j) j ?_ x
      · rwa [Nat.add_sub_cancel' hj'] at h3
      · have h4 : (k n i : ℝ≥0) * h n + ((k n (i + 1) - j : ℕ) : ℝ≥0) * h n ≤ k n i * h n + δ :=
          calc (k n i : ℝ≥0) * h n + ((k n (i + 1) - j : ℕ) : ℝ≥0) * h n
              = ((k n i + (k n (i + 1) - j) : ℕ) : ℝ≥0) * h n := by push_cast; ring
            _ ≤ k n (i + 1) * h n := by gcongr; omega
            _ ≤ s (i + 1) := hle hn _
            _ ≤ δ / 2 + s i := tsub_le_iff_right.1 (hmesh i)
            _ ≤ δ / 2 + (k n i * h n + δ / 2) := by gcongr; exact (hlt hn i).trans (by gcongr)
            _ = k n i * h n + δ := by rw [add_left_comm, add_halves]
        exact le_of_add_le_add_left h4) m 0 x
  rw [hk0, zero_add, Nat.sub_zero] at h1 h2
  have h3 := abs_lt.1 (hc x)
  simp only [ProbabilityMeasure.coe_mk] at h3
  exact abs_le.2 ⟨by linarith [h3.2], by linarith [h3.1]⟩

/-- **The values of the walks converge.** Let the steps of the `n`-th walk have the law `ν n` and
last the time `h n`, where `h n > 0` in the end and `h n → 0`, and let
`(φ_{ν n}(ξ) - 1) / h n → ψ ξ` for each `ξ`, where `exp (t ψ ξ)` is the characteristic function of
`μ t`. Let `F` be bounded and uniformly continuous on `[0, T] × ℝ`. Take grids `s b` from `0` to `T`
with `m b` steps and mesh tending to `0`, and let the values of stopping on these grids a walk whose
increments have the laws `μ (s b (i + 1) - s b i)` converge to `V x` for each start `x`. Then the
values of stopping the `n`-th walk before `T` converge to `V`, uniformly in the start. -/
theorem tendstoUniformly_walkStoppingValue_of_grid
    (hμ : ∀ t ξ, charFun (μ t) ξ = Complex.exp (t * ψ ξ)) (hpos : ∀ᶠ n in l, 0 < h n)
    (h0 : Tendsto h l (𝓝 0))
    (hν : ∀ ξ, Tendsto (fun n ↦ (charFun (ν n) ξ - 1) / (h n : ℂ)) l (𝓝 (ψ ξ))) {T : ℝ≥0}
    (hF : UniformContinuousOn (Function.uncurry F) (Iic T ×ˢ univ)) (hC : ∀ t ≤ T, ∀ x, |F t x| ≤ C)
    {β : Type*} {l' : Filter β} [NeBot l'] {s : β → ℕ → ℝ≥0} {m : β → ℕ}
    (hs : ∀ b, Monotone (s b)) (hs0 : ∀ b, s b 0 = 0) (hsT : ∀ b, s b (m b) = T)
    (hmesh : ∀ δ > 0, ∀ᶠ b in l', ∀ i, s b (i + 1) - s b i ≤ δ) {V : ℝ → ℝ}
    (hV : ∀ x, Tendsto (fun b ↦ walkStoppingValue (fun i ↦ μ (s b (i + 1) - s b i))
      (fun i ↦ F (s b i)) (m b) 0 x) l' (𝓝 (V x))) :
    TendstoUniformly
      (fun n ↦ walkStoppingValue (fun _ ↦ ν n) (fun i ↦ F (i * h n)) ⌊T / h n⌋₊ 0) V l := by
  rcases l.eq_or_neBot with rfl | _
  · simp [tendstoUniformly_iff_tendstoUniformlyOnFilter, TendstoUniformlyOnFilter]
  -- the reward after `T` does not matter
  set G : ℝ≥0 → ℝ → ℝ := fun t ↦ F (min t T) with hG
  have hGF {t : ℝ≥0} (ht : t ≤ T) : F t = G t := by simp [hG, ht]
  have hGu : UniformContinuous (Function.uncurry G) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hF ε hε
    refine ⟨δ, hδ, fun p q hpq ↦ h (min p.1 T, p.2) ⟨min_le_right _ _, mem_univ _⟩ (min q.1 T, q.2)
      ⟨min_le_right _ _, mem_univ _⟩ ((max_le_max_right _ ?_).trans_lt hpq)⟩
    simpa [NNReal.dist_eq] using abs_min_sub_min_le_max (p.1 : ℝ) T q.1 T
  have hGC (t : ℝ≥0) (x : ℝ) : |G t x| ≤ C := hC _ (min_le_right _ _) x
  have hgrid (b : β) : walkStoppingValue (fun i ↦ μ (s b (i + 1) - s b i)) (fun i ↦ F (s b i))
      (m b) 0 = walkStoppingValue (fun i ↦ μ (s b (i + 1) - s b i)) (fun i ↦ G (s b i)) (m b) 0 :=
    walkStoppingValue_congr fun j _ hj ↦ hGF ((hs b (by simpa using hj)).trans_eq (hsT b))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := exists_abs_walkStoppingValue_sub_le hμ hpos h0 hν hGu hGC
    (show 0 < ε / 4 by positivity)
  have hb {b : β} (hb : ∀ i, s b (i + 1) - s b i ≤ δ) := hw (s b) (m b) (hs b) (hs0 b) hb
  obtain ⟨b, hbδ⟩ := (hmesh δ hδ).exists
  -- the values on two fine grids are close to each other, so also the value on one and the limit
  have h1 (x : ℝ) : |walkStoppingValue (fun i ↦ μ (s b (i + 1) - s b i)) (fun i ↦ G (s b i))
      (m b) 0 x - V x| ≤ ε / 2 := by
    refine le_of_tendsto ((tendsto_const_nhds.sub (hV x)).abs) ?_
    filter_upwards [hmesh δ hδ] with b' hb'
    obtain ⟨n, h2, h3⟩ := ((hb hbδ).and (hb hb')).exists
    have h2 := h2 x
    have h3 := h3 x
    rw [hsT] at h2 h3
    rw [hgrid]
    rw [abs_sub_comm] at h2
    exact (abs_sub_le _ _ _).trans ((add_le_add h2 h3).trans_eq (by ring))
  filter_upwards [hb hbδ, hpos] with n h2 hn x
  have h3 := h2 x
  have h4 : walkStoppingValue (fun _ ↦ ν n) (fun i ↦ F (i * h n)) ⌊T / h n⌋₊ 0 =
      walkStoppingValue (fun _ ↦ ν n) (fun i ↦ G (i * h n)) ⌊T / h n⌋₊ 0 :=
    walkStoppingValue_congr fun j _ hj ↦ hGF ((le_div_iff₀ hn).1
      ((Nat.le_floor_iff zero_le).1 (by simpa using hj)))
  rw [hsT] at h3
  rw [h4, dist_comm, Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add h3 (h1 x)).trans_lt (by linarith))

end Convergence

end MathFinLib
