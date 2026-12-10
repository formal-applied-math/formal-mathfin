/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries

/-!
# The strong law for martingales with bounded increments

A real martingale `M` with `M 0 = 0` and increments bounded by `c` satisfies `M n / n → 0` almost
surely. Mathlib has the strong law for i.i.d. sequences (`ProbabilityTheory.strong_law_ae`) and the
martingale convergence theorem, but no strong law for martingales.

The proof is the fourth-moment argument. Write `d = M (n+1) - M n`. Orthogonality of the
increment to every bounded `ℱ n`-measurable variable (`integral_mul_sub_eq_zero`) kills the cross
terms `E[M_n d]` and `E[M_n³ d]` in the expansion of `(M_n + d)²` and `(M_n + d)⁴`. What is left
gives `E[M_n²] ≤ c² n` and `E[M_n⁴] ≤ K n²` for a constant `K` depending on `c` only
(`integral_pow_four_le`). Markov's inequality makes `P(|M_n| ≥ ε n) ≤ K/(ε⁴ n²)` summable, and the
first Borel–Cantelli lemma (`ae_eventually_notMem`) finishes (`martingale_ae_tendsto_div`).

## Main results

* `MathFin.integral_mul_sub_eq_zero`: `E[Z (M_{n+1} - M_n)] = 0` for a bounded `ℱ n`-measurable `Z`.
* `MathFin.integral_pow_four_le`: `E[M_n⁴] ≤ K n²` for a martingale with increments bounded by `c`.
* `MathFin.martingale_ae_tendsto_div`: `M n / n → 0` almost surely.

## References

* [D. Williams, *Probability with Martingales*][Williams1991], §12.1 (the strong law for
  martingales with bounded increments, by the same fourth-moment bound)

## Tags

martingale, strong law of large numbers, bounded increments, fourth moment, Borel–Cantelli,
MSC 60G42, MSC 60F15
-/

@[expose] public section

namespace MathFin

open MeasureTheory Filter Topology

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- A product of powers of two bounded, strongly measurable variables is integrable. -/
lemma integrable_pow_mul_pow [IsFiniteMeasure μ] {X D : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hD : AEStronglyMeasurable D μ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hXb : ∀ ω, |X ω| ≤ a) (hDb : ∀ ω, |D ω| ≤ c) (i j : ℕ) :
    Integrable (fun ω ↦ X ω ^ i * D ω ^ j) μ := by
  refine Integrable.of_bound ((hX.pow i).mul (hD.pow j)) (a ^ i * c ^ j) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hXb ω) i)
    (pow_le_pow_left₀ (abs_nonneg _) (hDb ω) j) (by positivity) (by positivity)

/-- **Orthogonality of martingale increments**: a bounded `ℱ n`-measurable variable is
uncorrelated with the next increment, `E[Z (M_{n+1} - M_n)] = 0`. -/
lemma integral_mul_sub_eq_zero [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (n : ℕ) {Z : Ω → ℝ} (hZ : StronglyMeasurable[ℱ n] Z) {C : ℝ} (hZb : ∀ ω, |Z ω| ≤ C) {c : ℝ}
    (hd : ∀ ω, |M (n + 1) ω - M n ω| ≤ c) :
    ∫ ω, Z ω * (M (n + 1) ω - M n ω) ∂μ = 0 := by
  have hdint : Integrable (M (n + 1) - M n) μ := (hM.integrable (n + 1)).sub (hM.integrable n)
  have hZm : StronglyMeasurable Z := hZ.mono (ℱ.le n)
  have hint : Integrable (Z * (M (n + 1) - M n)) μ := by
    refine Integrable.of_bound (hZm.aestronglyMeasurable.mul hdint.1) (C * c)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hZb ω) (hd ω) (abs_nonneg _) ((abs_nonneg _).trans (hZb ω))
  have hce : μ[Z * (M (n + 1) - M n)|ℱ n] =ᵐ[μ] 0 := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hZ hint hdint
    have h2 := condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n)
    have h3 := hM.condExp_ae_eq (Nat.le_succ n)
    have h4 := hM.condExp_ae_eq (le_refl n)
    filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
    rw [e1, Pi.mul_apply, e2, Pi.sub_apply, e3, e4]
    simp
  calc ∫ ω, Z ω * (M (n + 1) ω - M n ω) ∂μ = ∫ ω, (Z * (M (n + 1) - M n)) ω ∂μ := rfl
    _ = ∫ ω, μ[Z * (M (n + 1) - M n)|ℱ n] ω ∂μ := (integral_condExp (ℱ.le n)).symm
    _ = 0 := by rw [integral_congr_ae hce]; simp

/-- The one-step moment inequalities, for a variable `X` and an increment `D` with `E[X D] = 0` and
`E[X³ D] = 0`: `E[(X + D)²] ≤ E[X²] + c²` and
`E[(X + D)⁴] ≤ E[X⁴] + (6c² + 2c³) E[X²] + 2c³ + c⁴`. -/
lemma integral_moment_step [IsProbabilityMeasure μ] {X D : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hD : AEStronglyMeasurable D μ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hXb : ∀ ω, |X ω| ≤ a) (hDb : ∀ ω, |D ω| ≤ c)
    (h1 : ∫ ω, X ω * D ω ∂μ = 0) (h3 : ∫ ω, X ω ^ 3 * D ω ∂μ = 0) :
    ∫ ω, (X ω + D ω) ^ 2 ∂μ ≤ ∫ ω, X ω ^ 2 ∂μ + c ^ 2 ∧
      ∫ ω, (X ω + D ω) ^ 4 ∂μ ≤
        ∫ ω, X ω ^ 4 ∂μ + (6 * c ^ 2 + 2 * c ^ 3) * ∫ ω, X ω ^ 2 ∂μ + (2 * c ^ 3 + c ^ 4) := by
  have I : ∀ i j : ℕ, Integrable (fun ω ↦ X ω ^ i * D ω ^ j) μ :=
    integrable_pow_mul_pow hX hD ha hc hXb hDb
  have hD2 : ∀ ω, D ω ^ 2 ≤ c ^ 2 := fun ω ↦
    (sq_abs (D ω)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2)
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) μ := by simpa using I 2 0
  have hint4 : Integrable (fun ω ↦ X ω ^ 4) μ := by simpa using I 4 0
  have hD2i : Integrable (fun ω ↦ D ω ^ 2) μ := by simpa using I 0 2
  have hXD : Integrable (fun ω ↦ X ω * D ω) μ := by simpa using I 1 1
  have hX3D : Integrable (fun ω ↦ X ω ^ 3 * D ω) μ := by simpa using I 3 1
  constructor
  · calc ∫ ω, (X ω + D ω) ^ 2 ∂μ = ∫ ω, (X ω ^ 2 + 2 * (X ω * D ω) + D ω ^ 2) ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      _ = ∫ ω, X ω ^ 2 ∂μ + 2 * ∫ ω, X ω * D ω ∂μ + ∫ ω, D ω ^ 2 ∂μ := by
          rw [integral_add (f := fun ω ↦ X ω ^ 2 + 2 * (X ω * D ω)) (g := fun ω ↦ D ω ^ 2)
            (hint2.add (hXD.const_mul 2)) hD2i,
            integral_add (f := fun ω ↦ X ω ^ 2) (g := fun ω ↦ 2 * (X ω * D ω)) hint2
              (hXD.const_mul 2), integral_const_mul]
      _ ≤ ∫ ω, X ω ^ 2 ∂μ + c ^ 2 := by
          rw [h1, mul_zero, add_zero]
          gcongr
          calc ∫ ω, D ω ^ 2 ∂μ ≤ ∫ ω, c ^ 2 ∂μ :=
                integral_mono hD2i (integrable_const _) hD2
            _ = c ^ 2 := by simp
  · have hpt : ∀ ω, (X ω + D ω) ^ 4 ≤ X ω ^ 4 + 4 * (X ω ^ 3 * D ω)
        + ((6 * c ^ 2 + 2 * c ^ 3) * X ω ^ 2 + (2 * c ^ 3 + c ^ 4)) := fun ω ↦ by
      have e1 : X ω ^ 2 * D ω ^ 2 ≤ X ω ^ 2 * c ^ 2 :=
        mul_le_mul_of_nonneg_left (hD2 ω) (sq_nonneg _)
      have e2 : X ω * D ω ^ 3 ≤ |X ω| * c ^ 3 := by
        calc X ω * D ω ^ 3 ≤ |X ω * D ω ^ 3| := le_abs_self _
          _ = |X ω| * |D ω| ^ 3 := by rw [abs_mul, abs_pow]
          _ ≤ |X ω| * c ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 3) (abs_nonneg _)
      have e3 : |X ω| ≤ (1 + X ω ^ 2) / 2 := by
        nlinarith [sq_abs (X ω), sq_nonneg (|X ω| - 1)]
      have e4 : D ω ^ 4 ≤ c ^ 4 := by
        calc D ω ^ 4 = |D ω| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
          _ ≤ c ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 4
      have e5 : |X ω| * c ^ 3 ≤ (1 + X ω ^ 2) / 2 * c ^ 3 :=
        mul_le_mul_of_nonneg_right e3 (by positivity)
      nlinarith [e1, e2, e5, e4]
    have hrhs : Integrable (fun ω ↦ X ω ^ 4 + 4 * (X ω ^ 3 * D ω)
        + ((6 * c ^ 2 + 2 * c ^ 3) * X ω ^ 2 + (2 * c ^ 3 + c ^ 4))) μ :=
      (hint4.add (hX3D.const_mul 4)).add
        ((hint2.const_mul (6 * c ^ 2 + 2 * c ^ 3)).add (integrable_const (2 * c ^ 3 + c ^ 4)))
    have hlhs : Integrable (fun ω ↦ (X ω + D ω) ^ 4) μ := by
      refine Integrable.of_bound ((hX.add hD).pow 4) ((a + c) ^ 4) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add (hXb ω) (hDb ω))) 4
    calc ∫ ω, (X ω + D ω) ^ 4 ∂μ ≤ ∫ ω, (X ω ^ 4 + 4 * (X ω ^ 3 * D ω)
          + ((6 * c ^ 2 + 2 * c ^ 3) * X ω ^ 2 + (2 * c ^ 3 + c ^ 4))) ∂μ :=
        integral_mono hlhs hrhs hpt
      _ = _ := by
        rw [integral_add (f := fun ω ↦ X ω ^ 4 + 4 * (X ω ^ 3 * D ω))
            (g := fun ω ↦ (6 * c ^ 2 + 2 * c ^ 3) * X ω ^ 2 + (2 * c ^ 3 + c ^ 4))
            (hint4.add (hX3D.const_mul 4))
            ((hint2.const_mul (6 * c ^ 2 + 2 * c ^ 3)).add (integrable_const (2 * c ^ 3 + c ^ 4))),
          integral_add (f := fun ω ↦ X ω ^ 4) (g := fun ω ↦ 4 * (X ω ^ 3 * D ω)) hint4
            (hX3D.const_mul 4), integral_const_mul, h3,
          integral_add (f := fun ω ↦ (6 * c ^ 2 + 2 * c ^ 3) * X ω ^ 2)
            (g := fun _ ↦ 2 * c ^ 3 + c ^ 4) (hint2.const_mul (6 * c ^ 2 + 2 * c ^ 3))
            (integrable_const _), integral_const_mul]
        simp
        ring

variable [IsProbabilityMeasure μ]

/-- A martingale started at `0` with increments bounded by `c` is bounded by `n c` at time `n`. -/
lemma abs_le_mul_of_abs_sub_le {M : ℕ → Ω → ℝ} (h0 : ∀ ω, M 0 ω = 0) {c : ℝ}
    (hc : ∀ n ω, |M (n + 1) ω - M n ω| ≤ c) (n : ℕ) (ω : Ω) : |M n ω| ≤ n * c := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    calc |M (n + 1) ω| = |M n ω + (M (n + 1) ω - M n ω)| := by rw [add_sub_cancel]
      _ ≤ |M n ω| + |M (n + 1) ω - M n ω| := abs_add_le _ _
      _ ≤ (n + 1 : ℕ) * c := by push_cast; linarith [hc n ω]

/-- **Fourth-moment bound for a martingale with bounded increments.** If `M 0 = 0` and the
increments are bounded by `c`, then `E[M_n²] ≤ c² n` and `E[M_n⁴] ≤ K n²`, with
`K = (6 c² + 2 c³) c² + 2 c³ + c⁴`. -/
lemma integral_pow_four_le {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (h0 : ∀ ω, M 0 ω = 0) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ n ω, |M (n + 1) ω - M n ω| ≤ c) (n : ℕ) :
    ∫ ω, M n ω ^ 2 ∂μ ≤ c ^ 2 * n ∧
      ∫ ω, M n ω ^ 4 ∂μ ≤ ((6 * c ^ 2 + 2 * c ^ 3) * c ^ 2 + 2 * c ^ 3 + c ^ 4) * n ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hXm : ∀ m, StronglyMeasurable (M m) := fun m ↦ (hM.stronglyMeasurable m).mono (ℱ.le m)
    have ha : (0 : ℝ) ≤ n * c := by positivity
    have hXb := abs_le_mul_of_abs_sub_le h0 hc n
    have hDm : StronglyMeasurable (M (n + 1) - M n) := (hXm (n + 1)).sub (hXm n)
    have h1 : ∫ ω, M n ω * (M (n + 1) ω - M n ω) ∂μ = 0 :=
      integral_mul_sub_eq_zero hM n (hM.stronglyMeasurable n) hXb (hc n)
    have h3 : ∫ ω, M n ω ^ 3 * (M (n + 1) ω - M n ω) ∂μ = 0 :=
      integral_mul_sub_eq_zero hM n ((hM.stronglyMeasurable n).pow 3)
        (C := (n * c) ^ 3) (fun ω ↦ by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hXb ω) 3) (hc n)
    obtain ⟨s2, s4⟩ := integral_moment_step (μ := μ) (hXm n).aestronglyMeasurable
      hDm.aestronglyMeasurable ha hc0 hXb (hc n) h1 h3
    simp only [Pi.sub_apply, add_sub_cancel] at s2 s4
    have hQ : 0 ≤ 6 * c ^ 2 + 2 * c ^ 3 := by positivity
    have hq : 0 ≤ (6 * c ^ 2 + 2 * c ^ 3) * c ^ 2 := by positivity
    have hr : 0 ≤ 2 * c ^ 3 + c ^ 4 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨s2.trans ?_, s4.trans ?_⟩
    · push_cast; linarith [ih.1]
    · have := mul_le_mul_of_nonneg_left ih.1 hQ
      push_cast
      nlinarith [ih.2, mul_nonneg hq hn, mul_nonneg hr hn]

/-- **The strong law for martingales with bounded increments**: `M n / n → 0` almost surely. -/
theorem martingale_ae_tendsto_div {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (h0 : ∀ ω, M 0 ω = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ n ω, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ M n ω / n) atTop (𝓝 0) := by
  set K : ℝ := (6 * c ^ 2 + 2 * c ^ 3) * c ^ 2 + 2 * c ^ 3 + c ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hXm : ∀ m, StronglyMeasurable (M m) := fun m ↦ (hM.stronglyMeasurable m).mono (ℱ.le m)
  have hint4 : ∀ m, Integrable (fun ω ↦ M m ω ^ 4) μ := fun m ↦ by
    simpa using integrable_pow_mul_pow (μ := μ) (X := M m) (D := M m)
      (hXm m).aestronglyMeasurable (hXm m).aestronglyMeasurable
      (a := m * c) (c := m * c) (by positivity) (by positivity)
      (abs_le_mul_of_abs_sub_le h0 hc m) (abs_le_mul_of_abs_sub_le h0 hc m) 4 0
  have key : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, |M n ω / n| < ε := by
    intro ε hε
    set s : ℕ → Set Ω := fun n ↦ {ω | ε * ((n + 1 : ℕ) : ℝ) ≤ |M (n + 1) ω|} with hs
    have hbound : ∀ n, μ (s n) ≤ ENNReal.ofReal (K / ε ^ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      intro n
      set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm
      have hm0 : 0 < m := by positivity
      have ht : 0 < (ε * m) ^ 4 := by positivity
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (f := fun ω ↦ M (n + 1) ω ^ 4) (ae_of_all _ fun ω ↦ by positivity) (hint4 (n + 1))
        ((ε * m) ^ 4)
      have hsub : s n ⊆ {ω | (ε * m) ^ 4 ≤ M (n + 1) ω ^ 4} := fun ω hω ↦ by
        have := pow_le_pow_left₀ (by positivity) (show ε * m ≤ |M (n + 1) ω| from hω) 4
        simpa [pow_abs, abs_of_nonneg (show 0 ≤ M (n + 1) ω ^ 4 by positivity)] using this
      have hb := (integral_pow_four_le hM h0 hc0 hc (n + 1)).2
      have hreal : μ.real (s n) ≤ K / ε ^ 4 * (1 / m ^ 2) := by
        have h1 : μ.real (s n) ≤ μ.real {ω | (ε * m) ^ 4 ≤ M (n + 1) ω ^ 4} :=
          measureReal_mono hsub
        have h2 : (ε * m) ^ 4 * μ.real {ω | (ε * m) ^ 4 ≤ M (n + 1) ω ^ 4} ≤ K * m ^ 2 :=
          hmk.trans (by simpa [hm] using hb)
        have h3 : μ.real {ω | (ε * m) ^ 4 ≤ M (n + 1) ω ^ 4} ≤ K * m ^ 2 / (ε * m) ^ 4 :=
          (le_div_iff₀ ht).2 ((mul_comm _ _).le.trans h2)
        exact h1.trans (h3.trans_eq (by field_simp))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (s n))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsum : ∑' n, μ (s n) ≠ ⊤ := by
      have hsm : Summable (fun n : ℕ ↦ K / ε ^ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        ((summable_nat_add_iff 1).2
          (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsm]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := hN k (by omega)
    simp only [hs, Set.mem_setOf_eq, not_le] at this
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [abs_div, abs_of_pos hk, div_lt_iff₀ hk]
    linarith
  have hall := ae_all_iff.2 fun j : ℕ ↦ key (1 / (j + 1)) (by positivity)
  filter_upwards [hall] with ω hω
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j] with n hn
  rw [Real.dist_eq, sub_zero]
  exact hn.trans hj

end MathFin
