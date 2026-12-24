/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Conditional spanning by finitely many random variables

A finite family of real random variables spans a target, with coefficients measurable at the
conditioning date, if every bounded conditional annihilator of the family (with integrable
products) annihilates the target. This is the conditional finite-dimensional separation used in
discrete attainability.

The proof first makes the inputs bounded by a common positive weight. It then eliminates one
generator at a time. For the leading generator `b`, use the bounded sign of `b` as a dual pivot;
the pivot pairing is `E[|b| | m]`. On its zero set the conditional pairing with `b` vanishes
for every bounded test. The adjoint elimination transfers the test to the original family.

## Main results

* `exists_measurable_sum_mul_of_condExp_annihilators`: conditional annihilation implies
  almost-everywhere spanning by the given finite family.

## References

* [M. R. Tehranchi, *Characterizing attainable claims: a new proof*][Tehranchi2010],
  Theorem 1.1 for the pricing application.

## Tags

conditional expectation, finite span, attainable claims, MSC 60G42
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace MathFinLib

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {m g : MeasurableSpace Ω}
  {μ : @Measure Ω m₀} [IsFiniteMeasure μ]

/-- The difference between two conditional values has zero conditional expectation at the
earlier information. -/
theorem condExp_condExp_sub_condExp (hmg : m ≤ g) (hg : g ≤ m₀) (x : Ω → ℝ) :
    μ[μ[x | g] - μ[x | m] | m] =ᵐ[μ] 0 := by
  rw [← sub_self (μ[x | m])]
  exact (condExp_sub integrable_condExp integrable_condExp _).trans
    ((condExp_condExp_of_le hmg hg).sub (EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (hmg.trans hg) stronglyMeasurable_condExp integrable_condExp)))

/-- Bounded conditional spanning. Eliminate a generator with the sign of that generator as
the dual pivot. This version keeps all the transformed tests and generators essentially
bounded. -/
theorem exists_measurable_sum_mul_of_bounded_condExp_annihilators
    (hm : m ≤ m₀) (hmg : m ≤ g) (hg : g ≤ m₀)
    (n : ℕ) (u : Fin n → Ω → ℝ) (y : Ω → ℝ)
    (hum : ∀ i, Measurable[g] (u i)) (hym : Measurable[g] y)
    (hu : ∀ i, MemLp (u i) ∞ μ) (hy : MemLp y ∞ μ)
    (h : ∀ z : Ω → ℝ, Measurable[g] z → MemLp z ∞ μ →
      (∀ i, μ[z * u i | m] =ᵐ[μ] 0) → μ[z * y | m] =ᵐ[μ] 0) :
    ∃ a : Fin n → Ω → ℝ, (∀ i, Measurable[m] (a i)) ∧
      y =ᵐ[μ] fun ω ↦ ∑ i, a i ω * u i ω := by
  classical
  induction n generalizing y with
  | zero =>
    have hyy := h y hym hy fun i ↦ Fin.elim0 i
    have hz : (∫ ω, (y * y) ω ∂μ) = 0 := by
      calc
        _ = ∫ ω, μ[y * y | m] ω ∂μ :=
          (integral_condExp (m := m) (m₀ := m₀) (μ := μ) (f := y * y) hm).symm
        _ = _ := (integral_congr_ae hyy).trans (integral_zero Ω ℝ (μ := μ))
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ mul_self_nonneg (y ω)) ((hy.mul (r := ∞) hy).integrable le_top)).1 hz
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    filter_upwards [h0] with ω hω
    simpa using (mul_self_eq_zero.mp hω)
  | succ n ih =>
    let b := u 0
    have hb : MemLp b ∞ μ := hu _
    have hbm : Measurable[g] b := hum _
    let s : Ω → ℝ := fun ω ↦ if 0 ≤ b ω then 1 else -1
    have hsm : Measurable[g] s := measurable_const.piecewise
      (measurableSet_le measurable_const hbm) measurable_const
    have hs : MemLp s ∞ μ := memLp_top_of_bound (m0 := m₀) (μ := μ)
      (hsm.stronglyMeasurable.mono hg).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by by_cases hω : 0 ≤ b ω <;> simp [s, hω])
    let k₀ := μ[|b| | m]
    let k : Ω → ℝ := fun ω ↦ if k₀ ω = 0 then 1 else k₀ ω
    have hk₀m : Measurable[m] k₀ := stronglyMeasurable_condExp.measurable
    have hkm : Measurable[m] k :=
      measurable_const.piecewise (measurableSet_eq_fun hk₀m measurable_const) hk₀m
    have hk₀ : MemLp k₀ ∞ μ := hb.abs.condExp (by simp)
    have hk : MemLp k ∞ μ := by
      have hs0 : MeasurableSet[m₀] {ω | k₀ ω = 0} :=
        (hmg.trans hg) _ (measurableSet_eq_fun hk₀m measurable_const)
      exact (memLp_top_const (1 : ℝ)).piecewise hs0.nullMeasurableSet (hk₀.restrict _)
    have hkb (ω : Ω) : k ω ≠ 0 := by
      by_cases hω : k₀ ω = 0 <;> simp [k, hω]
    let j (x : Ω → ℝ) := μ[s * x | m]
    let f (x : Ω → ℝ) := k * x - j x * b
    let adj (z : Ω → ℝ) := k * z - μ[z * b | m] * s
    have hjm (x : Ω → ℝ) : Measurable[m] (j x) := stronglyMeasurable_condExp.measurable
    have hj {x : Ω → ℝ} (hx : MemLp x ∞ μ) : MemLp (j x) ∞ μ :=
      (hs.mul (r := ∞) hx).condExp le_top
    have hfm {x : Ω → ℝ} (hx : Measurable[g] x) : Measurable[g] (f x) :=
      ((hkm.stronglyMeasurable.mono hmg).measurable.mul hx).sub
        (((hjm x).stronglyMeasurable.mono hmg).measurable.mul hbm)
    have hf {x : Ω → ℝ} (hx : MemLp x ∞ μ) : MemLp (f x) ∞ μ :=
      (hk.mul (r := ∞) hx).sub ((hj hx).mul (r := ∞) hb)
    have ham {z : Ω → ℝ} (hz : Measurable[g] z) : Measurable[g] (adj z) :=
      ((hkm.stronglyMeasurable.mono hmg).measurable.mul hz).sub
        ((stronglyMeasurable_condExp.mono hmg).measurable.mul hsm)
    have ha {z : Ω → ℝ} (hz : MemLp z ∞ μ) : MemLp (adj z) ∞ μ :=
      (hk.mul (r := ∞) hz).sub (((hz.mul (r := ∞) hb).condExp le_top).mul (r := ∞) hs)
    have hpull {a d x : Ω → ℝ} (ham : Measurable[m] a) (ha : MemLp a ∞ μ)
        (hd : MemLp d ∞ μ) (hx : MemLp x ∞ μ) :
        μ[(a * d) * x | m] =ᵐ[μ] a * μ[d * x | m] := by
      rw [mul_assoc]
      exact condExp_mul_of_stronglyMeasurable_left ham.stronglyMeasurable
        ((ha.mul (r := ∞) (hd.mul (r := ∞) hx)).integrable le_top)
        ((hd.mul (r := ∞) hx).integrable le_top)
    have hleft {z x : Ω → ℝ} (hz : MemLp z ∞ μ) (hx : MemLp x ∞ μ) :
        μ[adj z * x | m] =ᵐ[μ] k * μ[z * x | m] - μ[z * b | m] * μ[s * x | m] := by
      rw [show adj z * x = (k * z) * x - (μ[z * b | m] * s) * x by dsimp [adj]; rw [sub_mul]]
      exact (condExp_sub (((hk.mul (r := ∞) hz).mul (r := ∞) hx).integrable le_top)
        (((((hz.mul (r := ∞) hb).condExp le_top).mul (r := ∞) hs).mul (r := ∞) hx).integrable
          le_top) m).trans
        ((hpull hkm hk hz hx).sub
          (hpull stronglyMeasurable_condExp.measurable ((hz.mul (r := ∞) hb).condExp le_top) hs hx))
    have hpair {z x : Ω → ℝ} (hz : MemLp z ∞ μ) (hx : MemLp x ∞ μ) :
        μ[adj z * x | m] =ᵐ[μ] μ[z * f x | m] := by
      rw [show z * f x = (k * z) * x - (j x * z) * b by dsimp [f]; ring]
      have hr := (condExp_sub (((hk.mul (r := ∞) hz).mul (r := ∞) hx).integrable le_top)
        ((((hj hx).mul (r := ∞) hz).mul (r := ∞) hb).integrable le_top) m).trans
          ((hpull hkm hk hz hx).sub (hpull (hjm x) (hj hx) hz hb))
      refine (hleft hz hx).trans ((EventuallyEq.of_eq ?_).trans hr.symm)
      ext ω
      simp only [j, Pi.sub_apply, Pi.mul_apply]
      rw [mul_comm (μ[z * b | m] ω)]
    have hjb : j b = k₀ := by
      change μ[s * b | m] = μ[|b| | m]
      congr 1
      funext ω
      change s ω * b ω = |b ω|
      by_cases hω : 0 ≤ b ω
      · simp [s, hω, abs_of_nonneg hω]
      · simp [s, hω, abs_of_neg (lt_of_not_ge hω)]
    have hpivot {z : Ω → ℝ} (hz : MemLp z ∞ μ) : μ[adj z * b | m] =ᵐ[μ] 0 := by
      let C := lpNorm z ∞ μ
      have hC : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ C := ae_le_lpNorm_exponent_top hz
      have hzb : |z * b| ≤ᵐ[μ] C • |b| := by
        filter_upwards [hC] with ω hω
        simpa [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs] using
          (mul_le_mul_of_nonneg_right hω (abs_nonneg (b ω)))
      have hbound := (abs_condExp_ae_le_condExp_abs (m := m) (z * b)).trans
        ((condExp_mono ((hz.mul (r := ∞) hb).integrable le_top).abs
          ((hb.integrable le_top).abs.smul C) hzb).trans_eq (condExp_smul C |b| m))
      filter_upwards [hleft hz hb, hbound] with ω hω hωb
      change μ[adj z * b | m] ω = 0
      rw [hω]
      change k ω * μ[z * b | m] ω - μ[z * b | m] ω * j b ω = 0
      rw [hjb]
      by_cases hω0 : k₀ ω = 0
      · have hzero : μ[z * b | m] ω = 0 := abs_nonpos_iff.mp (by simpa [k₀, hω0] using hωb)
        simp [hω0, hzero]
      · simp [k, hω0, mul_comm]
    obtain ⟨a, ham', hay⟩ := ih (fun i ↦ f (u i.succ)) (f y)
      (fun i ↦ hfm (hum _)) (hfm hym) (fun i ↦ hf (hu _)) (hf hy) fun z hzm hz hzu ↦ by
        have h0 : ∀ i, μ[adj z * u i | m] =ᵐ[μ] 0 := by
          intro i
          refine Fin.cases (hpivot hz) (fun i ↦ ?_) i
          exact (hpair hz (hu i.succ)).trans (hzu i)
        exact (hpair hz hy).symm.trans (h (adj z) (ham hzm) (ha hz) h0)
    let d : Ω → ℝ := fun ω ↦ (j y ω - ∑ i, a i ω * j (u i.succ) ω) / k ω
    have hdm : Measurable[m] d :=
      ((hjm y).sub (Finset.measurable_sum _ fun i _ ↦ (ham' i).mul (hjm _))).div hkm
    refine ⟨Fin.cons d a, fun i ↦ Fin.cases hdm (fun i ↦ ham' i) i, ?_⟩
    filter_upwards [hay] with ω hw
    simp only [f, Pi.sub_apply, Pi.mul_apply, mul_sub, Finset.sum_sub_distrib] at hw
    have hr (x : Fin n → Ω → ℝ) :
        ∑ i, a i ω * (k ω * x i ω) = k ω * ∑ i, a i ω * x i ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hl (x : Fin n → Ω → ℝ) :
        ∑ i, a i ω * (x i ω * b ω) = (∑ i, a i ω * x i ω) * b ω := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hr (fun i ↦ u i.succ), hl (fun i ↦ j (u i.succ))] at hw
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, d]
    field_simp [hkb ω]
    linear_combination hw

/-- If every bounded `g`-measurable test annihilating the finite family `u` conditionally on
`m` also annihilates `y`, then `y` is an a.e. linear combination of `u` with
`m`-measurable real coefficients. The coefficients need not be bounded. -/
theorem exists_measurable_sum_mul_of_condExp_annihilators (hmg : m ≤ g) (hg : g ≤ m₀)
    {n : ℕ} {u : Fin n → Ω → ℝ} {y : Ω → ℝ}
    (hum : ∀ i, Measurable[g] (u i)) (hym : Measurable[g] y)
    (h : ∀ z : Ω → ℝ, Measurable[g] z → MemLp z ∞ μ →
      (∀ i, Integrable (z * u i) μ) → Integrable (z * y) μ →
      (∀ i, μ[z * u i | m] =ᵐ[μ] 0) → μ[z * y | m] =ᵐ[μ] 0) :
    ∃ a : Fin n → Ω → ℝ, (∀ i, Measurable[m] (a i)) ∧
      y =ᵐ[μ] fun ω ↦ ∑ i, a i ω * u i ω := by
  let w : Ω → ℝ := fun ω ↦ (1 + |y ω| + ∑ i, |u i ω|)⁻¹
  have hwm : Measurable[g] w :=
    ((measurable_const.add (continuous_abs.measurable.comp hym)).add
      (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp (hum i))).inv
  have hn (ω : Ω) : 0 ≤ ∑ i, |u i ω| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp (ω : Ω) : 0 < 1 + |y ω| + ∑ i, |u i ω| := by linarith [abs_nonneg (y ω), hn ω]
  have hw (ω : Ω) : 0 < w ω := inv_pos.mpr (hp ω)
  have hbu (i : Fin n) (ω : Ω) : |u i ω| ≤ 1 + |y ω| + ∑ i, |u i ω| := by
    have hle := Finset.single_le_sum (f := fun j ↦ |u j ω|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    linarith [abs_nonneg (y ω)]
  have hbounded {x : Ω → ℝ} (hxm : Measurable[g] x)
      (hx : ∀ ω, |x ω| ≤ 1 + |y ω| + ∑ i, |u i ω|) : MemLp (w * x) ∞ μ := by
    refine memLp_top_of_bound ((hwm.mul hxm).stronglyMeasurable.mono hg).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (hw ω)]
    exact (inv_mul_le_iff₀ (hp ω)).2 (by simpa using hx ω)
  have hb (i : Fin n) : MemLp (w * u i) ∞ μ := hbounded (hum i) (hbu i)
  have hby : MemLp (w * y) ∞ μ := hbounded hym fun ω ↦ by linarith [hn ω]
  have hbw : MemLp w ∞ μ := by
    have h1 := hbounded (x := (1 : Ω → ℝ)) measurable_const fun ω ↦ by
      change |(1 : ℝ)| ≤ _
      rw [abs_one]
      linarith [abs_nonneg (y ω), hn ω]
    rwa [mul_one] at h1
  obtain ⟨a, ham, ha⟩ := exists_measurable_sum_mul_of_bounded_condExp_annihilators
    (m₀ := m₀) (g := g) (μ := μ) (hmg.trans hg) hmg hg n
    (fun i ↦ w * u i) (w * y) (fun i ↦ hwm.mul (hum i)) (hwm.mul hym) hb hby
    (fun z hzm hz hzu ↦ by
      simpa only [mul_assoc] using h (z * w) (hzm.mul hwm) (hz.mul (r := ∞) hbw)
        (fun i ↦ by simpa only [mul_assoc] using (hz.mul (r := ∞) (hb i)).integrable le_top)
        (by simpa only [mul_assoc] using (hz.mul (r := ∞) hby).integrable le_top)
        (fun i ↦ by simpa only [mul_assoc] using hzu i))
  refine ⟨a, ham, ?_⟩
  filter_upwards [ha] with ω hω
  apply mul_left_cancel₀ (hw ω).ne'
  simp only [Pi.mul_apply] at hω
  rw [Finset.mul_sum]
  exact hω.trans (Finset.sum_congr rfl fun i _ ↦ by ring)

end MathFinLib
