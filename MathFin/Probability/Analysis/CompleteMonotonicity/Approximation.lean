/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Probability.Analysis.CompleteMonotonicity.Mixtures
public import MathFin.Probability.Analysis.CompleteMonotonicity.TaylorBound

/-!
# Approximation by finite positive mixtures

Taylor polynomials evaluated at a shifted exponential argument produce a sequence
of positive exponential mixtures converging pointwise on positive times.

## Main results

* `cm_approximation`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Hyper/PickApprox.lean`.

## Tags

American put, complete monotonicity, Pick function, Laplace transform, MSC 44A10, JEL G13
-/

@[expose] public section

namespace MathFin.CompleteMonotonicity

open MathFin.BlackScholes.AmericanPut.Hyper
open Set Filter
open scoped Topology
noncomputable section

private theorem shifted_argument_limit (T : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ T+n-n*Real.exp (-t/n)) atTop (𝓝 (T+t)) := by
  have hu : Tendsto (fun n : ℕ ↦ -t/(n:ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_atTop_atTop.const_div_atTop _, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_ne_zero (neg_ne_zero.mpr ht.ne') (by positivity)
  have hx := (((Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hu).const_mul t).const_add T
  rw [Real.exp_zero, mul_one] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  field_simp
  ring

private def cmCoeff (f : ℝ → ℝ) (T : ℝ) (n j : ℕ) : ℝ :=
  (n:ℝ)^j / (j.factorial:ℝ) * ((-1:ℝ)^j * iteratedDeriv j f (T+n))

variable {f : ℝ → ℝ} {T : ℝ}

theorem cm_approximation (hf : CompletelyMonotoneFrom f T) :
    ∃ (A : ℕ → ℕ → ℝ) (C : ℝ), MixtureBound A C ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ mixSum A n t) atTop (𝓝 (f (T+t))) := by
  have hfT : 0 ≤ f T := by simpa using (hf T le_rfl).2 0
  refine ⟨cmCoeff f T, 1 + f T, ⟨by positivity, ?_, ?_⟩, ?_⟩
  · intro n j
    exact mul_nonneg (by positivity) ((hf (T+n) (by simp)).2 j)
  · intro n
    by_cases hn : n = 0
    · simp [hn, cmCoeff]
    have hn' : 0 < (n:ℝ) := by positivity
    exact (cm_taylor_bound hf hn' hn' le_rfl (n^2)).1.trans (by linarith)
  intro t ht
  let G := fun n : ℕ ↦ f (T+n-n*Real.exp (-t/n))
  have herr : ∀ᶠ n in atTop, 0 ≤ G n - mixSum (cmCoeff f T) n t ∧
      G n - mixSum (cmCoeff f T) n t ≤ Real.exp (-t*(n:ℝ))*f T := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    let x := (n:ℝ)*Real.exp (-t/n)
    have hx : 0 < x := by unfold x; positivity
    have hxn : x ≤ (n:ℝ) := mul_le_of_le_one_right hn'.le
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hn'.le))
    have hex : x/n = Real.exp (-t/n) := by unfold x; field_simp
    have hp (j : ℕ) : (x/n)^j = Real.exp (-((j:ℝ)/n)*t) := by
      rw [hex, ← Real.exp_nat_mul]
      congr 1
      ring
    have hq : (x/n)^(n^2) = Real.exp (-t*(n:ℝ)) := by
      rw [hp]
      push_cast
      field_simp
    have hsum : (∑ j ∈ Finset.range (n^2+1), cmCoeff f T n j * (x/n)^j) =
        mixSum (cmCoeff f T) n t := by
      unfold mixSum
      simp only [hp]
    rw [← hsum, ← hq]
    exact (cm_taylor_bound hf hn' hx hxn (n^2)).2
  have he : Tendsto (fun n : ℕ ↦ Real.exp (-t*(n:ℝ))*f T) atTop (𝓝 0) := by
    have hlim := (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))).mul_const (f T)
    simpa only [Function.comp_apply, zero_mul] using hlim
  have hd : Tendsto (fun n ↦ G n - mixSum (cmCoeff f T) n t) atTop (𝓝 0) :=
    squeeze_zero' (herr.mono fun _ h ↦ h.1) (herr.mono fun _ h ↦ h.2) he
  have hG : Tendsto G atTop (𝓝 (f (T+t))) :=
    ((hf (T+t) (le_add_of_nonneg_right ht.le)).1.continuousAt.tendsto).comp
      (shifted_argument_limit T ht)
  simpa only [sub_zero, sub_sub_cancel] using hG.sub hd

end

end MathFin.CompleteMonotonicity
