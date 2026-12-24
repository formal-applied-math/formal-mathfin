/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Insurance.OptimalDividends.WaitingBoundary
public import MathFinLib.Probability.Laws.ExponentialMGF
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two insurers for which waiting on the free boundary is optimal

Let every claim cost company 1 a fixed amount `m` and company 2 an exponential amount of rate `d`.
Then the gain from surviving the next claim is explicit, and the criterion of `IsWaitingArc` becomes
three inequalities between numbers. For each such model there is a piece of the free boundary of
company 2 at which every optimal strategy pays nothing for a positive time
(`HasExponentialClaims.exists_isWaitingBoundaryPoint`).

The second part has one model with numbers, `twoInsurers`. So the statement "at every point of the
free boundary an optimal strategy pays a lump or keeps the surplus on the boundary" is false.

What is not shown: the conjecture of Azcue and Muler (2018, Section 6) is about the free boundaries
in their two numerical examples. There each claim hits one company and the companies may merge.
Azcue, Muler and Palmowski (2019, Section 6) describe a control of this kind from numerical results:
on one boundary neither company pays and the surplus moves into the non-action region.

## Main definitions

* `DividendModel.HasExponentialClaims`: the family of claim laws.
* `DividendModel.twoInsurers`: the model with premium rates `1` and `17`, a claim of `2` for company
  1 and of an `Exp(1)` amount for company 2, and discount rate, claim rate and weights `1`.

## Main results

* `DividendModel.HasExponentialClaims.exists_isWaitingBoundaryPoint`: the piece of the boundary for
  the family.
* `DividendModel.twoInsurers_isWaitingBoundaryPoint`: the piece for `twoInsurers`, in closed form.
* `DividendModel.twoInsurers_not_lump_not_slide`: at these points of the free boundary the optimal
  strategies pay no lump and do not stay in the closed payment regions, so not on the boundary.
  `DividendModel.exists_mem_frontier_not_lump_not_slide` is one such point.

## References

* [P. Azcue and N. Muler, *A multidimensional problem of optimal dividends with irreversible
  switching: a convergent numerical scheme*][AzcueMuler2018], Section 6
* [P. Azcue, N. Muler and Z. Palmowski, *Optimal dividend payments for a two-dimensional insurance
  risk process*][AzcueMulerPalmowski2019], Section 6

## Tags

optimal dividends, singular control, free boundary, exponential claims, ruin, MSC 91G05, MSC 93E20,
JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

namespace MathFinLib

namespace DividendModel

variable {M : DividendModel (Fin 2)} {m d : ℝ}

/-- Every claim costs company 1 the amount `m` and company 2 an exponential amount of rate `d`. -/
def HasExponentialClaims (M : DividendModel (Fin 2)) (m d : ℝ) : Prop :=
  M.claimLaw = (expMeasure d).map fun ξ ↦ ![m, ξ]

/-- The number `κ = λ (C d - a₂) / (c a₂)`, with `C` the `premiumWorth`. The best level of company 2
is `log κ / d`. -/
noncomputable def levelRatio (M : DividendModel (Fin 2)) (d : ℝ) : ℝ :=
  M.intensity * (M.premiumWorth * d - M.weight 1) / (M.discount * M.weight 1)

/-- The slope of the gain at the surplus `log κ / d - p₂ w` of company 2, for `w ≥ 0`. -/
noncomputable def exponentialSlope (M : DividendModel (Fin 2)) (d w : ℝ) : ℝ :=
  M.discount * M.weight 1 / (M.discount + M.intensity) *
    (Real.exp (d * M.premium 1 * max w 0) - 1)

namespace HasExponentialClaims

lemma claim_eq (hF : M.HasExponentialClaims m d) : ∀ᵐ α ∂M.claimLaw, α 0 = m := by
  rw [hF]
  exact (ae_map_iff (by fun_prop : Measurable fun ξ : ℝ ↦ ![m, ξ]).aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)).2 (.of_forall fun _ ↦ rfl)

/-- The gain at the level `m` of company 1. -/
lemma levelGain_eq (hF : M.HasExponentialClaims m d) (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    M.levelGain m y = M.discount * M.weight 1 / (M.discount + M.intensity) *
      (M.levelRatio d * (1 - Real.exp (-(d * y))) / d - y) - M.weight 0 * m := by
  have hm : Measurable fun ξ : ℝ ↦ ![m, ξ] := by fun_prop
  have hpre : (fun ξ : ℝ ↦ ![m, ξ]) ⁻¹' Iic ![m, y] = Iic y := by
    ext ξ
    simp [Pi.le_def, Fin.forall_fin_two]
  have hmeas : Measurable fun α : Fin 2 → ℝ ↦ M.weight ⬝ᵥ (![m, y] - α) + M.premiumWorth + 0 :=
    ((M.measurable_dotProduct_weight.comp (measurable_const.sub measurable_id)).add_const
      _).add_const _
  have h1 : ∫ α in Iic ![m, y], (M.weight ⬝ᵥ (![m, y] - α) + M.premiumWorth + 0) ∂M.claimLaw
      = ∫ ξ in Iic y, (M.weight 1 * (y - ξ) + M.premiumWorth) ∂expMeasure d := by
    rw [hF, setIntegral_map measurableSet_Iic hmeas.aestronglyMeasurable hm.aemeasurable, hpre]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [dotProduct, Fin.sum_univ_two]
  have hβ := M.clock_rate_pos
  have hc := M.discount_pos
  have ha := M.weight_pos 1
  rw [levelGain, holdGain, h1, setIntegral_affine_expMeasure hd hy, levelRatio]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The gain has the slope `exponentialSlope d w` at the surplus `log κ / d - p₂ w`. -/
lemma hasDerivAt_levelGain (hF : M.HasExponentialClaims m d) (hd : 0 < d) (hκ : 0 < M.levelRatio d)
    {w : ℝ} (hw : 0 ≤ w) (hw' : M.premium 1 * w < Real.log (M.levelRatio d) / d) :
    HasDerivAt (M.levelGain m) (M.exponentialSlope d w)
      (Real.log (M.levelRatio d) / d - M.premium 1 * w) := by
  set z := Real.log (M.levelRatio d) / d - M.premium 1 * w with hz
  have h1 : HasDerivAt (fun z ↦ Real.exp (-(d * z))) (Real.exp (-(d * z)) * -(d * 1)) z :=
    ((hasDerivAt_id z).const_mul d).neg.exp
  have h2 : M.levelRatio d * Real.exp (-(d * z)) = Real.exp (d * M.premium 1 * w) := by
    nth_rewrite 1 [← Real.exp_log hκ]
    rw [← Real.exp_add, hz]
    congr 1
    field_simp
    ring
  refine ((((((h1.const_sub 1).const_mul (M.levelRatio d)).div_const d).sub
    (hasDerivAt_id z)).const_mul (M.discount * M.weight 1 / (M.discount + M.intensity))).sub_const
      (M.weight 0 * m)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds (sub_pos.2 hw')] with y hy using hF.levelGain_eq hd (le_of_lt hy)
  · rw [exponentialSlope, max_eq_left hw, ← h2]
    field_simp

lemma concaveOn_levelGain (hF : M.HasExponentialClaims m d) (hd : 0 < d)
    (hκ : 0 < M.levelRatio d) : ConcaveOn ℝ (Ici 0) (M.levelGain m) := by
  have hA : 0 ≤ M.discount * M.weight 1 / (M.discount + M.intensity) :=
    (div_pos (mul_pos M.discount_pos (M.weight_pos 1)) M.clock_rate_pos).le
  have h1 : ConvexOn ℝ (Ici 0) fun y ↦ Real.exp (-(d * y)) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have := convexOn_exp.2 (mem_univ (-(d * x))) (mem_univ (-(d * y))) ha hb hab
    refine (congrArg Real.exp ?_).trans_le this
    simp only [smul_eq_mul]
    ring
  have h2 : ConvexOn ℝ (Ici 0) fun y : ℝ ↦ y := convexOn_id (convex_Ici 0)
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h3 := h1.2 hx hy ha hb hab
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hA (div_pos hκ hd).le)
  rw [hF.levelGain_eq hd hx, hF.levelGain_eq hd hy,
    hF.levelGain_eq hd ((convex_Ici (0 : ℝ)) hx hy ha hb hab)]
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul] at h4 ⊢
  rw [← sub_nonneg] at h4 ⊢
  refine h4.trans_eq ?_
  ring

/-- The largest gain at the level `m` of company 1. -/
lemma levelGain_best (hF : M.HasExponentialClaims m d) (hd : 0 < d) (hκ : 1 ≤ M.levelRatio d) :
    M.levelGain m (Real.log (M.levelRatio d) / d)
      = M.discount * M.weight 1 / (M.discount + M.intensity) / d
          * (M.levelRatio d - 1 - Real.log (M.levelRatio d)) - M.weight 0 * m := by
  have h0 : 0 < M.levelRatio d := one_pos.trans_le hκ
  rw [hF.levelGain_eq hd (div_nonneg (Real.log_nonneg hκ) hd.le), mul_div_cancel₀ _ hd.ne',
    Real.exp_neg, Real.exp_log h0]
  field_simp

/-- `log κ / d` is the best level of company 2. -/
lemma levelGain_le (hF : M.HasExponentialClaims m d) (hd : 0 < d) (hκ : 1 ≤ M.levelRatio d) {z : ℝ}
    (hz : 0 ≤ z) : M.levelGain m z ≤ M.levelGain m (Real.log (M.levelRatio d) / d) := by
  have h0 : 0 < M.levelRatio d := one_pos.trans_le hκ
  have hA : 0 ≤ M.discount * M.weight 1 / (M.discount + M.intensity) / d :=
    (div_pos (div_pos (mul_pos M.discount_pos (M.weight_pos 1)) M.clock_rate_pos) hd).le
  have h1 := Real.add_one_le_exp (Real.log (M.levelRatio d) + -(d * z))
  rw [Real.exp_add, Real.exp_log h0] at h1
  have h2 := mul_le_mul_of_nonneg_left (show M.levelRatio d * (1 - Real.exp (-(d * z))) - d * z
    ≤ M.levelRatio d - 1 - Real.log (M.levelRatio d) by linarith) hA
  rw [hF.levelGain_best hd hκ, hF.levelGain_eq hd hz]
  refine (le_of_eq ?_).trans (sub_le_sub_right h2 _)
  field_simp

/-- The numerical form of `IsThreshold` for exponential claims. -/
lemma isThreshold (hF : M.HasExponentialClaims m d) (hd : 0 < d) (hm : 0 < m)
    (hκ : 1 ≤ M.levelRatio d) {γ h : ℝ}
    (hγ : γ = M.levelGain m (Real.log (M.levelRatio d) / d)) (hγ0 : 0 ≤ γ) (h0 : 0 ≤ h)
    (hhm : h ≤ m) (h1 : M.intensity * γ ≤ M.discount * (M.weight 0 * h))
    (h2 : (M.discount + M.intensity) * γ ≤ M.discount * (M.weight 0 *
      ((h + M.premium 0 / (M.discount + M.intensity)) *
          Real.exp ((M.discount + M.intensity) * ((m - h) / M.premium 0))
        - (m + M.premium 0 / (M.discount + M.intensity))))) : M.IsThreshold m γ :=
  ⟨hm, hF.claim_eq, hγ0, fun _ hz ↦ hγ ▸ hF.levelGain_le hd hκ hz, h, h0, hhm, h1, h2⟩

end HasExponentialClaims

/-! ### The slope and the waiting time -/

lemma continuous_exponentialSlope (M : DividendModel (Fin 2)) (d : ℝ) :
    Continuous (M.exponentialSlope d) := by
  unfold exponentialSlope
  fun_prop

lemma exponentialSlope_of_nonpos (M : DividendModel (Fin 2)) (d : ℝ) {w : ℝ} (hw : w ≤ 0) :
    M.exponentialSlope d w = 0 := by
  simp [exponentialSlope, max_eq_right hw]

lemma exponentialSlope_pos (M : DividendModel (Fin 2)) (hd : 0 < d) {w : ℝ} (hw : 0 < w) :
    0 < M.exponentialSlope d w := by
  rw [exponentialSlope, max_eq_left hw.le]
  exact mul_pos (div_pos (mul_pos M.discount_pos (M.weight_pos 1)) M.clock_rate_pos)
    (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos (mul_pos hd (M.premium_pos 1)) hw)))

lemma monotone_exponentialSlope (M : DividendModel (Fin 2)) (hd : 0 < d) :
    Monotone (M.exponentialSlope d) := by
  intro v w hvw
  have hA := (div_pos (mul_pos M.discount_pos (M.weight_pos 1)) M.clock_rate_pos).le
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (max_le_max_right 0 hvw) (mul_pos hd (M.premium_pos 1)).le)) 1) hA

/-- The mean slope in closed form. -/
lemma meanSlope_exponentialSlope (M : DividendModel (Fin 2)) (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) :
    M.meanSlope (M.exponentialSlope d) T
      = M.discount * M.weight 1 / (M.discount + M.intensity) *
        ((M.discount + M.intensity) / (M.discount + M.intensity + d * M.premium 1) *
            (Real.exp (d * M.premium 1 * T) - Real.exp (-((M.discount + M.intensity) * T)))
          - (1 - Real.exp (-((M.discount + M.intensity) * T)))) := by
  have hβ := M.clock_rate_pos
  have hq : 0 < d * M.premium 1 := mul_pos hd (M.premium_pos 1)
  have := isProbabilityMeasure_expMeasure hβ
  set β := M.discount + M.intensity
  set q := d * M.premium 1
  have hlt : -q < β := (neg_neg_of_pos hq).trans hβ
  have i1 : Integrable (fun u ↦ Real.exp (-q * u)) (expMeasure β) :=
    integrable_exp_mul_expMeasure hβ hlt
  have e1 : ∫ u, Real.exp (-q * u) ∂expMeasure β = β / (β + q) := by
    simpa [mgf] using mgf_id_expMeasure hβ hlt
  have i2 := i1.sub (integrable_const (1 : ℝ))
  obtain ⟨i3, e3⟩ := integral_expMeasure_delay hβ hT i2
  have h (u : ℝ) : Real.exp (q * max (T - u) 0) - 1 = Real.exp (q * T) * Real.exp (-q * u) - 1
      - if T ≤ u then ((fun u : ℝ ↦ Real.exp (-q * u)) - fun _ : ℝ ↦ (1 : ℝ)) (u - T) else 0 := by
    split_ifs with hu
    · rw [max_eq_right (sub_nonpos.2 hu), Pi.sub_apply, ← Real.exp_add]
      simp only [mul_zero, Real.exp_zero]
      rw [show q * T + -q * u = -q * (u - T) by ring]
      ring
    · rw [max_eq_left (sub_nonneg.2 (not_le.1 hu).le), ← Real.exp_add, sub_zero]
      ring_nf
  simp only [meanSlope, clock, exponentialSlope]
  rw [integral_const_mul]
  congr 1
  change ∫ u, (Real.exp (q * max (T - u) 0) - 1) ∂expMeasure β = _
  simp only [h]
  rw [integral_sub (f := fun u ↦ Real.exp (q * T) * Real.exp (-q * u) - 1)
    ((i1.const_mul _).sub (integrable_const _)) i3, e3,
    integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul, e1,
    integral_sub' i1 (integrable_const _), e1]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-! ### The family -/

/-- **A piece of the free boundary at which waiting is optimal, for exponential claims.** Let every
claim cost company 1 the amount `m` and company 2 an exponential amount of rate `d`. If `κ > 1`, the
largest gain is positive and `IsThreshold` holds, then for all small `T > 0` the point
`approach m (log κ / d) t T` with `t = waitTime (exponentialSlope d) T` is on the free boundary, and
every optimal strategy waits there. -/
theorem HasExponentialClaims.exists_isWaitingBoundaryPoint (hF : M.HasExponentialClaims m d)
    (hd : 0 < d) (hκ : 1 < M.levelRatio d)
    (hγ : M.IsThreshold m (M.levelGain m (Real.log (M.levelRatio d) / d)))
    (hpos : 0 < M.levelGain m (Real.log (M.levelRatio d) / d)) :
    ∃ T₁ > 0, ∀ T, 0 < T → T < T₁ → M.IsWaitingBoundaryPoint 1
      (M.approach m (Real.log (M.levelRatio d) / d) (M.waitTime (M.exponentialSlope d) T) T)
      (M.waitTime (M.exponentialSlope d) T) := by
  have hy : 0 < Real.log (M.levelRatio d) / d := div_pos (Real.log_pos hκ) hd
  have hp := M.premium_pos 1
  obtain ⟨T₁, -, h⟩ := exists_isWaitingArc_of_hasDerivAt
    (d := Real.log (M.levelRatio d) / d / (2 * M.premium 1)) hγ hpos
    (hF.concaveOn_levelGain hd (one_pos.trans hκ)) hy (by positivity)
    (M.continuous_exponentialSlope d) (M.monotone_exponentialSlope hd)
    (fun _ ↦ M.exponentialSlope_of_nonpos d) (fun _ ↦ M.exponentialSlope_pos hd)
    fun w hw hw1 ↦ hF.hasDerivAt_levelGain hd (one_pos.trans hκ) hw (by
      rw [le_div_iff₀ (by positivity)] at hw1
      linarith)
  exact ⟨T₁, h.end_pos, fun T hT hT1 ↦ h.isWaitingBoundaryPoint hT hT1⟩

/-! ### Two insurers -/

/-- Two companies with premium rates `1` and `17`. Claims arrive at rate `1`. A claim costs company
1 the amount `2` and company 2 an `Exp(1)` amount. The discount rate and both weights are `1`. -/
noncomputable def twoInsurers : DividendModel (Fin 2) where
  premium := ![1, 17]
  weight := 1
  discount := 1
  intensity := 1
  claimLaw := (expMeasure 1).map fun ξ ↦ ![2, ξ]
  premium_pos := by simp [Fin.forall_fin_two]
  weight_pos := by simp
  discount_pos := one_pos
  intensity_pos := one_pos
  isProbabilityMeasure_claimLaw :=
    have := isProbabilityMeasure_expMeasure one_pos
    inferInstance
  claim_nonneg := by
    refine (ae_map_iff (by fun_prop : Measurable fun ξ : ℝ ↦ ![2, ξ]).aemeasurable
      measurableSet_Ici).2 ?_
    filter_upwards [ae_expMeasure_pos one_pos] with ξ hξ
    simp [Pi.le_def, Fin.forall_fin_two, hξ.le]

private lemma hasExponentialClaims_twoInsurers : twoInsurers.HasExponentialClaims 2 1 := rfl

private lemma levelRatio_twoInsurers : twoInsurers.levelRatio 1 = 8 := by
  norm_num [levelRatio, premiumWorth, twoInsurers, dotProduct, Fin.sum_univ_two]

private lemma meanSlope_twoInsurers {T : ℝ} (hT : 0 ≤ T) :
    twoInsurers.meanSlope (twoInsurers.exponentialSlope 1) T
      = (Real.exp (17 * T) - Real.exp (-(2 * T))) / 19 - (1 - Real.exp (-(2 * T))) / 2 := by
  rw [meanSlope_exponentialSlope _ one_pos hT]
  norm_num [twoInsurers]
  ring

/-- `twoInsurers` has an arc up to `T₁ = 1/250`. -/
private lemma isWaitingArc_twoInsurers :
    twoInsurers.IsWaitingArc 2 (Real.log 8) (1 / 250) (twoInsurers.exponentialSlope 1) := by
  have hF := hasExponentialClaims_twoInsurers
  have hκ := levelRatio_twoInsurers
  have hlog : 2.0794 < Real.log 8 ∧ Real.log 8 < 2.0795 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    constructor <;> push_cast <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hexp3 : (11 : ℝ) ≤ Real.exp 3 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    calc (11 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
  have hquad {s : ℝ} (h : |s| ≤ 1) : Real.exp s ≤ 1 + s + s ^ 2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2]
  have hc : twoInsurers.discount = 1 := rfl
  have hl : twoInsurers.intensity = 1 := rfl
  have ha0 : twoInsurers.weight 0 = 1 := rfl
  have ha1 : twoInsurers.weight 1 = 1 := rfl
  have hp0 : twoInsurers.premium 0 = 1 := rfl
  have hp1 : twoInsurers.premium 1 = 17 := rfl
  -- the gain and its slope on the arc
  have hgain (w : ℝ) (h1 : w ≤ 1 / 250) : twoInsurers.levelGain 2 (Real.log 8 - 17 * w)
      = (4 - Real.log 8 + 17 * w - Real.exp (17 * w)) / 2 := by
    rw [hF.levelGain_eq one_pos (by linarith), hκ, hc, hl, ha0, ha1,
      show -(1 * (Real.log 8 - 17 * w)) = 17 * w - Real.log 8 by ring, Real.exp_sub,
      Real.exp_log (by norm_num)]
    ring
  have hslope (w : ℝ) (h0 : 0 ≤ w) :
      twoInsurers.exponentialSlope 1 w = (Real.exp (17 * w) - 1) / 2 := by
    rw [exponentialSlope, max_eq_left h0, hc, hl, ha1, hp1]
    ring_nf
  have hexp (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1 / 250) :
      1 ≤ Real.exp (17 * w) ∧ Real.exp (17 * w) ≤ 1.0727 ∧ Real.exp (17 * w) ≤ 1.005 + 17 * w := by
    have h := hquad (s := 17 * w) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h2 : (17 * w) ^ 2 ≤ (17 * (1 / 250)) ^ 2 := by gcongr
    refine ⟨Real.one_le_exp (by linarith), ?_, ?_⟩ <;> norm_num at h2 <;> linarith
  have hμ : twoInsurers.meanSlope (twoInsurers.exponentialSlope 1) (1 / 250) ≤ 1 / 3000 := by
    have h1 := hquad (s := 17 * (1 / 250)) (abs_le.2 ⟨by norm_num, by norm_num⟩)
    have h2 := hquad (s := -(2 * (1 / 250))) (abs_le.2 ⟨by norm_num, by norm_num⟩)
    rw [meanSlope_twoInsurers (by norm_num)]
    norm_num at h1 h2 ⊢
    linarith
  have hμ0 : 0 ≤ twoInsurers.meanSlope (twoInsurers.exponentialSlope 1) (1 / 250) :=
    integral_nonneg fun u ↦ (le_or_gt (1 / 250 - u) 0).elim
      (fun h ↦ (twoInsurers.exponentialSlope_of_nonpos 1 h).ge)
      fun h ↦ (twoInsurers.exponentialSlope_pos one_pos h).le
  have hbest := hgain 0 (by norm_num)
  simp only [mul_zero, sub_zero, add_zero, Real.exp_zero] at hbest
  have hy (w : ℝ) : Real.log 8 - 17 * w = Real.log (twoInsurers.levelRatio 1) / 1
      - twoInsurers.premium 1 * w := by rw [hκ, hp1, div_one]
  refine isWaitingArc_of_concaveOn ?_ (hF.concaveOn_levelGain one_pos (by rw [hκ]; norm_num))
    (by norm_num) (twoInsurers.continuous_exponentialSlope 1)
    (twoInsurers.monotone_exponentialSlope one_pos)
    (fun _ ↦ twoInsurers.exponentialSlope_of_nonpos 1)
    (fun _ ↦ twoInsurers.exponentialSlope_pos one_pos) (fun w h0 h1 ↦ ?_)
    (fun w h0 h1 ↦ ?_) ?_ ?_ ?_
  · refine hF.isThreshold one_pos two_pos (by rw [hκ]; norm_num) (h := 1 / 2)
      (by rw [hκ, div_one]) (by rw [hbest]; linarith) (by norm_num) (by norm_num) ?_ ?_
    · rw [hbest, hc, hl, ha0]
      linarith
    · rw [hbest, hc, hl, ha0, hp0, show ((1 : ℝ) + 1) * ((2 - 1 / 2) / 1) = 3 by norm_num]
      linarith
  · have := hF.hasDerivAt_levelGain one_pos (by rw [hκ]; norm_num) h0
      (by rw [hκ, hp1, div_one]; linarith)
    rwa [hκ, div_one] at this
  · obtain ⟨h2, h3, h4⟩ := hexp w h0 h1
    rw [hp1, hgain w h1, hslope w h0]
    have h5 := mul_le_mul (show Real.exp (17 * w) - 1 ≤ 0.0727 by linarith)
      (show Real.log 8 - 17 * w ≤ 2.0795 by linarith) (by linarith) (by norm_num)
    linarith
  · obtain ⟨h2, h3, h4⟩ := hexp (1 / 250) (by norm_num) le_rfl
    rw [hp1, hgain _ le_rfl, hc, hl, ha0, ha1]
    have h5 := mul_le_mul hμ hμ hμ0 (by norm_num)
    have h6 := mul_le_mul hμ hlog.2.le (by linarith) (by norm_num)
    linarith
  · rw [hp0, hc, hl, ha1]
    linarith
  · rw [hp1, hc, hl, ha1]
    linarith

/-- The time that company 1 waits in `twoInsurers`, if company 2 then needs the premiums of the time
`T` to reach its best level `log 8`. -/
noncomputable def twoInsurersTime (T : ℝ) : ℝ :=
  Real.log (1 + (Real.exp (17 * T) - Real.exp (-(2 * T))) / 19 - (1 - Real.exp (-(2 * T))) / 2) / 2

/-- **On the free boundary, waiting can be the only optimal control.** For `twoInsurers` and every
`0 < T < 1/250` let `t = twoInsurersTime T`. The point `(2 - t, log 8 - 17 (T + t))` is on the free
boundary of company 2, and every optimal strategy from there pays nothing before the time `t > 0`
and before the first claim. For `T = 1/500` the point is about `(1.99998, 2.04515)`. -/
theorem twoInsurers_isWaitingBoundaryPoint {T : ℝ} (hT : 0 < T) (hT1 : T < 1 / 250) :
    twoInsurers.IsWaitingBoundaryPoint 1
      ![2 - twoInsurersTime T, Real.log 8 - 17 * (T + twoInsurersTime T)] (twoInsurersTime T) := by
  have h := isWaitingArc_twoInsurers.isWaitingBoundaryPoint hT hT1
  have h1 : twoInsurers.waitTime (twoInsurers.exponentialSlope 1) T = twoInsurersTime T := by
    rw [waitTime, meanSlope_twoInsurers hT.le, twoInsurersTime]
    norm_num [twoInsurers, add_sub_assoc]
  rw [h1] at h
  simpa [approach, twoInsurers] using h

/-- **The dichotomy "slide or lump" is false on a whole piece of the boundary.** In `twoInsurers`
the points of `twoInsurers_isWaitingBoundaryPoint` are on the boundary between the payment region of
company 2 and the waiting region. From each of them an optimal strategy exists, no optimal strategy
pays a lump at once, and none keeps the surplus in the closed payment regions for a positive time.
So none keeps it on their boundaries. -/
theorem twoInsurers_not_lump_not_slide {T : ℝ} (hT : 0 < T) (hT1 : T < 1 / 250) :
    let P : Fin 2 → ℝ := ![2 - twoInsurersTime T, Real.log 8 - 17 * (T + twoInsurersTime T)]
    P ∈ frontier (twoInsurers.payRegion 1) ∧ P ∈ closure (interior twoInsurers.waitRegion) ∧
      (∃ L : twoInsurers.Strategy P, L.IsOptimal) ∧
      ∀ L : twoInsurers.Strategy P, L.IsOptimal →
        ¬ L.LumpAtStart ∧ ¬ L.StaysIn (⋃ i, closure (twoInsurers.payRegion i)) :=
  have h := twoInsurers_isWaitingBoundaryPoint hT hT1
  ⟨h.mem_frontier, h.mem_closure_waitRegion, h.exists_isOptimal, h.not_lump_not_slide⟩

/-- The dichotomy "slide or lump" is false: `twoInsurers_not_lump_not_slide` at `T = 1/500`. -/
theorem exists_mem_frontier_not_lump_not_slide :
    ∃ P ∈ frontier (twoInsurers.payRegion 1), P ∈ closure (interior twoInsurers.waitRegion) ∧
      (∃ L : twoInsurers.Strategy P, L.IsOptimal) ∧
      ∀ L : twoInsurers.Strategy P, L.IsOptimal →
        ¬ L.LumpAtStart ∧ ¬ L.StaysIn (⋃ i, closure (twoInsurers.payRegion i)) :=
  have h := twoInsurers_not_lump_not_slide (T := 1 / 500) (by norm_num) (by norm_num)
  ⟨_, h.1, h.2⟩

end DividendModel

end MathFinLib
