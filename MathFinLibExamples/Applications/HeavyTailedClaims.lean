/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Three claims for an exponential insurer

An insurer with the utility `-e^{-γx}`, `γ > 0`, and any capital `w` may write any number `θ` of
identical contracts, or buy them (`θ < 0`). The question: does its marginal utility at the best
position price the contract? The answer depends on the tail of the claim.

* **The claim `ω`, exponential with mean 1, for the premium 3/2.** The insurer writes `1/(3γ)`
  contracts, and marginal utility there prices the contract: under the pricing measure, the tilt of
  the claim law by `e^{ω/3}`, the claim has mean 3/2 (`linear_claim`).
* **The claim `ω²`, with mean 2, for the premium 3.** Every contract written has expected utility
  `-∞`, because `e^{γθω²}` has no expectation, and every contract bought loses 1 on average. The
  best position is none. Marginal utility at the constant wealth `w` is a constant, so it is
  integrable against the gain, but it does not price the contract, whose gain has mean 1
  (`square_claim`).
* **The exchange of `e^{ω₁}` for `e^{ω₂}`, two independent claims without a mean.** Every position
  but `0` has expected utility `-∞`, so `0` is optimal, and marginal utility is not integrable
  against the gain (`exchange`).

None of the three markets has an arbitrage, so each has an equivalent martingale measure. In the
last two it is not the one with density proportional to marginal utility. The second shows that the
integrability of marginal utility against the prices is not enough for that, and why
`isOptimalPortfolio_iff_isCentringMeasure` asks for finite expected utility near the optimum.

The figures are illustrative. The insurer holds one line of business and no other risk, and the
claim laws are assumed rather than estimated.

## References

* [P. J. C. Spreij, *Portfolio Theory*][Spreij2021], §6.1, for the theorems whose limits this shows

## Tags

exponential utility, optimal portfolio, heavy-tailed claims, equivalent martingale measure, Esscher
transform, MSC 91B16, MSC 91G05, JEL G11, JEL G22
-/

@[expose] public section

namespace MathFinLib.Examples.HeavyTailedClaims

open MeasureTheory ProbabilityTheory OnePeriodVector Filter Topology

/-- The law of the claim size: exponential with mean 1. -/
noncomputable abbrev claimLaw : Measure ℝ := expMeasure 1

instance : IsProbabilityMeasure claimLaw := isProbabilityMeasure_expMeasure one_pos

/-- The utility of the insurer with risk aversion `γ`. -/
noncomputable def utility (γ x : ℝ) : ℝ := -Real.exp (-(γ * x))

variable {γ w : ℝ}

/-- The density proportional to marginal utility at the wealth `w + θ Y`. -/
noncomputable def marginalMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (Y : Ω → ℝ)
    (γ w θ : ℝ) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (deriv (utility γ) (w + inner ℝ θ (Y ω)) / ∫ x, deriv (utility γ) (w + inner ℝ θ (Y x)) ∂P)

private lemma inner_eq (θ y : ℝ) : inner ℝ θ y = θ * y := by simp [mul_comm]

private lemma deriv_utility (γ x : ℝ) : deriv (utility γ) x = γ * Real.exp (-(γ * x)) :=
  ProbabilityTheory.hasDerivAt_neg_exp_mul_exp.deriv

private lemma concaveOn_utility (hγ : 0 < γ) : ConcaveOn ℝ Set.univ (utility γ) :=
  (strictConcaveOn_neg_exp_neg_mul hγ).concaveOn

private lemma strictMono_utility (hγ : 0 < γ) : StrictMono (utility γ) :=
  strictMono_neg_exp_neg_mul hγ

private lemma differentiable_utility (γ : ℝ) : Differentiable ℝ (utility γ) :=
  fun x ↦ ProbabilityTheory.hasDerivAt_neg_exp_mul_exp.differentiableAt

private lemma deriv_utility_pos (hγ : 0 < γ) (x : ℝ) : 0 < deriv (utility γ) x :=
  (concaveOn_utility hγ).deriv_pos_of_strictMono (strictMono_utility hγ)
    (differentiable_utility γ) x

/-- Capital does not decide whether the expected utility is finite. -/
private lemma integrable_utility_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : Ω → ℝ} {θ : ℝ} : Integrable (fun ω ↦ utility γ (w + inner ℝ θ (Y ω))) P ↔
      Integrable (fun ω ↦ Real.exp (-(γ * (θ * Y ω)))) P := by
  have h (ω : Ω) : utility γ (w + inner ℝ θ (Y ω)) =
      -Real.exp (-(γ * w)) * Real.exp (-(γ * (θ * Y ω))) := by
    rw [utility, inner_eq, neg_mul, ← Real.exp_add]; ring_nf
  simp only [h]
  exact integrable_const_mul_iff (neg_ne_zero.2 (Real.exp_pos _).ne').isUnit _

/-- The optimality of a position precludes arbitrage, and then there is a pricing measure. -/
private lemma exists_pricing {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {θ : ℝ} (hγ : 0 < γ) (hY : AEMeasurable Y P)
    (h : IsOptimalPortfolio P Y (utility γ) w θ) : ∃ Q, IsCentringMeasure P Y Q :=
  OnePeriodVector.exists_isEMM_of_noArbitrage P Y hY
    (h.noArbitrage hY (strictMono_utility hγ) (bddAbove_range_neg_exp_neg_mul γ))

/-! ### The exponential claim -/

/-- **The exponential claim.** For the premium `3/2` the best position is to write `1/(3γ)`
contracts, and marginal utility at that wealth is the density of a pricing measure. -/
theorem linear_claim (hγ : 0 < γ) (w : ℝ) :
    IsOptimalPortfolio claimLaw (fun ω ↦ 3 / 2 - ω) (utility γ) w (1 / (3 * γ)) ∧
      IsCentringMeasure claimLaw (fun ω ↦ 3 / 2 - ω)
        (marginalMeasure claimLaw (fun ω ↦ 3 / 2 - ω) γ w (1 / (3 * γ))) := by
  have hY : AEMeasurable (fun ω : ℝ ↦ 3 / 2 - ω) claimLaw := by fun_prop
  have hsplit (θ ω : ℝ) : Real.exp (-(γ * (θ * (3 / 2 - ω)))) =
      Real.exp (-(γ * θ * (3 / 2))) * Real.exp (γ * θ * ω) := by
    rw [← Real.exp_add]; ring_nf
  have hfin : ∀ᶠ θ in 𝓝 (1 / (3 * γ)),
      Integrable (fun ω ↦ Real.exp (-(γ * (θ * (3 / 2 - ω))))) claimLaw := by
    have : γ * (1 / (3 * γ)) < 1 := by field_simp; norm_num
    filter_upwards [(continuous_const.mul continuous_id).tendsto (1 / (3 * γ)) |>.eventually
      (gt_mem_nhds this)] with θ hθ
    simp only [hsplit]
    exact (integrable_exp_mul_expMeasure one_pos hθ).const_mul _
  -- the first two moments of the claim weighted by `e^{ω/3}`
  have hint : (1 / 3 : ℝ) ∈ interior (integrableExpSet id claimLaw) :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset (Iio_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1))
      fun t ht ↦ integrable_exp_mul_expMeasure one_pos ht)
  have h0 : ∫ ω, Real.exp (1 / 3 * ω) ∂claimLaw = 3 / 2 :=
    (mgf_id_expMeasure one_pos (by norm_num : (1 / 3 : ℝ) < 1)).trans (by norm_num)
  have h1 : ∫ ω, ω * Real.exp (1 / 3 * ω) ∂claimLaw = 9 / 4 :=
    ((hasDerivAt_mgf hint).unique (hasDerivAt_mgf_id_expMeasure one_pos (by norm_num))).trans
      (by norm_num)
  have hI0 := integrable_exp_mul_expMeasure one_pos (by norm_num : (1 / 3 : ℝ) < 1)
  have hI1 : Integrable (fun ω ↦ ω * Real.exp (1 / 3 * ω)) claimLaw :=
    .of_integral_ne_zero (by rw [h1]; norm_num)
  have hz (ω : ℝ) : deriv (utility γ) (w + inner ℝ (1 / (3 * γ)) (3 / 2 - ω)) =
      γ * Real.exp (-(γ * w) - 1 / 2) * Real.exp (1 / 3 * ω) := by
    have h : -(γ * (w + 1 / (3 * γ) * (3 / 2 - ω))) = -(γ * w) - 1 / 2 + 1 / 3 * ω := by
      field_simp
      ring
    rw [deriv_utility, inner_eq, mul_assoc, ← Real.exp_add, h]
  have hzY (ω : ℝ) : deriv (utility γ) (w + inner ℝ (1 / (3 * γ)) (3 / 2 - ω)) • (3 / 2 - ω) =
      γ * Real.exp (-(γ * w) - 1 / 2) *
        (3 / 2 * Real.exp (1 / 3 * ω) - ω * Real.exp (1 / 3 * ω)) := by
    rw [hz, smul_eq_mul]; ring
  have hQ : IsCentringMeasure claimLaw (fun ω ↦ 3 / 2 - ω)
      (marginalMeasure claimLaw (fun ω ↦ 3 / 2 - ω) γ w (1 / (3 * γ))) := by
    refine (isCentringMeasure_withDensity_div_integral_iff fun ω ↦ ?_).2 ⟨?_, ?_, ?_⟩
    · exact deriv_utility_pos hγ _
    · simp only [hz]; exact hI0.const_mul _
    · simp only [hzY]
      exact ((hI0.const_mul _).sub hI1).const_mul _
    · simp only [hzY]
      rw [integral_const_mul, integral_sub (hI0.const_mul _) hI1, integral_const_mul, h0, h1]
      norm_num
  exact ⟨isOptimalPortfolio_of_isCentringMeasure hY (concaveOn_utility hγ) (strictMono_utility hγ)
    (differentiable_utility γ) (integrable_utility_iff.2 hfin.self_of_nhds) hQ, hQ⟩

/-! ### A claim without exponential moments -/

/-- `e^ω` has no mean under the exponential law of mean 1: the exponential moments
`1/(1 - t)` for `t < 1` are unbounded. -/
lemma not_integrable_exp : ¬ Integrable Real.exp claimLaw := by
  intro h
  have hC : 0 ≤ ∫ ω, Real.exp ω ∂claimLaw := integral_nonneg fun ω ↦ (Real.exp_pos ω).le
  set C := ∫ ω, Real.exp ω ∂claimLaw
  have ht0 : 0 ≤ 1 - 1 / (C + 2) := sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  have ht1 : 1 - 1 / (C + 2) < 1 := sub_lt_self _ (by positivity)
  have hle : ∫ ω, Real.exp ((1 - 1 / (C + 2)) * ω) ∂claimLaw ≤ ∫ ω, (Real.exp ω + 1) ∂claimLaw :=
    integral_mono (integrable_exp_mul_expMeasure one_pos ht1) (h.add (integrable_const 1))
      fun ω ↦ by
        rcases le_total 0 ω with hω | hω
        · exact (Real.exp_le_exp.2 (mul_le_of_le_one_left hω ht1.le)).trans
            (le_add_of_nonneg_right zero_le_one)
        · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht0 hω)).trans
            (le_add_of_nonneg_left (Real.exp_pos ω).le)
  have hmgf : ∫ ω, Real.exp ((1 - 1 / (C + 2)) * ω) ∂claimLaw = C + 2 :=
    (mgf_id_expMeasure one_pos ht1).trans (by rw [sub_sub_cancel, one_div_one_div])
  rw [hmgf, integral_add h (integrable_const 1)] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
  linarith

/-- `e^{aω²}` has no mean under the exponential law, for any `a > 0`. -/
lemma not_integrable_exp_mul_sq {a : ℝ} (ha : 0 < a) :
    ¬ Integrable (fun ω ↦ Real.exp (a * ω ^ 2)) claimLaw := fun h ↦
  not_integrable_exp <| (h.const_mul (Real.exp (1 / (4 * a)))).mono'
    Real.continuous_exp.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos ω).le, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 1 / (4 * a) + a * ω ^ 2 - ω = a * (ω - 1 / (2 * a)) ^ 2 := by field_simp; ring
      nlinarith [mul_nonneg ha.le (sq_nonneg (ω - 1 / (2 * a)))])

/-- The squared claim has mean 2. -/
lemma integral_sq_claim : Integrable (fun ω : ℝ ↦ ω ^ 2) claimLaw ∧ ∫ ω, ω ^ 2 ∂claimLaw = 2 := by
  have hL : MemLp id 2 claimLaw := by simpa using memLp_id_expMeasure one_pos 2
  have h := variance_eq_sub hL
  rw [variance_id_expMeasure one_pos, integral_id_expMeasure one_pos] at h
  refine ⟨hL.integrable_sq, ?_⟩
  simp only [Pi.pow_apply, id_eq] at h
  linarith

/-- **Marginal utility that is integrable against the gain and does not price it.** The insurer
offered the premium `3` for the claim `ω²` writes none and buys none. Marginal utility at its wealth
is integrable against the gain `3 - ω²`, but its density does not give a martingale measure,
although there is one. -/
theorem square_claim (hγ : 0 < γ) (w : ℝ) :
    IsOptimalPortfolio claimLaw (fun ω ↦ 3 - ω ^ 2) (utility γ) w 0 ∧
      Integrable (fun ω ↦ deriv (utility γ) (w + inner ℝ 0 (3 - ω ^ 2)) • (3 - ω ^ 2)) claimLaw ∧
      ¬ IsCentringMeasure claimLaw (fun ω ↦ 3 - ω ^ 2)
        (marginalMeasure claimLaw (fun ω ↦ 3 - ω ^ 2) γ w 0) ∧
      ∃ Q, IsCentringMeasure claimLaw (fun ω ↦ 3 - ω ^ 2) Q := by
  have hY : AEMeasurable (fun ω : ℝ ↦ 3 - ω ^ 2) claimLaw := by fun_prop
  obtain ⟨hI, h2⟩ := integral_sq_claim
  have hYI : Integrable (fun ω : ℝ ↦ 3 - ω ^ 2) claimLaw := (integrable_const 3).sub hI
  have hYm : ∫ ω, (3 - ω ^ 2) ∂claimLaw = 1 := by
    rw [integral_sub (integrable_const 3) hI, h2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hopt : IsOptimalPortfolio claimLaw (fun ω ↦ 3 - ω ^ 2) (utility γ) w 0 := by
    refine ⟨integrable_utility_iff.2 (by simp), fun θ hθ ↦ ?_⟩
    -- a position with finite expected utility writes no contract
    have hθ0 : θ ≤ 0 := by
      by_contra! hpos
      refine not_integrable_exp_mul_sq (mul_pos hγ hpos)
        (((integrable_utility_iff.1 hθ).const_mul (Real.exp (γ * θ * 3))).congr
          (ae_of_all _ fun ω ↦ (Real.exp_add _ _).symm.trans (congrArg _ (by ring))))
    -- and a contract bought lowers the mean wealth by `1`, so Jensen's inequality rules it out
    have hW : Integrable (fun ω : ℝ ↦ w + inner ℝ θ (3 - ω ^ 2)) claimLaw :=
      (integrable_const w).add (hYI.const_inner θ)
    have hWm : ∫ ω, (w + inner ℝ θ (3 - ω ^ 2)) ∂claimLaw = w + θ := by
      rw [integral_add (integrable_const w) (hYI.const_inner θ)]
      simp only [inner_eq, integral_const_mul, hYm, integral_const, probReal_univ, one_smul,
        mul_one]
    simp only [Set.mem_ofPred_eq, inner_zero_left, add_zero, integral_const, probReal_univ,
      one_smul]
    calc _ ≤ utility γ (∫ ω, (w + inner ℝ θ (3 - ω ^ 2)) ∂claimLaw) :=
          (concaveOn_utility hγ).le_map_integral (differentiable_utility γ).continuous.continuousOn
            isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) hW hθ
      _ ≤ utility γ w := (strictMono_utility hγ).monotone (by rw [hWm]; linarith)
  refine ⟨hopt, ?_, fun hQ ↦ ?_, exists_pricing hγ hY hopt⟩
  · simp only [inner_zero_left, add_zero]
    exact hYI.const_mul _
  · have h0 := ((isCentringMeasure_withDensity_div_integral_iff
      fun ω ↦ deriv_utility_pos hγ _).1 hQ).2.2
    simp only [inner_zero_left, add_zero, smul_eq_mul, integral_const_mul, hYm, mul_one] at h0
    exact (deriv_utility_pos hγ w).ne' h0

/-! ### Two claims without a mean -/

/-- **Marginal utility that is not integrable against the gain.** The insurer may exchange the claim
`e^{ω₂}` for the independent claim `e^{ω₁}` with the same law. No position but `0` has finite
expected utility, so `0` is optimal; marginal utility there is a constant, and the gain has no mean.
There is a martingale measure all the same. -/
theorem exchange (hγ : 0 < γ) (w : ℝ) :
    (∀ θ : ℝ, Integrable (fun ω : ℝ × ℝ ↦
        utility γ (w + inner ℝ θ (Real.exp ω.1 - Real.exp ω.2))) (claimLaw.prod claimLaw) ↔
          θ = 0) ∧
      IsOptimalPortfolio (claimLaw.prod claimLaw) (fun ω ↦ Real.exp ω.1 - Real.exp ω.2)
        (utility γ) w 0 ∧
      ¬ Integrable (fun ω : ℝ × ℝ ↦
        deriv (utility γ) (w + inner ℝ 0 (Real.exp ω.1 - Real.exp ω.2)) •
          (Real.exp ω.1 - Real.exp ω.2)) (claimLaw.prod claimLaw) ∧
      ∃ Q, IsCentringMeasure (claimLaw.prod claimLaw) (fun ω ↦ Real.exp ω.1 - Real.exp ω.2) Q := by
  have hY : AEMeasurable (fun ω : ℝ × ℝ ↦ Real.exp ω.1 - Real.exp ω.2)
      (claimLaw.prod claimLaw) := by fun_prop
  -- `e^{a e^ω}` has no mean either
  have hexp {a : ℝ} (ha : 0 < a) : ¬ Integrable (fun ω ↦ Real.exp (a * Real.exp ω)) claimLaw :=
    fun h ↦ not_integrable_exp <| (h.const_mul a⁻¹).mono'
      Real.continuous_exp.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos ω).le, le_inv_mul_iff₀ ha]
        linarith [Real.add_one_le_exp (a * Real.exp ω)])
  -- a position short the second claim, and by symmetry one short the first
  have hpos {a : ℝ} (ha : 0 < a) : ¬ Integrable
      (fun ω : ℝ × ℝ ↦ Real.exp (-(a * (Real.exp ω.1 - Real.exp ω.2))))
        (claimLaw.prod claimLaw) := fun h ↦ by
    obtain ⟨x, hx⟩ := h.prod_right_ae.exists
    exact hexp ha ((hx.const_mul (Real.exp (a * Real.exp x))).congr (ae_of_all _ fun ω ↦
      (Real.exp_add _ _).symm.trans (congrArg _ (by ring))))
  have hiff (θ : ℝ) : Integrable (fun ω : ℝ × ℝ ↦
      utility γ (w + inner ℝ θ (Real.exp ω.1 - Real.exp ω.2))) (claimLaw.prod claimLaw) ↔
        θ = 0 := by
    rw [integrable_utility_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    rcases lt_trichotomy θ 0 with hθ | hθ | hθ
    · refine absurd (h.swap.congr (ae_of_all _ fun ω ↦ ?_)) (hpos (mul_pos hγ (neg_pos.2 hθ)))
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      ring_nf
    · exact hθ
    · exact absurd (h.congr (ae_of_all _ fun ω ↦ by simp only [mul_assoc])) (hpos (mul_pos hγ hθ))
  have hopt : IsOptimalPortfolio (claimLaw.prod claimLaw) (fun ω ↦ Real.exp ω.1 - Real.exp ω.2)
      (utility γ) w 0 :=
    ⟨(hiff 0).2 rfl, fun θ hθ ↦ by rw [(hiff θ).1 hθ]; exact le_rfl⟩
  refine ⟨hiff, hopt, fun h ↦ ?_, exists_pricing hγ hY hopt⟩
  simp only [inner_zero_left, add_zero] at h
  have h' := (integrable_smul_iff (deriv_utility_pos hγ w).ne' _).1 h
  obtain ⟨x, hx⟩ := h'.prod_right_ae.exists
  exact not_integrable_exp (((integrable_const (Real.exp x)).sub hx).congr
    (ae_of_all _ fun ω ↦ by simp))

end MathFinLib.Examples.HeavyTailedClaims
