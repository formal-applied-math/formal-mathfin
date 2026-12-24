/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# A desk solves the pricing equation for a put: is the number it reads the price?

The stock follows `S_t = S₀ exp((r − σ²/2) t + σ B_t)`, `B` a Brownian motion.  A desk solves the
Black–Scholes pricing equation for a put struck at `K` and reads the solution at today's spot.
The payoff `max (K − S) 0` has a kink at `S = K`, so the solution has no derivative in the spot
there at maturity.  Verification asks for none.  Before maturity the solution is smooth
(`bsPutFormula_logPrice_pde`), and at maturity its value converges to the payoff, at the strike too
(`tendsto_bsPutFormula_payoff`).  So the number is the expected discounted payoff, by the
Feynman–Kac formula (`HasItoDifferential.integral_discounted_eq`).

For `S₀ = K = 100`, no interest, a volatility of 20 % and one year, that number lies between 7.9
and 8.

`IsFilteredPreBrownian.martingale_discounted_bsPut` reaches the same martingale without the
equation, by conditioning the payoff.  The route here checks a candidate: smoothness, the equation,
a bound and the limit at maturity are all it needs, and the Feynman–Kac formula states it for any
solution that has them.

## Main results

* `solution_at_todays_spot`
* `one_year_put_bracket`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6

## Tags

European put, pricing equation, verification theorem, Black–Scholes, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Examples.PutPricingEquation

open MeasureTheory ProbabilityTheory Filter Topology Set MathFinLib
open MathFinLib.AdaptedDrift (driftPath driftPath_const)
open MathFinLib.FilteredIto.CommonIto (itoDriftND)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **The solution of the pricing equation at today's spot is the expected discounted payoff**,
kink included. `P(S₀, T)`, the Black–Scholes put formula, solves the equation; its value is
`E[e^{−rT} (K − S_T)⁺]` under the law in which the stock drifts at the rate `r`. -/
theorem solution_at_todays_spot (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {K r σ S₀ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hS₀ : 0 < S₀) {T : ℝ≥0} (hT : 0 < T) :
    bsPutFormula K r σ S₀ T = ∫ ω, Real.exp (-(r * T))
      * max (K - S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0 ∂μ := by
  -- the log-price less its start
  let L (t : ℝ≥0) (ω : Ω) : ℝ := (r - σ ^ 2 / 2) * t + ∑ _j : Unit, σ * B t ω
  have hL (t : ℝ≥0) (ω : Ω) : Real.exp (Real.log S₀ + L t ω)
      = S₀ * Real.exp ((r - σ ^ 2 / 2) * t + σ * B t ω) := by
    rw [Real.exp_add, Real.exp_log hS₀]
    simp [L]
  have hLc (ω : Ω) : Continuous fun t ↦ L t ω := by
    have h := hBc ω
    simp only [L]
    fun_prop
  -- the solution before maturity, and the payoff at maturity
  let v (t y : ℝ) : ℝ := if t < T then bsPutFormula K r σ (Real.exp (Real.log S₀ + y)) (T - t)
    else max (K - Real.exp (Real.log S₀ + y)) 0
  have huf {t y : ℝ} (ht : t < T) :
      v t y = bsPutFormula K r σ (Real.exp (Real.log S₀ + y)) (T - t) := ite_eq_left ht
  have hvT (y : ℝ) : v T y = max (K - Real.exp (Real.log S₀ + y)) 0 := ite_eq_right (lt_irrefl _)
  obtain ⟨v_t, v_x, v_xx, hv, hvc, hv_tc, hv_xc, hv_xxc⟩ :=
    bsPutFormula_logPrice_pde (r := r) hK hσ (T : ℝ)
  have hx : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, Real.log S₀ + p.2)) {p | p.1 < (T : ℝ)} := by
    fun_prop
  have hu := HasC12On.of_scalar (f := v) (f_t := fun t y ↦ v_t (t, Real.log S₀ + y))
    (f_x := fun t y ↦ v_x (t, Real.log S₀ + y)) (f_xx := fun t y ↦ v_xx (t, Real.log S₀ + y))
    (U := {p : ℝ × ℝ | p.1 < T})
    (fun p hp ↦ (hv (p.1, Real.log S₀ + p.2) (interior_subset hp)).1.congr_of_eventuallyEq
      ((eventually_lt_nhds (interior_subset hp)).mono fun _ hs ↦ huf hs))
    (fun p hp ↦ (HasDerivAt.comp_const_add (Real.log S₀) p.2
      (hv (p.1, Real.log S₀ + p.2) hp).2.1).congr_of_eventuallyEq (.of_forall fun _ ↦ huf hp))
    (fun p hp ↦ HasDerivAt.comp_const_add (Real.log S₀) p.2
      (hv (p.1, Real.log S₀ + p.2) hp).2.2.1)
    ((hvc.comp hx fun _ hp ↦ hp).congr fun _ hp ↦ huf hp) (hv_tc.comp hx fun _ hp ↦ hp)
    (hv_xc.comp hx fun _ hp ↦ hp) (hv_xxc.comp hx fun _ hp ↦ hp)
  -- the solution lies between zero and the discounted strike
  have hbound (t : ℝ≥0) (ω : Ω) : |v t (L t ω)| ≤ K * Real.exp (|r| * T) := by
    by_cases ht : (t : ℝ) < T
    · have hτ : (0 : ℝ) < T - t := sub_pos.2 ht
      rw [huf ht, abs_of_nonneg (bsPutFormula_nonneg_of_pos (Real.exp_pos _) hK hσ hτ)]
      refine (bsPutFormula_le_K_disc K r σ _ _ (Real.exp_pos _).le hK.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
      calc -(r * (T - t)) ≤ |r| * (T - t) := by
            rw [← neg_mul]
            exact mul_le_mul_of_nonneg_right (neg_le_abs r) hτ.le
        _ ≤ |r| * T := mul_le_mul_of_nonneg_left (sub_le_self _ t.coe_nonneg) (abs_nonneg r)
    · have h1 := le_mul_of_one_le_right hK.le (Real.one_le_exp (by positivity : 0 ≤ |r| * T))
      have h2 := Real.exp_pos (Real.log S₀ + L t ω)
      rw [show v t (L t ω) = max (K - Real.exp (Real.log S₀ + L t ω)) 0 from ite_eq_right ht,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by positivity)
  have hri (t : ℝ≥0) : IntegrableOn (fun _ ↦ r) (Ioc 0 t) timeMeasure :=
    integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
  have key := HasItoDifferential.integral_discounted_eq (hB := .singleton hB) (T := T)
    (X := fun _ : Unit ↦ L) (ρ := fun _ _ ↦ r) (fun _ ↦ hBc)
    (fun _ ↦ .drift_add_brownian (.singleton hB) (fun _ ↦ hBc) T (r - σ ^ 2 / 2) fun _ ↦ σ)
    .const
    (ae_of_all _ fun _ ↦ hri T)
    ((isOpen_lt continuous_fst continuous_const).preimage (by fun_prop)) hu
    (ae_of_all _ fun ω t ht ↦ NNReal.coe_lt_coe.2 ht)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s hs ↦ by
      have hs' : (s : ℝ) < T := NNReal.coe_lt_coe.2 hs
      have h := (hv ((s : ℝ), Real.log S₀ + L s ω) hs').2.2.2
      simp only [itoDriftND, Finset.univ_unique, Finset.sum_singleton]
      rw [huf hs']
      linear_combination h)
    (ae_of_all _ fun ω ↦ by
      have hc : Continuous fun s ↦ Real.exp (Real.log S₀ + L s ω) :=
        (continuous_const.add (hLc ω)).rexp
      have hτ : Tendsto (fun s : ℝ≥0 ↦ (T : ℝ) - s) (𝓝[<] T) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous fun s : ℝ≥0 ↦ (T : ℝ) - s := by fun_prop
          simpa using (h.tendsto T).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 (NNReal.coe_lt_coe.2 hs)
      change Tendsto (fun s : ℝ≥0 ↦ v s (L s ω)) _ (𝓝 (v T (L T ω)))
      rw [hvT]
      refine (tendsto_bsPutFormula_payoff (r := r) hK hσ (Real.exp_pos _)
        ((hc.tendsto T).mono_left nhdsWithin_le_nhds) hτ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (huf (NNReal.coe_lt_coe.2 hs)).symm)
    (fun t _ ↦ by
      have hvt : Measurable (v t) := .ite (.const _)
        ((measurable_bsPutFormula_spot K r σ _).comp (by fun_prop)) (by fun_prop)
      have hBt := (hB.stronglyAdapted t).measurable
      let : MeasurableSpace Ω := ℱ t
      exact (hvt.comp (measurable_const.add
        (Finset.measurable_fun_sum _ fun _ _ ↦ hBt.const_mul σ))).stronglyMeasurable)
    (integrable_const _)
    (ae_of_all _ fun ω t ht ↦ abs_exp_neg_driftPath_mul_le ht (hri t) (K := |r|)
      (fun _ _ ↦ neg_abs_le r) (hbound t ω))
  have h0 : ∫ ω, v 0 (L 0 ω) ∂μ = bsPutFormula K r σ S₀ T := by
    have h1 : ∀ᵐ ω ∂μ, v 0 (L 0 ω) = bsPutFormula K r σ S₀ T := by
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h
      have h2 : L 0 ω = 0 := by simp [L, h]
      rw [huf (NNReal.coe_pos.2 hT), h2, add_zero, Real.exp_log hS₀, sub_zero]
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  rw [← h0]
  refine key.symm.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  change Real.exp (-driftPath (fun _ _ ↦ r) T ω) * v T (L T ω) = _
  rw [driftPath_const, mul_comm (T : ℝ), hvT, hL]

/-- **The one-year put at the money**: spot and strike 100, no interest, volatility 20 %. Its
expected discounted payoff lies between 7.9 and 8. -/
theorem one_year_put_bracket (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    7.9 < ∫ ω, max (100 - 100 * Real.exp (-(0.2 ^ 2 / 2) + 0.2 * B 1 ω)) 0 ∂μ ∧
      ∫ ω, max (100 - 100 * Real.exp (-(0.2 ^ 2 / 2) + 0.2 * B 1 ω)) 0 ∂μ < 8 := by
  have h := solution_at_todays_spot hB hBc (K := 100) (r := 0) (σ := 0.2) (S₀ := 100)
    (by norm_num) (by norm_num) (by norm_num) (T := 1) one_pos
  simp only [NNReal.coe_one, mul_one, neg_zero, Real.exp_zero, one_mul, zero_sub] at h
  rw [← h]
  have hP : bsPutFormula 100 0 0.2 100 1
      = 100 * ∫ z in Ioc (-0.1 : ℝ) 0.1, gaussianPDFReal 0 1 z := by
    have h1 : bsd1 100 100 0 0.2 1 = 0.1 := by norm_num [bsd1]
    have h2 : bsd2 100 100 0 0.2 1 = -0.1 := by norm_num [bsd2, bsd1]
    have hint : ∫ z in Ioc (-0.1 : ℝ) 0.1, gaussianPDFReal 0 1 z = Phi 0.1 - Phi (-0.1) := by
      rw [Phi_eq_integral, Phi_eq_integral, ← Iic_union_Ioc_eq_Iic (by norm_num : (-0.1 : ℝ) ≤ 0.1),
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrable_gaussianPDFReal 0 1).integrableOn
          (integrable_gaussianPDFReal 0 1).integrableOn]
      ring
    rw [bsPutFormula, h1, h2, neg_neg, hint]
    simp only [neg_zero, Real.exp_zero, mul_one]
    ring
  -- the density on `[-0.1, 0.1]` lies between `0.396` and `0.3995`
  have hsq : (2.505 : ℝ) < √(2 * Real.pi) ∧ √(2 * Real.pi) < 2.51 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]
      nlinarith [Real.pi_gt_d2]
    · rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [Real.pi_lt_d2]
  have hdens (z : ℝ) (hz : z ∈ Ioc (-0.1 : ℝ) 0.1) :
      0.396 ≤ gaussianPDFReal 0 1 z ∧ gaussianPDFReal 0 1 z ≤ 0.3995 := by
    have hz2 : z ^ 2 ≤ 0.01 := by nlinarith [hz.1, hz.2]
    have hexp1 : Real.exp (-z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : 0.995 ≤ Real.exp (-z ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-z ^ 2 / 2)]
    have h0 : 0 < √(2 * Real.pi) := by linarith [hsq.1]
    have he : gaussianPDFReal 0 1 z = Real.exp (-z ^ 2 / 2) / √(2 * Real.pi) := by
      simp [gaussianPDFReal, div_eq_inv_mul]
    rw [he, le_div_iff₀ h0, div_le_iff₀ h0]
    constructor <;> nlinarith [hsq.1, hsq.2]
  have hvol : volume.real (Ioc (-0.1 : ℝ) 0.1) = 0.2 := by
    rw [Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have hlo := setIntegral_ge_of_const_le_real (c := 0.396) measurableSet_Ioc
    (by simp) (fun z hz ↦ (hdens z hz).1) (integrable_gaussianPDFReal 0 1).integrableOn
  have hhi : ∫ z in Ioc (-0.1 : ℝ) 0.1, gaussianPDFReal 0 1 z ≤ ∫ _ in Ioc (-0.1 : ℝ) 0.1, 0.3995 :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc fun z hz ↦ (hdens z hz).2
  rw [setIntegral_const, hvol, smul_eq_mul] at hhi
  rw [hvol] at hlo
  rw [hP]
  constructor <;> linarith

end MathFinLib.Examples.PutPricingEquation
