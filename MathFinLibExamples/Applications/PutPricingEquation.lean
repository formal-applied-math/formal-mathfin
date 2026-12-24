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
(`tendsto_bsPutFormula_payoff`).  So the number is the expected discounted payoff
(`integral_discounted_eq_of_pde`).

For `S₀ = K = 100`, no interest, a volatility of 20 % and one year, that number lies between 7.9
and 8.

`IsFilteredPreBrownian.martingale_discounted_bsPut` reaches the same martingale without the
equation, by conditioning the payoff.  The route here checks a candidate: smoothness, the equation,
a bound and the limit at maturity are all it needs, and `integral_discounted_eq_of_pde` states it
for any solution that has them.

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

open MeasureTheory ProbabilityTheory Filter Topology Set MathFinLib MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **The solution of the pricing equation at today's spot is the expected discounted payoff**,
kink included. `P(S₀, T)`, the Black–Scholes put formula, solves the equation; its value is
`E[e^{−rT} (K − S_T)⁺]` under the law in which the stock drifts at the rate `r`. -/
theorem solution_at_todays_spot (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {K r σ S₀ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hS₀ : 0 < S₀) {T : ℝ≥0} (hT : 0 < T) :
    bsPutFormula K r σ S₀ T = ∫ ω, Real.exp (-(r * T))
      * max (K - S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0 ∂μ := by
  have h1 : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (1 : ℝ) :=
    PathwiseSquareIntegrable.ofContinuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const)
  have hB0 : ∀ᵐ ω ∂μ, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hG := IsBrownianFamily.singleton hB
  -- the state is `ν t + B t`, so that the log-price is `log S₀ + σ Y`
  set ν : ℝ := (r - σ ^ 2 / 2) / σ with hν
  have hνσ : ν * σ = r - σ ^ 2 / 2 := div_mul_cancel₀ _ hσ.ne'
  let x (p : ℝ × (Unit → ℝ)) : ℝ × ℝ := (p.1, Real.log S₀ + σ * p.2 ())
  -- the solution before maturity, and the payoff at maturity
  let v (q : ℝ × ℝ) : ℝ := if q.1 < T then bsPutFormula K r σ (Real.exp q.2) (T - q.1)
    else max (K - Real.exp q.2) 0
  let u (p : ℝ × (Unit → ℝ)) : ℝ := v (x p)
  obtain ⟨v_t, v_x, v_xx, hv, hvc, hv_tc, hv_xc, hv_xxc⟩ :=
    bsPutFormula_logPrice_pde (r := r) hK hσ (T : ℝ)
  have huf {t y : ℝ} (ht : t < T) : v (t, y) = bsPutFormula K r σ (Real.exp y) (T - t) :=
    ite_eq_left ht
  have hxc : Continuous x := by fun_prop
  have hmaps : MapsTo x {p | p.1 < (T : ℝ)} {p | p.1 < (T : ℝ)} := fun _ hp ↦ hp
  have hshift (p : ℝ × (Unit → ℝ)) :
      HasDerivAt (fun s ↦ Real.log S₀ + σ * (p.2 () + s)) σ 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (p.2 ())).const_mul σ).const_add
      (Real.log S₀)
  have hline (p : ℝ × (Unit → ℝ)) (s : ℝ) :
      x (p + s • ((0 : ℝ), Pi.single () (1 : ℝ))) = (p.1, Real.log S₀ + σ * (p.2 () + s)) := by
    simp [x]
  have hut (p : ℝ × (Unit → ℝ)) (hp : p.1 < T) :
      HasLineDerivAt ℝ u (v_t (x p)) p (1, 0) := by
    have h : HasDerivAt (fun s ↦ bsPutFormula K r σ (Real.exp (x p).2) ((T : ℝ) - (p.1 + s)))
        (v_t (x p)) 0 :=
      HasDerivAt.comp_const_add p.1 0 (by rw [add_zero]; exact (hv (x p) hp).1)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (sub_pos.mpr hp)] with s hs
    have hps : p.1 + s < T := by linarith
    simp only [u, x, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, Prod.snd_add,
      Prod.smul_snd, smul_zero, add_zero]
    exact huf hps
  have hux (p : ℝ × (Unit → ℝ)) (hp : p.1 < T) :
      HasLineDerivAt ℝ u (σ * v_x (x p)) p (0, Pi.single () 1) := by
    have h := ((hv (x p) hp).2.1).comp_of_eq 0 (hshift p) (by simp [x])
    rw [mul_comm] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    change v (x (p + s • (0, Pi.single () 1))) = _
    rw [hline]
    exact huf hp
  have huxx (p : ℝ × (Unit → ℝ)) (hp : p.1 < T) :
      HasLineDerivAt ℝ (fun p ↦ σ * v_x (x p)) (σ ^ 2 * v_xx (x p)) p (0, Pi.single () 1) := by
    have h := (((hv (x p) hp).2.2.1).comp_of_eq 0 (hshift p) (by simp [x])).const_mul σ
    rw [show σ * (v_xx (x p) * σ) = σ ^ 2 * v_xx (x p) by ring] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    change σ * v_x (x (p + s • (0, Pi.single () 1))) = _
    rw [hline]
    rfl
  have hL : ∀ (_ : Unit) (_ : Unit), PathwiseSquareIntegrable ℱ T fun _ _ ↦ (1 : ℝ) :=
    fun _ _ ↦ h1
  have hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, (fun i ↦ localState hG (fun _ _ ↦ 0) (fun _ _ _ ↦ ν)
      (b := fun _ _ _ _ ↦ (1 : ℝ)) hL i t ω) = fun _ ↦ ν * t + B t ω := by
    filter_upwards [localItoMod_one hB hBc h1, hB0] with ω h h0' t ht
    funext i
    have hd : MathFinLib.AdaptedDrift.driftPath (fun _ (_ : Ω) ↦ ν) t ω = ν * t := by
      simp [MathFinLib.AdaptedDrift.driftPath, Measure.real,
        MathFinLib.ItoIntegralL2.timeMeasure_Ioc, mul_comm]
    simp only [localState, hd, Finset.univ_unique, Finset.sum_singleton, zero_add]
    rw [show localItoMod (hG.filtered default) (hL i default) t ω = B t ω - B 0 ω from h t ht,
      h0', sub_zero]
  have hspot (t : ℝ≥0) (ω : Ω) : Real.exp (Real.log S₀ + σ * (ν * t + B t ω))
      = S₀ * Real.exp ((r - σ ^ 2 / 2) * t + σ * B t ω) := by
    rw [Real.exp_add, Real.exp_log hS₀, ← hνσ]
    ring_nf
  have key := integral_discounted_eq_of_pde (T := T) (y := fun _ _ ↦ 0)
    (a := fun _ _ _ ↦ ν) (b := fun _ _ _ _ ↦ (1 : ℝ)) h0 hG (fun _ ↦ hBc)
    (fun _ ↦ measurable_const) (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ continuous_const)
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ continuous_const) (u := u)
    (u_t := fun p ↦ v_t (x p)) (u_x := fun _ p ↦ σ * v_x (x p))
    (u_xx := fun _ _ p ↦ σ ^ 2 * v_xx (x p))
    { time := fun p hp ↦ hut p (interior_subset hp)
      space := fun _ ↦ hux
      space_space := fun _ _ ↦ huxx
      continuousOn := (hvc.comp hxc.continuousOn hmaps).congr fun _ hp ↦ huf hp
      continuousOn_time := hv_tc.comp hxc.continuousOn hmaps
      continuousOn_space := fun _ ↦ continuousOn_const.mul (hv_xc.comp hxc.continuousOn hmaps)
      continuousOn_space_space := fun _ _ ↦
        continuousOn_const.mul (hv_xxc.comp hxc.continuousOn hmaps) } (r := r)
    (C := K * Real.exp (|r| * T)) (by
      refine ae_of_all _ fun ω s hs ↦ ?_
      set p : ℝ × (Unit → ℝ) := ((s : ℝ), fun k ↦ localState hG (fun _ _ ↦ 0) (fun _ _ _ ↦ ν)
        (b := fun _ _ _ _ ↦ (1 : ℝ)) hL k s ω) with hp
      have hpT : p.1 < T := NNReal.coe_lt_coe.mpr hs.2
      have h := (hv (x p) hpT).2.2.2
      have he : u p = bsPutFormula K r σ (Real.exp (x p).2) ((T : ℝ) - (x p).1) := huf hpT
      simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
      rw [he]
      linear_combination h + v_x (x p) * hνσ)
    (by
      refine ae_of_all _ fun ω s hs ↦ ?_
      have hτ : (0 : ℝ) < T - s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
      rw [show u _ = _ from huf (NNReal.coe_lt_coe.mpr hs),
        abs_of_nonneg (bsPutFormula_nonneg_of_pos (Real.exp_pos _) hK hσ hτ)]
      refine (bsPutFormula_le_K_disc K r σ _ _ (Real.exp_pos _).le hK.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le)
      calc -(r * (T - s)) ≤ |r| * (T - s) := by
            rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs r) hτ.le
        _ ≤ |r| * T := mul_le_mul_of_nonneg_left (sub_le_self _ s.coe_nonneg) (abs_nonneg r))
    (by
      filter_upwards [hY] with ω h
      rw [h T le_rfl]
      have hc : Continuous fun s : ℝ≥0 ↦ Real.exp (Real.log S₀ + σ * (ν * s + B s ω)) := by
        have := hBc ω
        fun_prop
      have hτ : Tendsto (fun s : ℝ≥0 ↦ (T : ℝ) - s) (𝓝[<] T) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous fun s : ℝ≥0 ↦ (T : ℝ) - s := by fun_prop
          simpa using (h.tendsto T).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
      rw [show u ((T : ℝ), fun _ ↦ ν * T + B T ω)
        = max (K - Real.exp (Real.log S₀ + σ * (ν * T + B T ω))) 0 from
          ite_eq_right (lt_irrefl _)]
      refine (tendsto_bsPutFormula_payoff (r := r) hK hσ (Real.exp_pos _)
        ((hc.tendsto T).mono_left nhdsWithin_le_nhds) hτ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [h s (le_of_lt hs)]
      exact (huf (NNReal.coe_lt_coe.mpr hs)).symm)
  have h00 : u (0, fun _ ↦ 0) = bsPutFormula K r σ S₀ T := by
    have h : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
    change v (0, Real.log S₀ + σ * 0) = _
    rw [huf h, mul_zero, add_zero, Real.exp_log hS₀, sub_zero]
  rw [h00, integral_const, probReal_univ, one_smul] at key
  rw [← key]
  refine integral_congr_ae ?_
  filter_upwards [hY] with ω hy
  rw [hy T le_rfl, neg_mul]
  simp only [u, x, v, hspot, lt_self_iff_false, ite_false]

/-- **The one-year put at the money**: spot and strike 100, no interest, volatility 20 %. Its
expected discounted payoff lies between 7.9 and 8. -/
theorem one_year_put_bracket (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    7.9 < ∫ ω, max (100 - 100 * Real.exp (-(0.2 ^ 2 / 2) + 0.2 * B 1 ω)) 0 ∂μ ∧
      ∫ ω, max (100 - 100 * Real.exp (-(0.2 ^ 2 / 2) + 0.2 * B 1 ω)) 0 ∂μ < 8 := by
  have h := solution_at_todays_spot h0 hB hBc (K := 100) (r := 0) (σ := 0.2) (S₀ := 100)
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
