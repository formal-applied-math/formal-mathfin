/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.PollaczekKhinchine
public import MathFinLib.Probability.Laws.KeyRenewal

/-!
# The exact exponential decay of the ruin probability (Cramér)

Claims `X ≥ 0` arrive at the times of a Poisson process of rate `λ` against a premium rate
`c > 0`, and `R > 0` solves the Cramér–Lundberg equation `λ(E[e^{RX}] − 1) = cR` with
`E[X e^{RX}]` finite. Then
`e^{Ru} ψ(u) → (c − λ E X) / (λ E[X e^{RX}] − c)` as `u → ∞`,
so Lundberg's bound `ψ(u) ≤ e^{−Ru}` has the right rate and this is its right constant. The net
profit condition `c > λ E X` is not assumed: it follows from the equation.

The function `Z u = e^{Ru} ψ(u)` solves a renewal equation whose law, of density
`(λ/c) e^{Ry} P(X > y)`, is a probability law exactly because `R` solves the Cramér–Lundberg
equation. The key renewal theorem gives the limit.

## Main results

* `IsPoissonProcess.tendsto_exp_mul_ruin`: Cramér's asymptotic formula.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV
* [A. Cohen and V. R. Young, *Rate of Convergence of the Probability of Ruin in the Cramér–Lundberg
  Model to its Diffusion Approximation*][CohenYoung2020], (4.14)

## Tags

Cramér–Lundberg approximation, ruin probability, adjustment coefficient, key renewal theorem,
MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib.IsPoissonProcess

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Cramér's asymptotic formula for the ruin probability.** Let claims `Xₖ ≥ 0`, i.i.d. and
independent of the count path, arrive at the times of a Poisson process of rate `λ > 0` against a
premium rate `c > 0`. If `R > 0` solves `λ(𝔼[e^{R X₀}] − 1) = cR` and `𝔼[X₀ e^{R X₀}]` is finite,
then `e^{Ru} ψ(u) → (c − λ 𝔼 X₀) / (λ 𝔼[X₀ e^{R X₀}] − c)` as `u → ∞`. -/
theorem tendsto_exp_mul_ruin {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} (hN : IsPoissonProcess N rate P)
    (hr : 0 < rate) {X : ℕ → Ω → ℝ} {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hX : ∀ k, 0 ≤ᵐ[P] X k) (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)
    (hadj : IsLundbergAdjustmentCoefficient rate c R fun r ↦ mgf (X 0) P r)
    (hXR : Integrable (fun ω ↦ X 0 ω * Real.exp (R * X 0 ω)) P) :
    Tendsto (fun u ↦ Real.exp (R * u) *
        P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}) atTop
      (𝓝 ((c - rate * ∫ ω, X 0 ω ∂P)
        / (rate * (∫ ω, X 0 ω * Real.exp (R * X 0 ω) ∂P) - c))) := by
  have hl : (0 : ℝ) < rate := NNReal.coe_pos.2 hr
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  set ν := P.map (X 0) with hν
  have hνid : 0 ≤ᵐ[ν] id :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 (hX 0)
  -- the moments of the claim law
  have hmap (g : ℝ → ℝ) (hg : Measurable g) :
      (Integrable g ν ↔ Integrable (fun ω ↦ g (X 0 ω)) P) ∧
        ∫ x, g x ∂ν = ∫ ω, g (X 0 ω) ∂P :=
    ⟨integrable_map_measure hg.aestronglyMeasurable (hm 0).aemeasurable,
      integral_map (hm 0).aemeasurable hg.aestronglyMeasurable⟩
  have hM : rate * (mgf (X 0) P R - 1) = c * R := sub_eq_zero.1 hadj
  have heP : Integrable (fun ω ↦ Real.exp (R * X 0 ω)) P :=
    Integrable.of_integral_ne_zero fun h0 ↦ by
      change mgf (X 0) P R = 0 at h0
      rw [h0] at hM
      nlinarith [mul_pos hc hR]
  have he : Integrable (fun x ↦ Real.exp (R * x)) ν := (hmap _ (by fun_prop)).1.2 heP
  have heint : ∫ x, Real.exp (R * x) ∂ν = 1 + c * R / rate := by
    rw [(hmap _ (by fun_prop)).2]
    change mgf (X 0) P R = _
    rw [← hM]
    field_simp
    ring
  have hxe : Integrable (fun x ↦ x * Real.exp (R * x)) ν := (hmap _ (by fun_prop)).1.2 hXR
  have hx : Integrable id ν := by
    refine hxe.mono' aestronglyMeasurable_id (hνid.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg hx]
    exact le_mul_of_one_le_right hx (Real.one_le_exp (mul_nonneg hR.le hx))
  set μ := ∫ ω, X 0 ω ∂P with hμ
  set E := ∫ ω, X 0 ω * Real.exp (R * X 0 ω) ∂P with hE
  have hxint : ∫ x, x ∂ν = μ := (hmap _ measurable_id').2
  have hxeint : ∫ x, x * Real.exp (R * x) ∂ν = E := (hmap _ (by fun_prop)).2
  -- the claims are not all zero, and the premium exceeds the mean claim
  have hμ0 : 0 < μ := by
    refine (integral_nonneg_of_ae (hX 0)).lt_of_ne fun h ↦ ?_
    have h0 : ∀ᵐ x ∂ν, x = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae hνid hx).1 ?_
      exact hxint.trans h.symm
    have : ∫ x, Real.exp (R * x) ∂ν = 1 := by
      rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (h0.mono fun x hx ↦ by simp [hx]),
        integral_const, probReal_univ, one_smul]
    rw [this] at heint
    have : 0 < c * R / rate := div_pos (mul_pos hc hR) hl
    linarith
  -- the weighted tails
  have hprim (w W : ℝ → ℝ) (hw : Continuous w) (hW : ∀ x, HasDerivAt W (w x) x) (h0 : W 0 = 0) :
      (fun x ↦ ∫ t in (0)..x, w t) = W := funext fun x ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW t)
      (hw.intervalIntegrable _ _), h0, sub_zero]
  have hexp (x : ℝ) : HasDerivAt (fun y ↦ Real.exp (R * y)) (Real.exp (R * x) * R) x := by
    simpa using ((hasDerivAt_id x).const_mul R).exp
  have h1 : (fun x ↦ ∫ t in (0)..x, Real.exp (R * t)) = fun x ↦ (Real.exp (R * x) - 1) / R := by
    refine hprim _ _ (by fun_prop) (fun x ↦ ?_) (by simp)
    refine (((hexp x).sub_const 1).div_const R).congr_deriv ?_
    field_simp
  have h2 : (fun x ↦ ∫ t in (0)..x, t * Real.exp (R * t))
      = fun x ↦ x * Real.exp (R * x) / R - (Real.exp (R * x) - 1) / R ^ 2 := by
    refine hprim _ _ (by fun_prop) (fun x ↦ ?_) (by simp)
    refine ((((hasDerivAt_id x).mul (hexp x)).div_const R).sub
      (((hexp x).sub_const 1).div_const (R ^ 2))).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  set G : ℝ → ℝ := fun y ↦ ν.real (Ioi y) with hG
  have hGm : Measurable G := measurable_measureReal_Ioi ν
  have hG0 (y : ℝ) : 0 ≤ G y := measureReal_nonneg
  have hGi : IntegrableOn G (Ioi 0) := integrableOn_measureReal_Ioi hνid hx
  have hGint : ∫ y in Ioi 0, G y = μ := (setIntegral_Ioi_measureReal_Ioi hνid hx).trans hxint
  have hi1 : Integrable (fun x ↦ (Real.exp (R * x) - 1) / R) ν :=
    (he.sub (integrable_const 1)).div_const R
  obtain ⟨heG, heGint⟩ := integral_mul_measureReal_Ioi hνid
    (w := fun t ↦ Real.exp (R * t)) (by fun_prop) (fun _ _ ↦ (Real.exp_pos _).le)
    (by rw [h1]; exact hi1)
  have hi2 : Integrable (fun x ↦ x * Real.exp (R * x) / R - (Real.exp (R * x) - 1) / R ^ 2) ν :=
    (hxe.div_const R).sub ((he.sub (integrable_const 1)).div_const (R ^ 2))
  obtain ⟨hyG, hyGint⟩ := integral_mul_measureReal_Ioi hνid
    (w := fun t ↦ t * Real.exp (R * t)) (by fun_prop)
    (fun t ht ↦ mul_nonneg ht (Real.exp_pos _).le) (by rw [h2]; exact hi2)
  have heGval : ∫ y in Ioi 0, Real.exp (R * y) * G y = c / rate := by
    rw [heGint, h1, integral_div, integral_sub he (integrable_const 1), heint, integral_const,
      probReal_univ, one_smul]
    field_simp
    ring
  have hyGval : ∫ y in Ioi 0, y * Real.exp (R * y) * G y = E / R - c / (rate * R) := by
    rw [hyGint, h2, integral_sub (f := fun x ↦ x * Real.exp (R * x) / R)
      (g := fun x ↦ (Real.exp (R * x) - 1) / R ^ 2) (hxe.div_const R)
      ((he.sub (integrable_const 1)).div_const (R ^ 2)),
      integral_div, integral_div, integral_sub he (integrable_const 1), hxeint, heint,
      integral_const, probReal_univ, one_smul]
    field_simp
    ring
  -- the renewal law
  set a : ℝ := rate / c with ha
  have ha0 : 0 < a := div_pos hl hc
  set f : ℝ → ℝ := fun y ↦ a * (Real.exp (R * y) * G y) with hf
  have hfm : Measurable f := ((measurable_const_mul R).exp.mul hGm).const_mul a
  have hf0 (y : ℝ) : 0 ≤ f y := mul_nonneg ha0.le (mul_nonneg (Real.exp_pos _).le (hG0 y))
  set F : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun y ↦ ENNReal.ofReal (f y) with hF
  have hfi : IntegrableOn f (Ioi 0) := heG.const_mul a
  have hFprob : IsProbabilityMeasure F := by
    constructor
    rw [hF, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0), integral_const_mul, heGval,
      ← ENNReal.ofReal_one]
    congr 1
    rw [ha]
    field_simp
  have hFac : F ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hFneg : F (Iio 0) = 0 := withDensity_absolutelyContinuous _ _ <| by
    rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Ioo_self, measure_empty]
  have htoReal (y : ℝ) : (ENNReal.ofReal (f y)).toReal = f y := ENNReal.toReal_ofReal (hf0 y)
  have hFid : Integrable id F := by
    rw [hF, integrable_withDensity_iff hfm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hyG.const_mul a).congr (ae_of_all _ fun y ↦ ?_)
    change a * (y * Real.exp (R * y) * G y) = y * (ENNReal.ofReal (f y)).toReal
    rw [htoReal]
    simp only [hf]
    ring
  have hFmean : ∫ y, y ∂F = (rate * E - c) / (c * R) := by
    rw [hF, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have : (fun y ↦ (ENNReal.ofReal (f y)).toReal • y)
        = fun y ↦ a * (y * Real.exp (R * y) * G y) := funext fun y ↦ by
      rw [htoReal, smul_eq_mul]; simp only [hf]; ring
    rw [this, integral_const_mul, hyGval, ha]
    field_simp
  -- the forcing term
  set z : ℝ → ℝ := fun u ↦ a * (Real.exp (R * u) * ∫ y in Ioi (max u 0), G y) with hz
  have hTm : Measurable fun u ↦ ∫ y in Ioi (max u 0), G y := by
    refine Antitone.measurable fun u v huv ↦ ?_
    exact setIntegral_mono_set (hGi.mono_set (Ioi_subset_Ioi (le_max_right _ _)))
      (ae_of_all _ hG0)
      (ae_of_all _ fun _ h ↦ Ioi_subset_Ioi (max_le_max_right 0 huv) h)
  have hzm : Measurable z := ((measurable_const_mul R).exp.mul hTm).const_mul a
  have hz0 (u : ℝ) : 0 ≤ z u :=
    mul_nonneg ha0.le (mul_nonneg (Real.exp_pos _).le (integral_nonneg hG0))
  have hzle (u : ℝ) (hu : 0 ≤ u) : z u ≤ ∫ y in Ioi u, f y := by
    simp only [hz, hf, max_eq_left hu]
    rw [integral_const_mul, ← integral_const_mul (Real.exp (R * u))]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    refine setIntegral_mono_on ((hGi.mono_set (Ioi_subset_Ioi hu)).const_mul _)
      (heG.mono_set (Ioi_subset_Ioi hu)) measurableSet_Ioi fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hy) hR.le)) (hG0 y)
  have hzb : ∃ C, ∀ t, 0 ≤ t → |z t| ≤ C := by
    refine ⟨∫ y in Ioi 0, f y, fun t ht ↦ ?_⟩
    rw [abs_of_nonneg (hz0 t)]
    exact (hzle t ht).trans (setIntegral_mono_set hfi (ae_of_all _ hf0)
      (ae_of_all _ fun _ h ↦ Ioi_subset_Ioi ht h))
  have hzlim : Tendsto z atTop (𝓝 0) := by
    have htail : Tendsto (fun u ↦ ∫ y in Ioi u, f y) atTop (𝓝 0) := by
      have h := (intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id).const_sub
        (∫ y in Ioi 0, f y)
      rw [sub_self] at h
      refine h.congr' ((eventually_ge_atTop 0).mono fun u hu ↦ ?_)
      rw [id, ← intervalIntegral.integral_interval_add_Ioi hfi
        (hfi.mono_set (Ioi_subset_Ioi hu)), add_sub_cancel_left]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall hz0) ((eventually_ge_atTop 0).mono hzle)
  -- its integral, after exchanging the order of integration
  have hwG : Integrable (fun x ↦ ∫ t in (0)..x, (Real.exp (R * t) - 1)) ν ∧
      ∫ x, (∫ t in (0)..x, (Real.exp (R * t) - 1)) ∂ν = c / rate - μ := by
    have h3 : (fun x ↦ ∫ t in (0)..x, (Real.exp (R * t) - 1))
        = fun x ↦ (Real.exp (R * x) - 1) / R - x := by
      refine hprim _ _ (by fun_prop) (fun x ↦ ?_) (by simp)
      refine ((((hexp x).sub_const 1).div_const R).sub (hasDerivAt_id x)).congr_deriv ?_
      field_simp
    rw [h3]
    refine ⟨hi1.sub hx, ?_⟩
    rw [integral_sub (f := fun x ↦ (Real.exp (R * x) - 1) / R) hi1 (g := fun x ↦ x) hx,
      integral_div, integral_sub he (integrable_const 1), heint, hxint, integral_const,
      probReal_univ, one_smul]
    field_simp
    ring
  have hzint : IntegrableOn z (Ioi 0) ∧ ∫ u in Ioi 0, z u = (c - rate * μ) / (c * R) := by
    obtain ⟨hw, hwval⟩ := integral_mul_measureReal_Ioi hνid
      (w := fun t ↦ Real.exp (R * t) - 1) (by fun_prop)
      (fun t ht ↦ sub_nonneg.2 (Real.one_le_exp (mul_nonneg hR.le ht))) hwG.1
    rw [hwG.2] at hwval
    -- the two orders of integration over `0 < u < y`
    set H : ℝ → ℝ → ℝ := fun u y ↦ (Ioi u).indicator (fun y ↦ Real.exp (R * u) * G y) y with hH
    have hHm : Measurable (Function.uncurry H) := by
      have : Function.uncurry H = {p : ℝ × ℝ | p.1 < p.2}.indicator
          fun p ↦ Real.exp (R * p.1) * G p.2 := rfl
      rw [this]
      exact ((measurable_fst.const_mul R).exp.mul (hGm.comp measurable_snd)).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    have hH0 (u y : ℝ) : 0 ≤ H u y :=
      indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hG0 _)) _
    have hinner (y : ℝ) (hy : 0 < y) :
        Integrable (fun u ↦ H u y) (volume.restrict (Ioi 0)) ∧
          ∫ u in Ioi 0, H u y = (Real.exp (R * y) - 1) / R * G y := by
      have hfun : (fun u ↦ H u y) = (Iio y).indicator fun u ↦ Real.exp (R * u) * G y := rfl
      have hset : Ioi (0 : ℝ) ∩ Iio y = Ioo 0 y := Ioi_inter_Iio
      constructor
      · rw [hfun, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
          Measure.restrict_restrict measurableSet_Iio, inter_comm, hset]
        exact ((by fun_prop : Continuous fun u ↦ Real.exp (R * u) * G y).integrableOn_Icc
          (a := 0) (b := y)).mono_set Ioo_subset_Icc_self
      · rw [hfun, setIntegral_indicator measurableSet_Iio, hset, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_mul_const,
          congrFun h1 y]
    have hprod : Integrable (Function.uncurry H)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine (integrable_prod_iff' hHm.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hinner y hy).1
      · refine (hw.div_const R).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hH0 _ _)]
        rw [(hinner y hy).2]
        ring
    have hzH (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : z u = a * ∫ y in Ioi 0, H u y := by
      have hu0 : 0 ≤ u := le_of_lt hu
      simp only [hz, hH, max_eq_left hu0]
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hu0), integral_const_mul]
    constructor
    · refine (hprod.integral_prod_left.const_mul a).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hzH u hu).symm
    · rw [setIntegral_congr_fun measurableSet_Ioi hzH, integral_const_mul,
        integral_integral_swap hprod,
        setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ (hinner y hy).2]
      have : (fun y ↦ (Real.exp (R * y) - 1) / R * G y)
          = fun y ↦ (Real.exp (R * y) - 1) * G y / R := funext fun y ↦ by ring
      rw [this, integral_div, hwval, ha]
      field_simp
  -- the renewal equation of `e^{Ru} ψ(u)`
  set ψ : ℝ → ℝ := fun v ↦ P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus v c N X t ω < 0} with hψ
  have hnet : rate * μ < c := by
    have h : 0 < ∫ y, y ∂F := by
      have hpos : ∀ᵐ y ∂F, 0 < y :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
      refine (integral_nonneg_of_ae (hpos.mono fun _ h ↦ h.le)).lt_of_ne fun h ↦ ?_
      have h0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hFid).1 h.symm
      obtain ⟨y, hy, hy0⟩ := (hpos.and h0).exists
      exact hy.ne' hy0
    have hz' : 0 ≤ ∫ u in Ioi 0, z u := integral_nonneg hz0
    rw [hzint.2] at hz'
    have h' : 0 ≤ c - rate * μ := by
      have := mul_nonneg hz' (mul_pos hc hR).le
      rwa [div_mul_cancel₀ _ (mul_pos hc hR).ne'] at this
    refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
    -- equality would make `(e^{Ry} − 1) P(X > y)` vanish, but `μ > 0`
    obtain ⟨hw, hwval⟩ := integral_mul_measureReal_Ioi hνid
      (w := fun t ↦ Real.exp (R * t) - 1) (by fun_prop)
      (fun t ht ↦ sub_nonneg.2 (Real.one_le_exp (mul_nonneg hR.le ht))) hwG.1
    rw [hwG.2, ← heq, mul_div_cancel_left₀ _ hl.ne', sub_self] at hwval
    have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ mul_nonneg
        (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hR.le (le_of_lt ht)))) (hG0 t)) hw).1 hwval
    have hG00 : ∫ y in Ioi 0, G y = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with y hy hy0
      refine (mul_eq_zero.1 hy).resolve_left (sub_pos.2 ?_).ne'
      exact Real.one_lt_exp_iff.2 (mul_pos hR hy0)
    exact hμ0.ne' (hGint.symm.trans hG00)
  have hren := fun u hu ↦ hN.ruin_renewal hr hX hm hi hd hind (c := c)
    ((hmap _ measurable_id').1.1 hx) hμ0 hnet (u := u) hu
  have hψanti : Antitone ψ := antitone_measureReal_ruin c N X
  have hGP (y : ℝ) : P.real {ω | y < X 0 ω} = G y := by
    simp only [hG, hν]; rw [map_measureReal_apply (hm 0) measurableSet_Ioi]; rfl
  have heq (t : ℝ) (ht : 0 ≤ t) : Real.exp (R * t) * ψ t
      = z t + ∫ y in Icc 0 t, Real.exp (R * (t - y)) * ψ (t - y) ∂F := by
    have h : c * ψ t = rate * (∫ y in (0)..t, ψ (t - y) * G y) + rate * ∫ y in Ioi t, G y := by
      simpa only [hGP] using hren t ht
    have hint : ∫ y in Icc 0 t, Real.exp (R * (t - y)) * ψ (t - y) ∂F
        = a * Real.exp (R * t) * ∫ y in (0)..t, ψ (t - y) * G y := by
      rw [hF, setIntegral_withDensity_eq_setIntegral_toReal_smul hfm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, intervalIntegral.integral_of_le ht,
        ← integral_const_mul]
      have : Icc 0 t ∩ Ioi (0 : ℝ) = Ioc 0 t := by
        ext y; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
      rw [this]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      have hee : Real.exp (R * y) * Real.exp (R * (t - y)) = Real.exp (R * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [htoReal, smul_eq_mul]
      simp only [hf]
      linear_combination (a * G y * ψ (t - y)) * hee
    rw [hint]
    simp only [hz, max_eq_left ht]
    have hψt : ψ t = a * (∫ y in (0)..t, ψ (t - y) * G y) + a * ∫ y in Ioi t, G y := by
      rw [ha]; field_simp; linear_combination h
    rw [hψt]
    ring
  have h := tendsto_of_renewal hFneg hFac hFid (z := z)
    (Z := fun u ↦ Real.exp (R * u) * ψ u) hzm hzb hzint.1 hzlim
    ((measurable_const_mul R).exp.mul hψanti.measurable)
    (fun T ↦ ⟨Real.exp (R * T), fun t ht ↦ by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hR.le))⟩) heq
  have hval : (c - rate * μ) / (c * R) / ((rate * E - c) / (c * R))
      = (c - rate * μ) / (rate * E - c) :=
    div_div_div_cancel_right₀ (mul_pos hc hR).ne' _ _
  rwa [hzint.2, hFmean, hval] at h

end MathFinLib.IsPoissonProcess
