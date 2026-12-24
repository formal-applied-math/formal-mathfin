/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Insurance.PoissonRuin
public import MathFinLib.Probability.Laws.EquilibriumLaw
public import MathFinLib.Probability.Laws.ExponentialClock
public import MathFinLib.Probability.Laws.ProductShift
public import MathFinLib.Probability.Laws.RenewalEquation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Probability.StrongLaw

/-!
# The largest loss is a geometric sum (Pollaczek–Khinchine)

Claims of mean `μ > 0` arrive at the times of a Poisson process of rate `λ` against a premium rate
`c` with `ρ = λμ/c < 1`. Write `ψ(u)` for the probability of ruin from initial capital `u`, and
`B₀` for the equilibrium law of the claims, of density `P(X > x)/μ`. Then

* `1 − ψ(u) = (1 − ρ) ∑ₙ ρⁿ B₀^{*n}([0, u])`: the largest aggregate loss is a sum of
  independent variables of law `B₀` whose number is geometric;
* `c ψ(u) = λ ∫₀ᵘ ψ(u − y) P(X > y) dy + λ ∫ᵤ^∞ P(X > y) dy`, and `ψ` is the only measurable
  solution of this equation that is bounded on bounded intervals.

The proof conditions on the first claim. For the walk of the surplus at claim times,
`Uₙ = u + ∑_{k<n} (c Tₖ − Xₖ)`, the survival probability `φ` satisfies
`φ(u) = E[φ(u + c T₀ − X₀)]`. Integrating over the exponential waiting time shows that `φ` is
continuous with `φ' = (λ/c)(φ − φ ∗ F)` off a countable set, `F` the claim law, and the tail
identity of the renewal equation turns this into
`φ(u) = φ(0) + (λ/c) ∫₀ᵘ φ(u − y) P(X > y) dy`. The strong law gives `φ(u) → 1` as `u → ∞`,
whence `φ(0) = 1 − ρ`. The series is the iteration of the renewal equation.

## Main results

* `cramerLundberg_embedded_survival_renewal`: the renewal equation for the walk at claim times.
* `IsPoissonProcess.survival_hasSum_convPow`: the Pollaczek–Khinchine series.
* `IsPoissonProcess.ruin_renewal`: the equation for the ruin probability.
* `IsPoissonProcess.eq_ruin_of_renewal`: its bounded solution is the ruin probability.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], Ch. IV
* [I. Czarna and Z. Palmowski, *Ruin probability with Parisian delay for a spectrally negative Lévy
  risk process*][CzarnaPalmowski2010], (27)
* [A. Cohen and V. R. Young, *Rate of Convergence of the Probability of Ruin in the Cramér–Lundberg
  Model to its Diffusion Approximation*][CohenYoung2020], (2.5)
* [R. L. Gudmundarson, M. Guerra and A. B. de Moura, *Minimizing ruin probability under dependencies
  for insurance pricing*][GudmundarsonGuerraMoura2021], Proposition 2.1

## Tags

Pollaczek–Khinchine formula, ruin probability, Cramér–Lundberg model, ladder height, compound
geometric sum, renewal equation, MSC 91G05, MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [IsProbabilityMeasure P]

/-- **The renewal equation of the walk at claim times.** Let the gaps `c Tₖ − Xₖ` be i.i.d. with
`T₀ ∼ Exp(λ)` independent of `X₀ ≥ 0`, let `μ = 𝔼 X₀ > 0` and `ρ = λμ/c < 1`. The probability
`φ u` that `u + ∑_{k<n} (c Tₖ − Xₖ) ≥ 0` for every `n` satisfies
`φ u = (1 − ρ) + (λ/c) ∫₀ᵘ φ (u − y) P(X₀ > y) dy` for `u ≥ 0`. -/
theorem cramerLundberg_embedded_survival_renewal {T X : ℕ → Ω → ℝ} {lam c : ℝ} (hlam : 0 < lam)
    (hTm : ∀ k, Measurable (T k)) (hXm : ∀ k, Measurable (X k))
    (hindep : iIndepFun (fun k ω ↦ c * T k ω - X k ω) P)
    (hident : ∀ k, IdentDistrib (fun ω ↦ c * T k ω - X k ω) (fun ω ↦ c * T 0 ω - X 0 ω) P P)
    (hpair : IndepFun (T 0) (X 0) P) (hT : HasLaw (T 0) (expMeasure lam) P)
    (hX0 : 0 ≤ᵐ[P] X 0) (hXi : Integrable (X 0) P) (hmu : 0 < ∫ ω, X 0 ω ∂P)
    (hnet : lam * ∫ ω, X 0 ω ∂P < c) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∀ n, 0 ≤ surplus u (fun k ω ↦ c * T k ω - X k ω) n ω}
      = 1 - lam * (∫ ω, X 0 ω ∂P) / c
        + lam / c * ∫ y in (0)..u,
          P.real {ω | ∀ n, 0 ≤ surplus (u - y) (fun k ω ↦ c * T k ω - X k ω) n ω}
            * P.real {ω | y < X 0 ω} := by
  set Y : ℕ → Ω → ℝ := fun k ω ↦ c * T k ω - X k ω with hY
  have hc : 0 < c := (mul_pos hlam hmu).trans hnet
  have hYm (k : ℕ) : Measurable (Y k) := ((hTm k).const_mul c).sub (hXm k)
  set η := P.map (Y 0) with hη
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).2 inferInstance
  set ν := P.map (X 0) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  set Q := Measure.infinitePi fun _ : ℕ ↦ η with hQ
  set A : ℝ → Set (ℕ → ℝ) := fun v ↦ {y | ∀ n, 0 ≤ v + ∑ k ∈ Finset.range n, y k} with hA
  set φ : ℝ → ℝ := fun v ↦ Q.real (A v) with hφ
  have hAm (v : ℝ) : MeasurableSet (A v) := by
    simp only [hA, ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (by fun_prop)
  have hlaw : P.map (fun ω k ↦ Y k ω) = Q := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hYm).1 hindep, hQ]
    exact congrArg _ (funext fun k ↦ (hident k).map_eq)
  have hPφ (v : ℝ) : P.real {ω | ∀ n, 0 ≤ surplus v Y n ω} = φ v := by
    simp only [hφ, ← hlaw]
    rw [map_measureReal_apply (measurable_pi_iff.2 hYm) (hAm v)]
    rfl
  have hφmono : Monotone φ := fun a b hab ↦
    measureReal_mono fun y hy n ↦ (hy n).trans (by gcongr)
  have hφm : Measurable φ := hφmono.measurable
  have hφ0 (v : ℝ) (hv : v < 0) : φ v = 0 := by
    have : A v = ∅ := eq_empty_of_forall_notMem fun y hy ↦ by
      have := hy 0
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at this
      exact this.not_gt hv
    simp only [hφ, this, measureReal_empty]
  have hφ1 (v : ℝ) : ‖φ v‖ ≤ 1 := by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  -- condition on the first waiting time and the first claim
  set g : ℝ → ℝ := fun v ↦ ∫ x, φ (v - x) ∂ν with hg
  have hφi (v : ℝ) : Integrable (fun x ↦ φ (v - x)) ν :=
    Integrable.of_bound (hφm.comp (measurable_const_sub v)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ hφ1 _)
  have hgmono : Monotone g := fun a b hab ↦
    integral_mono (hφi a) (hφi b) fun x ↦ hφmono (by linarith)
  have hg1 (v : ℝ) : ‖g v‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun _ ↦ hφ1 _)).trans_eq
      (by rw [probReal_univ, mul_one])
  have hstep (v : ℝ) (hv : 0 ≤ v) : φ v = ∫ t, g (v + c * t) ∂(expMeasure lam) := by
    have h1 : φ v = ∫ a, φ (v + a) ∂η := infinitePi_real_forall_nonneg_step η hv
    have h2 : η = ((expMeasure lam).prod ν).map fun p ↦ c * p.1 - p.2 := by
      rw [← hT.map_eq, hν, ← (indepFun_iff_map_prod_eq_prod_map_map (hTm 0).aemeasurable
        (hXm 0).aemeasurable).1 hpair, Measure.map_map (by fun_prop) ((hTm 0).prodMk (hXm 0)), hη]
      rfl
    have hm : Measurable fun a ↦ φ (v + a) := hφm.comp (measurable_const_add v)
    rw [h1, h2, integral_map (by fun_prop) hm.aestronglyMeasurable, integral_prod]
    · simp only [hg, add_sub_assoc]
    · exact Integrable.of_bound (hm.comp (by fun_prop :
        Measurable fun p : ℝ × ℝ ↦ c * p.1 - p.2)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ hφ1 _)
  set a := lam / c with ha
  have ha0 : 0 < a := div_pos hlam hc
  set k : ℝ → ℝ := fun v ↦ Real.exp (-a * v) * g v with hk
  have hki : IntegrableOn k (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 ha0).mul_bdd (c := 1) hgmono.measurable.aestronglyMeasurable
      (ae_of_all _ hg1)
  have hkint (x y : ℝ) : IntervalIntegrable k volume x y :=
    hgmono.intervalIntegrable.continuousOn_mul (by fun_prop)
  set Φ : ℝ → ℝ := fun v ↦ a * Real.exp (a * v) * ((∫ w in Ioi 0, k w) - ∫ w in (0)..v, k w)
    with hΦ
  have hΦφ (v : ℝ) (hv : 0 ≤ v) : φ v = Φ v := by
    have htail : (∫ w in Ioi 0, k w) - ∫ w in (0)..v, k w = ∫ w in Ioi v, k w := by
      rw [← intervalIntegral.integral_interval_add_Ioi hki (hki.mono_set (Ioi_subset_Ioi hv)),
        add_sub_cancel_left]
    set F : ℝ → ℝ := fun s ↦ lam * Real.exp (-(a * s)) * g (v + s) with hF
    have h1 : ∫ t in Ioi 0, lam * Real.exp (-(lam * t)) * g (v + c * t)
        = ∫ t in Ioi 0, F (c * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [hF, ha]
      rw [← mul_assoc (lam / c), div_mul_cancel₀ lam hc.ne']
    have h2 : ∫ s in Ioi 0, F s = ∫ w in Ioi v, F (w - v) := by
      have := (measurePreserving_add_right volume v).setIntegral_preimage_emb
        (measurableEmbedding_addRight v) (fun w ↦ F (w - v)) (Ioi v)
      simpa only [preimage_add_const_Ioi, sub_self, add_sub_cancel_right] using this
    have h3 : ∫ w in Ioi v, F (w - v) = lam * Real.exp (a * v) * ∫ w in Ioi v, k w := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      simp only [hF, hk, add_sub_cancel]
      rw [show -(a * (w - v)) = a * v + -a * w by ring, Real.exp_add]
      ring
    rw [hstep v hv, integral_expMeasure hlam.le, h1, integral_comp_mul_left_Ioi F 0 hc, mul_zero,
      h2, h3, hΦ]
    simp only [htail, smul_eq_mul, ha]
    ring
  -- the survival probability is differentiable where `g` is continuous
  have hΦc : Continuous Φ := by
    have := intervalIntegral.continuous_primitive hkint 0
    fun_prop
  have hΦd (v : ℝ) (hv : 0 < v) (hgc : ContinuousAt g v) :
      HasDerivAt Φ (a * (φ v - g v)) v := by
    have hkc : ContinuousAt k v :=
      (by fun_prop : ContinuousAt (fun w ↦ Real.exp (-a * w)) v).mul hgc
    have hI : HasDerivAt (fun x ↦ ∫ w in (0)..x, k w) (k v) v :=
      intervalIntegral.integral_hasDerivAt_right (hkint _ _)
        (((measurable_const_mul (-a)).exp.mul
          hgmono.measurable).stronglyMeasurable.stronglyMeasurableAtFilter) hkc
    have he : HasDerivAt (fun x ↦ a * Real.exp (a * x)) (a * (Real.exp (a * v) * a)) v := by
      simpa using (((hasDerivAt_id v).const_mul a).exp).const_mul a
    refine (he.mul (hI.const_sub _)).congr_deriv ?_
    have h1 : Real.exp (a * v) * Real.exp (-a * v) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    rw [hΦφ v hv.le]
    simp only [hΦ, hk]
    linear_combination (-(a * g v)) * h1
  have hderiv : ∫ s in (0)..u, a * (φ s - g s) = Φ u - Φ 0 := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le Φ _ hu
      hgmono.countable_not_continuousAt hΦc.continuousOn (fun v hv ↦ ?_) ?_
    · exact hΦd v hv.1.1 (not_not.1 hv.2)
    · exact (hφmono.intervalIntegrable.sub hgmono.intervalIntegrable).const_mul a
  have hν0 : ν (Iio 0) = 0 := by
    rw [hν, Measure.map_apply (hXm 0) measurableSet_Iio]
    refine measure_mono_null (fun ω (h : X 0 ω < 0) ↦ ?_) (ae_iff.1 hX0)
    exact not_le.2 h
  have hren (v : ℝ) (hv : 0 ≤ v) : φ v - φ 0 = a * ∫ y in (0)..v, φ (v - y) * ν.real (Ioi y) := by
    have h : ∫ s in (0)..v, a * (φ s - g s) = Φ v - Φ 0 := by
      refine integral_eq_of_hasDerivAt_off_countable_of_le Φ _ hv
        hgmono.countable_not_continuousAt hΦc.continuousOn (fun w hw ↦ ?_) ?_
      · exact hΦd w hw.1.1 (not_not.1 hw.2)
      · exact (hφmono.intervalIntegrable.sub hgmono.intervalIntegrable).const_mul a
    rw [hΦφ v hv, hΦφ 0 le_rfl, ← h, intervalIntegral.integral_const_mul,
      integral_sub_integral_comp_sub hν0 hφm hφ0 (fun _ ↦ ⟨1, fun w _ ↦ ?_⟩) hv]
    exact hφ1 w
  -- from far above, ruin is unlikely: the walk drifts to infinity
  have hTi : Integrable (T 0) P := by
    have h := (memLp_id_expMeasure hlam 1).integrable le_rfl
    rw [← hT.map_eq] at h
    exact h.comp_measurable (hTm 0)
  have hYi : Integrable (Y 0) P := (hTi.const_mul c).sub hXi
  have hmean : 0 < ∫ ω, Y 0 ω ∂P := by
    have h1 : ∫ ω, T 0 ω ∂P = 1 / lam := by
      rw [← integral_id_expMeasure hlam, ← hT.map_eq,
        integral_map (hTm 0).aemeasurable aestronglyMeasurable_id]
      rfl
    rw [integral_sub (hTi.const_mul c) hXi, integral_const_mul, h1, mul_one_div, sub_pos,
      lt_div_iff₀ hlam, mul_comm]
    exact hnet
  have hbelow : ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ n, 0 ≤ surplus m Y n ω := by
    filter_upwards [strong_law_ae_real Y hYi (fun i j hij ↦ hindep.indepFun hij) hident]
      with ω hω
    have htend : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, Y i ω) atTop atTop := by
      refine (Tendsto.pos_mul_atTop hmean hω tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
    obtain ⟨b, hb⟩ := bddBelow_range_of_tendsto_atTop_atTop htend
    obtain ⟨m, hm⟩ := exists_nat_ge (-b)
    exact ⟨m, fun n ↦ by
      have := hb ⟨n, rfl⟩
      simp only [surplus]; linarith⟩
  have hlim : Tendsto φ atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ φ m) atTop (𝓝 1) := by
      have hmono : Monotone fun m : ℕ ↦ {ω | ∀ n, 0 ≤ surplus m Y n ω} :=
        fun a b hab ω hω n ↦ (hω n).trans (by simp only [surplus]; gcongr)
      have h := tendsto_measure_iUnion_atTop (μ := P) hmono
      have hU : P (⋃ m : ℕ, {ω | ∀ n, 0 ≤ surplus m Y n ω}) = 1 := by
        rw [← measure_univ (μ := P)]
        refine measure_congr (eventuallyEqSet_univ.2 ?_)
        filter_upwards [hbelow] with ω hω using mem_iUnion.2 hω
      rw [hU] at h
      exact ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h).congr fun m ↦ hPφ m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1.comp tendsto_nat_floor_atTop)
      tendsto_const_nhds ?_ (Eventually.of_forall fun v ↦ measureReal_le_one)
    filter_upwards [eventually_ge_atTop 0] with v hv using hφmono (Nat.floor_le hv)
  -- so the survival probability from no reserve is `1 − ρ`
  have hνid : 0 ≤ᵐ[ν] id := by
    rw [EventuallyLE, ae_iff]; simpa only [Pi.zero_apply, id, not_le, Iio_def] using hν0
  have hνi : Integrable id ν := by
    rw [hν, integrable_map_measure aestronglyMeasurable_id (hXm 0).aemeasurable]
    exact hXi
  have hνmean : ∫ y, y ∂ν = ∫ ω, X 0 ω ∂P := by
    rw [hν, integral_map (hXm 0).aemeasurable (by fun_prop)]
  have hGi := integrableOn_measureReal_Ioi hνid hνi
  have hconv : Tendsto (fun v ↦ ∫ y in (0)..v, φ (v - y) * ν.real (Ioi y)) atTop
      (𝓝 (∫ y in Ioi 0, ν.real (Ioi y))) := by
    have h : Tendsto (fun v ↦ ∫ y in Ioi 0, φ (v - y) * ν.real (Ioi y)) atTop
        (𝓝 (∫ y in Ioi 0, ν.real (Ioi y))) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun v ↦ ((hφm.comp (measurable_const_sub v)).mul
          (measurable_measureReal_Ioi ν)).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ ae_of_all _ fun y ↦ ?_) hGi (ae_of_all _ fun y ↦ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (measureReal_nonneg (s := Ioi y))]
        exact mul_le_of_le_one_left measureReal_nonneg (hφ1 _)
      · simpa only [one_mul, Function.comp_def, ← sub_eq_add_neg, id] using
          (hlim.comp (tendsto_atTop_add_const_right _ (-y) tendsto_id)).mul_const
            (ν.real (Ioi y))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with v hv
    rw [intervalIntegral.integral_of_le hv]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun y hy ↦ ?_
    have : v < y := not_le.1 fun h ↦ hy.2 ⟨hy.1, h⟩
    rw [hφ0 _ (by linarith), zero_mul]
  have hzero : φ 0 = 1 - lam * (∫ ω, X 0 ω ∂P) / c := by
    have h1 : Tendsto (fun v ↦ φ v - φ 0) atTop (𝓝 (1 - φ 0)) := hlim.sub_const _
    have h2 := tendsto_nhds_unique h1 ((hconv.const_mul a).congr' <|
      (eventually_ge_atTop 0).mono fun v hv ↦ (hren v hv).symm)
    rw [setIntegral_Ioi_measureReal_Ioi hνid hνi, hνmean, ha, div_mul_eq_mul_div] at h2
    linarith
  have hνX (y : ℝ) : ν.real (Ioi y) = P.real {ω | y < X 0 ω} := by
    rw [hν, map_measureReal_apply (hXm 0) measurableSet_Ioi]; rfl
  simp only [hPφ, ← hνX]
  rw [← hzero, ← hren u hu, add_sub_cancel]

namespace IsPoissonProcess

variable {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} (hN : IsPoissonProcess N rate P) (hr : 0 < rate)
  {X : ℕ → Ω → ℝ} {c : ℝ} (hX : ∀ k, 0 ≤ᵐ[P] X k) (hm : ∀ k, Measurable (X k))
  (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
  (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)
  (hXi : Integrable (X 0) P) (hmu : 0 < ∫ ω, X 0 ω ∂P) (hnet : rate * ∫ ω, X 0 ω ∂P < c)

include hN hr hX hm hmu hnet

/-- No ruin in continuous time is no ruin of the walk at claim times. -/
private lemma survival_eq_one_sub_ruin (u : ℝ) :
    P.real {ω | ∀ n, 0 ≤ surplus u (fun k ω ↦ c * interarrival N k ω - X k ω) n ω}
      = 1 - P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} := by
  have hc : 0 < c := (mul_pos (NNReal.coe_pos.2 hr) hmu).trans hnet
  have hsm : MeasurableSet
      {ω | ∃ n, surplus u (fun k ω ↦ c * interarrival N k ω - X k ω) n ω < 0} := by
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun n ↦ measurableSet_lt ?_ measurable_const
    unfold surplus
    exact measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦
      ((measurable_interarrival hN k).const_mul c).sub (hm k))
  rw [measureReal_congr (hN.ruin_eq_embedded hr hX u hc.le), ← probReal_compl_eq_one_sub hsm]
  congr 1
  ext ω
  simp [not_lt]

include hi hd hind hXi

/-- The survival probability `φ = 1 − ψ` solves the renewal equation
`φ u = (1 − ρ) + ∫_{[0,u]} φ (u − y) ρ B₀(dy)`. -/
private lemma survival_renewal_kernel {u : ℝ} (hu : 0 ≤ u) :
    1 - P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      = (1 - rate * (∫ ω, X 0 ω ∂P) / c)
        + ∫ y in Icc 0 u,
          (1 - P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0})
          ∂(ENNReal.ofReal (rate * (∫ ω, X 0 ω ∂P) / c)
            • equilibriumLaw (P.map (X 0))) := by
  have hc : 0 < c := (mul_pos (NNReal.coe_pos.2 hr) hmu).trans hnet
  have hφ := hN.survival_eq_one_sub_ruin hr hX hm hmu hnet
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have hmean : ∫ y, y ∂(P.map (X 0)) = ∫ ω, X 0 ω ∂P :=
    integral_map (hm 0).aemeasurable (by fun_prop)
  have hρ : 0 ≤ rate * (∫ ω, X 0 ω ∂P) / c :=
    div_nonneg (mul_nonneg rate.coe_nonneg hmu.le) hc.le
  obtain ⟨hgi, hgd, hpair⟩ := hN.gap_iid hr c hm hi hd hind
  have h := cramerLundberg_embedded_survival_renewal (lam := rate) (c := c)
    (NNReal.coe_pos.2 hr) (measurable_interarrival hN) hm hgi hgd hpair
    ⟨(measurable_interarrival hN 0).aemeasurable, (hN.interarrival_iid hr).2 0⟩ (hX 0) hXi hmu
    hnet hu
  simp only [hφ] at h
  rw [h, Measure.restrict_smul, integral_smul_measure,
    setIntegral_Icc_equilibriumLaw (hmean ▸ hmu.le) _ hu, hmean, ENNReal.toReal_ofReal hρ,
    smul_eq_mul]
  have hG (y : ℝ) : (P.map (X 0)).real (Ioi y) = P.real {ω | y < X 0 ω} := by
    rw [map_measureReal_apply (hm 0) measurableSet_Ioi]; rfl
  simp only [hG]
  field_simp

/-- **The Pollaczek–Khinchine formula.** Let claims `Xₖ ≥ 0` of mean `μ > 0` arrive at the times
of a Poisson process of rate `λ` against a premium rate `c > λμ`, put `ρ = λμ/c` and let `B₀` be
the equilibrium law of the claims, of density `P(X₀ > x)/μ`. For `u ≥ 0` the probability of no
ruin from `u` is `(1 − ρ) ∑ₙ ρⁿ B₀^{*n}([0, u])`: the largest aggregate loss is distributed as a
sum of a geometric number of independent variables of law `B₀`. -/
theorem survival_hasSum_convPow {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun n ↦ (1 - rate * (∫ ω, X 0 ω ∂P) / c) * (rate * (∫ ω, X 0 ω ∂P) / c) ^ n
        * (convPow (equilibriumLaw (P.map (X 0))) n).real (Icc 0 u))
      (1 - P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}) := by
  have hc : 0 < c := (mul_pos (NNReal.coe_pos.2 hr) hmu).trans hnet
  have hanti := antitone_measureReal_ruin (P := P) c N X
  set ρ := rate * (∫ ω, X 0 ω ∂P) / c with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg rate.coe_nonneg hmu.le) hc.le
  have hρ1 : ρ < 1 := (div_lt_one hc).2 hnet
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  set ν := P.map (X 0) with hν
  have hmean : ∫ y, y ∂ν = ∫ ω, X 0 ω ∂P := integral_map (hm 0).aemeasurable (by fun_prop)
  have hνid : 0 ≤ᵐ[ν] id :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 (hX 0)
  have hνi : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id (hm 0).aemeasurable).2 hXi
  have := isProbabilityMeasure_equilibriumLaw hνid hνi (hmean ▸ hmu)
  set B := equilibriumLaw ν with hB
  have hfin := Measure.smul_finite B (ENNReal.ofReal_ne_top (r := ρ))
  have hBneg : B (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (equilibriumLaw_Iic_zero ν)
  have h := hasSum_integral_convPow_of_renewal (ν := ENNReal.ofReal ρ • B) (z := fun _ ↦ 1 - ρ)
    (Z := fun v ↦ 1 - P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus v c N X t ω < 0})
    (by rw [smul_apply, hBneg, smul_zero])
    (lt_of_le_of_lt (measure_mono (subset_univ _))
      (by rwa [smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_lt_one]))
    (hanti.measurable.const_sub 1) measurable_const
    (fun _ ↦ ⟨1, fun v _ ↦ abs_le.2 ⟨by
        linarith [measureReal_le_one (μ := P)
          (s := {ω | ∃ t : ℝ≥0, cramerLundbergSurplus v c N X t ω < 0})], by
        linarith [measureReal_nonneg (μ := P)
          (s := {ω | ∃ t : ℝ≥0, cramerLundbergSurplus v c N X t ω < 0})]⟩⟩)
    (fun v hv ↦ hN.survival_renewal_kernel hr hX hm hi hd hind hXi hmu hnet hv) hu
  refine h.congr_fun fun n ↦ ?_
  rw [convPow_smul _ ENNReal.ofReal_ne_top, setIntegral_const, smul_eq_mul,
    measureReal_ennreal_smul_apply, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ0]
  ring

/-- **The equation of the ruin probability.** For `u ≥ 0`,
`c ψ(u) = λ ∫₀ᵘ ψ(u − y) P(X₀ > y) dy + λ ∫ᵤ^∞ P(X₀ > y) dy`. -/
theorem ruin_renewal {u : ℝ} (hu : 0 ≤ u) :
    c * P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      = rate * (∫ y in (0)..u,
          P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0}
            * P.real {ω | y < X 0 ω})
        + rate * ∫ y in Ioi u, P.real {ω | y < X 0 ω} := by
  have hc : 0 < c := (mul_pos (NNReal.coe_pos.2 hr) hmu).trans hnet
  have hanti := antitone_measureReal_ruin (P := P) c N X
  obtain ⟨hgi, hgd, hpair⟩ := hN.gap_iid hr c hm hi hd hind
  have h := cramerLundberg_embedded_survival_renewal (lam := rate) (c := c)
    (NNReal.coe_pos.2 hr) (measurable_interarrival hN) hm hgi hgd hpair
    ⟨(measurable_interarrival hN 0).aemeasurable, (hN.interarrival_iid hr).2 0⟩ (hX 0) hXi hmu
    hnet hu
  simp only [hN.survival_eq_one_sub_ruin hr hX hm hmu hnet] at h
  set ψ : ℝ → ℝ := fun v ↦ P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus v c N X t ω < 0} with hψ
  set G : ℝ → ℝ := fun y ↦ P.real {ω | y < X 0 ω} with hG
  change 1 - ψ u = 1 - rate * (∫ ω, X 0 ω ∂P) / c
    + rate / c * ∫ y in (0)..u, (1 - ψ (u - y)) * G y at h
  change c * ψ u = rate * (∫ y in (0)..u, ψ (u - y) * G y) + rate * ∫ y in Ioi u, G y
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have hGν : G = fun y ↦ (P.map (X 0)).real (Ioi y) := funext fun y ↦ by
    rw [map_measureReal_apply (hm 0) measurableSet_Ioi]; rfl
  have hνid : 0 ≤ᵐ[P.map (X 0)] id :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 (hX 0)
  have hνi : Integrable id (P.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hm 0).aemeasurable).2 hXi
  have hGi : IntegrableOn G (Ioi 0) := hGν ▸ integrableOn_measureReal_Ioi hνid hνi
  have hGint : ∫ y in Ioi 0, G y = ∫ ω, X 0 ω ∂P := by
    rw [hGν, setIntegral_Ioi_measureReal_Ioi hνid hνi]
    exact integral_map (hm 0).aemeasurable (by fun_prop)
  have hGu : IntervalIntegrable G volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).2 (hGi.mono_set Ioc_subset_Ioi_self)
  have hψG : IntervalIntegrable (fun y ↦ ψ (u - y) * G y) volume 0 u := by
    have hGm : Measurable G := hGν ▸ measurable_measureReal_Ioi _
    refine IntervalIntegrable.mono_fun' (g := G) hGu
      ((hanti.measurable.comp (measurable_const_sub u)).mul hGm).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have h0 : 0 ≤ G y := measureReal_nonneg
    change ‖ψ (u - y) * G y‖ ≤ G y
    rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left h0 measureReal_le_one
  have hsplit : ∫ y in (0)..u, (1 - ψ (u - y)) * G y
      = (∫ y in (0)..u, G y) - ∫ y in (0)..u, ψ (u - y) * G y := by
    simp only [sub_mul, one_mul]
    exact intervalIntegral.integral_sub hGu hψG
  have htail : (∫ y in (0)..u, G y) + ∫ y in Ioi u, G y = ∫ ω, X 0 ω ∂P := by
    rw [intervalIntegral.integral_interval_add_Ioi hGi (hGi.mono_set (Ioi_subset_Ioi hu)), hGint]
  rw [hsplit, ← htail] at h
  field_simp at h
  linear_combination -h

/-- **The ruin probability is the only solution** of its equation that is bounded on bounded
intervals. -/
theorem eq_ruin_of_renewal {f : ℝ → ℝ} (hf : Measurable f)
    (hfb : ∀ T, ∃ B, ∀ u ∈ Icc 0 T, |f u| ≤ B)
    (heq : ∀ u, 0 ≤ u → c * f u
      = rate * (∫ y in (0)..u, f (u - y) * P.real {ω | y < X 0 ω})
        + rate * ∫ y in Ioi u, P.real {ω | y < X 0 ω}) {u : ℝ} (hu : 0 ≤ u) :
    f u = P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} := by
  have hc : 0 < c := (mul_pos (NNReal.coe_pos.2 hr) hmu).trans hnet
  have hanti := antitone_measureReal_ruin (P := P) c N X
  set ψ : ℝ → ℝ := fun v ↦ P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus v c N X t ω < 0} with hψ
  set ρ := rate * (∫ ω, X 0 ω ∂P) / c with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg rate.coe_nonneg hmu.le) hc.le
  have hρ1 : ρ < 1 := (div_lt_one hc).2 hnet
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  set ν := P.map (X 0) with hν
  have hmean : ∫ y, y ∂ν = ∫ ω, X 0 ω ∂P := integral_map (hm 0).aemeasurable (by fun_prop)
  have hνid : 0 ≤ᵐ[ν] id :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 (hX 0)
  have hνi : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id (hm 0).aemeasurable).2 hXi
  have := isProbabilityMeasure_equilibriumLaw hνid hνi (hmean ▸ hmu)
  set B := equilibriumLaw ν with hB
  have hfin := Measure.smul_finite B (ENNReal.ofReal_ne_top (r := ρ))
  have hBneg : B (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (equilibriumLaw_Iic_zero ν)
  have hG : (fun y ↦ P.real {ω | y < X 0 ω}) = fun y ↦ ν.real (Ioi y) := funext fun y ↦ by
    rw [hν, map_measureReal_apply (hm 0) measurableSet_Ioi]; rfl
  have hGm : Measurable fun y ↦ P.real {ω | y < X 0 ω} := hG ▸ measurable_measureReal_Ioi ν
  have hψb (v : ℝ) : |ψ v| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  set d : ℝ → ℝ := fun v ↦ f v - ψ v with hdd
  have hdb (T : ℝ) : ∃ C, ∀ v ∈ Icc 0 T, |d v| ≤ C := by
    obtain ⟨C, hC⟩ := hfb T
    exact ⟨C + 1, fun v hv ↦ (abs_sub _ _).trans (add_le_add (hC v hv) (hψb v))⟩
  have hdeq (v : ℝ) (hv : 0 ≤ v) : d v = 0 + ∫ y in Icc 0 v, d (v - y) ∂(ENNReal.ofReal ρ • B) := by
    have hint (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x ∈ Icc 0 v, |g x| ≤ C) :
        IntervalIntegrable (fun y ↦ g (v - y) * P.real {ω | y < X 0 ω}) volume 0 v := by
      refine IntervalIntegrable.mono_fun' (g := fun _ ↦ C) intervalIntegrable_const
        ((hg.comp (measurable_const_sub v)).mul hGm).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun y hy ↦ ?_)
      rw [uIoc_of_le hv] at hy
      have h := hC (v - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      change ‖g (v - y) * _‖ ≤ C
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
      exact (mul_le_of_le_one_right (norm_nonneg _) measureReal_le_one).trans h
    obtain ⟨C, hC⟩ := hfb v
    have h1 := heq v hv
    have h2 := hN.ruin_renewal hr hX hm hi hd hind hXi hmu hnet hv
    have h3 : c * d v = rate * ∫ y in (0)..v, d (v - y) * P.real {ω | y < X 0 ω} := by
      simp only [hdd, sub_mul]
      rw [intervalIntegral.integral_sub (hint f hf C hC)
        (hint ψ hanti.measurable 1 fun x _ ↦ hψb x), mul_sub, h1, mul_sub, h2]
      ring
    rw [zero_add, Measure.restrict_smul, integral_smul_measure,
      setIntegral_Icc_equilibriumLaw (hmean ▸ hmu.le) _ hv, hmean, ENNReal.toReal_ofReal hρ0,
      smul_eq_mul]
    simp only [congrFun hG] at h3
    rw [hρ]
    field_simp
    linear_combination h3
  have h := hasSum_integral_convPow_of_renewal (ν := ENNReal.ofReal ρ • B) (z := fun _ ↦ 0)
    (Z := d) (by rw [smul_apply, hBneg, smul_zero])
    (lt_of_le_of_lt (measure_mono (subset_univ _))
      (by rwa [smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_lt_one]))
    (hf.sub hanti.measurable) measurable_const hdb hdeq hu
  simp only [integral_zero] at h
  exact sub_eq_zero.1 (h.unique hasSum_zero)

end IsPoissonProcess

end MathFinLib
