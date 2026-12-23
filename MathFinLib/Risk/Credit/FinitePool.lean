/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Laws.BernoulliCount
public import MathFinLib.Risk.Credit.VasicekIRB

/-!
# The finite-pool law and the variance decomposition of the loss fraction

In the one-factor Gaussian threshold model of `Risk/Credit/BernoulliMixture.lean`, obligor `i`
defaults when its asset value `√ρ F + √(1 − ρ) εᵢ` falls below `Φ⁻¹(π)`, and `L_m`
(`oneFactorLossFraction`) is the fraction of the first `m` obligors that default. The
large-portfolio limit of `L_m` is the conditional default probability `p(F)` with
`p = oneFactorPD π ρ` (`tendsto_oneFactorLossFraction_ae`); this file states what the model says
about a portfolio of any fixed size `m`:

* **The finite-pool law.** The loss fraction takes the value `k / m` with probability
  `P[L_m = k / m] = m.choose k * ∫ p(x) ^ k * (1 - p(x)) ^ (m - k) dN(0,1)(x)`
  (`oneFactor_measureReal_lossFraction_eq_choose_integral_pow`): given the factor, defaults are
  binomial with conditional probability `p(F)`, and the unconditional law integrates the binomial
  over the factor distribution.
* **The variance decomposition.** The variance of the loss fraction is the systematic variance of
  the conditional default probability plus a granularity term of order `1 / m`
  (`variance_oneFactorLossFraction_eq_add`), so the variances converge to the systematic one as
  the portfolio grows (`tendsto_variance_oneFactorLossFraction`).

Both hold for every Bernoulli mixture, and the one-factor model is one
(`oneFactor_bernoulliMixture`). Given the mixing variable `Q = q`, the defaults are independent
with probability `q`, so their number is binomial (`map_bernoulliCount_eq_binomial`); integrating
over `Q` gives `measureReal_card_default_eq_choose_integral_pow`. For the variance, two distinct
default indicators have covariance `Var[Q]` (`measureReal_inter_default_sub_mul`), and each has
variance `E[Q] (1 − E[Q])`; summing gives `variance_defaultFraction_eq_add`.

## Main results

* `measureReal_card_default_eq_choose_integral_pow`: the number of defaults in a Bernoulli mixture
  is a binomial mixture.
* `variance_defaultFraction_eq_add`: the variance of the default fraction in a Bernoulli mixture is
  `Var[Q] + E[Q (1 − Q)] / m`.
* `oneFactor_measureReal_lossFraction_eq_choose_integral_pow`: the finite-pool law, the exact
  distribution of the loss fraction of `m` obligors as a binomial mixture over the factor.
* `variance_oneFactorLossFraction_eq_add`: the variance of the loss fraction is
  `Var[p(F)] + (∫ p (1 − p) dN(0,1)) / m`, the decomposition into a systematic term and an
  idiosyncratic granularity term.
* `tendsto_variance_oneFactorLossFraction`: the granularity term dies at rate `1 / m`, so the
  variances of the loss fractions converge to the variance of `p(F)`.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002]: the one-factor model. The printed equations
  of Vasicek (2002) were not consulted for this module; the statements here were checked against
  the van der Burgt preprint below.
* [O. Vasicek, *Probability of loss on loan portfolio*][Vasicek1987]: a reference of the
  preprint for the limiting loss distribution (reprinted as the Wiley chapter
  10.1002/9781119186229.ch17, the form in its reference list). The note was not consulted.
* [M. J. van der Burgt, *Statistical moments, risk weighting and percentiles of a loss
  distribution of a finite homogeneous credit portfolio; extending the Vasicek
  distribution*][VanDerBurgt2026], §2–3: the model in the parametrization used here (his
  eq. (1) and (3), which is `oneFactorPD`), the binomial-with-conditional-probability law
  integrated over the factor (his eq. (4) prints the cumulative binomial in the number of
  defaults under the `lim`, with the large-pool Vasicek limit as its closed form; the theorem
  here is that expression's atom, the point mass at exactly `k`), and the second central moment
  of the finite portfolio with its decomposition (his eq. (9)).
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 25: the number of defaults
  among `n` names given the factor follows a binomial law.
* [J. C. Hull, *Options, Futures, and Other Derivatives, 11th edition, lecture
  slides*][HullOFOD11eSlides], ch. 25: the slide text carries the equation number (his eq. 25.5;
  the printed form was verified against the van der Burgt preprint).

## Tags

finite pool, loss distribution, binomial mixture, Vasicek model, variance decomposition,
granularity, one-factor model, credit portfolio, MSC 91G40, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Any Bernoulli mixture -/

section Mixture

variable {m : ℕ} {Q : Ω → ℝ} {U : Fin m → Ω → ℝ}

/-- **The number of defaults in a Bernoulli mixture.** Obligor `i` defaults when `Uᵢ ≤ Q`, where the
`Uᵢ` are independent uniforms on `(0, 1)`, independent of the mixing variable `Q ∈ [0, 1]`. Exactly
`k` of `m` obligors default with probability `m.choose k * E[Q ^ k * (1 - Q) ^ (m - k)]`: given `Q`
the number of defaults is binomial. -/
theorem measureReal_card_default_eq_choose_integral_pow
    (hQ : AEMeasurable Q P) (hQ01 : ∀ᵐ ω ∂P, Q ω ∈ Icc 0 1)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Ioo 0 1)) P) (hUind : iIndepFun U P)
    (hQU : Q ⟂ᵢ[P] fun ω i ↦ U i ω) (k : ℕ) :
    P.real {ω | (Finset.univ.filter fun i ↦ U i ω ≤ Q ω).card = k} =
      m.choose k * ∫ ω, Q ω ^ k * (1 - Q ω) ^ (m - k) ∂P := by
  have hUv : AEMeasurable (fun ω i ↦ U i ω) P := .of_eval fun i ↦ (hU i).aemeasurable
  -- the joint law of `(Q, U)` is `law(Q) ⊗ Unif(0,1)^m`
  set ν : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ volume.restrict (Ioo 0 1)
  have hlawU : P.map (fun ω i ↦ U i ω) = ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hU i).aemeasurable).1 hUind]
    exact congrArg Measure.pi (funext fun i ↦ (hU i).map_eq)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hQ hUv).1 hQU
  let S : Set (ℝ × (Fin m → ℝ)) := {p | (Finset.univ.filter fun i ↦ p.2 i ≤ p.1).card = k}
  have hS : MeasurableSet S := by
    have hcard : Measurable fun p : ℝ × (Fin m → ℝ) ↦
        (Finset.univ.filter fun i ↦ p.2 i ≤ p.1).card := by
      simp_rw [Finset.card_filter]
      exact Finset.measurable_sum _ fun i _ ↦
        .ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const
    exact hcard (measurableSet_singleton k)
  -- given `Q = q`, the number of defaults is binomial
  have hsec (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      ν.real (Prod.mk q ⁻¹' S) = m.choose k * (q ^ k * (1 - q) ^ (m - k)) := by
    let e : Fin m → (Fin m → ℝ) → Bool := fun i v ↦ decide (v i ≤ q)
    have hdec : Measurable fun x : ℝ ↦ decide (x ≤ q) := measurable_to_bool <| by
      rw [show (fun x : ℝ ↦ decide (x ≤ q)) ⁻¹' {true} = Iic q by ext x; simp]
      exact measurableSet_Iic
    have he (i : Fin m) : Measurable (e i) := hdec.comp (measurable_pi_apply i)
    have hlaw (i : Fin m) : ν.map (e i) = Ber(true, false, ⟨q, hq⟩) := by
      refine map_eq_bernoulliMeasure (he i) _ ?_
      have hpre : e i ⁻¹' {true} = Function.eval i ⁻¹' Iic q := by ext v; simp [e]
      rw [hpre, measureReal_def, (measurePreserving_eval _ i).measure_preimage
        measurableSet_Iic.nullMeasurableSet, uniformIoo_Iic hq.1 hq.2, ENNReal.toReal_ofReal hq.1]
    have hcount := map_bernoulliCount_eq_binomial he hlaw
      (iIndepFun_pi fun _ ↦ hdec.aemeasurable)
    have hset : Prod.mk q ⁻¹' S = bernoulliCount e ⁻¹' {k} := by
      ext v; simp [S, e, bernoulliCount]
    rw [hset, ← map_measureReal_apply (measurable_bernoulliCount he) (measurableSet_singleton k),
      hcount, binomial_real_singleton, mul_assoc]
  calc P.real {ω | (Finset.univ.filter fun i ↦ U i ω ≤ Q ω).card = k}
      = ((P.map Q).prod ν).real S := by
        rw [← hlawU, ← hjoint, map_measureReal_apply_of_aemeasurable (hQ.prodMk hUv) hS]
        rfl
    _ = ∫ ω, ν.real (Prod.mk (Q ω) ⁻¹' S) ∂P := by
        have hν : Measurable fun q ↦ ν (Prod.mk q ⁻¹' S) := measurable_measure_prodMk_left hS
        rw [measureReal_def, Measure.prod_apply hS, lintegral_map' hν.aemeasurable hQ]
        exact (integral_toReal (hν.comp_aemeasurable hQ)
          (.of_forall fun _ ↦ measure_lt_top _ _)).symm
    _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (hQ01.mono fun ω hω ↦ hsec (Q ω) hω)

/-- **The variance of the default fraction in a Bernoulli mixture** of `m` obligors is
`Var[Q] + E[Q (1 - Q)] / m`: the variance of the mixing variable, which no pool size removes, and a
granularity term of order `1 / m`. -/
theorem variance_defaultFraction_eq_add (hm : 0 < m)
    (hQ : AEMeasurable Q P) (hQ01 : ∀ᵐ ω ∂P, Q ω ∈ Icc 0 1)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Ioo 0 1)) P) (hUind : iIndepFun U P)
    (hQU : Q ⟂ᵢ[P] fun ω i ↦ U i ω) :
    Var[fun ω ↦ (m : ℝ)⁻¹ * ∑ i, {ω | U i ω ≤ Q ω}.indicator 1 ω; P] =
      Var[Q; P] + (∫ ω, Q ω * (1 - Q ω) ∂P) / m := by
  let A : Fin m → Set Ω := fun i ↦ {ω | U i ω ≤ Q ω}
  have hA (i : Fin m) : NullMeasurableSet (A i) P := nullMeasurableSet_le (hU i).aemeasurable hQ
  have hLp (i : Fin m) : MemLp ((A i).indicator (1 : Ω → ℝ)) 2 P :=
    memLp_indicator_const 2 (hA i) 1 (.inr (measure_ne_top _ _))
  have hint {s : Set Ω} (hs : NullMeasurableSet s P) :
      ∫ ω, s.indicator (1 : Ω → ℝ) ω ∂P = P.real s := by
    rw [integral_indicator₀ hs]; simp
  have hcov (i j : Fin m) : cov[(A i).indicator 1, (A j).indicator 1; P] =
      P.real (A i ∩ A j) - P.real (A i) * P.real (A j) := by
    rw [covariance_eq_sub (hLp i) (hLp j), ← inter_indicator_one, hint ((hA i).inter (hA j)),
      hint (hA i), hint (hA j)]
  have hQ2 : MemLp Q 2 P := .of_bound hQ.aestronglyMeasurable 1 <| hQ01.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2
  have hπ (i : Fin m) : P.real (A i) = P[Q] := by
    simpa using measureReal_iInter_default_eq_integral_pow hQ hQ01 hU hUind hQU {i}
  have hterm (i j : Fin m) : cov[(A i).indicator 1, (A j).indicator 1; P] =
      Var[Q; P] + if i = j then ∫ ω, Q ω * (1 - Q ω) ∂P else 0 := by
    rw [hcov]
    split_ifs with h
    · have hsq : Integrable (Q ^ 2) P := hQ2.integrable_sq
      have hsplit : ∫ ω, Q ω * (1 - Q ω) ∂P = P[Q] - P[Q ^ 2] := by
        rw [← integral_sub (hQ2.integrable one_le_two) hsq]
        exact integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.pow_apply]; ring)
      rw [h, inter_self, hπ, hsplit, variance_eq_sub hQ2]
      ring
    · rw [add_zero, measureReal_inter_default_sub_mul hQ hQ01 hU hUind hQU h]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [variance_const_mul, variance_fun_sum hLp]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Mixture

/-! ### The one-factor model -/

/-- The loss fraction of the first `m` obligors is the default fraction of the Bernoulli mixture
that represents the model (`oneFactor_bernoulliMixture`). -/
lemma oneFactorLossFraction_eq_defaultFraction {π ρ : ℝ} (hρ : ρ < 1) (F : Ω → ℝ) (ε : ℕ → Ω → ℝ)
    (m : ℕ) (ω : Ω) :
    oneFactorLossFraction π ρ F ε m ω = (m : ℝ)⁻¹ *
      ∑ i : Fin m, {ω | Phi (ε i ω) ≤ oneFactorPD π ρ (F ω)}.indicator 1 ω := by
  simp only [oneFactorLossFraction, Finset.sum_range, indicator_apply, mem_Iic, mem_ofPred_eq,
    oneFactor_default_iff hρ, Pi.one_apply]

/-- **The finite-pool law.** Given the factor, defaults are binomial with conditional probability
`p(F)`, so the loss fraction of `m` obligors takes the value `k / m` with probability
`m.choose k * ∫ p(x) ^ k * (1 - p(x)) ^ (m - k) dN(0,1)(x)`. Van der Burgt (2026), eq. (4), prints
the cumulative form; this is its atom at `k`. -/
theorem oneFactor_measureReal_lossFraction_eq_choose_integral_pow {π ρ : ℝ} {F : Ω → ℝ}
    {ε : ℕ → Ω → ℝ} {m k : ℕ}
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ : ρ < 1) (hm : 0 < m) :
    P.real {ω | oneFactorLossFraction π ρ F ε m ω = k / m} =
      (m.choose k) * ∫ x, oneFactorPD π ρ x ^ k * (1 - oneFactorPD π ρ x) ^ (m - k)
        ∂gaussianReal 0 1 := by
  obtain ⟨hQ, hQ01, hU, hUind, hQU⟩ := oneFactor_bernoulliMixture (π := π) (ρ := ρ) hF
    (fun i : Fin m ↦ hε i) (hεind.precomp Fin.val_injective)
    (hFε.comp measurable_id (.of_eval fun i : Fin m ↦ measurable_pi_apply (i : ℕ)))
  have hset : {ω | oneFactorLossFraction π ρ F ε m ω = k / m} =
      {ω | (Finset.univ.filter fun i : Fin m ↦ Phi (ε i ω) ≤ oneFactorPD π ρ (F ω)).card = k} := by
    ext ω
    have hm' : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hm.ne')
    simp only [mem_ofPred_eq, oneFactorLossFraction_eq_defaultFraction hρ, indicator_apply,
      Pi.one_apply, Finset.sum_boole, div_eq_inv_mul, mul_right_inj' hm', Nat.cast_inj]
  have hp := measurable_oneFactorPD π ρ
  rw [hset, measureReal_card_default_eq_choose_integral_pow hQ hQ01 hU hUind hQU,
    ← hF.integral_comp (by fun_prop)]
  rfl

/-- **The variance decomposition of the loss fraction.** The variance of the loss fraction of
`m` obligors is the systematic variance `Var[p(F)]` of the conditional default probability plus
a granularity term `E[p (1 - p)] / m` that vanishes as the portfolio grows. -/
theorem variance_oneFactorLossFraction_eq_add {π ρ : ℝ} {F : Ω → ℝ} {ε : ℕ → Ω → ℝ} {m : ℕ}
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ : ρ < 1) (hm : 0 < m) :
    Var[oneFactorLossFraction π ρ F ε m; P] =
      Var[fun ω ↦ oneFactorPD π ρ (F ω); P] +
        (∫ x, oneFactorPD π ρ x * (1 - oneFactorPD π ρ x) ∂gaussianReal 0 1) / (m : ℝ) := by
  obtain ⟨hQ, hQ01, hU, hUind, hQU⟩ := oneFactor_bernoulliMixture (π := π) (ρ := ρ) hF
    (fun i : Fin m ↦ hε i) (hεind.precomp Fin.val_injective)
    (hFε.comp measurable_id (.of_eval fun i : Fin m ↦ measurable_pi_apply (i : ℕ)))
  have hp := measurable_oneFactorPD π ρ
  rw [funext (oneFactorLossFraction_eq_defaultFraction hρ F ε m),
    variance_defaultFraction_eq_add hm hQ hQ01 hU hUind hQU, ← hF.integral_comp (by fun_prop)]
  rfl

/-- **The granularity limit.** As the number of obligors grows, the variance of the loss
fraction converges to the systematic variance `Var[p(F)]`: idiosyncratic risk cancels in the
pool at the rate `E[p (1 - p)] / m`, leaving exactly the factor risk. -/
theorem tendsto_variance_oneFactorLossFraction {π ρ : ℝ} {F : Ω → ℝ} {ε : ℕ → Ω → ℝ}
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ : ρ < 1) :
    Tendsto (fun m ↦ Var[oneFactorLossFraction π ρ F ε m; P]) Filter.atTop
      (𝓝 (Var[fun ω ↦ oneFactorPD π ρ (F ω); P])) := by
  have h := tendsto_const_nhds (x := Var[fun ω ↦ oneFactorPD π ρ (F ω); P]) |>.add
    (tendsto_const_div_atTop_nhds_zero_nat
      (∫ x, oneFactorPD π ρ x * (1 - oneFactorPD π ρ x) ∂gaussianReal 0 1))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (variance_oneFactorLossFraction_eq_add hF hε hεind hFε hρ hm).symm

end MathFinLib
