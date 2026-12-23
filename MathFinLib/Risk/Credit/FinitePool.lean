/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.IndepFunRestrict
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

Both statements rest on the Bernoulli-mixture representation of the model
(`oneFactor_bernoulliMixture`). The variance decomposition also uses the moment formula for
joint default probabilities (`measureReal_iInter_default_eq_integral_pow`); the general-mixture
arguments behind the two statements are proved inside their proofs, as in-proof facts. The
counting core is the generalization, to a random mixing probability, of the library's binomial
count law `map_bernoulliCount_eq_binomial` (`Probability/Laws/BernoulliCount.lean`): at a
constant mixing probability — here the `ρ = 0` collapse, where `p` is constant — the mixture
is exactly that law.

## Main results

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
* [O. Vasicek, *Probability of loss on loan portfolio*][Vasicek1987]: the 1987 KMV note the
  finite-pool mixture goes back to; its limiting distribution is the 2002 paper's closed form.
  The note was not consulted; the attribution follows the reference list of the preprint below.
* [M. J. van der Burgt, *Statistical moments, risk weighting and percentiles of a loss
  distribution of a finite homogeneous credit portfolio; extending the Vasicek
  distribution*][VanDerBurgt2026], §2–3: the model in the parametrization used here (his
  eq. (1) and (3), which is `oneFactorPD`), the binomial-with-conditional-probability law
  integrated over the factor (his eq. (4) prints the cumulative binomial in the number of
  defaults under the `lim`, with the large-pool Vasicek limit as its closed form; the theorem
  here is that expression's atom, the point mass at exactly `k`), and the second moment of the
  finite portfolio with its decomposition (his eq. (9)).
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

/-! ### The finite-pool law -/

/-- **The finite-pool law** (Vasicek's finite-portfolio correction of his loss-distribution law;
the binomial-with-conditional-probability mixture over the factor — van der Burgt 2026, eq. (4),
whose printed expression is the cumulative binomial, of which this theorem is the atom): given
the factor, defaults are
binomial with conditional probability `p(F)`, so the loss fraction of `m` obligors takes the
value `k / m` with probability
`m.choose k * ∫ p(x) ^ k * (1 - p(x)) ^ (m - k) dN(0,1)(x)`. -/
theorem oneFactor_measureReal_lossFraction_eq_choose_integral_pow {π ρ : ℝ} {F : Ω → ℝ}
    {ε : ℕ → Ω → ℝ} {m k : ℕ}
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ : ρ < 1) (hm : 0 < m) :
    P.real {ω | oneFactorLossFraction π ρ F ε m ω = k / m} =
      (m.choose k) * ∫ x, oneFactorPD π ρ x ^ k * (1 - oneFactorPD π ρ x) ^ (m - k)
        ∂gaussianReal 0 1 := by
  classical
  have count_choose : ∀ {ι : Type} [Fintype ι] {Q : Ω → ℝ} {U : ι → Ω → ℝ}
      (hQ : AEMeasurable Q P) (hQ01 : ∀ᵐ ω ∂P, Q ω ∈ Icc 0 1)
      (hU : ∀ i, HasLaw (U i) (volume.restrict (Ioo 0 1)) P) (hUind : iIndepFun U P)
      (hQU : Q ⟂ᵢ[P] fun ω i ↦ U i ω) (k : ℕ),
      P.real {ω | (Finset.univ.filter fun i ↦ U i ω ≤ Q ω).card = k} =
        (Fintype.card ι).choose k * ∫ ω, Q ω ^ k * (1 - Q ω) ^ (Fintype.card ι - k) ∂P := by
    intro ι _ Q U hQ hQ01 hU hUind hQU k
    classical
    have uniformIoo_compl_Iic : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
        volume.restrict (Ioo (0 : ℝ) 1) ((Iic c)ᶜ) = ENNReal.ofReal (1 - c) := by
      intro c h0 h1
      rw [Measure.restrict_apply (measurableSet_Iic (a := c)).compl]
      rcases h1.lt_or_eq with h1 | rfl
      · rw [show (Iic c)ᶜ ∩ Ioo 0 1 = Ioo c 1 by
          ext x
          constructor
          · intro h
            have hx : c < x :=
              not_le.1 fun hc ↦ (mem_compl_iff (Iic c) x).1 h.1 (mem_Iic.2 hc)
            exact mem_Ioo.2 ⟨hx, h.2.2⟩
          · intro h
            refine ⟨mem_compl_iff (Iic c) x |>.2 fun hc ↦ not_le.2 h.1 (mem_Iic.1 hc), ?_⟩
            exact mem_Ioo.2 ⟨h0.trans_lt h.1, h.2⟩]
        simp
      · rw [show (Iic (1 : ℝ))ᶜ ∩ Ioo 0 1 = ∅ from by
          ext x
          refine ⟨fun h ↦ (lt_irrefl 1 ((not_le.1
            (fun hc ↦ (mem_compl_iff (Iic (1 : ℝ)) x).1 h.1 (mem_Iic.2 hc))).trans h.2.2)).elim,
            fun hc ↦ hc.elim⟩]
        simp
    have hUv : AEMeasurable (fun ω i ↦ U i ω) P := .of_eval fun i ↦ (hU i).aemeasurable
    have hlawU : P.map (fun ω i ↦ U i ω) = Measure.pi fun _ ↦ volume.restrict (Ioo (0 : ℝ) 1) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hU i).aemeasurable).1 hUind]
      exact congrArg Measure.pi (funext fun i ↦ (hU i).map_eq)
    have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hQ hUv).1 hQU
    let S : Finset ι → Set (ℝ × (ι → ℝ)) := fun s ↦
      (⋂ i ∈ s, {p : ℝ × (ι → ℝ) | p.2 i ≤ p.1}) ∩
        (⋂ j ∈ Finset.univ \ s, {p : ℝ × (ι → ℝ) | p.1 < p.2 j})
    have hS : ∀ s : Finset ι, MeasurableSet (S s) := fun s ↦ by
      refine MeasurableSet.inter ?_ ?_
      · exact .biInter s.countable_toSet fun i _ ↦
          measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst
      · exact .biInter (Finset.univ \ s).countable_toSet fun j _ ↦
          measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    have hsec : ∀ q ∈ Icc (0 : ℝ) 1, ∀ s : Finset ι,
        (Measure.pi fun _ : ι ↦ volume.restrict (Ioo (0 : ℝ) 1)) (Prod.mk q ⁻¹' S s) =
          ENNReal.ofReal (q ^ s.card * (1 - q) ^ (Fintype.card ι - s.card)) := by
      intro q hq s
      have hbox : Prod.mk q ⁻¹' S s = univ.pi fun i ↦ if i ∈ s then Iic q else (Iic q)ᶜ := by
        ext v
        simp only [S, mem_preimage, mem_inter_iff, Set.mem_iInter₂, mem_ofPred_eq, mem_univ_pi]
        constructor
        · rintro ⟨h1, h2⟩ i
          by_cases hi : i ∈ s
          · rw [ite_eq_left hi]
            exact mem_Iic.2 (h1 i hi)
          · rw [ite_eq_right hi]
            refine (mem_compl_iff (Iic q) (v i)).2 fun hc ↦
              not_le.2 (h2 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)) (mem_Iic.2 hc)
        · intro h
          refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
          · have hi' := h i
            rw [ite_eq_left hi] at hi'
            exact mem_Iic.1 hi'
          · have hj' := h j
            rw [ite_eq_right (Finset.mem_sdiff.1 hj).2] at hj'
            exact not_le.1 fun hc ↦ (mem_compl_iff (Iic q) (v j)).mp hj' (mem_Iic.2 hc)
      have h1 : ∏ x ∈ Finset.univ \ s,
          (volume.restrict (Ioo (0 : ℝ) 1)) (if x ∈ s then Iic q else (Iic q)ᶜ) =
            ∏ _x ∈ Finset.univ \ s, (volume.restrict (Ioo (0 : ℝ) 1)) ((Iic q)ᶜ) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [ite_eq_right (Finset.mem_sdiff.1 hj).2]
      have h2 : ∏ x ∈ s,
          (volume.restrict (Ioo (0 : ℝ) 1)) (if x ∈ s then Iic q else (Iic q)ᶜ) =
            ∏ _x ∈ s, (volume.restrict (Ioo (0 : ℝ) 1)) (Iic q) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [ite_eq_left hi]
      rw [hbox, Measure.pi_pi, ← Finset.prod_sdiff s.subset_univ, h1, h2,
        uniformIoo_compl_Iic hq.1 hq.2, uniformIoo_Iic hq.1 hq.2, Finset.prod_const,
        Finset.prod_const, ← ENNReal.ofReal_pow (sub_nonneg.2 hq.2), ← ENNReal.ofReal_pow hq.1,
        Finset.card_sdiff_of_subset s.subset_univ,
        ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 hq.2) _),
        mul_comm ((1 - q) ^ _) (q ^ s.card), Finset.card_univ]
    have hint : ∀ s : Finset ι,
        Integrable (fun ω ↦ Q ω ^ s.card * (1 - Q ω) ^ (Fintype.card ι - s.card)) P := by
      intro s
      refine .of_bound
        ((hQ.pow_const s.card).mul
          ((hQ.const_sub 1).pow_const (Fintype.card ι - s.card))).aestronglyMeasurable 1 ?_
      filter_upwards [hQ01] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hω.1 _)
        (pow_nonneg (sub_nonneg.2 hω.2) _))]
      exact (mul_le_mul (pow_le_one₀ hω.1 hω.2)
        (pow_le_one₀ (sub_nonneg.2 hω.2) ((sub_le_self_iff _).2 hω.1))
        (pow_nonneg (sub_nonneg.2 hω.2) _) zero_le_one).trans (by norm_num)
    set t : Finset (Finset ι) := Finset.univ.filter fun s ↦ s.card = k with ht
    have hA : {ω | (Finset.univ.filter fun i ↦ U i ω ≤ Q ω).card = k} =
        (fun ω ↦ (Q ω, fun i ↦ U i ω)) ⁻¹' (⋃ s ∈ t, S s) := by
      have hcard : ∀ ω : Ω, ∀ s : Finset ι,
          (∀ i ∈ s, U i ω ≤ Q ω) ∧ (∀ j ∈ Finset.univ \ s, Q ω < U j ω) →
            Finset.univ.filter (fun i ↦ U i ω ≤ Q ω) = s := by
        intro ω s h
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s
        · constructor
          · exact fun _ ↦ hi
          · exact fun hi' ↦ h.1 i hi'
        · constructor
          · exact fun hc ↦ absurd hc
              (not_le.2 (h.2 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)))
          · exact fun hc ↦ absurd hc hi
      ext ω
      simp only [S, mem_preimage, mem_iUnion₂, mem_inter_iff, Set.mem_iInter₂]
      constructor
      · intro h
        exact ⟨Finset.univ.filter (fun i ↦ U i ω ≤ Q ω), by simpa [ht] using h,
          fun i hi ↦ (Finset.mem_filter.1 hi).2,
          fun j hj ↦ not_le.1 fun hc ↦ (Finset.mem_sdiff.1 hj).2
            (Finset.mem_filter.2 ⟨Finset.mem_univ j, hc⟩)⟩
      · rintro ⟨s, hs, h1, h2⟩
        have hfil := hcard ω s ⟨h1, h2⟩
        have hcardk : (Finset.univ.filter (fun i ↦ U i ω ≤ Q ω)).card = k := by
          rw [hfil]
          have hs' : s ∈ Finset.univ.filter (fun u : Finset ι ↦ u.card = k) := by rwa [ht] at hs
          exact (Finset.mem_filter.1 hs').2
        exact hcardk
    have hdisj : (t : Set (Finset ι)).PairwiseDisjoint S := by
      intro a ha b hb hab
      have hex : ∃ i, (i ∈ a ∧ i ∉ b) ∨ (i ∈ b ∧ i ∉ a) := by
        by_contra hc
        push Not at hc
        exact hab (Finset.ext fun i ↦ ⟨fun hi ↦ (hc i).1 hi, fun hi ↦ (hc i).2 hi⟩)
      obtain ⟨i, hi⟩ := hex
      change Disjoint (S a) (S b)
      refine Set.disjoint_left.2 fun p hp ↦ ?_
      simp only [S, Set.mem_iInter₂, mem_ofPred_eq, mem_inter_iff] at hp ⊢
      obtain ⟨ha1, ha2⟩ := hp
      rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
      · intro hc
        obtain ⟨-, hc2⟩ := hc
        exact absurd (ha1 i hi1) (not_le.2 (hc2 i
          (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi2⟩)))
      · intro hc
        obtain ⟨hc1, -⟩ := hc
        exact absurd (hc1 i hi1) (not_le.2 (ha2 i
          (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi2⟩)))
    have hterm : ∀ s ∈ t,
        ((Measure.map Q P).prod (Measure.pi fun _ ↦ volume.restrict (Ioo (0 : ℝ) 1)) (S s)).toReal =
          ∫ ω, Q ω ^ s.card * (1 - Q ω) ^ (Fintype.card ι - s.card) ∂P := by
      intro s _
      rw [Measure.prod_apply (hS s),
        lintegral_map' (measurable_measure_prodMk_left (hS s)).aemeasurable hQ,
        lintegral_congr_ae (hQ01.mono fun ω hω ↦ hsec (Q ω) hω s),
        ← ofReal_integral_eq_lintegral_ofReal (hint s) (hQ01.mono fun ω hω ↦ mul_nonneg
          (pow_nonneg hω.1 _) (pow_nonneg (sub_nonneg.2 hω.2) _)),
        ENNReal.toReal_ofReal (integral_nonneg_of_ae (hQ01.mono fun ω hω ↦ mul_nonneg
          (pow_nonneg hω.1 _) (pow_nonneg (sub_nonneg.2 hω.2) _)))]
    have hmeas : MeasurableSet (⋃ s ∈ t, S s) :=
      MeasurableSet.biUnion t.countable_toSet fun s _ ↦ hS s
    have hnetop : ∀ s ∈ t,
        (Measure.map Q P).prod (Measure.pi fun _ ↦ volume.restrict (Ioo (0 : ℝ) 1)) (S s) ≠ ⊤ :=
      fun s _ ↦ ne_of_lt (measure_lt_top _ (S s))
    rw [measureReal_def, hA, ← Measure.map_apply_of_aemeasurable (hQ.prodMk hUv) hmeas, hjoint,
      hlawU, measure_biUnion_finset hdisj (fun s _ ↦ hS s), ENNReal.toReal_sum hnetop,
      Finset.sum_congr rfl hterm]
    have hcardt : t.card = (Fintype.card ι).choose k := by
      rw [ht, show (Finset.univ.filter fun s : Finset ι ↦ s.card = k) = Finset.univ.powersetCard k
        from by ext s; simp [Finset.mem_powersetCard], Finset.card_powersetCard,
        Finset.card_univ]
    rw [Finset.sum_congr rfl fun s hs ↦ by
        have hs' : s ∈ Finset.univ.filter (fun u : Finset ι ↦ u.card = k) := by rwa [ht] at hs
        obtain ⟨-, hsc⟩ := Finset.mem_filter.1 hs'
        rw [hsc], Finset.sum_const, nsmul_eq_mul _ _, hcardt]
  obtain ⟨hQ, hQ01, hU, hUind, hQU⟩ := oneFactor_bernoulliMixture (ι := Fin m) (π := π) (ρ := ρ)
    hF (fun i ↦ hε (i : ℕ))
      (hεind.precomp (g := fun i : Fin m ↦ (i : ℕ)) Fin.val_injective)
    (indepFun_finRestrict hF.aemeasurable (fun i ↦ (hε (i : ℕ)).aemeasurable) hFε m)
  have hsum : ∀ ω : Ω, ∑ i ∈ Finset.range m,
      (Iic (PhiInv π)).indicator (1 : ℝ → ℝ) (√ρ * F ω + √(1 - ρ) * ε i ω) =
      ∑ i ∈ Finset.range m, (Iic (oneFactorPD π ρ (F ω))).indicator (1 : ℝ → ℝ)
        (Phi (ε i ω)) := by
    intro ω
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hc : √ρ * F ω + √(1 - ρ) * ε i ω ≤ PhiInv π
    · simp only [indicator_apply, mem_Iic, ite_eq_left hc,
        ite_eq_left ((oneFactor_default_iff hρ _ _).1 hc), Pi.one_apply]
    · simp only [indicator_apply, mem_Iic, ite_eq_right hc,
        ite_eq_right (fun hc2 ↦ hc ((oneFactor_default_iff hρ _ _).2 hc2)),
        Pi.one_apply]
  have hset : {ω | oneFactorLossFraction π ρ F ε m ω = k / m} =
      {ω | (Finset.univ.filter (fun i : Fin m ↦ Phi (ε (i : ℕ) ω)
        ≤ oneFactorPD π ρ (F ω))).card = k} := by
    ext ω
    simp only [mem_ofPred_eq, oneFactorLossFraction]
    have rsum : ∀ q : ℝ, ∀ v : Fin m → ℝ,
        (∑ i ∈ Finset.univ, (Iic q).indicator 1 (v i))
          = ((Finset.univ.filter fun i ↦ v i ≤ q).card : ℝ) := by
      intro q v
      simp only [indicator_apply, mem_Iic, Pi.one_apply]
      rw [Finset.sum_boole]
    rw [div_eq_inv_mul, hsum ω,
      Finset.sum_range (f := fun i : ℕ ↦ (Iic (oneFactorPD π ρ (F ω))).indicator 1
        (Phi (ε i ω))), rsum (oneFactorPD π ρ (F ω)) (fun i : Fin m ↦ Phi (ε (i : ℕ) ω))]
    exact ⟨fun hh ↦ Nat.cast_inj.1 (mul_left_cancel₀ (inv_ne_zero
      (by exact_mod_cast hm.ne')) hh), fun hh ↦ by rw [hh]⟩
  have hg : Measurable fun x ↦ oneFactorPD π ρ x ^ k *
      (1 - oneFactorPD π ρ x) ^ (m - k) :=
    ((measurable_oneFactorPD π ρ).pow_const k).mul
      ((measurable_const.sub (measurable_oneFactorPD π ρ)).pow_const (m - k))
  rw [hset,
    @count_choose (Fin m) _ (fun (ω : Ω) ↦ oneFactorPD π ρ (F ω))
      (fun (i : Fin m) (ω : Ω) ↦ Phi (ε (i : ℕ) ω)) hQ hQ01 hU hUind hQU k,
    Fintype.card_fin,
    ← integral_map hF.aemeasurable hg.aestronglyMeasurable, hF.map_eq]

/-! ### The variance decomposition -/

/-- **The variance decomposition of the loss fraction.** The variance of the loss fraction of
`m` obligors is the systematic variance `Var[p(F)]` of the conditional default probability plus
a granularity term `E[p (1 - p)] / m` that vanishes as the portfolio grows. -/
theorem variance_oneFactorLossFraction_eq_add {π ρ : ℝ} {F : Ω → ℝ} {ε : ℕ → Ω → ℝ} {m : ℕ}
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ : ρ < 1) (hm : 0 < m) :
    Var[oneFactorLossFraction π ρ F ε m; P] =
      Var[fun ω ↦ oneFactorPD π ρ (F ω); P] +
        (∫ x, oneFactorPD π ρ x * (1 - oneFactorPD π ρ x) ∂gaussianReal 0 1) / (m : ℝ) := by
  classical
  have varDecomp : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {Q : Ω → ℝ} {U : ι → Ω → ℝ}
      (hQ : AEMeasurable Q P) (hQ01 : ∀ᵐ ω ∂P, Q ω ∈ Icc 0 1)
      (hU : ∀ i, HasLaw (U i) (volume.restrict (Ioo 0 1)) P) (hUind : iIndepFun U P)
      (hQU : Q ⟂ᵢ[P] fun ω i ↦ U i ω),
      Var[(fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i ∈ Finset.univ,
          (Iic (Q ω)).indicator 1 (U i ω)); P] =
        Var[Q; P] + (P[Q] - P[Q ^ 2]) / (Fintype.card ι : ℝ) := by
    intro ι _ _ Q U hQ hQ01 hU hUind hQU
    classical
    have msum : ∀ (s : Finset ι) (f : ι → Ω → ℝ), (∀ i ∈ s, Measurable (f i)) →
        Measurable (∑ i ∈ s, f i) := by
      intro s f h
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact measurable_const
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))
    have isum : ∀ (s : Finset ι) (f : ι → Ω → ℝ), (∀ i ∈ s, Integrable (f i) P) →
        Integrable (∑ i ∈ s, f i) P := by
      intro s f h
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))
    have esum : ∀ (s : Finset ι) (f : ι → Ω → ℝ), (∀ i ∈ s, Integrable (f i) P) →
        P[∑ i ∈ s, f i] = ∑ i ∈ s, P[f i] := by
      intro s f h
      classical
      revert h
      induction s using Finset.induction_on with
      | empty => intro h; simp
      | insert a s ha ih =>
        intro h
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [Pi.add_apply]
        rw [integral_add (h a (by simp)) (isum s f fun i hi ↦ h i (by simp [hi])),
          ih fun i hi ↦ h i (by simp [hi])]
    obtain ⟨Q', hQ'm, hQ'ae⟩ := id hQ
    choose g hgmeas hgae using fun i : ι ↦ (hU i).aemeasurable
    have haeU : ∀ᵐ ω ∂P, ∀ i, U i ω = g i ω := (ae_all_iff).2 fun i ↦ hgae i
    have haeUeq : (fun (ω : Ω) (i : ι) ↦ U i ω) =ᵐ[P] fun (ω : Ω) (i : ι) ↦ g i ω := by
      filter_upwards [haeU] with ω h
      exact funext fun i ↦ h i
    have hQ01' : ∀ᵐ ω ∂P, Q' ω ∈ Icc 0 1 := by
      filter_upwards [hQ01, hQ'ae] with ω h1 h2
      rwa [← h2]
    have hgU : ∀ i, HasLaw (g i) (volume.restrict (Ioo 0 1)) P := fun i ↦
      ⟨(hgmeas i).aemeasurable, by
        rw [Measure.map_congr (hgae i).symm]
        exact (hU i).map_eq⟩
    have hgUind : iIndepFun g P := (iIndepFun_congr fun i ↦ hgae i).1 hUind
    have hmix' : AEMeasurable Q' P ∧ (∀ᵐ ω ∂P, Q' ω ∈ Icc 0 1) ∧
        (∀ i, HasLaw (g i) (volume.restrict (Ioo 0 1)) P) ∧ iIndepFun g P ∧
        (Q' ⟂ᵢ[P] fun ω i ↦ g i ω) :=
      ⟨hQ'm.aemeasurable, hQ01', hgU, hgUind, by
        have hUv : AEMeasurable (fun ω i ↦ U i ω) P := .of_eval fun i ↦ (hU i).aemeasurable
        have hUv' : AEMeasurable (fun ω i ↦ g i ω) P := .of_eval fun i ↦ (hgmeas i).aemeasurable
        have h1 : (fun ω ↦ (Q' ω, fun i ↦ g i ω)) =ᵐ[P] fun ω ↦ (Q ω, fun i ↦ U i ω) := by
          filter_upwards [hQ'ae, haeU] with ω h1 h2
          simp [h1, fun i ↦ h2 i]
        rw [indepFun_iff_map_prod_eq_prod_map_map hQ'm.aemeasurable hUv',
          Measure.map_congr h1, (indepFun_iff_map_prod_eq_prod_map_map hQ hUv).1 hQU,
          Measure.map_congr hQ'ae.symm,
          Measure.map_congr haeUeq.symm]⟩
    set n : ℕ := Fintype.card ι with hn
    have hnR : (n : ℝ) ≠ 0 := by
      rw [hn]
      exact Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    set D : ι → Ω → ℝ := fun i ω ↦ ({y | g i y ≤ Q' y}).indicator (1 : Ω → ℝ) ω with hD
    have hDm (i : ι) : Measurable (D i) := measurable_const.indicator
      (measurableSet_le (hgmeas i) hQ'm)
    have hDint (i : ι) : Integrable (D i) P :=
      .of_bound (hDm i).aestronglyMeasurable 1 <|
        Filter.Eventually.of_forall fun ω ↦ by
          simp only [hD, indicator_apply, Pi.one_apply, Real.norm_eq_abs]
          split_ifs <;> simp
    have hDijint {i j : ι} : Integrable (fun ω : Ω ↦ D i ω * D j ω) P :=
      .of_bound ((hDm i).aestronglyMeasurable.mul (hDm j).aestronglyMeasurable) 1 <|
        Filter.Eventually.of_forall fun ω ↦ by
          simp only [hD, indicator_apply, Pi.one_apply, Real.norm_eq_abs]
          split_ifs <;> simp
    have hQU' : Q' ⟂ᵢ[P] fun ω i ↦ g i ω := hmix'.2.2.2.2
    have hseti (i : ι) : {y | g i y ≤ Q' y}
        = ⋂ x ∈ ({i} : Finset ι), {ω | g x ω ≤ Q' ω} :=
      (Finset.set_biInter_singleton i fun x ↦ {ω | g x ω ≤ Q' ω}).symm
    have hED (i : ι) : P[D i] = P[Q'] := by
      rw [hD, integral_indicator_one (measurableSet_le (hgmeas i) hQ'm), hseti,
        measureReal_iInter_default_eq_integral_pow hQ'm.aemeasurable hQ01' hgU hgUind hQU' {i}]
      simp
    have hsetij {i j : ι} : {y | g i y ≤ Q' y} ∩ {y | g j y ≤ Q' y}
        = ⋂ x ∈ ({i, j} : Finset ι), {ω | g x ω ≤ Q' ω} := by
      ext y
      simp
    have hEDij {i j : ι} (hij : i ≠ j) : P[D i * D j] = P[Q' ^ 2] := by
      have hfun : ∀ ω : Ω, (D i * D j) ω =
          ({y | g i y ≤ Q' y} ∩ {y | g j y ≤ Q' y}).indicator (1 : Ω → ℝ) ω := by
        intro ω
        by_cases h1 : g i ω ≤ Q' ω <;> by_cases h2 : g j ω ≤ Q' ω <;>
          simp [h1, h2, hD, mem_inter_iff]
      rw [integral_congr_ae (Filter.Eventually.of_forall hfun),
        integral_indicator_one (MeasurableSet.inter
          (measurableSet_le (hgmeas i) hQ'm) (measurableSet_le (hgmeas j) hQ'm)), hsetij,
        measureReal_iInter_default_eq_integral_pow hQ'm.aemeasurable hQ01' hgU hgUind hQU' {i, j}]
      simp [Finset.card_pair hij]
    have hEsum : P[∑ i ∈ Finset.univ, D i] = (n : ℝ) * P[Q'] := by
      rw [esum Finset.univ (fun i ↦ D i) fun i _ ↦ hDint i,
        Finset.sum_congr rfl fun i _ ↦ hED i, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, hn]
    have hEsum2 : P[(∑ i ∈ Finset.univ, D i) ^ 2]
        = (n : ℝ) * P[Q'] + (n : ℝ) * ((n : ℝ) - 1) * P[Q' ^ 2] := by
      have hsq : (∑ i ∈ Finset.univ, D i) ^ 2
          = ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, D i * D j := by
        rw [sq, Finset.sum_mul_sum]
      have hdiag (i : ι) : P[D i * D i] = P[Q'] := by
        have hcong : D i * D i =
            fun ω ↦ ({y | g i y ≤ Q' y}).indicator (1 : Ω → ℝ) ω := by
          funext ω
          by_cases h : g i ω ≤ Q' ω <;> simp [h, hD]
        rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by rw [hcong]),
          integral_indicator_one (measurableSet_le (hgmeas i) hQ'm), hseti,
          measureReal_iInter_default_eq_integral_pow hQ'm.aemeasurable hQ01' hgU hgUind hQU' {i}]
        simp
      have hD2 (i : ι) : Integrable (∑ j ∈ Finset.univ, D i * D j) P :=
        isum Finset.univ (fun j ↦ D i * D j) fun j _ ↦ hDijint (i := i) (j := j)
      have hspl (i : ι) : P[∑ j ∈ Finset.univ, D i * D j]
          = P[D i * D i] + ∑ j ∈ Finset.univ.erase i, P[D i * D j] := by
        have hDi : Integrable (D i * D i) P := hDijint (i := i) (j := i)
        have hE : Integrable (∑ j ∈ Finset.univ.erase i, D i * D j) P :=
          isum (Finset.univ.erase i) (fun j ↦ D i * D j) fun j _ ↦ hDijint (i := i) (j := j)
        conv_lhs =>
          rw [show Finset.univ = insert i (Finset.univ.erase i) from by
            rw [Finset.insert_erase (Finset.mem_univ i)]]
        have hE' : ∀ j ∈ Finset.univ.erase i, Integrable (D i * D j) P :=
          fun j _ ↦ hDijint (i := i) (j := j)
        rw [Finset.sum_insert (by simp)]
        simp only [Pi.add_apply]
        rw [integral_add hDi hE, esum (Finset.univ.erase i) (fun j ↦ D i * D j) hE']
      rw [hsq, esum Finset.univ (fun i ↦ ∑ j ∈ Finset.univ, D i * D j) fun i _ ↦ hD2 i,
        Finset.sum_congr rfl fun i _ ↦ hspl i, Finset.sum_add_distrib]
      have hoff (i : ι) : ∑ j ∈ Finset.univ.erase i, P[D i * D j]
          = ((n : ℝ) - 1) * P[Q' ^ 2] := by
        rw [Finset.sum_congr rfl fun j hj ↦ hEDij (i := i) (j := j)
          (Ne.symm (Finset.mem_erase.1 hj).1), Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hn,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (ne_of_gt Fintype.card_pos)),
          Nat.cast_one]
      rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_congr rfl fun i _ ↦ hoff i]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hn]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
    set L : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ, D i ω with hL
    have hLf : (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i ∈ Finset.univ,
        (Iic (Q ω)).indicator 1 (U i ω)) =ᵐ[P] L := by
      filter_upwards [hQ'ae, haeU] with ω h1 h2
      rw [hL, hn, hD]
      simp only [h1, fun i ↦ h2 i, indicator_apply, mem_Iic, mem_ofPred_eq, Pi.one_apply]
    have hLeq : L =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ, D i ω :=
      Filter.Eventually.of_forall fun ω ↦ by rw [hL]
    have hDsum : Measurable (∑ i ∈ Finset.univ, D i) :=
      msum Finset.univ (fun i ↦ D i) fun i _ ↦ hDm i
    have hDfun : (∑ i ∈ Finset.univ, D i) = fun ω ↦ ∑ i ∈ Finset.univ, D i ω := by
      funext ω
      exact Finset.sum_apply ω Finset.univ D
    have hDsum' : Measurable fun ω ↦ ∑ i ∈ Finset.univ, D i ω := by
      rw [← hDfun]
      exact hDsum
    have hDcong : (fun ω ↦ ∑ i ∈ Finset.univ, D i ω) = ∑ i ∈ Finset.univ, D i := hDfun.symm
    have hLm : MemLp L 2 P := by
      rw [hL]
      have hnnp : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hb' : ∀ ω : Ω, |∑ i ∈ Finset.univ, D i ω| ≤ (n : ℝ) := fun ω ↦
        calc |∑ i ∈ Finset.univ, D i ω| ≤ ∑ i ∈ Finset.univ, |D i ω| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.univ, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              simp only [hD, indicator_apply, Pi.one_apply]
              split_ifs <;> simp
          _ = (n : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hn, mul_one]
      refine MemLp.of_bound (p := 2) (measurable_const.mul hDsum').aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      calc |(n : ℝ)⁻¹ * ∑ i ∈ Finset.univ, D i ω|
          = (n : ℝ)⁻¹ * |∑ i ∈ Finset.univ, D i ω| := by
            rw [abs_mul, abs_of_pos (inv_pos.2 hnnp)]
        _ ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (hb' ω) (inv_nonneg.2 hnnp.le)
        _ = 1 := inv_mul_cancel₀ hnnp.ne'
    have hLsqL : ∀ ω : Ω, (L ^ 2) ω
        = (n : ℝ)⁻¹ ^ 2 * (∑ i ∈ Finset.univ, D i ω) ^ 2 := by
      intro ω
      rw [hL]
      simp only [Pi.pow_apply]
      rw [mul_pow]
    have hLcong : (fun ω ↦ (∑ i ∈ Finset.univ, D i ω) ^ 2)
        = fun ω ↦ ((∑ i ∈ Finset.univ, D i) ^ 2) ω := by
      funext ω
      simp [Finset.sum_apply]
    have hQ2 : MemLp Q 2 P := .of_bound hQ.aestronglyMeasurable 1 <| by
      filter_upwards [hQ01] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
      exact hω.2
    rw [variance_congr hLf, variance_eq_sub hLm, variance_eq_sub hQ2]
    rw [integral_congr_ae (Filter.Eventually.of_forall hLsqL), integral_const_mul, hLcong, hEsum2,
      integral_congr_ae hLeq, integral_const_mul, hDcong, hEsum]
    have hA : P[Q] = P[Q'] := by rw [integral_congr_ae hQ'ae]
    have hB : P[Q ^ 2] = P[Q' ^ 2] := by
      have h2 : (fun ω ↦ (Q ^ 2) ω) =ᵐ[P] fun ω ↦ (Q' ^ 2) ω := by
        filter_upwards [hQ'ae] with ω hω
        change Q ω ^ 2 = Q' ω ^ 2
        rw [hω]
      rw [integral_congr_ae h2]
    rw [hA, hB]
    field_simp [hnR]
    ring
  have : Nonempty (Fin m) := ⟨Fin.mk 0 hm⟩
  obtain ⟨hQ, hQ01, hU, hUind, hQU⟩ := oneFactor_bernoulliMixture (ι := Fin m) (π := π) (ρ := ρ)
    hF (fun i ↦ hε (i : ℕ))
      (hεind.precomp (g := fun i : Fin m ↦ (i : ℕ)) Fin.val_injective)
    (indepFun_finRestrict hF.aemeasurable (fun i ↦ (hε (i : ℕ)).aemeasurable) hFε m)
  have hX : ∀ ω : Ω, oneFactorLossFraction π ρ F ε m ω =
      (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i ∈ (Finset.univ : Finset (Fin m)),
        (Iic (oneFactorPD π ρ (F ω))).indicator (1 : ℝ → ℝ) (Phi (ε (i : ℕ) ω)) := by
    have hsum' : ∀ ω : Ω, ∑ i ∈ Finset.range m,
        (Iic (PhiInv π)).indicator (1 : ℝ → ℝ) (√ρ * F ω + √(1 - ρ) * ε i ω) =
        ∑ i ∈ Finset.range m, (Iic (oneFactorPD π ρ (F ω))).indicator (1 : ℝ → ℝ)
          (Phi (ε i ω)) := by
      intro ω
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hc : √ρ * F ω + √(1 - ρ) * ε i ω ≤ PhiInv π
      · simp only [indicator_apply, mem_Iic, ite_eq_left hc,
          ite_eq_left ((oneFactor_default_iff hρ _ _).1 hc), Pi.one_apply]
      · simp only [indicator_apply, mem_Iic, ite_eq_right hc,
          ite_eq_right (fun hc2 ↦ hc ((oneFactor_default_iff hρ _ _).2 hc2)),
          Pi.one_apply]
    intro ω
    simp only [oneFactorLossFraction]
    rw [hsum' ω,
      Finset.sum_range (f := fun i : ℕ ↦ (Iic (oneFactorPD π ρ (F ω))).indicator
        (1 : ℝ → ℝ) (Phi (ε i ω))), Fintype.card_fin]
  rw [variance_congr (Filter.Eventually.of_forall hX), varDecomp hQ hQ01 hU hUind hQU,
    Fintype.card_fin]
  have hQint : Integrable (fun ω ↦ oneFactorPD π ρ (F ω)) P :=
    .of_bound hQ.aestronglyMeasurable 1 <| by
      filter_upwards [hQ01] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
      exact hω.2
  have hQ2int : Integrable ((fun ω ↦ oneFactorPD π ρ (F ω)) ^ 2) P := by
    have hQ2int' : Integrable
        (fun ω ↦ oneFactorPD π ρ (F ω) * oneFactorPD π ρ (F ω)) P :=
      .of_bound (hQ.aestronglyMeasurable.mul hQ.aestronglyMeasurable) 1 <| by
        filter_upwards [hQ01] with ω hω
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hω.1]
        exact le_trans (mul_le_mul hω.2 hω.2 hω.1 zero_le_one) (by norm_num)
    rw [sq]
    exact hQ2int'
  have hpt : (fun ω ↦ oneFactorPD π ρ (F ω)
        - ((fun v : Ω ↦ oneFactorPD π ρ (F v)) ^ 2) ω)
      =ᵐ[P] fun ω ↦ oneFactorPD π ρ (F ω) * (1 - oneFactorPD π ρ (F ω)) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    change oneFactorPD π ρ (F ω) - oneFactorPD π ρ (F ω) ^ 2 =
      oneFactorPD π ρ (F ω) * (1 - oneFactorPD π ρ (F ω))
    rw [mul_sub, mul_one, sq]
  rw [← integral_sub hQint hQ2int, integral_congr_ae hpt]
  have hg : Measurable fun x ↦ oneFactorPD π ρ x * (1 - oneFactorPD π ρ x) :=
    (measurable_oneFactorPD π ρ).mul (measurable_const.sub (measurable_oneFactorPD π ρ))
  rw [← integral_map hF.aemeasurable hg.aestronglyMeasurable, hF.map_eq]

/-- **The granularity limit.** As the number of obligors grows, the variance of the loss
fraction converges to the systematic variance `Var[p(F)]`: idiosyncratic risk cancels in the
pool at the rate `E[p (1 - p)] / m`, leaving exactly the factor risk. -/
theorem tendsto_variance_oneFactorLossFraction {π ρ : ℝ} {F : Ω → ℝ} {ε : ℕ → Ω → ℝ}
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ : ρ < 1) :
    Tendsto (fun m ↦ Var[oneFactorLossFraction π ρ F ε m; P]) Filter.atTop
      (𝓝 (Var[fun ω ↦ oneFactorPD π ρ (F ω); P])) := by
  set C : ℝ := ∫ x, oneFactorPD π ρ x * (1 - oneFactorPD π ρ x) ∂gaussianReal 0 1 with hC
  have hcongr : (fun m ↦ Var[oneFactorLossFraction π ρ F ε m; P])
      =ᶠ[Filter.atTop] fun m ↦ Var[fun ω ↦ oneFactorPD π ρ (F ω); P] + (m : ℝ)⁻¹ * C := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [variance_oneFactorLossFraction_eq_add hF hε hεind hFε hρ
      (lt_of_lt_of_le zero_lt_one hm), div_eq_mul_inv, mul_comm, ← hC]
  have hmul : Tendsto (fun m : ℕ ↦ (↑m)⁻¹ * C) Filter.atTop (𝓝 0) := by
    simpa [mul_comm, zero_mul] using
      Tendsto.mul_const C tendsto_inv_atTop_nhds_zero_nat
  exact Tendsto.congr' hcongr.symm (by
    simpa [add_zero] using
      Tendsto.add tendsto_const_nhds hmul)

end MathFinLib
