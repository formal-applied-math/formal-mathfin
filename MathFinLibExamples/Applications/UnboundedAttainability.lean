/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Trading on an unbounded signal

A trader learns a real signal `n`, standard Gaussian under the reference law, at date 1. Between
dates 1 and 2 the discounted price then moves by `+1` or `-1`, with reference probability `2/3`
of going up, independently of the signal. Nothing moves before date 1. The state space is
`ℝ × Bool`, so the finite-state attainability theorem does not apply.

A measurable claim is attainable from capital `c` exactly when the average of its up and down
payoffs is `c` for almost every signal. The sufficiency direction uses the general-state
attainability criterion: every equivalent martingale measure integrating the claim is shown to
price it at `c`. Holding `n` units over the second period replicates the payoff `± n` from zero
capital, and no bounded predictable strategy does. A digital on the sign of the signal is not
attainable, and its martingale prices form the open interval `(0, 1)`.

Every probability law equivalent to the Gaussian may serve as the signal's law under an
equivalent martingale measure, with the two moves equally likely. The market is illustrative,
with cash, one risky asset and frictionless trading.

## Main results

* `noArbitrage`: the market has no arbitrage.
* `replicates_iff_average_eq`: the attainability test for measurable claims.
* `signalPosition_replicates_and_needs_unbounded_holdings`: an unbounded hedge is necessary.
* `signDigital_priceRange`: an unattainable claim and its exact open price range.

## References

* [M. R. Tehranchi, *Characterizing attainable claims: a new proof*][Tehranchi2010], Theorem 1.1.

## Tags

attainable claims, incomplete market, unbounded strategies, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.UnboundedAttainability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The law of the move, up with weight `p`. -/
noncomputable def coin (p : ℝ≥0∞) : Measure Bool :=
  p • Measure.dirac true + (1 - p) • Measure.dirac false

/-- The reference law: a standard Gaussian signal and an independent move, up with
probability `2/3`. -/
noncomputable def reference : Measure (ℝ × Bool) := (gaussianReal 0 1).prod (coin (2 / 3))

/-- The size and direction of the second-period move. -/
def move (b : Bool) : ℝ := bif b then 1 else -1

/-- The discounted price, measured from its initial value. -/
def price (t : ℕ) (ω : ℝ × Bool) : ℝ := if t < 2 then 0 else move ω.2

/-- No information at date 0, the signal at date 1, everything from date 2. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace (ℝ × Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl
  le'
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl

private theorem isProbabilityMeasure_coin {p : ℝ≥0∞} (hp : p ≤ 1) :
    IsProbabilityMeasure (coin p) :=
  ⟨by simp [coin, add_tsub_cancel_of_le hp]⟩

instance : IsProbabilityMeasure (coin (2 / 3)) :=
  isProbabilityMeasure_coin (ENNReal.div_le_of_le_mul (by norm_num))

instance : IsProbabilityMeasure (coin (1 / 2)) :=
  isProbabilityMeasure_coin (ENNReal.div_le_of_le_mul (by norm_num))

instance : IsProbabilityMeasure reference := by
  unfold reference
  infer_instance

private theorem coin_singleton (p : ℝ≥0∞) (b : Bool) :
    coin p {b} = bif b then p else 1 - p := by
  cases b <;> simp [coin]

private theorem coin_absolutelyContinuous {p q : ℝ≥0∞} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    coin p ≪ coin q := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have h : s = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun b hb ↦ ?_
    have h0 := measure_mono_null (Set.singleton_subset_iff.2 hb) hs
    rw [coin_singleton] at h0
    cases b
    exacts [hq1 h0, hq h0]
  simp [h]

private theorem half_ne : (1 / 2 : ℝ≥0∞) ≠ 0 ∧ 1 - (1 / 2 : ℝ≥0∞) ≠ 0 := by
  refine ⟨by simp, ?_⟩
  rw [one_div, ENNReal.one_sub_inv_two]
  simp

private theorem twoThirds_ne : (2 / 3 : ℝ≥0∞) ≠ 0 ∧ 1 - (2 / 3 : ℝ≥0∞) ≠ 0 := by
  refine ⟨by simp [ENNReal.div_eq_zero_iff], (tsub_pos_of_lt ?_).ne'⟩
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

private theorem measurable_move : Measurable move := measurable_of_finite _

private theorem price_adapted : StronglyAdapted information price := by
  intro t
  by_cases ht : t < 2
  · have h : price t = fun _ ↦ 0 := by
      funext ω
      simp [price, ht]
    rw [h]
    exact stronglyMeasurable_const
  · obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by lia⟩
    have h : price (n + 2) = fun ω ↦ move ω.2 := by
      funext ω
      simp [price]
    rw [h]
    exact (measurable_move.comp measurable_snd).stronglyMeasurable

private theorem integrable_price (Q : Measure (ℝ × Bool)) [IsFiniteMeasure Q] (t : ℕ) :
    Integrable (price t) Q := by
  refine Integrable.of_bound
    ((price_adapted t).mono (information.le t)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  cases h : ω.2 <;> by_cases ht : t < 2 <;> simp [price, move, ht, h]

/-- Every signal law equivalent to the Gaussian one, combined with a fair move, is an
equivalent martingale measure. -/
theorem isEMM_prod_fair (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν ≪ gaussianReal 0 1) (hν' : gaussianReal 0 1 ≪ ν) :
    IsEMM information reference price 2 (ν.prod (coin (1 / 2))) := by
  have hQ : IsEquivProbMeasure reference (ν.prod (coin (1 / 2))) :=
    ⟨inferInstance, hν.prod (coin_absolutelyContinuous twoThirds_ne.1 twoThirds_ne.2),
      hν'.prod (coin_absolutelyContinuous half_ne.1 half_ne.2)⟩
  refine IsEMM.of_condExp_succ hQ (fun t _ ↦ price_adapted t)
    (fun t _ ↦ integrable_price _ t) fun t ht ↦ ?_
  have ht' : t = 0 ∨ t = 1 := by lia
  rcases ht' with rfl | rfl
  · have h0 : price 0 = 0 := rfl
    have h1 : price (0 + 1) = 0 := rfl
    rw [h0, h1, condExp_zero]
  · refine ae_eq_condExp_of_forall_setIntegral_eq (information.le 1) (integrable_price _ _)
      (fun _ _ _ ↦ (integrable_price _ _).integrableOn) (fun A hA _ ↦ ?_)
      (price_adapted 1).aestronglyMeasurable
    obtain ⟨B, -, rfl⟩ := (show
      @MeasurableSet _ (MeasurableSpace.comap Prod.fst inferInstance) A from hA)
    have h1 : price 1 = 0 := rfl
    have h2 : price (1 + 1) = fun ω ↦ move ω.2 := rfl
    have hr : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set Bool) := Set.prod_univ.symm
    have hm : ∫ b, move b ∂coin (1 / 2) = 0 := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      norm_num [measureReal_def, coin_singleton, move, one_div, ENNReal.one_sub_inv_two]
    have hp := setIntegral_prod_mul (μ := ν) (ν := coin (1 / 2)) (fun _ ↦ (1 : ℝ)) move
      B Set.univ
    simp only [one_mul] at hp
    rw [h1, h2, hr, hp, Measure.restrict_univ, hm, mul_zero]
    simp

/-- The market has no arbitrage: the Gaussian signal with a fair move is a martingale law. -/
theorem noArbitrage : NoArbitrage information reference price 2 :=
  (isEMM_prod_fair (gaussianReal 0 1) .rfl .rfl).noArbitrage

/-- Under an equivalent martingale measure, up and down moves have the same probability on
every event of the signal. -/
private theorem emm_symmetric {Q : Measure (ℝ × Bool)}
    (hQ : IsEMM information reference price 2 Q) {A : Set ℝ} (hA : MeasurableSet A) :
    Q (A ×ˢ {true}) = Q (A ×ˢ {false}) := by
  have := hQ.isProb
  have hF : MeasurableSet[information 1] (Prod.fst ⁻¹' A : Set (ℝ × Bool)) := ⟨A, hA, rfl⟩
  have h := hQ.martingale.setIntegral_eq (show 1 ≤ 2 by norm_num) hF
  have h1 : price (min 1 2) = 0 := rfl
  have h2 : price (min 2 2) = fun ω ↦ move ω.2 := rfl
  have hr : (Prod.fst ⁻¹' A : Set (ℝ × Bool)) = A ×ˢ {true} ∪ A ×ˢ {false} := by
    ext ⟨n, b⟩
    cases b <;> simp
  have hd : Disjoint (A ×ˢ ({true} : Set Bool)) (A ×ˢ {false}) :=
    Set.Disjoint.set_prod_right (by simp) _ _
  have hi : Integrable (fun ω : ℝ × Bool ↦ move ω.2) Q := integrable_price Q 2
  have hb (b : Bool) : ∫ ω in A ×ˢ {b}, move ω.2 ∂Q = Q.real (A ×ˢ {b}) * move b := by
    rw [setIntegral_congr_fun (hA.prod (measurableSet_singleton b))
      (g := fun _ ↦ move b) (fun ω hω ↦ by rw [show ω.2 = b from hω.2]),
      setIntegral_const, smul_eq_mul]
  simp only [h1, h2, Pi.zero_apply, integral_zero] at h
  rw [hr, setIntegral_union hd (hA.prod (measurableSet_singleton _)) hi.integrableOn
    hi.integrableOn, hb, hb] at h
  simp only [move, Bool.cond_true, Bool.cond_false] at h
  exact (measureReal_eq_measureReal_iff).1 (by linarith)

/-- An equivalent martingale measure is unchanged when up and down are exchanged. -/
private theorem emm_map_swap {Q : Measure (ℝ × Bool)}
    (hQ : IsEMM information reference price 2 Q) :
    Q.map (Prod.map id Bool.not) = Q := by
  have hσ : Measurable (Prod.map id Bool.not : ℝ × Bool → ℝ × Bool) :=
    measurable_id.prodMap (measurable_of_finite _)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hσ hs]
  let E (b : Bool) : Set ℝ := (fun n ↦ (n, b)) ⁻¹' s
  have hE (b : Bool) : MeasurableSet (E b) := measurable_prodMk_right hs
  have hsplit (B C : Set ℝ) (hC : MeasurableSet C) :
      Q (B ×ˢ {true} ∪ C ×ˢ {false}) = Q (B ×ˢ {true}) + Q (C ×ˢ {false}) :=
    measure_union (Set.Disjoint.set_prod_right (by simp) _ _)
      (hC.prod (measurableSet_singleton _))
  have h1 : s = E true ×ˢ {true} ∪ E false ×ˢ {false} := by
    ext ⟨n, b⟩
    cases b <;> simp [E]
  have h2 : Prod.map id Bool.not ⁻¹' s = E false ×ˢ {true} ∪ E true ×ˢ {false} := by
    ext ⟨n, b⟩
    cases b <;> simp [E]
  rw [h2, hsplit _ _ (hE true), emm_symmetric hQ (hE false), ← emm_symmetric hQ (hE true),
    add_comm, ← hsplit _ _ (hE false), ← h1]

/-- A holding chosen at date 1 depends on the signal alone. -/
private theorem holding_eq_of_signal {h : ℝ × Bool → ℝ}
    (hh : StronglyMeasurable[information 1] h) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ ω, h ω = a ω.1 := by
  have h1 : Measurable[MeasurableSpace.comap Prod.fst inferInstance] h := hh.measurable
  have h2 : Measurable h := h1.mono measurable_fst.comap_le le_rfl
  have hsection : Measurable fun n : ℝ ↦ (n, true) := measurable_id.prodMk measurable_const
  refine ⟨fun n ↦ h (n, true), h2.comp hsection, fun ω ↦ ?_⟩
  obtain ⟨B, -, hB⟩ := h1 (measurableSet_singleton (h ω))
  have hω : ω ∈ Prod.fst ⁻¹' B := by
    rw [hB]
    rfl
  have h' : (ω.1, true) ∈ Prod.fst ⁻¹' B := hω
  rw [hB] at h'
  exact h'.symm

/-- **Which claims can be hedged.** A measurable claim is attainable from capital `c` exactly
when its two payoffs average to `c` for almost every signal. -/
theorem replicates_iff_average_eq {X : ℝ × Bool → ℝ} (hX : Measurable X) (c : ℝ) :
    PredictablyReplicates information reference price 2 X c ↔
      ∀ᵐ n ∂gaussianReal 0 1, X (n, true) + X (n, false) = 2 * c := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨a, ha, hφa⟩ := holding_eq_of_signal (hφ 1 (by norm_num))
    have hgain : X =ᵐ[reference] fun ω ↦ c + a ω.1 * move ω.2 := by
      refine h.trans (.of_eq (funext fun ω ↦ ?_))
      rw [martingaleTransform_real, Finset.sum_range_succ, Finset.sum_range_one, hφa ω]
      simp [price]
    have hm : MeasurableSet {ω : ℝ × Bool | X ω = c + a ω.1 * move ω.2} :=
      measurableSet_eq_fun hX (measurable_const.add
        ((ha.comp measurable_fst).mul (measurable_move.comp measurable_snd)))
    filter_upwards [(Measure.ae_prod_iff_ae_ae hm).1 hgain] with n hn
    have hall (b : Bool) : X (n, b) = c + a n * move b := by
      refine (ae_iff_of_countable.1 hn) b ?_
      rw [coin_singleton]
      cases b
      exacts [twoThirds_ne.2, twoThirds_ne.1]
    rw [hall true, hall false]
    simp only [move, Bool.cond_true, Bool.cond_false]
    ring
  · intro h
    refine (predictablyReplicates_iff_forall_isEMM_integral_eq
      (fun t _ ↦ price_adapted t) noArbitrage hX).2 fun Q hQ hXQ ↦ ?_
    have := hQ.isProb
    have hσ : Measurable (Prod.map id Bool.not : ℝ × Bool → ℝ × Bool) :=
      measurable_id.prodMap (measurable_of_finite _)
    have hXm : AEStronglyMeasurable X (Q.map (Prod.map id Bool.not)) :=
      hX.aestronglyMeasurable
    have hXσ : Integrable (X ∘ Prod.map id Bool.not) Q :=
      (integrable_map_measure hXm hσ.aemeasurable).1 (by rwa [emm_map_swap hQ])
    have hswap : ∫ ω, X (Prod.map id Bool.not ω) ∂Q = ∫ ω, X ω ∂Q := by
      rw [← integral_map hσ.aemeasurable hXm, emm_map_swap hQ]
    have hfst : ∀ᵐ ω ∂reference, X (ω.1, true) + X (ω.1, false) = 2 * c :=
      Measure.quasiMeasurePreserving_fst.ae h
    have hsum : ∀ᵐ ω ∂Q, X ω + X (Prod.map id Bool.not ω) = 2 * c := by
      filter_upwards [hQ.ac.ae_le hfst] with ⟨n, b⟩ hω
      cases b
      · simpa [add_comm] using hω
      · simpa using hω
    have hint := integral_congr_ae hsum
    rw [integral_add hXQ (show Integrable (fun ω ↦ X (Prod.map id Bool.not ω)) Q from hXσ),
      hswap, integral_const, probReal_univ, one_smul] at hint
    linarith

/-- Receiving `n` on an up move and paying `n` on a down move costs nothing to replicate, and
no bounded predictable strategy replicates it from zero. -/
theorem signalPosition_replicates_and_needs_unbounded_holdings :
    PredictablyReplicates information reference price 2 (fun ω ↦ ω.1 * move ω.2) 0 ∧
      ¬ ∃ φ : ℕ → ℝ × Bool → ℝ, (∀ t < 2, StronglyMeasurable[information t] (φ (t + 1))) ∧
        (∃ C, ∀ ω, |φ 2 ω| ≤ C) ∧
        (fun ω ↦ ω.1 * move ω.2) =ᵐ[reference] fun ω ↦ 0 + martingaleTransform φ price 2 ω := by
  have hX : Measurable fun ω : ℝ × Bool ↦ ω.1 * move ω.2 :=
    measurable_fst.mul (measurable_move.comp measurable_snd)
  refine ⟨(replicates_iff_average_eq hX 0).2 (ae_of_all _ fun n ↦ by simp [move]), ?_⟩
  rintro ⟨φ, hφ, ⟨C, hC⟩, h⟩
  obtain ⟨a, ha, hφa⟩ := holding_eq_of_signal (hφ 1 (by norm_num))
  have hgain : ∀ᵐ ω ∂reference, ω.1 * move ω.2 = a ω.1 * move ω.2 := by
    filter_upwards [h] with ω hω
    rw [hω, martingaleTransform_real, Finset.sum_range_succ, Finset.sum_range_one, hφa]
    simp [price]
  have hm : MeasurableSet {ω : ℝ × Bool | ω.1 * move ω.2 = a ω.1 * move ω.2} :=
    measurableSet_eq_fun hX
      ((ha.comp measurable_fst).mul (measurable_move.comp measurable_snd))
  have hle : ∀ᵐ n ∂gaussianReal 0 1, n ≤ C := by
    filter_upwards [(Measure.ae_prod_iff_ae_ae hm).1 hgain] with n hn
    have hup : n * move true = a n * move true := by
      refine (ae_iff_of_countable.1 hn) true ?_
      rw [coin_singleton]
      exact twoThirds_ne.1
    have han : n = a n := by simpa [move] using hup
    have hb := hC (n, true)
    rw [hφa] at hb
    exact han ▸ (le_abs_self _).trans hb
  have h0 : gaussianReal 0 1 (Set.Ioi C) = 0 := by
    simpa only [not_le, Set.Ioi] using ae_iff.1 hle
  have hv := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal)) h0
  simp at hv

/-- A signal law equivalent to the Gaussian one with any prescribed probability of a
nonnegative signal. -/
private theorem exists_signal_law {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ gaussianReal 0 1 ∧
      gaussianReal 0 1 ≪ ν ∧ ν.real (Set.Ici 0) = p := by
  let γ := gaussianReal 0 1
  have hac : volume ≪ γ := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hB : γ (Set.Ici 0) ≠ 0 := fun h ↦ by simpa using hac h
  have hBc : γ (Set.Ici 0)ᶜ ≠ 0 := fun h ↦ by simpa using hac h
  let a : ℝ≥0∞ := ENNReal.ofReal p / γ (Set.Ici 0)
  let b : ℝ≥0∞ := ENNReal.ofReal (1 - p) / γ (Set.Ici 0)ᶜ
  have ha : a ≠ 0 := (ENNReal.div_pos (by simpa using hp.1) (measure_ne_top _ _)).ne'
  have hb : b ≠ 0 := (ENNReal.div_pos (by simpa using hp.2) (measure_ne_top _ _)).ne'
  let ν := a • γ.restrict (Set.Ici 0) + b • γ.restrict (Set.Ici 0)ᶜ
  have haB : a * γ (Set.Ici 0) = ENNReal.ofReal p := ENNReal.div_mul_cancel hB (measure_ne_top _ _)
  have hbB : b * γ (Set.Ici 0)ᶜ = ENNReal.ofReal (1 - p) :=
    ENNReal.div_mul_cancel hBc (measure_ne_top _ _)
  have hν : ν (Set.Ici 0) = ENNReal.ofReal p := by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ici, Set.inter_self, Set.inter_compl_self,
      measure_empty, mul_zero, add_zero, haB]
  have htotal : ν Set.univ = 1 := by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, haB, hbB]
    rw [← ENNReal.ofReal_add hp.1.le (by linarith [hp.2]), add_sub_cancel, ENNReal.ofReal_one]
  refine ⟨ν, ⟨htotal⟩, ?_, ?_, by rw [measureReal_def, hν, ENNReal.toReal_ofReal hp.1.le]⟩
  · exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.smul_left a).add_left
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.smul_left b)
  · change γ ≪ ν
    rw [← Measure.restrict_add_restrict_compl (μ := γ) (measurableSet_Ici (a := (0 : ℝ)))]
    refine Measure.AbsolutelyContinuous.add ?_ ?_
    · exact Measure.absolutelyContinuous_smul ha
    · exact Measure.absolutelyContinuous_smul hb

/-- The digital paying 1 when the signal is nonnegative. -/
noncomputable def signDigital (ω : ℝ × Bool) : ℝ := (Set.Ici (0 : ℝ)).indicator 1 ω.1

/-- The sign digital cannot be replicated, and its prices under equivalent martingale measures
are exactly the numbers strictly between 0 and 1. -/
theorem signDigital_priceRange :
    (¬ ∃ c, PredictablyReplicates information reference price 2 signDigital c) ∧
      emmPriceRange information reference price 2 signDigital = Set.Ioo 0 1 := by
  have hX : Measurable signDigital :=
    (measurable_const.indicator measurableSet_Ici).comp measurable_fst
  have hnot : ¬ ∃ c, PredictablyReplicates information reference price 2 signDigital c := by
    rintro ⟨c, hc⟩
    have h := (replicates_iff_average_eq hX c).1 hc
    have hac : volume ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
    have hfreq (s : Set ℝ) (hs : volume s ≠ 0) :
        ∃ n ∈ s, signDigital (n, true) + signDigital (n, false) = 2 * c := by
      by_contra hcon
      push Not at hcon
      exact hs (hac (measure_mono_null (fun n hn ↦ hcon n hn) (ae_iff.1 h)))
    obtain ⟨n, hn, h1⟩ := hfreq (Set.Ici 0) (by simp)
    obtain ⟨m, hm, h0⟩ := hfreq (Set.Iio 0) (by simp)
    have hm' : m ∉ Set.Ici (0 : ℝ) := not_le.2 hm
    simp only [signDigital, Set.indicator_of_mem hn, Set.indicator_of_notMem hm',
      Pi.one_apply] at h1 h0
    linarith
  refine ⟨hnot, ?_⟩
  have hprice (Q : Measure (ℝ × Bool)) :
      ∫ ω, signDigital ω ∂Q = Q.real (Prod.fst ⁻¹' Set.Ici 0) := by
    have h : signDigital = (Prod.fst ⁻¹' Set.Ici (0 : ℝ)).indicator 1 := rfl
    rw [h, integral_indicator_one (measurable_fst measurableSet_Ici)]
  have hint : ∀ Q, IsEMM information reference price 2 Q → Integrable signDigital Q := by
    intro Q hQ
    have := hQ.isProb
    exact (integrable_const (1 : ℝ)).indicator (measurable_fst measurableSet_Ici)
  have hsub : emmPriceRange information reference price 2 signDigital ⊆ Set.Icc 0 1 := by
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.isProb
    change (∫ ω, signDigital ω ∂Q) ∈ Set.Icc (0 : ℝ) 1
    rw [hprice]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsup : Set.Ioo (0 : ℝ) 1 ⊆ emmPriceRange information reference price 2 signDigital := by
    intro p hp
    obtain ⟨ν, hν, hνγ, hγν, hνp⟩ := exists_signal_law hp
    refine ⟨_, isEMM_prod_fair ν hνγ hγν, (hprice _).trans ?_⟩
    rw [← Set.prod_univ, measureReal_prod_prod, probReal_univ, mul_one, hνp]
  have hne : (emmPriceRange information reference price 2 signDigital).Nonempty :=
    (Set.nonempty_Ioo.2 zero_lt_one).mono hsup
  have hl : BddBelow (emmPriceRange information reference price 2 signDigital) :=
    bddBelow_Icc.mono hsub
  have hu : BddAbove (emmPriceRange information reference price 2 signDigital) :=
    bddAbove_Icc.mono hsub
  have hInf : sInf (emmPriceRange information reference price 2 signDigital) = 0 :=
    le_antisymm ((csInf_le_csInf hl (Set.nonempty_Ioo.2 zero_lt_one) hsup).trans_eq
      (csInf_Ioo zero_lt_one)) (le_csInf hne fun _ h ↦ (hsub h).1)
  have hSup : sSup (emmPriceRange information reference price 2 signDigital) = 1 :=
    le_antisymm (csSup_le hne fun _ h ↦ (hsub h).2)
      ((csSup_Ioo zero_lt_one).symm.trans_le (csSup_le_csSup hu (Set.nonempty_Ioo.2 zero_lt_one)
        hsup))
  rw [emmPriceRange_eq_Ioo_of_not_predictablyReplicates hX hint hne hl hu hnot, hInf, hSup]

end MathFinLib.Examples.UnboundedAttainability
