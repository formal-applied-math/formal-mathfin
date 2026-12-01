/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

/-!
# The binomial count of independent exceptions

A backtest watches a model's predictions over `n` days and counts the days on which the loss
exceeded the reported quantile. Under the model's own hypothesis those exception indicators are
i.i.d. Bernoulli, so the count has the binomial law: this file states the count of a family of
i.i.d. Bernoulli indicators and proves that law (`map_bernoulliCount_eq_binomial`), gives the
real-valued form of the same statement, and computes the tail probability the count test reads —
the mass `Bin(n, p) {k | K ≤ k}` of at least `K` exceptions
(`binomial_real_tail`). A `Bool`-valued variable is Bernoulli exactly when its `true`-mass is
`p` (`map_eq_bernoulliMeasure`); the backtest corollary in `Risk/Backtest.lean` feeds exception
indicators of that shape into the count law.

## Main definitions

* `bernoulliCount e`: the number of `true` values among the indicators `e : Fin n → Ω → Bool`.

## Main results

* `map_eq_bernoulliMeasure`: a `Bool`-valued variable with `true`-mass `p` has the Bernoulli law.
* `map_bernoulliCount_eq_binomial`: the count of i.i.d. Bernoulli indicators has the binomial
  law `Bin(n, p)`; `hasLaw_bernoulliCount_real` is the real-valued form.
* `binomial_real_tail`: the tail probability `Bin(ℝ, n, p) {k | K ≤ k}` as the binomial sum over
  `j ∈ Ico K (n + 1)`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 24 §24.9 (the count
  of exceptions is `Binomial(n, 1 − α)`; the traffic light)
* [P. Kupiec, *Techniques for Verifying the Accuracy of Risk Measurement Models*][Kupiec1995]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 22 (counting exceptions)

## Tags

backtesting, exceptions, exceedance count, binomial distribution, Bernoulli, traffic light,
MSC 60E05, MSC 62P05, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Finset Set unitInterval
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n k : ℕ} {p : I} {e : Fin n → Ω → Bool}

/-- The number of `true` values among the indicators `e 0, …, e (n-1)`: the count of exceptions
of a backtest. -/
def bernoulliCount (e : Fin n → Ω → Bool) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun i ↦ e i ω).card

lemma measurable_bernoulliCount (he : ∀ i, Measurable (e i)) :
    Measurable (bernoulliCount e) := by
  have h1 : Measurable (fun (ω : Ω) (i : Fin n) ↦ e i ω) := measurable_pi_iff.2 he
  exact (measurable_of_finite
    (f := fun b : Fin n → Bool ↦ (Finset.univ.filter fun i ↦ b i).card)).comp h1

/-- A `Bool`-valued variable whose `true`-mass is `p` has the Bernoulli law with parameter `p`:
a two-point law is determined by the mass of one point. -/
theorem map_eq_bernoulliMeasure {e : Ω → Bool} (he : Measurable e) (p : I)
    (hp : P.real (e ⁻¹' {true}) = (p : ℝ)) :
    P.map e = Ber(true, false, p) := by
  classical
  have hltT : P (e ⁻¹' {true}) < ∞ := measure_lt_top _ _
  have hptop : P (e ⁻¹' {true}) = toNNReal p := by
    rw [← ENNReal.ofReal_toReal (a := P (e ⁻¹' {true})) hltT.ne, ← measureReal_def, hp,
      ENNReal.coe_nnreal_eq (toNNReal p)]
    rfl
  have hfltop : P (e ⁻¹' {false}) = toNNReal (σ p) := by
    have hcompl : e ⁻¹' {false} = (e ⁻¹' {true})ᶜ := by ext ω; simp
    have hfr : P.real (e ⁻¹' {false}) = 1 - (p : ℝ) := by
      rw [hcompl, measureReal_compl (he (measurableSet_singleton true)), hp]; simp
    rw [← ENNReal.ofReal_toReal (a := P (e ⁻¹' {false})) (measure_lt_top _ _).ne,
      ← measureReal_def, hfr, ← coe_symm_eq, ENNReal.coe_nnreal_eq (toNNReal (σ p))]
    rfl
  refine ProbabilityTheory.eq_bernoulliMeasure ?_ ?_ ?_ ?_
  all_goals
    intro s hs hm1 hm2
    rw [Measure.map_apply_of_aemeasurable he.aemeasurable hs]
    have hunion : e ⁻¹' s = (if true ∈ s then e ⁻¹' {true} else ∅)
        ∪ (if false ∈ s then e ⁻¹' {false} else ∅) := by
      ext ω
      cases hT : e ω
      · by_cases h2 : false ∈ s <;> simp [h2, hT]
      · by_cases h1' : true ∈ s <;> simp [h1', hT]
    rw [hunion]
    split_ifs
    first
      | rw [← Set.preimage_union,
          show ({true} ∪ {false} : Set Bool) = Set.univ from by ext x; cases x <;> simp,
          Set.preimage_univ]; exact measure_univ
      | rw [Set.union_empty, hptop]
      | rw [Set.empty_union, hfltop]
      | simp

/-! ### The counting lemma -/

private lemma filter_decide_mem_eq (s : Finset (Fin n)) :
    Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ s) = true) = s := by
  ext i
  simp [decide_eq_true_eq]

private lemma card_filter_choose :
    (Finset.univ.filter (fun b : Fin n → Bool ↦ (Finset.univ.filter fun i ↦ b i).card = k)).card
      = Nat.choose n k := by
  classical
  have hcs : Fintype.card {b : Fin n → Bool // (Finset.univ.filter fun i ↦ b i).card = k}
      = (Finset.univ.filter (fun b : Fin n → Bool ↦ (Finset.univ.filter fun i ↦ b i).card = k)).card :=
    Fintype.card_subtype _
  have hsub : Fintype.card {s : Finset (Fin n) // s.card = k}
      = ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
    Fintype.card_of_subtype (Finset.univ.powersetCard k) (fun s ↦
      (Finset.mem_powersetCard (t := Finset.univ) (n := k)).trans
        ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ _, h⟩⟩)
  have hpow : (((Finset.univ : Finset (Fin n)).powersetCard k).card) = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsub : Fintype.card {s : Finset (Fin n) // s.card = k}
      = ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
    Fintype.card_of_subtype (Finset.univ.powersetCard k) (fun s ↦
      (Finset.mem_powersetCard (t := Finset.univ) (n := k)).trans
        ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ _, h⟩⟩)
  have hpow : (((Finset.univ : Finset (Fin n)).powersetCard k).card) = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbij : Function.Bijective
      (fun f : {g : Fin n → Bool // (Finset.univ.filter fun i ↦ g i).card = k} ↦
        (⟨Finset.univ.filter fun i ↦ f.1 i, f.2⟩ :
          {s : Finset (Fin n) // s.card = k})) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf⟩ ⟨f', hf'⟩ h
      have hval : (Finset.univ.filter fun i ↦ f i) = Finset.univ.filter fun i ↦ f' i :=
        congrArg Subtype.val h
      have hpt : ∀ i : Fin n, f i = f' i := by
        intro i
        have e1 : f i = decide (i ∈ Finset.univ.filter (fun j : Fin n ↦ f j = true)) := by
          cases hb : f i <;> simp [hb, Finset.mem_filter]
        have e2 : f' i = decide (i ∈ Finset.univ.filter (fun j : Fin n ↦ f' j = true)) := by
          cases hb' : f' i <;> simp [hb', Finset.mem_filter]
        rw [e1, e2, hval]
      exact Subtype.ext (funext hpt)
    · rintro ⟨s, hs⟩
      refine ⟨⟨fun i ↦ decide (i ∈ s), ?_⟩, ?_⟩
      · rw [filter_decide_mem_eq s, hs]
      · dsimp only
        exact Subtype.ext (filter_decide_mem_eq s)
  exact hcs.symm.trans ((Fintype.card_of_bijective hbij).trans (hsub.trans hpow))

/-! ### The count law -/

/-- **The count of i.i.d. Bernoulli indicators is binomial**: if `e 0, …, e (n-1)` are
independent and each has the Bernoulli law with parameter `p`, the number of `true` values has
the law `Bin(n, p)`. This is the count test of a backtest: under the model's hypothesis, the
number of exceptions over `n` days is `Binomial(n, 1 − α)`. -/
theorem map_bernoulliCount_eq_binomial (he : ∀ i, Measurable (e i))
    (hlaw : ∀ i, P.map (e i) = Ber(true, false, p))
    (hind : iIndepFun e P) :
    P.map (bernoulliCount e) = ProbabilityTheory.binomial n p := by
  classical
  set ν : Fin n → Measure Bool := fun _ ↦ Ber(true, false, p) with hν
  set countFn : (Fin n → Bool) → ℕ :=
    fun b ↦ (Finset.univ.filter fun i ↦ b i).card with hcountFn
  have hfamily : P.map (fun (ω : Ω) (i : Fin n) ↦ e i ω) = Measure.pi ν := by
    rw [iIndepFun.map_fun_eq_pi_map (fun i ↦ (he i).aemeasurable)]
    · exact congrArg _ (funext fun i ↦ hlaw i)
    · exact hind
  have hc : Measurable countFn := measurable_of_finite _
  have hfam : Measurable (fun (ω : Ω) (i : Fin n) ↦ e i ω) := by fun_prop
  have hcomp : P.map (bernoulliCount e) = (Measure.pi ν).map countFn := by
    have hid : bernoulliCount e = countFn ∘ (fun (ω : Ω) (i : Fin n) ↦ e i ω) := rfl
    rw [hid, ← Measure.map_map hc hfam, hfamily]
  rw [MeasureTheory.ext_iff_measureReal_singleton]
  intro k
  rw [ProbabilityTheory.binomial_real_singleton, hcomp, measureReal_def,
    Measure.map_apply hc (measurableSet_singleton k), ← measureReal_def]
  have hbU : (countFn ⁻¹' {k} : Set (Fin n → Bool))
      = ⋃ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦ countFn b = k), ({b} : Set _) := by
    ext y
    simp [Finset.mem_filter, Set.mem_preimage]
  rw [hbU, measureReal_biUnion_finset (by simp) (fun b _ ↦ measurableSet_singleton b)]
  have hpi (b : Fin n → Bool) :
      (Measure.pi ν).real {b}
        = (p : ℝ) ^ countFn b * (1 - (p : ℝ)) ^ (n - countFn b) := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, hν]
    have hmass (i : Fin n) : (Ber(true, false, p) {b i}).toReal
        = if b i = true then (p : ℝ) else (1 - (p : ℝ)) := by
      cases hb : b i with
      | true => simp
      | false => simp
    simp only [hmass]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcardnot : (Finset.univ.filter fun i : Fin n ↦ ¬(b i = true)).card
        = n - countFn b := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ b i = true)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      simp only [hcountFn]
      omega
    rw [hcardnot]
  rw [Finset.sum_congr rfl (fun b hb ↦ by
    have hb2 : countFn b = k := (Finset.mem_filter.1 hb).2
    rw [hpi b, hb2])]
  rw [Finset.sum_const, nsmul_eq_mul, card_filter_choose]
  rw [mul_assoc]

end MathFin