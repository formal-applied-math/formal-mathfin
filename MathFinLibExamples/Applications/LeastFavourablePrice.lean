/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Using the library: the worst frictionless price for a logarithmic investor

An investor with logarithmic utility of consumption trades assets with bid and ask prices on a
finite probability space. Someone proposes to study a simpler, frictionless market instead, with
one price somewhere between bid and ask. Every such price flatters the investor: whatever can be
done with costs can be done without them, with something left over (`exists_frictionless_ge`). Is
there a price that does not flatter at all?

Yes, when the investor has an optimal plan with costs, the bid is positive at date `0` and the
initial holdings are nonnegative: at the shadow price the best frictionless expected utility is the
one with costs (`exists_price_leastFavourable`). So the value with costs is the minimum of the
frictionless values over all adapted prices in the spread. The same holds for exponential utility,
with no condition on the sign of the bid or of the holdings (`exists_price_leastFavourable_exp`).

## What the library supplies

* `MathFinLib.IsConsumptionPlan`, `MathFinLib.IsOptimalPlan`: the plans and the optimal ones.
* `MathFinLib.exists_shadowPrice`: the price at which the optimal plan stays optimal.
* `MathFinLib.exists_shadowPrice_of_domain_eq_univ`: the same for utilities finite everywhere.

## Limits

The probability space is finite and time is discrete. That the investor has an optimal plan is a
hypothesis: existence is not proved here.

## Main results

* `MathFinLib.Examples.LeastFavourablePrice.exists_frictionless_ge`: without the spread the same
  trades allow at least the same consumption.
* `MathFinLib.Examples.LeastFavourablePrice.exists_price_leastFavourable`: a logarithmic investor
  has a price in the spread whose frictionless value is the value with costs.
* `MathFinLib.Examples.LeastFavourablePrice.exists_price_leastFavourable_exp`: so has an investor
  with exponential utility.

## References

* [J. Kallsen and J. Muhle-Karbe, *Existence of shadow prices in finite probability
  spaces*][KallsenMuhleKarbe2011], Theorem 3.2.
* [R. T. Rockafellar, *Convex Analysis*][Rockafellar1970], §28.

## Tags

shadow price, transaction costs, logarithmic utility, exponential
utility, duality, MSC 91G10, MSC 91B16, JEL G11
-/

@[expose] public section

open MeasureTheory MathFinLib Set

namespace MathFinLib.Examples.LeastFavourablePrice

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {T : ℕ}
  {bid ask S : ℕ → Ω → ι → ℝ} {η₀ : ℝ} {η : ι → ℝ} {buy sell : ℕ → Ω → ι → ℝ} {c : ℕ → Ω → ℝ}

/-- **Removing costs never hurts**: at any adapted price in the spread the trades of a plan are
feasible with at least the same consumption at every date. What they save is consumed at `T`. -/
theorem exists_frictionless_ge (hS : StronglyAdapted 𝓕 S) (hbid : StronglyAdapted 𝓕 bid)
    (hask : StronglyAdapted 𝓕 ask)
    (hmem : ∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i))
    (h : IsConsumptionPlan 𝓕 T bid ask η₀ η buy sell c) :
    ∃ c', IsConsumptionPlan 𝓕 T S S η₀ η buy sell c' ∧ ∀ t ω, c t ω ≤ c' t ω := by
  let saved (t : ℕ) (ω : Ω) : ℝ :=
    ∑ i, ((S t ω i - bid t ω i) * sell t ω i + (ask t ω i - S t ω i) * buy t ω i)
  have hsaved (t : ℕ) (ht : t ≤ T) (ω : Ω) : 0 ≤ saved t ω := Finset.sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (sub_nonneg.2 (hmem t ht ω i).1) (h.sell_nonneg t ω i))
      (mul_nonneg (sub_nonneg.2 (hmem t ht ω i).2) (h.buy_nonneg t ω i))
  let total (ω : Ω) : ℝ := ∑ t ∈ Finset.range (T + 1), saved t ω
  have htotal (ω : Ω) : 0 ≤ total ω := Finset.sum_nonneg fun t ht ↦
    hsaved t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) ω
  refine ⟨fun t ω ↦ c t ω + if t = T then total ω else 0,
    ⟨h.adapted_buy, h.adapted_sell, fun t ↦ (h.adapted_consumption t).add ?_, h.buy_nonneg,
      h.sell_nonneg, h.shares, fun ω ↦ ?_⟩, fun t ω ↦ le_add_of_nonneg_right ?_⟩
  · by_cases ht : t = T
    · subst ht
      simp only [ite_true]
      refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
      have hst := 𝓕.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
      have coord {f : ℕ → Ω → ι → ℝ} (hf : StronglyAdapted 𝓕 f) (i : ι) :
          StronglyMeasurable[𝓕 t] fun ω ↦ f s ω i :=
        (continuous_apply i).comp_stronglyMeasurable ((hf s).mono hst)
      exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (((coord hS i).sub (coord hbid i)).mul (coord h.adapted_sell i)).add
          (((coord hask i).sub (coord hS i)).mul (coord h.adapted_buy i))
    · simp only [ite_eq_right ht]
      exact stronglyMeasurable_const
  · have hsum : ∑ t ∈ Finset.range (T + 1), (c t ω + if t = T then total ω else 0)
        = ∑ t ∈ Finset.range (T + 1), c t ω + total ω := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ T,
        ite_eq_left (Finset.self_mem_range_succ T)]
    have htrade : ∑ t ∈ Finset.range (T + 1), ∑ i, (S t ω i * sell t ω i - S t ω i * buy t ω i)
        = (∑ t ∈ Finset.range (T + 1), ∑ i, (bid t ω i * sell t ω i - ask t ω i * buy t ω i))
          + total ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h' := h.bank ω
    rw [Finset.sum_sub_distrib] at h' ⊢
    rw [hsum, htrade]
    linear_combination h'
  · split_ifs
    exacts [htotal ω, le_rfl]

/-- With an increasing utility on an upper set of consumption levels, the trades of an optimal plan
with costs are worth at least as much at any adapted price in the spread. -/
private theorem exists_plan_ge [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Set ℝ} {f : ℝ → ℝ} (hD : IsUpperSet D) (hf : MonotoneOn f D)
    (hbid : StronglyAdapted 𝓕 bid) (hask : StronglyAdapted 𝓕 ask)
    (hopt : IsOptimalPlan P 𝓕 T bid ask η₀ η (fun _ _ ↦ D) (fun _ _ ↦ f) buy sell c)
    (hS : StronglyAdapted 𝓕 S)
    (hmem : ∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) :
    ∃ c', IsConsumptionPlan 𝓕 T S S η₀ η buy sell c' ∧ (∀ t ≤ T, ∀ ω, c' t ω ∈ D) ∧
      ∫ ω, ∑ t ∈ Finset.range (T + 1), f (c t ω) ∂P
        ≤ ∫ ω, ∑ t ∈ Finset.range (T + 1), f (c' t ω) ∂P := by
  have := Fintype.ofFinite Ω
  obtain ⟨c', hplan, hle⟩ := exists_frictionless_ge hS hbid hask hmem hopt.toIsConsumptionPlan
  have hin : ∀ t ≤ T, ∀ ω, c' t ω ∈ D := fun t ht ω ↦ hD (hle t ω) (hopt.mem_domain t ht ω)
  refine ⟨c', hplan, hin, integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
    Finset.sum_le_sum fun t ht ↦ ?_⟩
  have ht' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  exact hf (hopt.mem_domain t ht' ω) (hin t ht' ω) (hle t ω)

/-- **The least favourable frictionless price of a logarithmic investor.** With a positive bid at
date `0` and nonnegative initial holdings, an optimal plan with costs has an adapted price in the
spread at which it is optimal without costs, while at every other such price some plan does at least
as well. -/
theorem exists_price_leastFavourable [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hP : ∀ ω, 0 < P.real {ω}) (hbid : StronglyAdapted 𝓕 bid)
    (hask : StronglyAdapted 𝓕 ask) (hbid0 : ∀ ω i, 0 < bid 0 ω i) (hη₀ : 0 ≤ η₀)
    (hη : ∀ i, 0 ≤ η i)
    (hopt : IsOptimalPlan P 𝓕 T bid ask η₀ η (fun _ _ ↦ Ioi 0) (fun _ _ ↦ Real.log)
      buy sell c) :
    ∃ S : ℕ → Ω → ι → ℝ, StronglyAdapted 𝓕 S ∧
      (∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) ∧
      IsOptimalPlan P 𝓕 T S S η₀ η (fun _ _ ↦ Ioi 0) (fun _ _ ↦ Real.log) buy sell c ∧
      ∀ S' : ℕ → Ω → ι → ℝ, StronglyAdapted 𝓕 S' →
        (∀ t ≤ T, ∀ ω i, S' t ω i ∈ Icc (bid t ω i) (ask t ω i)) →
        ∃ c', IsConsumptionPlan 𝓕 T S' S' η₀ η buy sell c' ∧ (∀ t ≤ T, ∀ ω, 0 < c' t ω) ∧
          ∫ ω, ∑ t ∈ Finset.range (T + 1), Real.log (c t ω) ∂P
            ≤ ∫ ω, ∑ t ∈ Finset.range (T + 1), Real.log (c' t ω) ∂P := by
  have hlog : StrictMonoOn Real.log (Ioi 0) := Real.strictMonoOn_log
  obtain ⟨S, hS, hmem, -, -, hSopt, -⟩ := exists_shadowPrice hP hbid hask hbid0 hη₀ hη
    (fun _ _ _ ↦ ⟨subset_rfl, Ioi_subset_Ici_self⟩) (fun _ _ _ ↦ IsUpperSet.Ioi 0)
    (fun _ _ _ ↦ strictConcaveOn_log_Ioi.concaveOn) (fun _ _ _ ↦ hlog.monotoneOn)
    (fun _ ↦ hlog) hopt
  refine ⟨S, hS, hmem, hSopt, fun S' hS' hmem' ↦ ?_⟩
  exact exists_plan_ge (IsUpperSet.Ioi 0) hlog.monotoneOn hbid hask hopt hS' hmem'

/-- **The same for an investor with exponential utility**, who may consume any amount: no sign is
asked of the bid or of the holdings. -/
theorem exists_price_leastFavourable_exp [Finite Ω] [MeasurableSingletonClass Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hP : ∀ ω, 0 < P.real {ω}) (hbid : StronglyAdapted 𝓕 bid)
    (hask : StronglyAdapted 𝓕 ask)
    (hopt : IsOptimalPlan P 𝓕 T bid ask η₀ η (fun _ _ ↦ univ) (fun _ _ x ↦ -Real.exp (-x))
      buy sell c) :
    ∃ S : ℕ → Ω → ι → ℝ, StronglyAdapted 𝓕 S ∧
      (∀ t ≤ T, ∀ ω i, S t ω i ∈ Icc (bid t ω i) (ask t ω i)) ∧
      IsOptimalPlan P 𝓕 T S S η₀ η (fun _ _ ↦ univ) (fun _ _ x ↦ -Real.exp (-x)) buy sell c ∧
      ∀ S' : ℕ → Ω → ι → ℝ, StronglyAdapted 𝓕 S' →
        (∀ t ≤ T, ∀ ω i, S' t ω i ∈ Icc (bid t ω i) (ask t ω i)) →
        ∃ c', IsConsumptionPlan 𝓕 T S' S' η₀ η buy sell c' ∧
          ∫ ω, ∑ t ∈ Finset.range (T + 1), -Real.exp (-c t ω) ∂P
            ≤ ∫ ω, ∑ t ∈ Finset.range (T + 1), -Real.exp (-c' t ω) ∂P := by
  have hmono : StrictMono fun x : ℝ ↦ -Real.exp (-x) := fun a b hab ↦
    neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg hab))
  have hconc : ConcaveOn ℝ univ fun x : ℝ ↦ -Real.exp (-x) :=
    (convexOn_exp.comp_linearMap (-LinearMap.id)).neg
  obtain ⟨S, hS, hmem, -, -, hSopt, -⟩ := exists_shadowPrice_of_domain_eq_univ hP hbid hask
    (fun _ ↦ rfl) (fun _ _ _ ↦ isUpperSet_univ) (fun _ _ _ ↦ hconc)
    (fun _ _ _ ↦ hmono.monotone.monotoneOn _) (fun _ ↦ hmono) hopt
  refine ⟨S, hS, hmem, hSopt, fun S' hS' hmem' ↦ ?_⟩
  obtain ⟨c', hplan, -, hle⟩ := exists_plan_ge isUpperSet_univ (hmono.monotone.monotoneOn _) hbid
    hask hopt hS' hmem'
  exact ⟨c', hplan, hle⟩

end MathFinLib.Examples.LeastFavourablePrice
