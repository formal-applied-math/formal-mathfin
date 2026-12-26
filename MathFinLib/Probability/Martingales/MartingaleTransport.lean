/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Analysis.SemianalyticIntegral
public import MathFinLib.Probability.Laws.LinearGrowth
public import MathFinLib.Probability.Martingales.Kellerer.MartingaleLaws
import MathFinLib.Probability.Laws.LinearGrowthApproximation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Duality of martingale optimal transport

Fix the law `μᵢ` of a price vector at each of the dates `0, …, n`, with first moments and increasing
in convex order. For a path payoff `Φ` that is lower semicontinuous and at least `-C (1 + ‖s‖)`, the
least expectation over the martingale laws with these marginals is the supremum of the prices of the
semistatic subhedges: a static claim at each date plus the gain of a trading strategy. The upper
bound is for upper semicontinuous payoffs that are at most `C (1 + ‖s‖)`. M. Riesz's extension
theorem along the test functions and a continuous payoff gives a positive functional, the
Riesz-Markov-Kakutani theorem represents it by a martingale law, and compactness passes to lower
semicontinuous payoffs.

## Main definitions

* `MartingaleTransport.Strategy`, `MartingaleTransport.gain`: trading strategies and their gains.
* `MartingaleTransport.subhedgePrices`: the prices of the semistatic subhedges of a payoff.
* `MartingaleTransport.superhedgePrices`: the prices of the semistatic superhedges.
* `MartingaleTransport.IsHedgingClass`: a space of static claims that is rich enough.

## Main results

* `MartingaleTransport.isLeast_erealIntegral_martingaleLaws`: duality for the lower bound, which
  is attained by a martingale law.
* `MartingaleTransport.isGreatest_erealIntegral_martingaleLaws`: the same for the upper bound.
* `MartingaleTransport.le_erealIntegral_of_mem_subhedgePrices`,
  `MartingaleTransport.erealIntegral_le_of_mem_superhedgePrices`: weak duality.
* `MartingaleTransport.isHedgingClass_top`: the continuous functions of linear growth suffice.

## References

* [M. Beiglböck, P. Henry-Labordère and F. Penkner, *Model-independent bounds for option prices: a
  mass transport approach*][BeiglbockHenryLaborderePenkner2013]
* [D. A. Zaev, *On the Monge-Kantorovich problem with additional linear constraints*][Zaev2015]

## Tags

martingale optimal transport, superhedging duality, model-independent finance, semistatic hedging,
peacock, MSC 60G42, MSC 49Q22, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace MathFinLib

open linGrowth ProcessLaw

namespace MartingaleTransport

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trading strategy on the dates `0, …, n`: the position held from `j` to `j + 1` is a bounded
continuous function of the prices up to `j`, with values in the dual space. -/
abbrev Strategy (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (j : Fin n) → (Iic j.castSucc → E) →ᵇ StrongDual ℝ E

/-- The gain `∑ⱼ Δⱼ(s₀, …, sⱼ)(sⱼ₊₁ - sⱼ)` along the path `s` of holdings `Δⱼ` that depend on the
prices up to `j`. -/
noncomputable def gain (Δ : (j : Fin n) → (Iic j.castSucc → E) → StrongDual ℝ E)
    (s : Fin (n + 1) → E) : ℝ :=
  ∑ j : Fin n, Δ j (fun i ↦ s i) (s j.succ - s j.castSucc)

variable [MeasurableSpace E]

/-- The prices `∑ᵢ ∫ uᵢ dμᵢ` of the static claims `uᵢ` in `S`, one for each date, that together with
the gain of some strategy stay below the payoff `Φ` on every path. -/
def subhedgePrices (S : Submodule ℝ (linGrowth E)) (μ : Fin (n + 1) → ProbabilityMeasure E)
    (Φ : (Fin (n + 1) → E) → EReal) : Set ℝ :=
  {p | ∃ (u : Fin (n + 1) → linGrowth E) (Δ : Strategy n E), (∀ i, u i ∈ S) ∧
    (∀ s, ((∑ i, (u i).1 (s i) + gain (Δ ·) s : ℝ) : EReal) ≤ Φ s) ∧
      p = ∑ i, ∫ x, (u i).1 x ∂(μ i : Measure E)}

/-- The prices of the static claims in `S`, one for each date, that together with the gain of some
strategy stay above the payoff `Φ` on every path. -/
def superhedgePrices (S : Submodule ℝ (linGrowth E)) (μ : Fin (n + 1) → ProbabilityMeasure E)
    (Φ : (Fin (n + 1) → E) → EReal) : Set ℝ :=
  {p | ∃ (u : Fin (n + 1) → linGrowth E) (Δ : Strategy n E), (∀ i, u i ∈ S) ∧
    (∀ s, Φ s ≤ ((∑ i, (u i).1 (s i) + gain (Δ ·) s : ℝ) : EReal)) ∧
      p = ∑ i, ∫ x, (u i).1 x ∂(μ i : Measure E)}

/-- A space of static claims that is rich enough for the marginals `μ`: it contains cash and a claim
above `1 + ‖x‖`, it bounds the tails by claims whose prices tend to zero, and the prices of its
claims determine each `μ t` among the laws with a first moment. -/
structure IsHedgingClass {T : Type*} (S : Submodule ℝ (linGrowth E))
    (μ : T → ProbabilityMeasure E) : Prop where
  /-- Cash is a claim. -/
  one_mem : ∃ f ∈ S, ∀ x, f.1 x = 1
  /-- Some claim dominates `1 + ‖x‖`. -/
  dominates : ∃ f ∈ S, ∀ x, 1 + ‖x‖ ≤ f.1 x
  /-- The tails are dominated by claims whose prices tend to zero. -/
  tail (t : T) : ∃ u : ℕ → linGrowth E, (∀ k, u k ∈ S ∧ ∀ x, (linGrowth.tail E k).1 x ≤ (u k).1 x) ∧
    Tendsto (fun k ↦ ∫ x, (u k).1 x ∂(μ t : Measure E)) atTop (𝓝 0)
  /-- The prices of the claims determine the law. -/
  determines (t : T) (ρ : Measure E) [IsProbabilityMeasure ρ] : Integrable id ρ →
    (∀ f ∈ S, ∫ x, f.1 x ∂ρ = ∫ x, f.1 x ∂(μ t : Measure E)) → ρ = μ t

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Fin (n + 1) → ProbabilityMeasure E}
  {S : Submodule ℝ (linGrowth E)} {Φ : (Fin (n + 1) → E) → EReal}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- All continuous functions of linear growth form a hedging class. -/
theorem isHedgingClass_top {T : Type*} {μ : T → ProbabilityMeasure E}
    (hμ : ∀ t, Integrable id (μ t : Measure E)) : IsHedgingClass ⊤ μ := by
  refine ⟨⟨⟨.const E 1, 1, fun x ↦ by simp⟩, trivial, fun _ ↦ rfl⟩,
    ⟨weight E, trivial, fun _ ↦ le_rfl⟩,
    fun t ↦ ⟨fun k ↦ linGrowth.tail E k, fun _ ↦ ⟨trivial, fun _ ↦ le_rfl⟩,
      tendsto_integral_tail (hμ t).norm⟩,
    fun t ρ _ _ h ↦ ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  exact h ⟨f.toContinuousMap, ‖f‖, fun x ↦
    (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (norm_nonneg f) (by simp))⟩ trivial

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The value at the date `i` of a path payoff is integrable when the marginal integrates it. -/
private lemma integrable_eval_of_withMarginals {P : ProcessLaw (Fin (n + 1)) E}
    (hP : P ∈ withMarginals μ) (i : Fin (n + 1)) {G : Type*} [NormedAddCommGroup G] {f : E → G}
    (hf : Integrable f (μ i : Measure E)) : Integrable (fun s ↦ f (s i)) P.toMeasure :=
  (show MeasurePreserving (fun s : Fin (n + 1) → E ↦ s i) P.toMeasure (μ i) from
    ⟨measurable_pi_apply i, congrArg Subtype.val (hP i)⟩).integrable_comp_of_integrable hf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integral_eval_of_withMarginals {P : ProcessLaw (Fin (n + 1)) E}
    (hP : P ∈ withMarginals μ) (i : Fin (n + 1)) (f : linGrowth E) :
    ∫ s, f.1 (s i) ∂P.toMeasure = ∫ x, f.1 x ∂(μ i : Measure E) := by
  have h : P.toMeasure.map (fun s ↦ s i) = μ i := congrArg Subtype.val (hP i)
  rw [← h, integral_map (measurable_pi_apply i).aemeasurable
    f.1.continuous.measurable.aestronglyMeasurable]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_norm_of_mem_withMarginals [SecondCountableTopology E]
    (hμ : ∀ t, Integrable id (μ t : Measure E)) {P : ProcessLaw (Fin (n + 1)) E}
    (hP : P ∈ withMarginals μ) : Integrable (fun s ↦ ‖s‖) P.toMeasure := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_eval_of_withMarginals hP i (f := id) (hμ i)).norm).mono'
    continuous_norm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    Finset.single_le_sum (f := fun i ↦ ‖s i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- Under a martingale law trading has mean zero. -/
theorem integrable_and_integral_gain (hμ : ∀ t, Integrable id (μ t : Measure E))
    {P : ProcessLaw (Fin (n + 1)) E} (hP : P ∈ ProcessLaw.martingaleLaws μ) (Δ : Strategy n E) :
    Integrable (gain (Δ ·)) P.toMeasure ∧ ∫ s, gain (Δ ·) s ∂P.toMeasure = 0 := by
  have : SecondCountableTopology E :=
    have := FiniteDimensional.proper_real E; inferInstance
  let b := Module.finBasis ℝ E
  let c (k) : E →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
  let G (j : Fin n) (k) (s : Fin (n + 1) → E) : ℝ := Δ j (fun i ↦ s i) (b k)
  have hG (j k) : Measurable[cylinderEvents (Iic j.castSucc)] (G j k) :=
    ((ContinuousLinearMap.apply ℝ ℝ (b k)).continuous.comp (Δ j).continuous).measurable.comp
      (measurable_restrict_cylinderEvents (Iic j.castSucc))
  have hb (j k s) : |G j k s| ≤ ‖Δ j‖ * ‖b k‖ :=
    ((Δ j fun i ↦ s i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((Δ j).norm_coe_le_norm _) (norm_nonneg _))
  have hi (j : Fin n) (k) (i : Fin (n + 1)) :
      Integrable (fun s ↦ G j k s * c k (s i)) P.toMeasure :=
    ((c k).integrable_comp (integrable_eval_of_withMarginals hP.1 i (f := id) (hμ i))).bdd_mul
      ((hG j k).mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable (ae_of_all _ (hb j k))
  have hgain : gain (Δ ·) = fun s ↦
      ∑ j, ∑ k, (G j k s * c k (s j.succ) - G j k s * c k (s j.castSucc)) := by
    ext s
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← b.sum_repr (s j.succ - s j.castSucc)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← mul_sub, ← map_sub, mul_comm]
    rfl
  have hij (j : Fin n) (k) : Integrable
      (fun s ↦ G j k s * c k (s j.succ) - G j k s * c k (s j.castSucc)) P.toMeasure :=
    (hi j k j.succ).sub (hi j k j.castSucc)
  rw [hgain]
  refine ⟨integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hij j k, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hij j k]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hij j k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_sub (hi j k _) (hi j k _), sub_eq_zero]
  exact integral_mul_eq_of_martingale hP.2 j.castSucc_lt_succ.le (hG j k) (hb j k) (c k)

/-- The test functions `s ↦ ∑ᵢ uᵢ(sᵢ) + gain Δ s`, linear in the claims and the strategy. -/
private noncomputable def testMap (S : Submodule ℝ (linGrowth E)) :
    (Fin (n + 1) → S) × Strategy n E →ₗ[ℝ] linGrowth (Fin (n + 1) → E) where
  toFun a := ⟨⟨fun s ↦ ∑ i, (a.1 i).1.1 (s i) + gain (a.2 ·) s, by unfold gain; fun_prop⟩, by
    choose C hC using fun i ↦ (a.1 i).1.2
    refine ⟨∑ i, |C i| + ∑ j, 2 * ‖a.2 j‖, fun s ↦ ?_⟩
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    · exact (hC i (s i)).trans (mul_le_mul (le_abs_self _)
        (by linarith [norm_le_pi_norm s i]) (by positivity) (abs_nonneg _))
    · refine ((a.2 i _).le_opNorm _).trans ?_
      rw [mul_comm 2, mul_assoc]
      refine mul_le_mul ((a.2 i).norm_coe_le_norm _)
        ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      have h1 := norm_le_pi_norm s i.succ
      have h2 := norm_le_pi_norm s i.castSucc
      linarith⟩
  map_add' a b := by
    ext s
    simp [gain, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    ext s
    simp [gain, Finset.mul_sum, mul_add, mul_sub, Finset.sum_sub_distrib]

/-- The price `∑ᵢ ∫ uᵢ dμᵢ` of the static claims. -/
private noncomputable def price (S : Submodule ℝ (linGrowth E))
    (hμ : ∀ t, Integrable id (μ t : Measure E)) : (Fin (n + 1) → S) × Strategy n E →ₗ[ℝ] ℝ where
  toFun a := ∑ i, ∫ x, (a.1 i).1.1 x ∂(μ i : Measure E)
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_add (linGrowth.integrable (hμ i).norm _) (linGrowth.integrable (hμ i).norm _)
  map_smul' c a := by simp [integral_const_mul, Finset.mul_sum]

private lemma mem_subhedgePrices_iff (hμ : ∀ t, Integrable id (μ t : Measure E)) {p : ℝ} :
    p ∈ subhedgePrices S μ Φ ↔
      ∃ a, (∀ s, (((testMap S a).1 s : ℝ) : EReal) ≤ Φ s) ∧ price S hμ a = p := by
  constructor
  · rintro ⟨u, Δ, hu, hle, rfl⟩
    exact ⟨(fun i ↦ ⟨u i, hu i⟩, Δ), hle, rfl⟩
  · rintro ⟨a, hle, rfl⟩
    exact ⟨fun i ↦ a.1 i, a.2, fun i ↦ (a.1 i).2, hle, rfl⟩

/-- A test function is integrable under a martingale law, with expectation the price of its
claims. -/
private lemma integral_testMap (hμ : ∀ t, Integrable id (μ t : Measure E))
    {P : ProcessLaw (Fin (n + 1)) E} (hP : P ∈ martingaleLaws μ)
    (a : (Fin (n + 1) → S) × Strategy n E) :
    Integrable (fun s ↦ (testMap S a).1 s) P.toMeasure ∧
      ∫ s, (testMap S a).1 s ∂P.toMeasure = price S hμ a := by
  have hu (i) : Integrable (fun s ↦ (a.1 i).1.1 (s i)) P.toMeasure :=
    integrable_eval_of_withMarginals hP.1 i (linGrowth.integrable (hμ i).norm _)
  have hΔ := integrable_and_integral_gain hμ hP a.2
  have hsum := integrable_finsetSum Finset.univ fun i _ ↦ hu i
  refine ⟨hsum.add hΔ.1, ?_⟩
  change ∫ s, (∑ i, (a.1 i).1.1 (s i) + gain (a.2 ·) s) ∂P.toMeasure = _
  rw [integral_add hsum hΔ.1, hΔ.2, add_zero, integral_finsetSum _ fun i _ ↦ hu i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_eval_of_withMarginals hP.1 i _

/-- **Weak duality.** The price of a subhedge is at most the expectation of the payoff under every
martingale law with the given marginals. -/
theorem le_erealIntegral_of_mem_subhedgePrices (hμ : ∀ t, Integrable id (μ t : Measure E))
    {P : ProcessLaw (Fin (n + 1)) E} (hP : P ∈ ProcessLaw.martingaleLaws μ) {p : ℝ}
    (hp : p ∈ subhedgePrices S μ Φ) : (p : EReal) ≤ erealIntegral P.toMeasure Φ := by
  obtain ⟨a, hle, rfl⟩ := (mem_subhedgePrices_iff hμ).1 hp
  have h := integral_testMap hμ hP a
  rw [← h.2, ← erealIntegral_coe h.1]
  exact erealIntegral_mono (ae_of_all _ hle)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A claim above `1 + ‖x‖`, held in a large enough amount at every date, covers any multiple of
`1 + ‖s‖`. -/
private lemma mul_one_add_norm_le_sum {d : linGrowth E} (hd : ∀ x, 1 + ‖x‖ ≤ d.1 x) (C : ℝ)
    (s : Fin (n + 1) → E) : C * (1 + ‖s‖) ≤ ∑ i, |C| * d.1 (s i) := by
  rw [← Finset.mul_sum]
  refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C)
  have h : ‖s‖ ≤ ∑ i, ‖s i‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    Finset.single_le_sum (f := fun i ↦ ‖s i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hd (s i))
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  linarith [n.cast_nonneg (α := ℝ)]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma subhedgePrices_nonempty (hS : IsHedgingClass S μ) {C : ℝ}
    (hC : ∀ s, ((-(C * (1 + ‖s‖)) : ℝ) : EReal) ≤ Φ s) : (subhedgePrices S μ Φ).Nonempty := by
  obtain ⟨d, hd, hd'⟩ := hS.dominates
  refine ⟨_, fun _ ↦ -(|C| • d), 0, fun _ ↦ S.neg_mem (S.smul_mem _ hd), fun s ↦ ?_, rfl⟩
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hC s)
  simpa [gain] using mul_one_add_norm_le_sum hd' C s

/-- The telescoping sum of the increments between two dates. -/
lemma sum_ite_succ_sub (f : Fin (n + 1) → ℝ) {s t : Fin (n + 1)} (hst : s ≤ t) :
    ∑ j : Fin n, (if s ≤ j.castSucc ∧ j.castSucc < t then f j.succ - f j.castSucc else 0)
      = f t - f s := by
  let g (k : ℕ) : ℝ := f ⟨min k n, by omega⟩
  have hg (i : Fin (n + 1)) : g i = f i :=
    congrArg f (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2)))
  have h (j : Fin n) : (if s ≤ j.castSucc ∧ j.castSucc < t then f j.succ - f j.castSucc else 0)
      = if (j : ℕ) ∈ Finset.Ico (s : ℕ) t then g (j + 1) - g j else 0 := by
    rw [← hg j.succ, ← hg j.castSucc]
    simp [Fin.le_def, Fin.lt_def, -Fin.val_fin_le, -Fin.val_fin_lt]
  rw [Finset.sum_congr rfl fun j _ ↦ h j,
    Fin.sum_univ_eq_sum_range fun k ↦ if k ∈ Finset.Ico (s : ℕ) t then g (k + 1) - g k else 0,
    Finset.sum_ite_mem, Finset.inter_eq_right.2, Finset.sum_Ico_sub g hst, hg, hg]
  intro k hk
  rw [Finset.mem_Ico] at hk
  exact Finset.mem_range.2 (by omega)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A position in a product of functions of earlier prices, held from `s` to `t`, is the gain of a
strategy. -/
private lemma exists_gain_eq_prod_mul (F : Finset (Fin (n + 1))) {s t : Fin (n + 1)} (hst : s ≤ t)
    (hF : ∀ i ∈ F, i ≤ s) (g : Fin (n + 1) → E →ᵇ ℝ) (l : E →L[ℝ] ℝ) :
    ∃ Δ : Strategy n E, ∀ x,
      gain (Δ ·) x = (∏ i ∈ F, g i (x i)) * l (x t) - (∏ i ∈ F, g i (x i)) * l (x s) := by
  have h (j : Fin n) : ∃ D : (Iic j.castSucc → E) →ᵇ StrongDual ℝ E, ∀ x : Fin (n + 1) → E,
      D (fun i ↦ x i) =
        if s ≤ j.castSucc ∧ j.castSucc < t then (∏ i ∈ F, g i (x i)) • l else 0 := by
    split_ifs with hj
    · have hF' (i : F) : (i : Fin (n + 1)) ∈ Iic j.castSucc := (hF i i.2).trans hj.1
      let G : (Iic j.castSucc → E) →ᵇ ℝ :=
        ∏ i : F, (g i).compContinuous ⟨fun y ↦ y ⟨i, hF' i⟩, continuous_apply _⟩
      refine ⟨(ContinuousLinearMap.toSpanSingleton ℝ l).compLeftContinuousBounded _ G,
        fun x ↦ ?_⟩
      have hG : G (fun i ↦ x i) = ∏ i ∈ F, g i (x i) := by
        simp [G, ← Finset.prod_coe_sort F]
      simp [hG]
    · exact ⟨0, fun _ ↦ rfl⟩
  choose Δ hΔ using h
  refine ⟨Δ, fun x ↦ ?_⟩
  rw [← mul_sub, ← sum_ite_succ_sub (fun i ↦ l (x i)) hst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  beta_reduce
  rw [hΔ j x]
  split_ifs <;> simp [mul_sub]

/-- A nonnegative combination of a test function and the payoff has a nonnegative price, the payoff
being priced at the supremum of its subhedge prices. -/
private lemma price_add_mul_sSup_nonneg (hμ : IsPeacock μ) (hS : IsHedgingClass S μ)
    (F : linGrowth (Fin (n + 1) → E)) (a : (Fin (n + 1) → S) × Strategy n E) (t : ℝ)
    (ha' : ∀ s, 0 ≤ (testMap S a).1 s + t * F.1 s) :
    0 ≤ price S hμ.integrable_id a + t * sSup (subhedgePrices S μ fun s ↦ (F.1 s : EReal)) := by
  have hμi := hμ.integrable_id
  set D := subhedgePrices S μ fun s ↦ (F.1 s : EReal) with hD
  set p := sSup D with hp
  obtain ⟨P, hP⟩ := nonempty_martingaleLaws hμ
  obtain ⟨C, hC⟩ := F.2
  have hne : D.Nonempty := subhedgePrices_nonempty hS (C := C) fun s ↦
    EReal.coe_le_coe_iff.2 (abs_le.1 (hC s)).1
  have hmem {q : ℝ} : q ∈ D ↔ ∃ a, (∀ s, (testMap S a).1 s ≤ F.1 s) ∧ price S hμi a = q := by
    simp_rw [hD, mem_subhedgePrices_iff hμi, EReal.coe_le_coe_iff]
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hFint : Integrable (fun s ↦ F.1 s) P.toMeasure :=
    linGrowth.integrable (integrable_norm_of_mem_withMarginals hμi hP.1) _
  have hbdd : BddAbove D := ⟨∫ s, F.1 s ∂P.toMeasure, fun q hq ↦ by
    have h := le_erealIntegral_of_mem_subhedgePrices hμi hP hq
    rwa [erealIntegral_coe hFint, EReal.coe_le_coe_iff] at h⟩
  have hpos0 (a) (ha : ∀ s, 0 ≤ (testMap S a).1 s) : 0 ≤ price S hμi a :=
    (integral_testMap hμi hP a).2 ▸ integral_nonneg ha
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : p ≤ (-t)⁻¹ * price S hμi a := csSup_le hne fun q hq ↦ by
      obtain ⟨b, hb, rfl⟩ := hmem.1 hq
      have := hpos0 ((-t)⁻¹ • a - b) fun s ↦ by
        have h1 : F.1 s ≤ (-t)⁻¹ * (testMap S a).1 s := by
          rw [le_inv_mul_iff₀ (neg_pos.2 ht)]
          linarith [ha' s]
        rw [(testMap S).map_sub ((-t)⁻¹ • a) b, (testMap S).map_smul (-t)⁻¹ a]
        exact sub_nonneg.2 ((hb s).trans h1)
      rw [(price S hμi).map_sub ((-t)⁻¹ • a) b, (price S hμi).map_smul (-t)⁻¹ a,
        smul_eq_mul] at this
      linarith
    rw [le_inv_mul_iff₀ (neg_pos.2 ht)] at h
    linarith
  · simpa using hpos0 a fun s ↦ by simpa using ha' s
  · have h : (-t⁻¹) * price S hμi a ≤ p := le_csSup hbdd <| hmem.2 ⟨(-t⁻¹) • a, fun s ↦ by
      have h1 : -(t * F.1 s) ≤ (testMap S a).1 s := by linarith [ha' s]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
      rw [mul_neg, inv_mul_cancel_left₀ ht.ne'] at h2
      rw [map_smul]
      change (-t⁻¹) * (testMap S a).1 s ≤ F.1 s
      linarith, by rw [map_smul, smul_eq_mul]⟩
    rw [neg_mul, neg_le, inv_mul_eq_div, le_div_iff₀ ht] at h
    linarith

/-- M. Riesz's extension theorem along the test functions and the payoff: a positive functional
that prices the claims and takes the value `sSup` of the subhedge prices at the payoff. -/
private lemma exists_functional (hμ : IsPeacock μ) (hS : IsHedgingClass S μ)
    (F : linGrowth (Fin (n + 1) → E)) :
    ∃ L : linGrowth (Fin (n + 1) → E) →ₗ[ℝ] ℝ,
      (∀ G : linGrowth (Fin (n + 1) → E), (∀ s, 0 ≤ G.1 s) → 0 ≤ L G) ∧
      (∀ a, L (testMap S a) = price S hμ.integrable_id a) ∧
      L F = sSup (subhedgePrices S μ fun s ↦ (F.1 s : EReal)) := by
  have hμi := hμ.integrable_id
  set p := sSup (subhedgePrices S μ fun s ↦ (F.1 s : EReal)) with hp
  let l : ((Fin (n + 1) → S) × Strategy n E) × ℝ →ₗ[ℝ] ℝ :=
    (price S hμi).coprod (LinearMap.toSpanSingleton ℝ ℝ p)
  let T : ((Fin (n + 1) → S) × Strategy n E) × ℝ →ₗ[ℝ] linGrowth (Fin (n + 1) → E) :=
    (testMap S).coprod (LinearMap.toSpanSingleton ℝ _ F)
  let K : PointedCone ℝ (linGrowth (Fin (n + 1) → E)) :=
    { carrier := {G | ∀ z, 0 ≤ G.1 z}
      zero_mem' := fun _ ↦ le_rfl
      add_mem' := fun hF hG z ↦ add_nonneg (hF z) (hG z)
      smul_mem' := fun c G hG z ↦ mul_nonneg c.2 (hG z) }
  have hpos (a) (ha : T a ∈ K) : 0 ≤ l a :=
    price_add_mul_sSup_nonneg hμ hS F a.1 a.2 ha
  obtain ⟨d, hd, hd'⟩ := hS.dominates
  obtain ⟨L, hLa, hL⟩ := exists_positive_extension K T l hpos fun G ↦ by
    obtain ⟨C', hC'⟩ := G.2
    refine ⟨((fun _ ↦ |C'| • ⟨d, hd⟩, 0), 0), fun s ↦ ?_⟩
    have h1 := mul_one_add_norm_le_sum hd' C' s
    have h2 := (abs_le.1 (hC' s)).1
    have h3 : (T ((fun _ ↦ |C'| • ⟨d, hd⟩, 0), 0) + G).1 s = ∑ i, |C'| * d.1 (s i) + G.1 s := by
      simp [T, testMap, gain]
    rw [h3]
    linarith
  refine ⟨L, hL, fun a ↦ ?_, ?_⟩
  · simpa [T, l] using hLa (a, 0)
  · simpa [T, l] using hLa (0, 1)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The test function of one claim held at one date. -/
private lemma testMap_single (i : Fin (n + 1)) (f : S) (s : Fin (n + 1) → E) :
    (testMap S (Pi.single i f, 0)).1 s = f.1.1 (s i) := by
  change ∑ j, ((Pi.single i f : Fin (n + 1) → S) j).1.1 (s j) + gain 0 s = _
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp [gain]

omit [FiniteDimensional ℝ E] in
private lemma price_single (hμ : ∀ t, Integrable id (μ t : Measure E)) (i : Fin (n + 1)) (f : S) :
    price S hμ (Pi.single i f, 0) = ∫ x, f.1.1 x ∂(μ i : Measure E) := by
  change ∑ j, ∫ x, ((Pi.single i f : Fin (n + 1) → S) j).1.1 x ∂(μ j : Measure E) = _
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Pi.single_eq_same]

/-- A probability measure with a first moment under which every test function has the price of its
claims is a martingale law with the marginals `μ`. -/
private lemma mem_martingaleLaws_of_integral_testMap (hμ : ∀ t, Integrable id (μ t : Measure E))
    (hS : IsHedgingClass S μ) (π : Measure (Fin (n + 1) → E)) [IsProbabilityMeasure π]
    (hnorm : Integrable (fun s ↦ ‖s‖) π)
    (key : ∀ b, ∫ s, (testMap S b).1 s ∂π = price S hμ b) :
    (⟨π⟩ : ProcessLaw (Fin (n + 1)) E) ∈ martingaleLaws μ := by
  have hmarg : (⟨π⟩ : ProcessLaw (Fin (n + 1)) E) ∈ withMarginals μ := fun i ↦ Subtype.ext <| by
    change π.map (fun s ↦ s i) = μ i
    have hi : AEMeasurable (fun s : Fin (n + 1) → E ↦ s i) π :=
      (measurable_pi_apply i).aemeasurable
    have := (Measure.isProbabilityMeasure_map_iff (μ := π) hi).2 inferInstance
    refine hS.determines i _ ?_ fun f hf ↦ ?_
    · rw [integrable_map_measure aestronglyMeasurable_id hi]
      exact hnorm.mono' (measurable_pi_apply i).aestronglyMeasurable
        (ae_of_all _ fun s ↦ norm_le_pi_norm s i)
    · rw [integral_map hi f.1.continuous.measurable.aestronglyMeasurable,
        ← price_single hμ i ⟨f, hf⟩, ← key]
      simp_rw [testMap_single]
  refine (mem_martingaleLaws_iff hμ).2 ⟨hmarg, fun s t hst G hG g l ↦ ?_⟩
  obtain ⟨Δ, hΔ⟩ := exists_gain_eq_prod_mul G hst (fun i hi ↦ hG hi) g l
  have hint (r : Fin (n + 1)) : Integrable (fun x ↦ (∏ i ∈ G, g i (x i)) * l (x r)) π :=
    integrable_prod_mul G g (l.integrable_comp
      (integrable_eval_of_withMarginals hmarg r (f := id) (hμ r)))
  have h0 : ∫ x, gain (Δ ·) x ∂π = 0 := by
    have h1 (x) : (testMap S (0, Δ)).1 x = gain (Δ ·) x := by simp [testMap]
    have h2 : price S hμ (0, Δ) = 0 := by simp [price]
    simpa only [h1, h2] using key (0, Δ)
  simp_rw [hΔ] at h0
  rwa [integral_sub (hint t) (hint s), sub_eq_zero] at h0

/-- Duality with an optimal law for a continuous payoff of linear growth, for marginals on a
finite-dimensional space with first moments that increase in convex order. The proof is M. Riesz's
extension theorem along the test functions and the payoff. -/
theorem exists_integral_eq_sSup_subhedgePrices (hμ : IsPeacock μ) (hS : IsHedgingClass S μ)
    (F : linGrowth (Fin (n + 1) → E)) :
    ∃ P ∈ ProcessLaw.martingaleLaws μ,
      ∫ s, F.1 s ∂P.toMeasure = sSup (subhedgePrices S μ fun s ↦ (F.1 s : EReal)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hμi := hμ.integrable_id
  obtain ⟨L, hL, hLa, hLF⟩ := exists_functional hμ hS F
  choose u hu hu0 using fun i : Fin (n + 1) ↦ hS.tail i
  let a (k : ℕ) : (Fin (n + 1) → S) × Strategy n E := (fun i ↦ ⟨u i k, (hu i k).1⟩, 0)
  have htail (k : ℕ) (s : Fin (n + 1) → E) :
      (linGrowth.tail (Fin (n + 1) → E) k).1 s ≤ (testMap S (a k)).1 s := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖s i‖) Finset.univ_nonempty
    have hs : ‖s‖ = ‖s i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ hi j (Finset.mem_univ _))
      (norm_le_pi_norm s i)
    have h1 : (linGrowth.tail (Fin (n + 1) → E) k).1 s = (linGrowth.tail E k).1 (s i) := by
      simp [linGrowth.tail, cut, hs]
    have h2 : (testMap S (a k)).1 s = ∑ j, (u j k).1 (s j) := by simp [testMap, gain, a]
    rw [h1, h2]
    exact ((hu i k).2 _).trans (Finset.single_le_sum (f := fun j ↦ (u j k).1 (s j))
      (fun j _ ↦ (tail_nonneg k (s j)).trans ((hu j k).2 _)) (Finset.mem_univ i))
  obtain ⟨π, hπ⟩ := exists_measure_of_positive L hL <|
    squeeze_zero (fun k ↦ hL _ (tail_nonneg k))
      (fun k ↦ (apply_mono_of_nonneg hL (htail k)).trans_eq (hLa _))
      (show Tendsto (fun k ↦ price S hμi (a k)) atTop (𝓝 0) by
        simpa [price, a] using tendsto_finsetSum Finset.univ fun i _ ↦ hu0 i)
  have key (b) : ∫ s, (testMap S b).1 s ∂π = price S hμi b := (hπ _).2.trans (hLa b)
  obtain ⟨e, he, he1⟩ := hS.one_mem
  have h1 (s : Fin (n + 1) → E) : (testMap S (Pi.single 0 ⟨e, he⟩, 0)).1 s = 1 := by
    rw [testMap_single, he1]
  have h2 : price S hμi (Pi.single (0 : Fin (n + 1)) ⟨e, he⟩, 0) = 1 := by
    simp [price_single, he1]
  have hfin : IsFiniteMeasure π := by
    have h := (hπ (testMap S (Pi.single 0 ⟨e, he⟩, 0))).1
    simpa [h1, integrable_const_iff] using h
  have hprob : IsProbabilityMeasure π := by
    have h := key (Pi.single 0 ⟨e, he⟩, 0)
    simp only [h1, h2, integral_const, smul_eq_mul, mul_one] at h
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h⟩
  have hnorm : Integrable (fun s : Fin (n + 1) → E ↦ ‖s‖) π := by
    have h : Integrable (fun s : Fin (n + 1) → E ↦ 1 + ‖s‖) π := (hπ (weight _)).1
    refine (h.sub (integrable_const 1)).congr (ae_of_all _ fun s ↦ ?_)
    simp
  exact ⟨⟨π⟩, mem_martingaleLaws_of_integral_testMap hμi hS π hnorm key, (hπ F).2.trans hLF⟩

/-- On the process laws with fixed marginals on a finite-dimensional space, which have first
moments, the expectation of a continuous path payoff of linear growth is continuous in the law, for
the convergence of finite-dimensional laws. -/
theorem continuousOn_integral_linGrowth
    (hμ : ∀ t, Integrable id (μ t : Measure E)) (F : linGrowth (Fin (n + 1) → E)) :
    ContinuousOn (fun P : ProcessLaw (Fin (n + 1)) E ↦ ∫ s, F.1 s ∂P.toMeasure)
      (ProcessLaw.withMarginals μ) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨C, hC⟩ := F.2
  have hbdd (k : ℕ) (x : Fin (n + 1) → E) : ‖F.1 x * cut k x‖ ≤ |C| * (1 + (k + 1)) := by
    rcases le_total ‖x‖ (k + 1) with h | h
    · rw [norm_mul, Real.norm_of_nonneg (cut_nonneg k x)]
      refine (mul_le_of_le_one_right (norm_nonneg _) (cut_le_one k x)).trans ((hC x).trans ?_)
      exact mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
    · have : cut k x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp only [this, mul_zero, norm_zero]
      positivity
  let g (k : ℕ) : (↥(Finset.univ : Finset (Fin (n + 1))) → E) →ᵇ ℝ :=
    .ofNormedAddCommGroup
      (fun y ↦ F.1 (fun i ↦ y ⟨i, Finset.mem_univ i⟩) *
        cut k (fun i ↦ y ⟨i, Finset.mem_univ i⟩)) (by fun_prop) _ fun _ ↦ hbdd k _
  have hlim : Tendsto (fun k ↦ |C| * ∑ i, ∫ x, (linGrowth.tail E k).1 x ∂(μ i : Measure E))
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_integral_tail (hμ i).norm).const_mul |C|
  refine TendstoUniformlyOn.continuousOn (p := atTop)
    (F := fun k (P : ProcessLaw (Fin (n + 1)) E) ↦
      ∫ s, g k (Finset.univ.restrict s) ∂P.toMeasure) ?_
    (Eventually.of_forall fun k ↦
      (continuous_integral_cylinder _ (g k)).continuousOn).frequently
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
    ((tendsto_order.1 hlim).2 ε hε).mono fun k hk P hP ↦ lt_of_le_of_lt ?_ hk
  have hnorm := integrable_norm_of_mem_withMarginals hμ hP
  have hF := linGrowth.integrable hnorm F
  have hcut : Integrable (fun s ↦ F.1 s * cut k s) P.toMeasure :=
    (integrable_const _).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ (hbdd k))
  have htail (i : Fin (n + 1)) :
      Integrable (fun s ↦ (linGrowth.tail E k).1 (s i)) P.toMeasure :=
    integrable_eval_of_withMarginals hP i (linGrowth.integrable (hμ i).norm _)
  change dist (∫ s, F.1 s ∂P.toMeasure) (∫ s, F.1 s * cut k s ∂P.toMeasure) ≤ _
  simp_rw [dist_eq_norm, ← integral_sub hF hcut, ← integral_eval_of_withMarginals hP]
  rw [← integral_finsetSum _ fun i _ ↦ htail i, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun i _ ↦ htail i).const_mul _)
    (ae_of_all _ fun s ↦ ?_)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖s i‖) Finset.univ_nonempty
  have hs : ‖s‖ = ‖s i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ hi j (Finset.mem_univ _))
    (norm_le_pi_norm s i)
  have h1 := cut_le_one k s
  have htl : (1 + ‖s‖) * (1 - cut k s) ≤ ∑ i, (linGrowth.tail E k).1 (s i) := by
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (f := fun j ↦ (linGrowth.tail E k).1 (s j)) (fun j _ ↦ tail_nonneg k (s j))
      (Finset.mem_univ i))
    simp [linGrowth.tail, cut, hs]
  rw [← mul_one_sub, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htl (abs_nonneg C))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hC s).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (sub_nonneg.2 h1)

/-- **Duality of martingale optimal transport.** For marginals on a finite-dimensional space with
first moments that increase in convex order and a lower semicontinuous payoff bounded below by `-C
(1 + ‖s‖)`, the least expectation over the martingale laws with these marginals is attained and
equals the supremum of the prices of the semistatic subhedges with static claims in a hedging class.
-/
theorem isLeast_erealIntegral_martingaleLaws (hμ : IsPeacock μ) (hS : IsHedgingClass S μ)
    (hΦ : LowerSemicontinuous Φ) {C : ℝ} (hC : ∀ s, ((-(C * (1 + ‖s‖)) : ℝ) : EReal) ≤ Φ s) :
    IsLeast ((fun P : ProcessLaw (Fin (n + 1)) E ↦ erealIntegral P.toMeasure Φ) ''
      ProcessLaw.martingaleLaws μ) (⨆ p ∈ subhedgePrices S μ Φ, (p : EReal)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hμi := hμ.integrable_id
  set V : EReal := ⨆ p ∈ subhedgePrices S μ Φ, (p : EReal) with hV
  have weak (P) (hP : P ∈ martingaleLaws μ) : V ≤ erealIntegral P.toMeasure Φ :=
    iSup₂_le fun p hp ↦ le_erealIntegral_of_mem_subhedgePrices hμi hP hp
  obtain ⟨F, hmono, hlow, hsup⟩ := LowerSemicontinuous.exists_monotone_linGrowth hΦ hC
  have hle (k s) : ((F k).1 s : EReal) ≤ Φ s := hsup s ▸ le_iSup (fun k ↦ ((F k).1 s : EReal)) k
  choose P hP hPeq using fun k ↦ exists_integral_eq_sSup_subhedgePrices hμ hS (F k)
  have hPV (k) : ((∫ s, (F k).1 s ∂(P k).toMeasure : ℝ) : EReal) ≤ V := by
    have hne : (subhedgePrices S μ fun s ↦ ((F k).1 s : EReal)).Nonempty :=
      subhedgePrices_nonempty hS fun s ↦ EReal.coe_le_coe_iff.2 (hlow k s)
    have hsub {q} (hq : q ∈ subhedgePrices S μ fun s ↦ ((F k).1 s : EReal)) : (q : EReal) ≤ V := by
      obtain ⟨u, Δ, hu, h, rfl⟩ := hq
      exact le_iSup₂_of_le _ ⟨u, Δ, hu, fun s ↦ (h s).trans (hle k s), rfl⟩ le_rfl
    rw [hPeq]
    induction hv : V with
    | bot =>
      obtain ⟨q, hq⟩ := hne
      exact absurd (le_bot_iff.1 (hv ▸ hsub hq)) (EReal.coe_ne_bot q)
    | top => exact le_top
    | coe v =>
      exact EReal.coe_le_coe_iff.2 (csSup_le hne fun q hq ↦ EReal.coe_le_coe_iff.1 (hv ▸ hsub hq))
  have hint {Q} (hQ : Q ∈ martingaleLaws μ) (k) :
      Integrable (fun s ↦ (F k).1 s) Q.toMeasure :=
    linGrowth.integrable (integrable_norm_of_mem_withMarginals hμi hQ.1) _
  let K (k : ℕ) := martingaleLaws μ ∩
    (fun Q ↦ ((∫ s, (F k).1 s ∂Q.toMeasure : ℝ) : EReal)) ⁻¹' Iic V
  have hcomp := isCompact_martingaleLaws hμi
  have hclosed (k) : IsClosed (K k) := by
    have h : ContinuousOn (fun Q : ProcessLaw (Fin (n + 1)) E ↦ ∫ s, (F k).1 s ∂Q.toMeasure)
        (martingaleLaws μ) := (continuousOn_integral_linGrowth hμi (F k)).mono fun _ h ↦ h.1
    exact (continuous_coe_real_ereal.comp_continuousOn h).preimage_isClosed_of_isClosed
      hcomp.isClosed isClosed_Iic
  obtain ⟨Q, hQ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun k Q hQ ↦ ⟨hQ.1, le_trans (EReal.coe_le_coe_iff.2
      (integral_mono (hint hQ.1 k) (hint hQ.1 (k + 1)) fun s ↦ hmono s k.le_succ)) hQ.2⟩)
    (fun k ↦ ⟨P k, hP k, hPV k⟩) (hcomp.of_isClosed_subset (hclosed 0) inter_subset_left) hclosed
  rw [mem_iInter] at hQ
  have hQm := (hQ 0).1
  have hQV : erealIntegral Q.toMeasure Φ ≤ V := by
    induction hv : V with
    | bot => exact absurd (le_bot_iff.1 (hv ▸ (hQ 0).2)) (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe v =>
      refine erealIntegral_le_of_monotone (hint hQm) (ae_of_all _ hmono)
        (fun k ↦ EReal.coe_le_coe_iff.1 (hv ▸ (hQ k).2)) (ae_of_all _ fun s c hc ↦ ?_)
      exact hsup s ▸ iSup_le fun k ↦ EReal.coe_le_coe_iff.2 (hc k)
  refine ⟨⟨Q, hQm, le_antisymm hQV (weak Q hQm)⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact weak R hR

/-! ### The upper bound -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A position superhedges `Φ` exactly when the opposite position subhedges `-Φ`. -/
theorem mem_superhedgePrices_iff {p : ℝ} :
    p ∈ superhedgePrices S μ Φ ↔ -p ∈ subhedgePrices S μ fun s ↦ -Φ s := by
  have hneg (Δ : Strategy n E) (s : Fin (n + 1) → E) : gain ((-Δ) ·) s = -gain (Δ ·) s := by
    simp [gain]
  have key {q : ℝ} {Ψ : (Fin (n + 1) → E) → EReal} {u : Fin (n + 1) → linGrowth E}
      {Δ : Strategy n E} (hu : ∀ i, u i ∈ S)
      (hq : q = ∑ i, ∫ x, (u i).1 x ∂(μ i : Measure E)) :
      (∀ i, (-u) i ∈ S) ∧ -q = ∑ i, ∫ x, ((-u) i).1 x ∂(μ i : Measure E) ∧
        ∀ s, ∑ i, ((-u) i).1 (s i) + gain ((-Δ) ·) s = -(∑ i, (u i).1 (s i) + gain (Δ ·) s) :=
    ⟨fun i ↦ S.neg_mem (hu i), by simp [hq, integral_neg, Finset.sum_neg_distrib], fun s ↦ by
      rw [hneg]; simp [Finset.sum_neg_distrib]; ring⟩
  constructor
  · rintro ⟨u, Δ, hu, hle, hp⟩
    obtain ⟨h1, h2, h3⟩ := key (Ψ := Φ) (Δ := Δ) hu hp
    refine ⟨-u, -Δ, h1, fun s ↦ ?_, h2⟩
    rw [h3, EReal.coe_neg]
    exact EReal.neg_le_neg_iff.2 (hle s)
  · rintro ⟨u, Δ, hu, hle, hp⟩
    obtain ⟨h1, h2, h3⟩ := key (Ψ := Φ) (Δ := Δ) hu hp
    refine ⟨-u, -Δ, h1, fun s ↦ ?_, by simpa using h2⟩
    rw [h3, EReal.coe_neg]
    exact EReal.le_neg_of_le_neg (hle s)

/-- **Weak duality for the upper bound.** The expectation of the payoff under every martingale law
with the given marginals is at most the price of a superhedge. -/
theorem erealIntegral_le_of_mem_superhedgePrices (hμ : ∀ t, Integrable id (μ t : Measure E))
    {P : ProcessLaw (Fin (n + 1)) E} (hP : P ∈ ProcessLaw.martingaleLaws μ) {p : ℝ}
    (hp : p ∈ superhedgePrices S μ Φ) : erealIntegral P.toMeasure Φ ≤ p := by
  have h := le_erealIntegral_of_mem_subhedgePrices hμ hP (mem_superhedgePrices_iff.1 hp)
  exact EReal.neg_le_neg_iff.1 (by simpa using h.trans (erealIntegral_neg_le _ _))

/-- **Duality for the upper bound.** For marginals on a finite-dimensional space with first moments
that increase in convex order and an upper semicontinuous payoff bounded above by `C (1 + ‖s‖)`,
the greatest expectation over the martingale laws with these marginals is attained and equals the
infimum of the prices of the semistatic superhedges. -/
theorem isGreatest_erealIntegral_martingaleLaws (hμ : IsPeacock μ) (hS : IsHedgingClass S μ)
    (hΦ : UpperSemicontinuous Φ) {C : ℝ} (hC : ∀ s, Φ s ≤ ((C * (1 + ‖s‖) : ℝ) : EReal)) :
    IsGreatest ((fun P : ProcessLaw (Fin (n + 1)) E ↦ erealIntegral P.toMeasure Φ) ''
      ProcessLaw.martingaleLaws μ) (⨅ p ∈ superhedgePrices S μ Φ, (p : EReal)) := by
  have hlsc : LowerSemicontinuous fun s ↦ -Φ s := fun s y hy ↦
    (hΦ s (-y) (EReal.lt_neg_comm.1 hy)).mono fun z hz ↦ EReal.lt_neg_comm.1 hz
  have hfin (P : ProcessLaw (Fin (n + 1)) E) (hP : P ∈ ProcessLaw.martingaleLaws μ) :
      ∫⁻ s, (Φ s).toENNReal ∂P.toMeasure ≠ ∞ := by
    have hi (i : Fin (n + 1)) : Integrable (fun s : Fin (n + 1) → E ↦ ‖s i‖) P.toMeasure :=
      (hP.2.integrable i).norm
    have hw : Integrable (fun s : Fin (n + 1) → E ↦ |C| * (1 + ∑ i, ‖s i‖)) P.toMeasure :=
      ((integrable_const 1).add (integrable_finsetSum _ fun i _ ↦ hi i)).const_mul _
    refine ((lintegral_mono fun s ↦ ?_).trans_lt hw.lintegral_lt_top).ne
    rw [← EReal.real_coe_toENNReal]
    refine EReal.toENNReal_le_toENNReal ((hC s).trans (EReal.coe_le_coe_iff.2 ?_))
    have h1 : ‖s‖ ≤ ∑ i, ‖s i‖ := (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun i ↦
        Finset.single_le_sum (f := fun i ↦ ‖s i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
  have hneg (P : ProcessLaw (Fin (n + 1)) E) (hP : P ∈ ProcessLaw.martingaleLaws μ) :
      erealIntegral P.toMeasure (fun s ↦ -Φ s) = -erealIntegral P.toMeasure Φ :=
    erealIntegral_neg (hfin P hP)
  have h := isLeast_erealIntegral_martingaleLaws hμ hS hlsc (C := C) fun s ↦ by
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.2 (hC s)
  have hval : (⨆ p ∈ subhedgePrices S μ fun s ↦ -Φ s, (p : EReal)) =
      -⨅ p ∈ superhedgePrices S μ Φ, (p : EReal) := by
    refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (EReal.neg_le.1 (le_iInf₂ fun p hp ↦ ?_))
    · refine EReal.le_neg_of_le_neg (iInf₂_le_of_le (-p) ?_ (by simp))
      exact mem_superhedgePrices_iff.2 (by simpa using hp)
    · refine EReal.neg_le.1 (le_iSup₂_of_le (-p) (mem_superhedgePrices_iff.1 hp) (by simp))
  rw [hval] at h
  obtain ⟨⟨P, hP, hPv⟩, hlow⟩ := h
  refine ⟨⟨P, hP, ?_⟩, ?_⟩
  · exact neg_injective ((hneg P hP).symm.trans hPv)
  · rintro _ ⟨Q, hQ, rfl⟩
    exact EReal.neg_le_neg_iff.1 ((hlow ⟨Q, hQ, rfl⟩).trans_eq (hneg Q hQ))

end MartingaleTransport

end MathFinLib
