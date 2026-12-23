/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Martingales.Kellerer.CutMinimiser
public import MathFinLib.Probability.Martingales.MarkovMartingale
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas

/-!
# A Markov law in every compact family stable under pasting

A compact family of laws of processes on `[0, 1]` with fixed marginals, equicontinuous in
probability and stable under pasting at every date, contains a law that is Markov for its raw
filtration.

The proof has three steps.

* **Density.** Zorn's lemma gives a minimal compact subfamily `K` stable under pasting. For a
  payoff `f(X_t)` and `ε > 0`, the laws of `K` whose gap is at most `ε` at every date
  (`ProcessLaw.exists_forall_gap_le`) are dense in `K`: the limit points common to all payoffs and
  all `ε` form a compact family stable under pasting, which is `K` by minimality.
* **Category.** For dates `s ≤ t` and a rational level `q`, the laws for which the value at some
  date of `[s, t]` forecasts `f(X_t)` with mean square at most `q` form a closed set. Under a law
  that is on the boundary of none of these sets, the past of `s` forecasts no better than the value
  at any date of `[s, t]`. The boundaries have empty interior, so by Baire's theorem one law of `K`
  avoids them all for countably many `s`, `t` and `f`.
* **Passage to all dates and payoffs.** The forecast from the raw past is left continuous in the
  date, the payoffs are continuous in mean in `t`, and a monotone class argument reaches all bounded
  Borel payoffs.

The space of laws need not be metrizable.

## Main results

* `ProcessLaw.exists_isMarkovProcess_mem`: selection of a Markov law by pasting.

## References

* [Z. Liu, *A multidimensional Kellerer theorem for the raw natural
  filtration*][Liu2026Kellerer], Lemma 4.1 and Theorem 2.1

## Tags

Markov process, raw filtration, pasting, Baire category, monotone class, MSC 60J25, MSC 60G44
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval

namespace MathFinLib

/-! ### Payoffs for which two informations give the same forecast -/

section Agree

variable {Ω E : Type*} {m m' mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z Z' : Ω → ℝ}

/-- `m` and `m'` give the same conditional expectation of `Z`. -/
private def Agree (P : Measure Ω) (m m' : MeasurableSpace Ω) (Z : Ω → ℝ) : Prop :=
  P[Z | m'] =ᵐ[P] P[Z | m]

private lemma Agree.add (h : Agree P m m' Z) (h' : Agree P m m' Z') (hZ : Integrable Z P)
    (hZ' : Integrable Z' P) : Agree P m m' (Z + Z') :=
  (condExp_add hZ hZ' m').trans ((EventuallyEq.add h h').trans (condExp_add hZ hZ' m).symm)

private lemma Agree.const_smul (h : Agree P m m' Z) (c : ℝ) : Agree P m m' (c • Z) :=
  (condExp_smul c Z m').trans ((EventuallyEq.const_smul h c).trans (condExp_smul c Z m).symm)

private lemma Agree.of_measurable [IsProbabilityMeasure P] (hm : m ≤ m') (hm' : m' ≤ mΩ)
    (hZ : Measurable[m] Z) (hi : Integrable Z P) : Agree P m m' Z := by
  rw [Agree, condExp_of_stronglyMeasurable (hm.trans hm') hZ.stronglyMeasurable hi,
    condExp_of_stronglyMeasurable hm' (hZ.mono hm le_rfl).stronglyMeasurable hi]

/-- The payoffs on which two informations agree are closed in `L¹`. -/
private lemma Agree.of_forall_approx (hZ : Integrable Z P)
    (h : ∀ ε > 0, ∃ Z', Integrable Z' P ∧ Agree P m m' Z' ∧ ∫ ω, |Z ω - Z' ω| ∂P ≤ ε) :
    Agree P m m' Z := by
  have h0 : ∫ ω, |(P[Z | m'] - P[Z | m]) ω| ∂P = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (integral_nonneg fun _ ↦ abs_nonneg _)
    obtain ⟨Z', hZ', hA, hε'⟩ := h (ε / 2) (half_pos hε)
    calc ∫ ω, |(P[Z | m'] - P[Z | m]) ω| ∂P
        ≤ ∫ ω, (|(P[Z - Z' | m']) ω| + |(P[Z - Z' | m]) ω|) ∂P := by
          refine integral_mono_ae (integrable_condExp.sub integrable_condExp).abs
            (integrable_condExp.abs.add integrable_condExp.abs) ?_
          filter_upwards [condExp_sub hZ hZ' m', condExp_sub hZ hZ' m, hA] with ω h1 h2 h3
          rw [h1, h2, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h3]
          simpa using abs_sub (P[Z | m'] ω - P[Z' | m] ω) (P[Z | m] ω - P[Z' | m] ω)
      _ = ∫ ω, |(P[Z - Z' | m']) ω| ∂P + ∫ ω, |(P[Z - Z' | m]) ω| ∂P :=
          integral_add integrable_condExp.abs integrable_condExp.abs
      _ ≤ 0 + ε := by
          have h1 := integral_abs_condExp_le (μ := P) (m := m') (Z - Z')
          have h2 := integral_abs_condExp_le (μ := P) (m := m) (Z - Z')
          simp only [Pi.sub_apply] at h1 h2 hε' ⊢
          linarith
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
    (integrable_condExp.sub integrable_condExp).abs] at h0
  filter_upwards [h0] with ω hω
  exact sub_eq_zero.1 (abs_eq_zero.1 hω)

/-- Two informations that agree on uniformly bounded payoffs agree on their pointwise limit. -/
private lemma Agree.of_tendsto [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hY : ∀ n, Measurable (Y n)) (hC : ∀ n ω, |Y n ω| ≤ C) (hA : ∀ n, Agree P m m' (Y n))
    (hlim : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) : Agree P m m' Z := by
  have hZm : Measurable Z := measurable_of_tendsto_metrizable hY (tendsto_pi_nhds.2 hlim)
  have hZC ω : |Z ω| ≤ C := le_of_tendsto (hlim ω).abs (.of_forall fun n ↦ hC n ω)
  have h0 : Tendsto (fun n ↦ ∫ ω, |Z ω - Y n ω| ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C + C)
      (fun n ↦ (hZm.sub (hY n)).aestronglyMeasurable.norm) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · simpa using (abs_sub _ _).trans (add_le_add (hZC ω) (hC n ω))
    · simpa using ((hlim ω).const_sub (Z ω)).abs
  rw [integral_zero] at h0
  refine .of_forall_approx (.of_bound hZm.aestronglyMeasurable C (.of_forall hZC)) fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (h0.eventually_le_const hε).exists
  exact ⟨Y n, .of_bound (hY n).aestronglyMeasurable C (.of_forall (hC n)), hA n, hn⟩

/-- A monotone class argument: agreement on the sets of a π-system passes to all bounded
measurable functions. -/
private lemma Agree.comp_of_piSystem [IsProbabilityMeasure P] (hm : m ≤ mΩ) (hm' : m' ≤ mΩ)
    [mE : MeasurableSpace E] {X : Ω → E} (hX : Measurable X) {S : Set (Set E)}
    (hS : mE = MeasurableSpace.generateFrom S) (hπ : IsPiSystem S)
    (hA : ∀ C ∈ S, Agree P m m' fun ω ↦ C.indicator 1 (X ω)) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Agree P m m' fun ω ↦ f (X ω) := by
  have hone_le (B : Set E) (x : E) : |B.indicator (1 : E → ℝ) x| ≤ 1 := by
    by_cases h : x ∈ B <;> simp [indicator, h]
  have hint {B : Set E} (hB : MeasurableSet B) :
      Integrable (fun ω ↦ B.indicator (1 : E → ℝ) (X ω)) P :=
    .of_bound ((measurable_one.indicator hB).comp hX).aestronglyMeasurable 1
      (.of_forall fun ω ↦ hone_le B _)
  have hone : Agree P m m' (1 : Ω → ℝ) := by
    have h (n : MeasurableSpace Ω) (hn : n ≤ mΩ) : P[(1 : Ω → ℝ) | n] = 1 := condExp_const hn 1
    rw [Agree, h m hm, h m' hm']
  have hset (B : Set E) (hB : MeasurableSet B) :
      Agree P m m' fun ω ↦ B.indicator (1 : E → ℝ) (X ω) := by
    induction B, hB using MeasurableSpace.induction_on_inter hS hπ with
    | empty => simp [Agree]
    | basic B hB => exact hA B hB
    | compl B hB h =>
      have : (fun ω ↦ Bᶜ.indicator (1 : E → ℝ) (X ω)) =
          1 + (-1 : ℝ) • fun ω ↦ B.indicator (1 : E → ℝ) (X ω) := by
        ext ω; by_cases h : X ω ∈ B <;> simp [h]
      rw [this]
      exact hone.add (h.const_smul _) (integrable_const 1) ((hint hB).smul _)
    | iUnion B hd hB h =>
      have hsum (n : ℕ) : (fun ω ↦ (⋃ i ∈ Finset.range n, B i).indicator (1 : E → ℝ) (X ω)) =
          ∑ i ∈ Finset.range n, fun ω ↦ (B i).indicator (1 : E → ℝ) (X ω) := by
        ext ω
        rw [Finset.indicator_biUnion_apply _ _ fun i _ j _ hij ↦ hd hij, Finset.sum_apply]
      refine .of_tendsto (C := 1)
        (Y := fun n ω ↦ (⋃ i ∈ Finset.range n, B i).indicator (1 : E → ℝ) (X ω))
        (fun n ↦ (measurable_one.indicator (Finset.measurableSet_biUnion _ fun i _ ↦ hB i)).comp hX)
        (fun n ω ↦ hone_le _ _) (fun n ↦ ?_)
        fun ω ↦ ((tendsto_indicator_biUnion_finset B 1 (X ω)).comp tendsto_finset_range).mono_right
          (pure_le_nhds _)
      rw [hsum]
      induction n with
      | zero => simp [Agree]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        exact ih.add (h n) (integrable_finsetSum' _ fun i _ ↦ hint (hB i)) (hint (hB n))
  have hsimple (g : SimpleFunc E ℝ) : Agree P m m' fun ω ↦ g (X ω) := by
    induction g using SimpleFunc.induction with
    | const c hB =>
      convert (hset _ hB).const_smul c using 1
      ext ω
      simp [indicator, piecewise]
    | @add g g' _ h h' =>
      exact h.add h' (SimpleFunc.integrable_of_isFiniteMeasure (g.comp X hX))
        (SimpleFunc.integrable_of_isFiniteMeasure (g'.comp X hX))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  exact .of_tendsto (Y := fun n ω ↦ hf.stronglyMeasurable.approxBounded (max C 0) n (X ω))
    (fun n ↦ (SimpleFunc.measurable _).comp hX)
    (fun n ω ↦ hf.stronglyMeasurable.norm_approxBounded_le hC0 n (X ω))
    (fun n ↦ hsimple _) fun ω ↦ hf.stronglyMeasurable.tendsto_approxBounded_of_norm_le
      ((hC _).trans (le_max_left _ _))

end Agree

/-! ### Countably many payoffs -/

section Test

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]

/-- A Lipschitz approximation of the indicator of a closed set that is the complement of finitely
many sets of a countable basis. -/
private noncomputable def test (i : Finset (TopologicalSpace.countableBasis E) × ℕ) (x : E) : ℝ :=
  thickenedIndicator (Nat.one_div_pos_of_nat (α := ℝ) (n := i.2)) {x | ∀ b ∈ i.1, x ∉ b.1} x

private lemma exists_lipschitzWith_test (i : Finset (TopologicalSpace.countableBasis E) × ℕ) :
    ∃ L, LipschitzWith L (test i) :=
  ⟨_, NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator _ _)⟩

private lemma abs_test_le (i : Finset (TopologicalSpace.countableBasis E) × ℕ) (x : E) :
    |test i x| ≤ 1 := by
  rw [test, NNReal.abs_eq]
  exact_mod_cast thickenedIndicator_le_one _ _ x

/-- Two informations that agree on the countably many test payoffs of `X` agree on all its bounded
Borel payoffs. -/
private lemma Agree.comp_of_test [mE : MeasurableSpace E] [BorelSpace E] {Ω : Type*}
    {m m' mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (hm' : m' ≤ mΩ) {X : Ω → E} (hX : Measurable X)
    (hA : ∀ i, Agree P m m' fun ω ↦ test i (X ω)) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Agree P m m' fun ω ↦ f (X ω) := by
  classical
  let D (F : Finset (TopologicalSpace.countableBasis E)) : Set E := {x | ∀ b ∈ F, x ∉ b.1}
  have hD F : IsClosed (D F) := by
    simp only [D, ofPred_forall]
    exact isClosed_biInter fun b _ ↦
      (TopologicalSpace.isOpen_of_mem_countableBasis b.2).isClosed_compl
  refine .comp_of_piSystem hm hm' hX (S := range D) (le_antisymm ?_ ?_) ?_ ?_ hf hC
  · rw [BorelSpace.measurable_eq (α := E),
      (TopologicalSpace.isBasis_countableBasis E).borel_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le fun b hb ↦ ?_
    have : b = (D {⟨b, hb⟩})ᶜ := by ext; simp [D, hb]
    rw [this]
    exact (MeasurableSpace.measurableSet_generateFrom (mem_range_self _)).compl
  · exact MeasurableSpace.generateFrom_le fun _ ⟨F, hF⟩ ↦ hF ▸ (hD F).measurableSet
  · rintro _ ⟨F, rfl⟩ _ ⟨F', rfl⟩ -
    exact ⟨F ∪ F', by ext; simp [D, or_imp, forall_and]⟩
  · rintro _ ⟨F, rfl⟩
    refine .of_tendsto (Y := fun n ω ↦ test (F, n) (X ω)) (C := 1) (fun n ↦ ?_)
      (fun n ω ↦ abs_test_le _ _) (fun n ↦ hA _) fun ω ↦ ?_
    · obtain ⟨L, hL⟩ := exists_lipschitzWith_test (E := E) (F, n)
      exact hL.continuous.measurable.comp hX
    · have := (NNReal.continuous_coe.tendsto _).comp (tendsto_pi_nhds.1
        (thickenedIndicator_tendsto_indicator_closure (fun n ↦ Nat.one_div_pos_of_nat (n := n))
          tendsto_one_div_add_atTop_nhds_zero_nat (D F)) (X ω))
      rwa [(hD F).closure_eq, NNReal.coe_indicator] at this

end Test

namespace ProcessLaw

variable {E : Type*} [MeasurableSpace E]

private lemma measurable_payoff {f : E → ℝ} (hf : Measurable f) {S : Set I} {t : I} (ht : t ∈ S) :
    Measurable[coordSigma E S] fun ω : I → E ↦ f (ω t) :=
  hf.comp (measurable_eval_coordSigma ht)

variable [MetricSpace E] [SecondCountableTopology E] [BorelSpace E]
  {μ : I → ProbabilityMeasure E} {K : Set (ProcessLaw I E)}

/-! ### The forecasts from one value over an interval of dates -/

/-- The mean variation of a Lipschitz payoff over a short time is small, uniformly in the law. -/
private lemma exists_integral_abs_sub_le (hcont : EquicontinuousInProbability K) {L : ℝ≥0}
    {g : E → ℝ} (hg : LipschitzWith L g) (hb : ∀ x, |g x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ P ∈ K, ∀ u v : I, dist u v < δ →
      ∫ ω, |g (ω u) - g (ω v)| ∂P.toMeasure ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := hcont (ε / (2 * (L + 1))) (by positivity) (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨δ, hδ, fun P hP u v huv ↦ ?_⟩
  have hgm : Measurable g := hg.continuous.measurable
  set A : Set (I → E) := {ω | ε / (2 * (L + 1)) ≤ dist (ω u) (ω v)}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    ((measurable_pi_apply u).dist (measurable_pi_apply v))
  have hPA : P.toMeasure.real A ≤ ε / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (h P hP u v huv)
  have hi : Integrable (A.indicator fun _ ↦ (2 : ℝ)) P.toMeasure :=
    (integrable_const _).indicator hA
  have hle (ω : I → E) : |g (ω u) - g (ω v)| ≤ ε / 2 + A.indicator (fun _ ↦ 2) ω := by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      linarith [abs_sub (g (ω u)) (g (ω v)), hb (ω u), hb (ω v)]
    · rw [indicator_of_notMem hω, add_zero]
      have h1 : dist (ω u) (ω v) ≤ ε / (2 * (L + 1)) := (not_le.1 hω).le
      calc |g (ω u) - g (ω v)| ≤ L * dist (ω u) (ω v) := hg.dist_le_mul _ _
        _ ≤ (L + 1) * (ε / (2 * (L + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp
  calc ∫ ω, |g (ω u) - g (ω v)| ∂P.toMeasure
      ≤ ∫ ω, (ε / 2 + A.indicator (fun _ ↦ 2) ω) ∂P.toMeasure :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) ((integrable_const _).add hi)
          (.of_forall hle)
    _ = ε / 2 + P.toMeasure.real A * 2 := by
        rw [integral_add (integrable_const _) hi, integral_indicator_const _ hA]
        simp
    _ ≤ ε := by linarith

variable [CompleteSpace E]

/-- The forecast from one value is jointly lower semicontinuous in the law and the date, so the
laws for which some date of an interval gives a forecast below a level form a closed set. -/
private lemma isClosed_exists_forecast_le (hKμ : K ⊆ withMarginals μ)
    (hcont : EquicontinuousInProbability K) (s t : I) {f : E → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (c : ℝ) :
    IsClosed {P : K | ∃ u ∈ Icc s t,
      forecast P.1.toMeasure (coordSigma E {u}) (fun ω ↦ f (ω t)) ≤ c} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro P hP
  refine Filter.mem_of_superset (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (Q : K) u ↦ c < forecast Q.1.toMeasure (coordSigma E {u}) fun ω ↦ f (ω t))
    fun u hu ↦ ?_) fun Q hQ ⟨u, hu, hle⟩ ↦ (hQ u hu).not_ge hle
  have hZ : Measurable fun ω : I → E ↦ f (ω t) := hf.comp (measurable_pi_apply t)
  obtain ⟨a, ha, hPa⟩ : ∃ a > 0,
      c + 4 * a < forecast P.1.toMeasure (coordSigma E {u}) fun ω ↦ f (ω t) := by
    have : c < forecast P.1.toMeasure (coordSigma E {u}) fun ω ↦ f (ω t) :=
      not_le.1 fun h ↦ hP ⟨u, hu, h⟩
    exact ⟨(forecast P.1.toMeasure (coordSigma E {u}) (fun ω ↦ f (ω t)) - c) / 5, by linarith,
      by linarith⟩
  -- a Lipschitz predictor that is nearly optimal at `(P, u)`
  obtain ⟨L, g, hg, hgb, hge⟩ := exists_lipschitz_forecast P.1 u hZ (fun _ ↦ hb _) ha
  have hgm : Measurable g := hg.continuous.measurable
  let G (v : I) (ω : I → E) : ℝ := 2 * g (ω v) * f (ω t) - g (ω v) ^ 2
  have hint (Q : ProcessLaw I E) (v : I) {k : E → ℝ} (hk : Measurable k) (hkb : ∀ x, |k x| ≤ 1)
      (w : I) : Integrable (fun ω ↦ g (ω v) * k (ω w)) Q.toMeasure :=
    .of_bound ((hgm.comp (measurable_pi_apply v)).mul
      (hk.comp (measurable_pi_apply w))).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← one_mul 1]
        exact mul_le_mul (hgb _) (hkb _) (abs_nonneg _) zero_le_one)
  have hG (Q : ProcessLaw I E) (v : I) : Integrable (G v) Q.toMeasure := by
    simp only [G, mul_assoc, sq]
    exact ((hint Q v hf hb t).const_mul 2).sub (hint Q v hgm hgb v)
  -- its score is continuous in the law
  have hcts : Continuous fun Q : K ↦ ∫ ω, G u ω ∂Q.1.toMeasure := by
    have h1 {k : E → ℝ} (hk : Measurable k) (hkb : ∀ x, |k x| ≤ 1) (w : I) :
        Continuous fun Q : K ↦ ∫ ω, g (ω u) * k (ω w) ∂Q.1.toMeasure :=
      continuousOn_iff_continuous_domRestrict.1 ((continuousOn_integral_cylinder_mul μ {u}
        (.ofNormedAddCommGroup (fun x ↦ g (x ⟨u, Finset.mem_singleton_self u⟩))
          (hg.continuous.comp (continuous_apply _)) 1 fun _ ↦ hgb _) w hk ⟨1, hkb⟩).mono hKμ)
    refine (((h1 hf hb t).const_mul 2).sub (h1 hgm hgb u)).congr fun Q ↦ ?_
    simp only [G, mul_assoc, sq]
    rw [integral_sub ((hint Q.1 u hf hb t).const_mul 2) (hint Q.1 u hgm hgb u),
      integral_const_mul]
    rfl
  -- and it moves little with the date, uniformly in the law
  obtain ⟨δ, hδ, hδK⟩ := exists_integral_abs_sub_le hcont hg hgb (ε := a / 4) (by positivity)
  have h1 : ∀ᶠ Q : K in 𝓝 P, c + 2 * a < ∫ ω, G u ω ∂Q.1.toMeasure :=
    hcts.continuousAt.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ v in 𝓝 u, dist u v < δ := by
    simp_rw [dist_comm u]
    exact Metric.ball_mem_nhds u hδ
  filter_upwards [h1.prod_inl_nhds u, h2.prod_inr_nhds P] with ⟨Q, v⟩ hQ hv
  have h2 := hδK Q.1 Q.2 u v hv
  have h3 : ∫ ω, G u ω ∂Q.1.toMeasure ≤
      ∫ ω, G v ω ∂Q.1.toMeasure + 4 * ∫ ω, |g (ω u) - g (ω v)| ∂Q.1.toMeasure := by
    have hi : Integrable (fun ω ↦ |g (ω u) - g (ω v)|) Q.1.toMeasure :=
      .of_bound ((hgm.comp (measurable_pi_apply u)).sub
        (hgm.comp (measurable_pi_apply v))).aestronglyMeasurable.norm 2 (.of_forall fun ω ↦ by
          simpa using (abs_sub _ _).trans
            ((add_le_add (hgb (ω u)) (hgb (ω v))).trans_eq one_add_one_eq_two))
    rw [← integral_const_mul, ← integral_add (hG _ _) (hi.const_mul 4)]
    refine integral_mono (hG _ _) ((hG _ _).add (hi.const_mul 4)) fun ω ↦ ?_
    have h3 : |2 * f (ω t) - g (ω u) - g (ω v)| ≤ 4 := by
      have := abs_le.1 (hb (ω t))
      have := abs_le.1 (hgb (ω u))
      have := abs_le.1 (hgb (ω v))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := (le_abs_self _).trans
      (abs_mul (g (ω u) - g (ω v)) (2 * f (ω t) - g (ω u) - g (ω v))).le
    have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (g (ω u) - g (ω v)))
    dsimp only [G]
    linarith
  have h4 := integral_test_le_forecast (P := Q.1.toMeasure) (coordSigma_le {v}) hZ
    (fun _ ↦ hb _) (measurable_payoff hgm rfl) ⟨1, fun _ ↦ hgb _⟩
  dsimp only [G] at hQ h3 h4 ⊢
  linarith

/-- **Category.** If the laws of `K` with small gaps are dense for every payoff, one law of `K`
satisfies, for countably many `s`, `t` and `f`: the past of `s` forecasts `f` at `t` no better than
the value at any single date of `[s, t]`. -/
private lemma exists_forall_forecast_le (hK : IsCompact K) (hne : K.Nonempty)
    (hKμ : K ⊆ withMarginals μ) (hcont : EquicontinuousInProbability K)
    (hdense : ∀ (t : I) (f : E → ℝ), Measurable f → (∀ x, |f x| ≤ 1) → ∀ ε > 0,
      K ⊆ closure {P ∈ K | ∀ u ≤ t, gap P u t f ≤ ε})
    {τ : Type*} [Countable τ] (s t : τ → I) (f : τ → E → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, |f i x| ≤ 1) :
    ∃ P ∈ K, ∀ i, ∀ u ∈ Icc (s i) (t i),
      forecast P.toMeasure (coordSigma E (Iic (s i))) (fun ω ↦ f i (ω (t i))) ≤
        forecast P.toMeasure (coordSigma E {u}) (fun ω ↦ f i (ω (t i))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hne.to_subtype
  let C (i : τ) (q : ℚ) : Set K := {P | ∃ u ∈ Icc (s i) (t i),
    forecast P.1.toMeasure (coordSigma E {u}) (fun ω ↦ f i (ω (t i))) ≤ q}
  have hC i q : IsClosed (C i q) := isClosed_exists_forecast_le hKμ hcont _ _ (hf i) (hb i) _
  obtain ⟨P, hP⟩ := (dense_iInter_of_isOpen (f := fun p : τ × ℚ ↦ (frontier (C p.1 p.2))ᶜ)
    (fun p ↦ isClosed_frontier.isOpen_compl) fun p ↦
      interior_eq_empty_iff_dense_compl.1 (interior_frontier (hC _ _))).nonempty
  refine ⟨P, P.2, fun i u hu ↦ not_lt.1 fun hlt ↦ ?_⟩
  obtain ⟨q, hq, hlt⟩ := exists_rat_btwn hlt
  obtain ⟨q', hqq', hlt⟩ := exists_rat_btwn hlt
  have hPC : P ∈ interior (C i q) := by
    by_contra h
    exact mem_iInter.1 hP (i, q) ((hC i q).frontier_eq ▸ ⟨⟨u, hu, hq.le⟩, h⟩)
  have hopen : IsOpen {Q : K | (q' : ℝ) <
      forecast Q.1.toMeasure (coordSigma E (Iic (s i))) (fun ω ↦ f i (ω (t i)))} :=
    (lowerSemicontinuous_restrict_iff.2
      ((lowerSemicontinuousOn_forecast μ _ (t i) (hf i) (hb i)).mono hKμ)).isOpen_preimage q'
  have hD : Dense {Q : K | ∀ u ≤ t i, gap Q.1 u (t i) (f i) ≤ q' - q} := by
    refine Subtype.dense_iff.2 ((hdense (t i) (f i) (hf i) (hb i) _ (sub_pos.2 hqq')).trans
      (closure_mono fun Q hQ ↦ ⟨⟨Q, hQ.1⟩, hQ.2, rfl⟩))
  obtain ⟨Q, ⟨hQC, hQ⟩, hQgap⟩ := hD.inter_open_nonempty _ (isOpen_interior.inter hopen)
    ⟨P, hPC, hlt⟩
  obtain ⟨v, hv, hvq⟩ := interior_subset hQC
  have h1 := hQgap v hv.2
  have h2 := forecast_mono (P := Q.1.toMeasure) (coordSigma_mono (E := E) (Iic_subset_Iic.2 hv.1))
    (coordSigma_le _) ((hf i).comp (measurable_pi_apply (t i))) fun _ ↦ hb i _
  simp only [gap, mem_ofPred_eq, Function.comp_def] at h1 h2 hQ
  linarith

/-! ### Minimal families stable under pasting -/

/-- A nonempty compact family of laws that contains the pastings of its members. -/
private def IsStable (K : Set (ProcessLaw I E)) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ ∀ P ∈ K, ∀ Q ∈ K, ∀ r, paste r P Q ∈ K

/-- By Zorn's lemma a compact family stable under pasting contains a minimal one. -/
private lemma IsStable.exists_minimal {M : Set (ProcessLaw I E)} (hM : IsStable M) :
    ∃ K ⊆ M, Minimal IsStable K := by
  refine zorn_superset_nonempty {K | IsStable K} (fun c hc hchain hcne ↦ ?_) M hM
  have : Nonempty c := hcne.to_subtype
  obtain ⟨K, hK⟩ := hcne
  refine ⟨⋂₀ c, ⟨(hc hK).1.of_isClosed_subset (isClosed_sInter fun L hL ↦ (hc hL).1.isClosed)
    (sInter_subset_of_mem hK), ?_, fun P hP Q hQ r L hL ↦ (hc hL).2.2 P (hP L hL) Q (hQ L hL) r⟩,
    fun L hL ↦ sInter_subset_of_mem hL⟩
  exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    (fun L hL L' hL' ↦ (hchain.total hL hL').elim (fun h ↦ ⟨L, hL, Subset.rfl, h⟩)
      fun h ↦ ⟨L', hL', h, Subset.rfl⟩) (fun L hL ↦ (hc hL).2.1) (fun L hL ↦ (hc hL).1)
    fun L hL ↦ (hc hL).1.isClosed

/-- **Density.** In a minimal family every law is a limit of laws of the family that are almost
Markov at every date, for a given payoff. -/
private lemma subset_closure_of_minimal (hK : Minimal IsStable K)
    (hKμ : K ⊆ withMarginals μ) (hcont : EquicontinuousInProbability K) (t : I) (f : E → ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    K ⊆ closure {P ∈ K | ∀ u ≤ t, gap P u t f ≤ ε} := by
  classical
  obtain ⟨⟨hKc, hne, hpaste⟩, hmin⟩ := hK
  let Payoff := {f : E → ℝ // Measurable f ∧ ∀ x, |f x| ≤ 1}
  -- the laws of `K` with gaps at most `1 / (n + 1)` for the finitely many claims in `F`
  let U (i : Finset (I × Payoff) × ℕ) : Set (ProcessLaw I E) :=
    {P ∈ K | ∀ p ∈ i.1, ∀ u ≤ p.1, gap P u p.1 p.2.1 ≤ 1 / ((i.2 : ℝ) + 1)}
  have hUK i : U i ⊆ K := fun _ hP ↦ hP.1
  have hanti : Antitone U := fun i j hij P hP ↦ ⟨hP.1, fun p hp u hu ↦
    (hP.2 p (hij.1 hp) u hu).trans (Nat.one_div_le_one_div hij.2)⟩
  have hclK i : closure (U i) ⊆ K := closure_minimal (hUK i) hKc.isClosed
  suffices h : K ⊆ ⋂ i, closure (U i) by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact h.trans ((iInter_subset _ ({(t, ⟨f, hf, hb⟩)}, n)).trans (closure_mono fun P hP ↦
      ⟨hP.1, fun u hu ↦ (hP.2 _ (Finset.mem_singleton_self _) u hu).trans hn.le⟩))
  have hcl : IsClosed (⋂ i, closure (U i)) := isClosed_iInter fun _ ↦ isClosed_closure
  have hsub : ⋂ i, closure (U i) ⊆ K := (iInter_subset _ (∅, 0)).trans (hclK _)
  refine hmin ⟨hKc.of_isClosed_subset hcl hsub, ?_, fun P hP Q hQ r ↦ ?_⟩ hsub
  · refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      (directed_of_isDirected_le fun i j hij ↦ closure_mono (hanti hij)) (fun i ↦ ?_)
      (fun i ↦ hKc.of_isClosed_subset isClosed_closure (hclK i)) fun _ ↦ isClosed_closure
    obtain ⟨P, hP, h⟩ := exists_forall_gap_le hKc hne hKμ (fun P hP r ↦ hpaste P hP P hP r) hcont
      (fun p : i.1 ↦ p.1.1) (fun p ↦ p.1.2.1) (fun p ↦ p.1.2.2.1) (fun p ↦ p.1.2.2.2)
      (Nat.one_div_pos_of_nat (n := i.2))
    exact ⟨P, subset_closure ⟨hP, fun p hp ↦ h ⟨p, hp⟩⟩⟩
  · -- stability: approximate the future first, then the past for the claims priced at `r`
    have hPK := hsub hP
    have hQK := hsub hQ
    refine mem_iInter.2 fun i ↦ mem_closure_iff.2 fun O hO hmem ↦ ?_
    obtain ⟨Q', hQ'O, hQ'⟩ : ∃ Q', paste r P Q' ∈ O ∧ Q' ∈ U i := by
      have := mem_closure_iff_nhdsWithin_neBot.1 (mem_iInter.1 hQ i)
      exact ((((continuousOn_paste_right (hKμ hPK) r Q (hKμ hQK)).mono
        ((hUK i).trans hKμ)).eventually (hO.mem_nhds hmem)).and self_mem_nhdsWithin).exists
    choose k hkm hkb hk using fun p : I × Payoff ↦ exists_price Q' r
      (measurable_payoff p.2.2.1 (S := Ici r) (le_max_left r p.1)) fun _ ↦ p.2.2.2 _
    let i' : Finset (I × Payoff) × ℕ :=
      (i.1 ∪ i.1.image fun p ↦ (r, ⟨k p, hkm p, hkb p⟩), i.2)
    obtain ⟨P', hP'O, hP'⟩ : ∃ P', paste r P' Q' ∈ O ∧ P' ∈ U i' := by
      have := mem_closure_iff_nhdsWithin_neBot.1 (mem_iInter.1 hP i')
      exact ((((continuousOn_paste_left (hKμ (hUK i hQ')) r P (hKμ hPK)).mono
        ((hUK i').trans hKμ)).eventually (hO.mem_nhds hQ'O)).and self_mem_nhdsWithin).exists
    have hR : IsPasting r P' Q' (paste r P' Q') :=
      isPasting_paste ((hKμ hP'.1 r).trans (hKμ hQ'.1 r).symm)
    refine ⟨_, hP'O, hpaste _ hP'.1 _ hQ'.1 r, fun p hp u hu ↦ ?_⟩
    have hbp (ω : I → E) : |p.2.1 (ω p.1)| ≤ 1 := p.2.2.2 _
    rcases le_or_gt p.1 r with hpr | hpr
    · -- the claim matures before `r`
      have hm := measurable_payoff p.2.2.1 (S := Iic r) hpr
      rw [gap, hR.forecast_past (Iic_subset_Iic.2 (hu.trans hpr)) hm hbp,
        hR.forecast_past (singleton_subset_iff.2 (hu.trans hpr)) hm hbp]
      exact hP'.2 p (Finset.mem_union_left _ hp) u hu
    rcases le_or_gt u r with hur | hur
    · -- the claim matures after `r` and is forecast before `r`
      have hkp := hk p P' _ hR
      rw [max_eq_right hpr.le] at hkp
      rw [gap, hkp _ (Iic_subset_Iic.2 hur), hkp _ (singleton_subset_iff.2 hur)]
      exact hP'.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)) u hur
    · -- the claim matures after `r` and is forecast after `r`
      have hm := measurable_payoff p.2.2.1 (S := Ici r) hpr.le
      rw [gap, hR.forecast_Iic hur.le hm hbp,
        hR.forecast_future (singleton_subset_iff.2 hur.le) hm hbp]
      exact (sub_le_sub_right (forecast_mono (coordSigma_mono Icc_subset_Iic_self)
        (coordSigma_le _) (p.2.2.1.comp (measurable_pi_apply _)) hbp) _).trans (hQ'.2 p hp u hu)

/-- **Selection by pasting.** A nonempty compact family with fixed marginals, equicontinuous in
probability and stable under pasting, contains a law that is Markov for its raw filtration. -/
theorem exists_isMarkovProcess_mem {M : Set (ProcessLaw I E)} (hM : IsCompact M)
    (hne : M.Nonempty) (hμ : M ⊆ withMarginals μ)
    (hpaste : ∀ P ∈ M, ∀ Q ∈ M, ∀ r, paste r P Q ∈ M) (hcont : EquicontinuousInProbability M) :
    ∃ P ∈ M, IsMarkovProcess (fun t (ω : I → E) ↦ ω t) (rawFiltration I E) P.toMeasure := by
  obtain ⟨K, hKM, hK⟩ := IsStable.exists_minimal ⟨hM, hne, hpaste⟩
  have hKμ := hKM.trans hμ
  have hmono {L : Set (ProcessLaw I E)} (hL : L ⊆ M) : EquicontinuousInProbability L :=
    fun η hη ε hε ↦ (hcont η hη ε hε).imp fun δ hδ ↦ ⟨hδ.1, fun P hP ↦ hδ.2 P (hL hP)⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq I
  have := (TopologicalSpace.countable_countableBasis E).to_subtype
  -- one law for countably many pairs of dates and payoffs
  obtain ⟨P, hPK, hP⟩ := exists_forall_forecast_le hK.1.1 hK.1.2.1 hKμ (hmono hKM)
    (subset_closure_of_minimal hK hKμ (hmono hKM))
    (τ := (ℕ × ℕ) × (Finset (TopologicalSpace.countableBasis E) × ℕ))
    (fun i ↦ q i.1.1) (fun i ↦ q i.1.2) (fun i ↦ test i.2)
    (fun i ↦ (exists_lipschitzWith_test i.2).elim fun _ h ↦ h.continuous.measurable)
    fun i ↦ abs_test_le i.2
  have hcontP : EquicontinuousInProbability {P} := hmono (singleton_subset_iff.2 (hKM hPK))
  refine ⟨P, hKM hPK, fun s t hst f hf ⟨C, hC⟩ ↦ ?_⟩
  rw [rawFiltration_apply, ← coordSigma_singleton]
  change Agree P.toMeasure (coordSigma E {s}) (coordSigma E (Iic s)) fun ω ↦ f (ω t)
  have hle : coordSigma E {s} ≤ coordSigma E (Iic s) := coordSigma_mono (by simp)
  rcases hst.eq_or_lt with rfl | hst
  · exact .of_measurable hle (coordSigma_le _) (measurable_payoff hf rfl)
      (.of_bound (hf.comp (measurable_pi_apply s)).aestronglyMeasurable C (.of_forall fun _ ↦ hC _))
  refine .comp_of_test (coordSigma_le _) (coordSigma_le _) (measurable_pi_apply t) (fun i ↦ ?_)
    hf hC
  obtain ⟨L, hL⟩ := exists_lipschitzWith_test i
  have hm (v : I) : Measurable fun ω : I → E ↦ test i (ω v) :=
    hL.continuous.measurable.comp (measurable_pi_apply v)
  have hi (v : I) : Integrable (fun ω : I → E ↦ test i (ω v)) P.toMeasure :=
    .of_bound (hm v).aestronglyMeasurable 1 (.of_forall fun _ ↦ abs_test_le i _)
  refine .of_forall_approx (hi t) fun ε hε ↦ ?_
  -- a maturity in the dense sequence, after `s` and close to `t`
  obtain ⟨δ, hδ, h⟩ := exists_integral_abs_sub_le hcontP hL (abs_test_le i) hε
  obtain ⟨n, ⟨hsn, -⟩, hn⟩ : ∃ n, q n ∈ Ioo s t ∩ Metric.ball t δ := by
    refine hq.exists_mem_open (isOpen_Ioo.inter Metric.isOpen_ball) ?_
    have := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
    exact Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT hst)
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)))
  refine ⟨fun ω ↦ test i (ω (q n)), hi _, ?_, h P rfl t (q n) (by rwa [dist_comm])⟩
  refine condExp_ae_eq_of_forecast_le hle (coordSigma_le _) (hm _) (fun _ ↦ abs_test_le i _) ?_
  -- a date in the dense sequence just before `s`, by left continuity
  rcases eq_or_ne s 0 with rfl | hs
  · exact (congrArg (fun S ↦ forecast P.toMeasure (coordSigma E S) _) Iic_bot).le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hvs⟩ := exists_lt_forecast P hcontP (unitInterval.pos_iff_ne_zero.2 hs) (hm (q n))
    (fun _ ↦ abs_test_le i _) hε
  obtain ⟨_, ⟨k, rfl⟩, hvk, hks⟩ := hq.exists_between hv
  have h1 := forecast_mono (P := P.toMeasure) (coordSigma_mono (Iic_subset_Iic.2 hvk.le))
    (coordSigma_le _) (hm (q n)) fun _ ↦ abs_test_le i _
  have h2 := hP ((k, n), i) s ⟨hks.le, hsn.le⟩
  linarith

end ProcessLaw

end MathFinLib
