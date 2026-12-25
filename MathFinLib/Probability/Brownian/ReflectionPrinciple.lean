/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Brownian.BrownianMarkov
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import BrownianMotion.Gaussian.BrownianMotion

/-!
# The reflection principle for Brownian motion

For a Brownian motion `B`, levels `a > 0` and endpoints `x ≤ a`,

  `P(B_s ≥ a for some s ∈ [0, t], B_t < x) = P(B_t > 2a − x)`,

and, at `x = a`, `P(B_s ≥ a for some s ∈ [0, t]) = 2 · P(B_t ≥ a)`.

The proof is the reflection argument on a grid of mesh `τ = t/n`, then a limit as `n → ∞`; it
needs only the simple Markov property at *fixed* grid times (`shift_indep_natural`) and the
symmetry of the Gaussian law, not the strong Markov property.

On the grid `S_k = B_{kτ}`, let `E_k` be the event that `k` is the first grid index with
`S_k ≥ a`. The events `E_0, …, E_n` are disjoint, lie in the natural σ-algebra at time `kτ`, and
their union is the grid event `H_n = {max_{k ≤ n} S_k ≥ a}`. The increment `Z_k = S_n − S_k` is
independent of `E_k` and symmetric, so `P(F ∩ {Z_k < −c}) = P(F ∩ {Z_k > c})` for every
`F ∈ 𝓕_{kτ}` (`BrownianReflection.measure_inter_increment_lt_neg_eq`).

* *Upper bound.* On `E_k ∩ {S_n < x}`, `S_k ≥ a`, so `Z_k < −(a − x)`; reflecting,
  `P(E_k ∩ {S_n < x}) ≤ P(E_k ∩ {Z_k > a − x}) ≤ P(E_k ∩ {S_n > 2a − x})`. Summing over the
  disjoint `E_k`: `P(H_n ∩ {S_n < x}) ≤ P(S_n > 2a − x)`.
* *Lower bound.* The overshoot `S_k − a` at the first passage is at most `δ` unless some grid
  increment exceeds `δ`, an event of probability at most `n · 3τ²/δ⁴ = 3t²/(nδ⁴) → 0` by Markov's
  inequality for the fourth moment. On the good event, if `S_n > 2a − x + 2δ` then
  `Z_k > a − x + δ`, and reflecting gives `S_n < x`:
  `P(S_n > 2a − x + 2δ) ≤ P(H_n ∩ {S_n < x}) + P(bad)`.

By continuity, every strict crossing on `[0, t]` is detected on all sufficiently fine grids.
The absence of atoms of the Gaussian law removes the level shifts `ε, δ`. The marginal law of the
running maximum is the case `x = a`, since `{B_t ≥ a}` lies inside the crossing event.

The same identity holds for the event that the path exceeds the level, `P(∃ s ≤ t, a < B_s)`. Such
an event is the union of the events with the levels above `a`, so its probability is the limit of
theirs (`tendsto_measure_exists_ge_nhdsGT`).

## Main results

* `measure_lt_abs_le_of_hasGaussianLaw`: `P(|X| > ε) ≤ 6 (Var X)² / ε⁴` for a centred Gaussian
  variable `X`
* `tendsto_measure_exists_ge_nhdsGT`: the probability to reach a level `b` tends to the probability
  to exceed `a` as `b` decreases to `a`
* `measure_exists_grid_inter_lt_le`: the grid inequality
  `P(H_n ∩ {S_n < x}) ≤ P(S_n > 2a − x)`
* `measure_lt_add_le`: the grid inequality `P(S_n > 2a − x + 2δ) ≤ P(H_n ∩ {S_n < x}) + P(bad)`
* `ProbabilityTheory.IsBrownianReal.reflection_inter_lt`: the joint reflection identity
  `P(∃ s ≤ t, a ≤ B_s, B_t < x) = P(2a − x < B_t)` for `a > 0`, `x ≤ a`
* `ProbabilityTheory.IsBrownianReal.reflection_principle`: the reflection principle
  `P(∃ s ≤ t, a ≤ B_s) = 2 · P(a ≤ B_t)` for `a > 0`
* `ProbabilityTheory.IsBrownianReal.reflection_principle_lt`: the same for `P(∃ s ≤ t, a < B_s)`

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 5.1.7
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.6

## Tags

reflection principle, running maximum, Brownian motion, first passage, Markov property, MSC 60J65
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

section Gaussian

/-- **Fourth-moment tail bound.** `N(0, v)(x > δ) ≤ 3v²/δ⁴` (Markov's inequality for `x ↦ x⁴`). -/
theorem gaussianReal_Ioi_le (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    gaussianReal 0 v (Set.Ioi δ) ≤ ENNReal.ofReal (3 * (v : ℝ) ^ 2 / δ ^ 4) := by
  have hM : δ ^ 4 * (gaussianReal 0 v).real {x : ℝ | δ ^ 4 ≤ x ^ 4} ≤ 3 * (v : ℝ) ^ 2 :=
    (mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 v) (f := fun x : ℝ ↦ x ^ 4)
      (ae_of_all _ fun x ↦ (by positivity : (0 : ℝ) ≤ x ^ 4)) (integrable_pow4_gaussianReal v)
      (δ ^ 4)).trans_eq (integral_pow4_gaussianReal v)
  have hsub : Set.Ioi δ ⊆ {x : ℝ | δ ^ 4 ≤ x ^ 4} := fun x hx ↦
    pow_le_pow_left₀ hδ.le (le_of_lt hx) 4
  calc gaussianReal 0 v (Set.Ioi δ) ≤ gaussianReal 0 v {x : ℝ | δ ^ 4 ≤ x ^ 4} :=
        measure_mono hsub
    _ = ENNReal.ofReal ((gaussianReal 0 v).real {x : ℝ | δ ^ 4 ≤ x ^ 4}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (3 * (v : ℝ) ^ 2 / δ ^ 4) :=
        ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 (by linarith))

/-- **Symmetry of the centred Gaussian law**: `N(0, v)(x < −c) = N(0, v)(x > c)`. -/
theorem gaussianReal_Iio_neg (v : ℝ≥0) (c : ℝ) :
    gaussianReal 0 v (Set.Iio (-c)) = gaussianReal 0 v (Set.Ioi c) := by
  have h := gaussianReal_map_neg (μ := 0) (v := v)
  rw [neg_zero] at h
  calc gaussianReal 0 v (Set.Iio (-c))
      = gaussianReal 0 v ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi c) := by
        congr 1
        ext x
        simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi]
        constructor <;> intro hx <;> linarith
    _ = (gaussianReal 0 v).map (fun x : ℝ ↦ -x) (Set.Ioi c) :=
        (Measure.map_apply measurable_neg measurableSet_Ioi).symm
    _ = gaussianReal 0 v (Set.Ioi c) := by rw [h]

/-- **Fourth-moment tail bound.** A centred Gaussian variable `X` satisfies
`P(|X| > ε) ≤ 6 (Var X)² / ε⁴`. -/
theorem measure_lt_abs_le_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : P[X] = 0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε < |X ω|} ≤ ENNReal.ofReal (6 * Var[X; P] ^ 2 / ε ^ 4) := by
  have h1 : {ω | ε < |X ω|} = X ⁻¹' (Set.Iio (-ε) ∪ Set.Ioi ε) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs,
      lt_neg, or_comm]
  rw [h1, ← Measure.map_apply_of_aemeasurable hX.aemeasurable
    (measurableSet_Iio.union measurableSet_Ioi), hX.map_eq_gaussianReal, h0]
  refine (measure_union_le _ _).trans ?_
  rw [gaussianReal_Iio_neg, ← two_mul]
  refine (mul_le_mul_right (gaussianReal_Ioi_le _ hε) 2).trans ?_
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by rw [← mul_div_assoc, ← mul_assoc]; norm_num)

end Gaussian

/-! ### Reaching and exceeding a level -/

/-- **The probability to exceed a level is a limit from the right.** For any family `X` of real
functions on a measure space, a set `s` of indices and a level `a`, the measure of the event
`∃ t ∈ s, b ≤ X t` tends to that of `∃ t ∈ s, a < X t` as `b` decreases to `a`. Nothing is
measurable by assumption. So if the measure of the first event is continuous in `b` from the right
at `a`, both events have the same measure at `a`. -/
theorem tendsto_measure_exists_ge_nhdsGT {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ι → Ω → ℝ) (s : Set ι) (a : ℝ) :
    Tendsto (fun b ↦ μ {ω | ∃ t ∈ s, b ≤ X t ω}) (𝓝[>] a) (𝓝 (μ {ω | ∃ t ∈ s, a < X t ω})) := by
  have hf : Antitone fun b ↦ μ {ω | ∃ t ∈ s, b ≤ X t ω} := fun b c h ↦
    measure_mono fun ω ⟨t, ht, h1⟩ ↦ ⟨t, ht, h.trans h1⟩
  obtain ⟨u, hu, hua, hlim⟩ := exists_seq_strictAnti_tendsto a
  have h1 : {ω | ∃ t ∈ s, a < X t ω} = ⋃ n, {ω | ∃ t ∈ s, u n ≤ X t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨t, ht, h⟩ ↦ ?_, fun ⟨n, t, ht, h⟩ ↦ ⟨t, ht, (hua n).trans_le h⟩⟩
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const h).exists
    exact ⟨n, t, ht, hn.le⟩
  have h2 : Tendsto (fun n ↦ μ {ω | ∃ t ∈ s, u n ≤ X t ω}) atTop
      (𝓝 (μ {ω | ∃ t ∈ s, a < X t ω})) := by
    rw [h1]
    exact tendsto_measure_iUnion_atTop fun m n h ω ⟨t, ht, h3⟩ ↦
      ⟨t, ht, (hu.antitone h).trans h3⟩
  have h3 := hf.tendsto_nhdsGT a
  rwa [tendsto_nhds_unique (h3.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hua⟩)) h2] at h3

section GridEvents

/-- The first-passage event on the grid `ℕ τ`: `k` is the first index with `X (kτ) ≥ a`. -/
private def firstHit (X : ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (a : ℝ) (k : ℕ) : Set Ω :=
  (⋂ j ∈ Finset.range k, X ((j : ℝ≥0) * τ) ⁻¹' Set.Iio a) ∩ X ((k : ℝ≥0) * τ) ⁻¹' Set.Ici a

private lemma mem_firstHit {τ : ℝ≥0} {a : ℝ} {k : ℕ} {ω : Ω} :
    ω ∈ firstHit X τ a k ↔ (∀ j < k, X ((j : ℝ≥0) * τ) ω < a) ∧ a ≤ X ((k : ℝ≥0) * τ) ω := by
  simp [firstHit]

private lemma measurableSet_natural_firstHit (hm : ∀ t, Measurable (X t)) (τ : ℝ≥0) (a : ℝ)
    (k : ℕ) :
    MeasurableSet[Filtration.natural X (fun u ↦ (hm u).stronglyMeasurable) ((k : ℝ≥0) * τ)]
      (firstHit X τ a k) := by
  have hX := Filtration.stronglyAdapted_natural (fun u ↦ (hm u).stronglyMeasurable)
  refine MeasurableSet.inter (Finset.measurableSet_biInter _ fun j hj ↦ ?_) ?_
  · exact (hX.stronglyMeasurable_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.mem_range.1 hj).le) zero_le)).measurable measurableSet_Iio
  · exact (hX _).measurable measurableSet_Ici

private lemma measurableSet_firstHit (hm : ∀ t, Measurable (X t)) (τ : ℝ≥0) (a : ℝ) (k : ℕ) :
    MeasurableSet (firstHit X τ a k) :=
  ((Filtration.natural X (fun u ↦ (hm u).stronglyMeasurable)).le _) _
    (measurableSet_natural_firstHit hm τ a k)

private lemma disjoint_firstHit (τ : ℝ≥0) (a : ℝ) {k l : ℕ} (hkl : k < l) :
    Disjoint (firstHit X τ a k) (firstHit X τ a l) := by
  rw [Set.disjoint_left]
  intro ω hk hl
  rw [mem_firstHit] at hk hl
  exact absurd hk.2 (not_le.2 (hl.1 k hkl))

private lemma pairwiseDisjoint_firstHit (τ : ℝ≥0) (a : ℝ) (s : Finset ℕ) :
    (↑s : Set ℕ).PairwiseDisjoint (firstHit X τ a) := fun k _ l _ hkl ↦ by
  rcases lt_or_gt_of_ne hkl with h | h
  · exact disjoint_firstHit τ a h
  · exact (disjoint_firstHit τ a h).symm

/-- The first-passage events cover the grid event `{∃ k ≤ n, a ≤ X (kτ)}`. -/
private lemma biUnion_firstHit (τ : ℝ≥0) (a : ℝ) (n : ℕ) :
    (⋃ k ∈ Finset.range (n + 1), firstHit X τ a k)
      = {ω | ∃ k ≤ n, a ≤ X ((k : ℝ≥0) * τ) ω} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop, mem_firstHit]
  constructor
  · rintro ⟨k, hk, -, hak⟩
    exact ⟨k, Nat.lt_succ_iff.1 hk, hak⟩
  · rintro ⟨k₀, hk₀, hak₀⟩
    have hex : ∃ k : ℕ, a ≤ X ((k : ℝ≥0) * τ) ω := ⟨k₀, hak₀⟩
    exact ⟨Nat.find hex, Nat.lt_succ_of_le ((Nat.find_min' hex hak₀).trans hk₀),
      fun j hj ↦ not_le.1 (Nat.find_min hex hj), Nat.find_spec hex⟩

/-- A family of measurable sets inside the first-passage events has additive measure. -/
private lemma measure_biUnion_firstHit {τ : ℝ≥0} {a : ℝ} {f : ℕ → Set Ω}
    (hf : ∀ k, f k ⊆ firstHit X τ a k) (hmeas : ∀ k, MeasurableSet (f k)) (n : ℕ) :
    P (⋃ k ∈ Finset.range (n + 1), f k) = ∑ k ∈ Finset.range (n + 1), P (f k) :=
  measure_biUnion_finset ((pairwiseDisjoint_firstHit τ a _).mono hf) fun k _ ↦ hmeas k

private lemma sum_firstHit_inter_le (hm : ∀ t, Measurable (X t)) (τ : ℝ≥0) (a : ℝ) (n : ℕ)
    {G : Set Ω} (hG : MeasurableSet G) :
    ∑ k ∈ Finset.range (n + 1), P (firstHit X τ a k ∩ G) ≤ P G := by
  refine (measure_biUnion_firstHit (f := fun k ↦ firstHit X τ a k ∩ G)
    (fun k ↦ Set.inter_subset_left)
    (fun k ↦ (measurableSet_firstHit hm τ a k).inter hG) n).symm.trans_le ?_
  exact measure_mono (Set.iUnion₂_subset fun k _ ↦ Set.inter_subset_right)

end GridEvents

namespace BrownianReflection

/-- **Independence at a fixed time.** For `F ∈ σ(X_u : u ≤ t₀)`, the event `F` is independent of
the Brownian increment `X (t₀ + d) − X t₀ ~ N(0, d)`. -/
lemma measure_inter_increment (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (t₀ d : ℝ≥0) {F : Set Ω}
    (hF : MeasurableSet[Filtration.natural X (fun u ↦ (hm u).stronglyMeasurable) t₀] F)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P (F ∩ {ω | X (t₀ + d) ω - X t₀ ω ∈ S}) = P F * gaussianReal 0 d S := by
  have hI := (Indep_iff _ _ _).1 (shift_indep_natural hX hm t₀)
  have hT : MeasurableSet[MeasurableSpace.comap
      (fun ω (t : ℝ≥0) ↦ X (t₀ + t) ω - X t₀ ω) inferInstance]
      {ω | X (t₀ + d) ω - X t₀ ω ∈ S} :=
    ⟨(fun f : ℝ≥0 → ℝ ↦ f d) ⁻¹' S, measurable_pi_apply d hS, rfl⟩
  have hlaw : P {ω | X (t₀ + d) ω - X t₀ ω ∈ S} = gaussianReal 0 d S := by
    have h := hasLaw_increment hX (s := t₀) (t := t₀ + d) le_self_add
    rw [add_tsub_cancel_left] at h
    exact h.measure_eq (p := (· ∈ S)) hS
  rw [Set.inter_comm, hI _ _ hT hF, hlaw, mul_comm]

/-- **The reflection step.** For `F ∈ σ(X_u : u ≤ t₀)`, reflecting the future increment
`X (t₀ + d) − X t₀` leaves `P(F ∩ ·)` unchanged: `P(F ∩ {Z < −c}) = P(F ∩ {Z > c})`. -/
lemma measure_inter_increment_lt_neg_eq (hX : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (t₀ d : ℝ≥0)
    {F : Set Ω}
    (hF : MeasurableSet[Filtration.natural X (fun u ↦ (hm u).stronglyMeasurable) t₀] F) (c : ℝ) :
    P (F ∩ {ω | X (t₀ + d) ω - X t₀ ω < -c}) = P (F ∩ {ω | c < X (t₀ + d) ω - X t₀ ω}) := by
  have h1 := measure_inter_increment hX hm t₀ d hF (S := Set.Iio (-c)) measurableSet_Iio
  have h2 := measure_inter_increment hX hm t₀ d hF (S := Set.Ioi c) measurableSet_Ioi
  rw [gaussianReal_Iio_neg] at h1
  exact h1.trans h2.symm

/-- The reflection step between the grid times `kτ ≤ nτ`. -/
lemma measure_inter_grid_increment_lt_neg_eq (hX : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (τ : ℝ≥0)
    {n k : ℕ} (hk : k ≤ n) {F : Set Ω}
    (hF : MeasurableSet[Filtration.natural X (fun u ↦ (hm u).stronglyMeasurable)
      ((k : ℝ≥0) * τ)] F) (c : ℝ) :
    P (F ∩ {ω | X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω < -c})
      = P (F ∩ {ω | c < X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω}) := by
  have hsum : (k : ℝ≥0) * τ + ((n - k : ℕ) : ℝ≥0) * τ = (n : ℝ≥0) * τ := by
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hk]
  have h := measure_inter_increment_lt_neg_eq hX hm ((k : ℝ≥0) * τ) (((n - k : ℕ) : ℝ≥0) * τ) hF c
  rwa [hsum] at h

end BrownianReflection

open BrownianReflection

section Discrete

/-- **The grid inequality (Lévy), with the endpoint.** Reflecting the future increment at the
first grid passage of `a` gives
`P(max_{k ≤ n} X (kτ) ≥ a, X (nτ) < x) ≤ P(X (nτ) > 2a − x)`. -/
theorem measure_exists_grid_inter_lt_le (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (τ : ℝ≥0) (n : ℕ) (a x : ℝ) :
    P ({ω | ∃ k ≤ n, a ≤ X ((k : ℝ≥0) * τ) ω} ∩ {ω | X ((n : ℝ≥0) * τ) ω < x})
      ≤ P {ω | 2 * a - x < X ((n : ℝ≥0) * τ) ω} := by
  have hG : MeasurableSet {ω | 2 * a - x < X ((n : ℝ≥0) * τ) ω} :=
    measurableSet_lt measurable_const (hm _)
  have hk : ∀ k ∈ Finset.range (n + 1),
      P (firstHit X τ a k ∩ {ω | X ((n : ℝ≥0) * τ) ω < x})
        ≤ P (firstHit X τ a k ∩ {ω | 2 * a - x < X ((n : ℝ≥0) * τ) ω}) := by
    intro k hkn
    have hkn' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkn)
    calc P (firstHit X τ a k ∩ {ω | X ((n : ℝ≥0) * τ) ω < x})
        ≤ P (firstHit X τ a k
            ∩ {ω | X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω < -(a - x)}) := by
          refine measure_mono fun ω ⟨hE, hG⟩ ↦ ⟨hE, ?_⟩
          have h1 : X ((n : ℝ≥0) * τ) ω < x := hG
          have h2 := (mem_firstHit.1 hE).2
          show X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω < -(a - x)
          linarith
      _ = P (firstHit X τ a k
            ∩ {ω | a - x < X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω}) :=
          measure_inter_grid_increment_lt_neg_eq hX hm τ hkn'
            (measurableSet_natural_firstHit hm τ a k) (a - x)
      _ ≤ _ := by
          refine measure_mono fun ω ⟨hE, hZ⟩ ↦ ⟨hE, ?_⟩
          have h2 := (mem_firstHit.1 hE).2
          have hZ' : a - x < X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω := hZ
          show 2 * a - x < X ((n : ℝ≥0) * τ) ω
          linarith
  calc P ({ω | ∃ k ≤ n, a ≤ X ((k : ℝ≥0) * τ) ω} ∩ {ω | X ((n : ℝ≥0) * τ) ω < x})
      = P (⋃ k ∈ Finset.range (n + 1),
          firstHit X τ a k ∩ {ω | X ((n : ℝ≥0) * τ) ω < x}) := by
        rw [← biUnion_firstHit (X := X) τ a n, Set.iUnion₂_inter]
    _ ≤ ∑ k ∈ Finset.range (n + 1), P (firstHit X τ a k ∩ {ω | X ((n : ℝ≥0) * τ) ω < x}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          P (firstHit X τ a k ∩ {ω | 2 * a - x < X ((n : ℝ≥0) * τ) ω}) := Finset.sum_le_sum hk
    _ ≤ _ := sum_firstHit_inter_le hm τ a n hG

/-- The probability that some grid increment exceeds `δ`, or the path starts above `a`, is at
most `n · 3τ²/δ⁴`. -/
lemma BrownianReflection.measure_large_grid_increment_le (hX : IsPreBrownianReal X P)
    (τ : ℝ≥0) (n : ℕ) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) :
    P ({ω | a ≤ X (((0 : ℕ) : ℝ≥0) * τ) ω}
        ∪ ⋃ j ∈ Finset.range n,
          {ω | δ < X (((j + 1 : ℕ) : ℝ≥0) * τ) ω - X ((j : ℝ≥0) * τ) ω})
      ≤ n * ENNReal.ofReal (3 * (τ : ℝ) ^ 2 / δ ^ 4) := by
  have h0 : P {ω | a ≤ X (((0 : ℕ) : ℝ≥0) * τ) ω} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hX.eval_zero_ae_eq_zero)
    show ¬ X 0 ω = 0
    intro h
    have hω' : a ≤ X (((0 : ℕ) : ℝ≥0) * τ) ω := hω
    rw [Nat.cast_zero, zero_mul, h] at hω'
    linarith
  have hj : ∀ j ∈ Finset.range n,
      P {ω | δ < X (((j + 1 : ℕ) : ℝ≥0) * τ) ω - X ((j : ℝ≥0) * τ) ω}
        ≤ ENNReal.ofReal (3 * (τ : ℝ) ^ 2 / δ ^ 4) := by
    intro j _
    have hst : (j : ℝ≥0) * τ ≤ ((j + 1 : ℕ) : ℝ≥0) * τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ j)) zero_le
    have hv : ((j + 1 : ℕ) : ℝ≥0) * τ - (j : ℝ≥0) * τ = τ := by
      rw [Nat.cast_succ, add_mul, one_mul, add_tsub_cancel_left]
    have h := hasLaw_increment hX hst
    rw [hv] at h
    exact ((h.measure_eq (p := fun x ↦ δ < x) measurableSet_Ioi).trans_le
      (gaussianReal_Ioi_le τ hδ))
  calc _ ≤ P {ω | a ≤ X (((0 : ℕ) : ℝ≥0) * τ) ω}
        + P (⋃ j ∈ Finset.range n,
          {ω | δ < X (((j + 1 : ℕ) : ℝ≥0) * τ) ω - X ((j : ℝ≥0) * τ) ω}) := measure_union_le _ _
    _ ≤ 0 + ∑ j ∈ Finset.range n,
          P {ω | δ < X (((j + 1 : ℕ) : ℝ≥0) * τ) ω - X ((j : ℝ≥0) * τ) ω} :=
        add_le_add h0.le (measure_biUnion_finset_le _ _)
    _ ≤ 0 + ∑ j ∈ Finset.range n, ENNReal.ofReal (3 * (τ : ℝ) ^ 2 / δ ^ 4) :=
        add_le_add le_rfl (Finset.sum_le_sum hj)
    _ = n * ENNReal.ofReal (3 * (τ : ℝ) ^ 2 / δ ^ 4) := by
        rw [zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The overshoot grid inequality, with the endpoint.** At the first grid passage of `a > 0`
the overshoot is at most `δ` unless some grid increment exceeds `δ`; reflecting at `δ` gives, for
`x ≤ a`,
`P(X (nτ) > 2a − x + 2δ) ≤ P(max_{k ≤ n} X (kτ) ≥ a, X (nτ) < x) + n · 3τ²/δ⁴`. -/
theorem measure_lt_add_le (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (τ : ℝ≥0) (n : ℕ) {a x δ : ℝ} (ha : 0 < a) (hx : x ≤ a) (hδ : 0 < δ) :
    P {ω | 2 * a - x + 2 * δ < X ((n : ℝ≥0) * τ) ω}
      ≤ P ({ω | ∃ k ≤ n, a ≤ X ((k : ℝ≥0) * τ) ω} ∩ {ω | X ((n : ℝ≥0) * τ) ω < x})
        + n * ENNReal.ofReal (3 * (τ : ℝ) ^ 2 / δ ^ 4) := by
  classical
  -- the sets `W k`: first passage at `k` with overshoot at most `δ`
  let W : ℕ → Set Ω := fun k ↦ firstHit X τ a k ∩ X ((k : ℝ≥0) * τ) ⁻¹' Set.Iic (a + δ)
  have hWn : ∀ k : ℕ, MeasurableSet[Filtration.natural X (fun u ↦ (hm u).stronglyMeasurable)
      ((k : ℝ≥0) * τ)] (W k) := fun k ↦
    (measurableSet_natural_firstHit hm τ a k).inter
      (((Filtration.stronglyAdapted_natural (fun u ↦ (hm u).stronglyMeasurable) _).measurable)
        measurableSet_Iic)
  have hW : ∀ k, MeasurableSet (W k) := fun k ↦
    ((Filtration.natural X (fun u ↦ (hm u).stronglyMeasurable)).le _) _ (hWn k)
  have hWE : ∀ k, W k ⊆ firstHit X τ a k := fun k ↦ Set.inter_subset_left
  -- the bad event
  let Bad : Set Ω := {ω | a ≤ X (((0 : ℕ) : ℝ≥0) * τ) ω}
    ∪ ⋃ j ∈ Finset.range n,
      {ω | δ < X (((j + 1 : ℕ) : ℝ≥0) * τ) ω - X ((j : ℝ≥0) * τ) ω}
  -- (1) the reflected pieces fit inside the target event
  have hRefl : ∑ k ∈ Finset.range (n + 1),
        P (W k ∩ {ω | X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω < -(a - x + δ)})
      ≤ P ({ω | ∃ k ≤ n, a ≤ X ((k : ℝ≥0) * τ) ω} ∩ {ω | X ((n : ℝ≥0) * τ) ω < x}) := by
    refine (measure_biUnion_firstHit (f := fun k ↦
        W k ∩ {ω | X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω < -(a - x + δ)})
      (fun k ↦ Set.inter_subset_left.trans (hWE k))
      (fun k ↦ (hW k).inter
        (measurableSet_lt ((hm _).sub (hm _)) measurable_const)) n).symm.trans_le ?_
    refine measure_mono (Set.iUnion₂_subset fun k hk ↦ ?_)
    rintro ω ⟨⟨hE, hle⟩, hZ⟩
    have hE' := mem_firstHit.1 hE
    have hle' : X ((k : ℝ≥0) * τ) ω ≤ a + δ := hle
    have hZ' : X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω < -(a - x + δ) := hZ
    refine ⟨⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hE'.2⟩, ?_⟩
    show X ((n : ℝ≥0) * τ) ω < x
    linarith
  -- (2) the unreflected pieces cover the good part of the event
  have hCover : {ω | 2 * a - x + 2 * δ < X ((n : ℝ≥0) * τ) ω} \ Bad
      ⊆ ⋃ k ∈ Finset.range (n + 1),
        W k ∩ {ω | a - x + δ < X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω} := by
    intro ω ⟨hG, hB⟩
    have hG' : 2 * a - x + 2 * δ < X ((n : ℝ≥0) * τ) ω := hG
    have hS0 : X (((0 : ℕ) : ℝ≥0) * τ) ω < a := by
      by_contra h
      exact hB ((Set.mem_union _ _ _).2 (Or.inl (not_lt.1 h)))
    have hinc : ∀ j < n, X (((j + 1 : ℕ) : ℝ≥0) * τ) ω - X ((j : ℝ≥0) * τ) ω ≤ δ := by
      intro j hj
      by_contra h
      exact hB (Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, not_le.1 h⟩))
    have hex : ∃ k : ℕ, a ≤ X ((k : ℝ≥0) * τ) ω := ⟨n, by linarith⟩
    obtain ⟨k, hk_spec, hk_min, hkn⟩ : ∃ k : ℕ, a ≤ X ((k : ℝ≥0) * τ) ω
        ∧ (∀ j < k, X ((j : ℝ≥0) * τ) ω < a) ∧ k ≤ n :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ not_le.1 (Nat.find_min hex hj),
        Nat.find_min' hex (by linarith)⟩
    rcases k with _ | j
    · exact absurd hk_spec (not_le.2 hS0)
    · have hSj := hk_min j (Nat.lt_succ_self j)
      have hincj := hinc j (Nat.lt_of_succ_le hkn)
      have hle : X (((j + 1 : ℕ) : ℝ≥0) * τ) ω ≤ a + δ := by linarith
      refine Set.mem_iUnion₂.2 ⟨j + 1, Finset.mem_range.2 (Nat.lt_succ_of_le hkn),
        ⟨⟨mem_firstHit.2 ⟨hk_min, hk_spec⟩, hle⟩, ?_⟩⟩
      show a - x + δ < X ((n : ℝ≥0) * τ) ω - X (((j + 1 : ℕ) : ℝ≥0) * τ) ω
      linarith
  -- (3) assemble
  calc P {ω | 2 * a - x + 2 * δ < X ((n : ℝ≥0) * τ) ω}
      ≤ P Bad + P ({ω | 2 * a - x + 2 * δ < X ((n : ℝ≥0) * τ) ω} \ Bad) := by
        refine (measure_mono (t := Bad ∪ ({ω | 2 * a - x + 2 * δ < X ((n : ℝ≥0) * τ) ω} \ Bad))
          ?_).trans (measure_union_le _ _)
        intro ω hω
        by_cases hb : ω ∈ Bad
        · exact Or.inl hb
        · exact Or.inr ⟨hω, hb⟩
    _ ≤ P Bad + ∑ k ∈ Finset.range (n + 1),
          P (W k ∩ {ω | a - x + δ < X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω}) := by
        refine add_le_add le_rfl ((measure_mono hCover).trans ?_)
        exact (measure_biUnion_firstHit (f := fun k ↦
            W k ∩ {ω | a - x + δ < X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω})
          (fun k ↦ Set.inter_subset_left.trans (hWE k))
          (fun k ↦ (hW k).inter (measurableSet_lt measurable_const ((hm _).sub (hm _)))) n).le
    _ = P Bad + ∑ k ∈ Finset.range (n + 1),
          P (W k ∩ {ω | X ((n : ℝ≥0) * τ) ω - X ((k : ℝ≥0) * τ) ω < -(a - x + δ)}) := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact (measure_inter_grid_increment_lt_neg_eq hX hm τ
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (hWn k) (a - x + δ)).symm
    _ ≤ P Bad + P ({ω | ∃ k ≤ n, a ≤ X ((k : ℝ≥0) * τ) ω}
          ∩ {ω | X ((n : ℝ≥0) * τ) ω < x}) := add_le_add le_rfl hRefl
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add le_rfl (measure_large_grid_increment_le hX τ n ha hδ)

end Discrete

section Limit

/-- **A grid point near `s`.** Every `s ≤ nτ` is within `τ` of a grid point `kτ`, `k ≤ n`. -/
lemma BrownianReflection.exists_grid_point_within_mesh {τ s : ℝ≥0} {n : ℕ}
    (hs : s ≤ (n : ℝ≥0) * τ) :
    ∃ k ≤ n, dist ((k : ℝ≥0) * τ) s ≤ τ := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · have hs0 : s = 0 := le_antisymm (by simpa using hs) zero_le
    exact ⟨0, Nat.zero_le _, by simp [hs0]⟩
  · have hτ0 : (0 : ℝ) < τ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ)
    have hs' : (s : ℝ) ≤ n * τ := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s / τ := div_nonneg s.2 hτ0.le
    have hk1 : (⌊(s : ℝ) / τ⌋₊ : ℝ) ≤ s / τ := Nat.floor_le hs0
    have hk2 : (s : ℝ) / τ < ⌊(s : ℝ) / τ⌋₊ + 1 := Nat.lt_floor_add_one _
    have a1 : (⌊(s : ℝ) / τ⌋₊ : ℝ) * τ ≤ s := (le_div_iff₀ hτ0).1 hk1
    have a2 : (s : ℝ) < (⌊(s : ℝ) / τ⌋₊ + 1) * τ := (div_lt_iff₀ hτ0).1 hk2
    refine ⟨⌊(s : ℝ) / τ⌋₊, Nat.floor_le_of_le ((div_le_iff₀ hτ0).2 hs'), ?_⟩
    rw [NNReal.dist_eq]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A continuous path above `b` somewhere on `[0, t]` is above `b` on the grid of mesh `t/n`
for all large `n`.** -/
lemma BrownianReflection.eventually_exists_grid_ge_of_lt {ω : Ω}
    (hc : Continuous fun u ↦ X u ω) {t s : ℝ≥0} (hst : s ≤ t)
    {b : ℝ} (hb : b < X s ω) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ k ≤ m + 1, b ≤ X ((k : ℝ≥0) * (t / ((m + 1 : ℕ) : ℝ≥0))) ω := by
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1
      (hc.continuousAt (x := s)) (X s ω - b) (sub_pos.2 hb)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : s ≤ ((m + 1 : ℕ) : ℝ≥0) * (t / ((m + 1 : ℕ) : ℝ≥0)) := by
    rw [mul_div_cancel₀ t (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))]
    exact hst
  obtain ⟨k, hk, hdist⟩ := exists_grid_point_within_mesh hs
  refine ⟨k, hk, ?_⟩
  have hτη : ((t / ((m + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) < η := by
    push_cast
    rw [div_lt_iff₀ hm1]
    have h1 : (t : ℝ) / η < (m : ℝ) + 1 :=
      hN.trans_le ((Nat.cast_le.2 hm).trans (le_add_of_nonneg_right zero_le_one))
    have h2 := (div_lt_iff₀ hη).1 h1
    linarith
  have hd := hcont (x := (k : ℝ≥0) * (t / ((m + 1 : ℕ) : ℝ≥0))) (hdist.trans_lt hτη)
  rw [Real.dist_eq] at hd
  have := (abs_lt.1 hd).1
  linarith

/-- The probability that a pre-Brownian motion sits at exactly `a > 0` at time `t` is zero. -/
lemma BrownianReflection.measure_level_eq_zero_of_pos (hX : IsPreBrownianReal X P)
    (t : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    P {ω | X t ω = a} = 0 := by
  by_cases ht : t = 0
  · subst ht
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hX.eval_zero_ae_eq_zero)
    show ¬ X 0 ω = 0
    intro h
    have hω' : X 0 ω = a := hω
    linarith
  · haveI := nullSingletonClass_gaussianReal (μ := 0) ht
    exact ((hX.hasLaw_eval t).measure_eq (p := fun x ↦ x = a) (measurableSet_singleton a)).trans
      (measure_singleton a)

/-- **Upper bound for the maximum over `[0, t]`, with the endpoint.** For a Brownian motion with
measurable sections, `P(∃ s ≤ t, b < B_s, B_t < x) ≤ P(2b − x < B_t)`. -/
lemma BrownianReflection.measure_strict_crossing_inter_le (hB : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) (b x : ℝ) :
    P ({ω | ∃ s : ℝ≥0, s ≤ t ∧ b < X s ω} ∩ {ω | X t ω < x})
      ≤ P {ω | 2 * b - x < X t ω} := by
  let H : ℕ → Set Ω := fun m ↦
    {ω | ∃ k ≤ m + 1, b ≤ X ((k : ℝ≥0) * (t / ((m + 1 : ℕ) : ℝ≥0))) ω} ∩ {ω | X t ω < x}
  let F : ℕ → Set Ω := fun N ↦ ⋂ m ≥ N, H m
  have hH : ∀ m, P (H m) ≤ P {ω | 2 * b - x < X t ω} := by
    intro m
    have hn : ((m + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have h := measure_exists_grid_inter_lt_le hB.toIsPreBrownianReal hm
      (t / ((m + 1 : ℕ) : ℝ≥0)) (m + 1) b x
    rw [mul_div_cancel₀ t hn] at h
    exact h
  have hmono : Monotone F := fun N N' hNN' ω hω ↦ by
    simp only [F, Set.mem_iInter] at hω ⊢
    exact fun m hm ↦ hω m (hNN'.trans hm)
  have hL : P (⋃ N, F N) ≤ P {ω | 2 * b - x < X t ω} := by
    rw [hmono.measure_iUnion]
    exact iSup_le fun N ↦ (measure_mono (Set.iInter₂_subset N le_rfl)).trans (hH N)
  refine (measure_mono_ae ?_).trans hL
  filter_upwards [hB.cont] with ω hω ⟨⟨s, hst, hb⟩, hG⟩
  obtain ⟨N, hN⟩ := eventually_exists_grid_ge_of_lt hω hst hb
  exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun m hm ↦ ⟨hN m hm, hG⟩⟩

/-- **Lower bound for the maximum over `[0, t]`, with the endpoint.** For a pre-Brownian motion
with measurable sections, `a > 0` and `x ≤ a`,
`P(2a − x < B_t) ≤ P(∃ s ≤ t, a ≤ B_s, B_t < x)`. -/
lemma BrownianReflection.measure_lt_le_crossing_inter (hX : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) :
    P {ω | 2 * a - x < X t ω}
      ≤ P ({ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ∩ {ω | X t ω < x}) := by
  -- first, for each `δ > 0`, the grid inequality in the limit `n → ∞`
  have hδ : ∀ δ : ℝ, 0 < δ → P {ω | 2 * a - x + 2 * δ < X t ω}
      ≤ P ({ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ∩ {ω | X t ω < x}) := by
    intro δ hδ
    have hbound : ∀ m : ℕ, P {ω | 2 * a - x + 2 * δ < X t ω}
        ≤ P ({ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ∩ {ω | X t ω < x})
          + ENNReal.ofReal (3 * (t : ℝ) ^ 2 / δ ^ 4 * (1 / ((m : ℝ) + 1))) := by
      intro m
      have hn : ((m + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
      have h := measure_lt_add_le hX hm (t / ((m + 1 : ℕ) : ℝ≥0)) (m + 1) ha hx hδ
      rw [mul_div_cancel₀ t hn] at h
      refine h.trans (add_le_add ?_ ?_)
      · exact measure_mono fun ω ⟨⟨k, hk, hak⟩, hG⟩ ↦
          ⟨⟨(k : ℝ≥0) * (t / ((m + 1 : ℕ) : ℝ≥0)), by
            calc (k : ℝ≥0) * (t / ((m + 1 : ℕ) : ℝ≥0))
                ≤ ((m + 1 : ℕ) : ℝ≥0) * (t / ((m + 1 : ℕ) : ℝ≥0)) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) zero_le
              _ = t := mul_div_cancel₀ t hn, hak⟩, hG⟩
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        push_cast
        have : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp <;> ring
    have h0 : Tendsto (fun m : ℕ ↦ 3 * (t : ℝ) ^ 2 / δ ^ 4 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (3 * (t : ℝ) ^ 2 / δ ^ 4)
    have h1 := ENNReal.tendsto_ofReal h0
    rw [ENNReal.ofReal_zero] at h1
    have h2 := tendsto_const_nhds (x := P ({ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω}
      ∩ {ω | X t ω < x})) |>.add h1
    rw [add_zero] at h2
    exact ge_of_tendsto' h2 hbound
  -- then `δ ↓ 0`
  let C : ℕ → Set Ω := fun j ↦ {ω | 2 * a - x + 2 * (1 / ((j : ℝ) + 1)) < X t ω}
  have hCmono : Monotone C := fun i j hij ω hω ↦ by
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact lt_of_le_of_lt (by linarith) (show 2 * a - x + 2 * (1 / ((i : ℝ) + 1)) < X t ω from hω)
  have hCunion : (⋃ j, C j) = {ω | 2 * a - x < X t ω} := by
    ext ω
    simp only [C, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, hj⟩
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    · intro hω
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < (X t ω - (2 * a - x)) / 2 by linarith)
      exact ⟨j, by linarith⟩
  rw [← hCunion, hCmono.measure_iUnion]
  exact iSup_le fun j ↦ hδ _ (by positivity)

end Limit

section Main

/-- The probability that a pre-Brownian motion sits at a level `a` at time `t` is zero when
`a > 0`; hence `P(a ≤ B_t) = P(a < B_t)`. -/
lemma BrownianReflection.measure_Ici_eq_Ioi_of_pos (hX : IsPreBrownianReal X P) (t : ℝ≥0)
    {a : ℝ} (ha : 0 < a) : P {ω | a ≤ X t ω} = P {ω | a < X t ω} := by
  refine le_antisymm ?_ (measure_mono fun ω hω ↦ (show a < X t ω from hω).le)
  calc P {ω | a ≤ X t ω} ≤ P ({ω | a < X t ω} ∪ {ω | X t ω = a}) :=
        measure_mono fun ω hω ↦ (lt_or_eq_of_le (show a ≤ X t ω from hω)).imp id Eq.symm
    _ ≤ P {ω | a < X t ω} + P {ω | X t ω = a} := measure_union_le _ _
    _ = P {ω | a < X t ω} := by rw [measure_level_eq_zero_of_pos hX t ha, add_zero]

/-- **The joint reflection identity, for sections that are measurable.** -/
theorem BrownianReflection.reflection_inter_of_measurable (hB : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) {t : ℝ≥0} {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) :
    P ({ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ∩ {ω | X t ω < x}) = P {ω | 2 * a - x < X t ω} := by
  haveI : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hnull := measure_level_eq_zero_of_pos hB.toIsPreBrownianReal t
    (show 0 < 2 * a - x by linarith)
  apply le_antisymm
  · -- upper bound, shifting the level down by `1/(j+1)`
    let D : ℕ → Set Ω := fun j ↦ {ω | 2 * (a - 1 / ((j : ℝ) + 1)) - x < X t ω}
    have hDanti : Antitone D := fun i j hij ω hω ↦ by
      have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact lt_of_le_of_lt (by linarith)
        (show 2 * (a - 1 / ((j : ℝ) + 1)) - x < X t ω from hω)
    have hDinter : (⋂ j, D j) = {ω | 2 * a - x ≤ X t ω} := by
      ext ω
      simp only [D, Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · intro h
        by_contra hlt
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt
          (show 0 < (2 * a - x - X t ω) / 2 by linarith [not_le.1 hlt])
        linarith [h j]
      · intro h j
        have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith
    have hDmeas : ∀ j, NullMeasurableSet (D j) P := fun j ↦
      (measurableSet_lt measurable_const (hm t)).nullMeasurableSet
    have hlim := tendsto_measure_iInter_atTop hDmeas hDanti ⟨0, measure_ne_top _ _⟩
    rw [hDinter, measure_Ici_eq_Ioi_of_pos hB.toIsPreBrownianReal t
      (show 0 < 2 * a - x by linarith)] at hlim
    refine ge_of_tendsto' hlim fun j ↦ ?_
    refine le_trans ?_ (measure_strict_crossing_inter_le hB hm t (a - 1 / ((j : ℝ) + 1)) x)
    refine measure_mono fun ω ⟨⟨s, hst, has⟩, hG⟩ ↦ ⟨⟨s, hst, ?_⟩, hG⟩
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    show a - 1 / ((j : ℝ) + 1) < X s ω
    linarith [show a ≤ X s ω from has]
  · exact measure_lt_le_crossing_inter hB.toIsPreBrownianReal hm t ha hx

/-- **The reflection principle, for sections that are measurable.** The case `x = a` of
`reflection_inter_of_measurable`: a path that ends below `a` after touching it is the reflection
of a path that ends above `a`. -/
theorem BrownianReflection.reflection_of_measurable (hB : IsBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) {t : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} = 2 * P {ω | a ≤ X t ω} := by
  have hdiff : {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} \ {ω | X t ω < a} = {ω | a ≤ X t ω} := by
    ext ω
    simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨t, le_rfl, h⟩, h⟩⟩
  have h := measure_inter_add_diff
    {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} (μ := P)
    (measurableSet_lt (hm t) measurable_const : MeasurableSet {ω | X t ω < a})
  have h2a : 2 * a - a = a := by ring
  rw [hdiff, reflection_inter_of_measurable hB hm ha le_rfl, h2a] at h
  rw [← h, ← measure_Ici_eq_Ioi_of_pos hB.toIsPreBrownianReal t ha, two_mul]

/-- A Brownian motion has a modification with measurable sections that is again a Brownian motion
and agrees with it almost surely on all paths. -/
lemma BrownianReflection.exists_measurable_modification (hB : IsBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ IsBrownianReal Y P
      ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω :=
  ⟨IsPreBrownianReal.mk X hB.toIsPreBrownianReal, fun t ↦ hB.toIsPreBrownianReal.measurable_mk t,
    hB.toIsPreBrownianReal.isBrownianReal_mk, hB.mk_ae_forall_eq⟩

/-- **The joint reflection identity** (Karatzas–Shreve, Prop. 2.8.1). For a Brownian motion `B`,
a time `t`, a level `a > 0` and an endpoint `x ≤ a`,

  `P(B_s ≥ a for some s ∈ [0, t], B_t < x) = P(B_t > 2a − x)`.

The paths that touch `a` and end below `x` are the reflections, about `a` at the first passage, of
the paths that end above `2a − x`. The grid argument of `MathFinLib.measure_exists_grid_inter_lt_le`
and `MathFinLib.measure_lt_add_le` is the one of the reflection principle, with the endpoint
constraint carried along. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.reflection_inter_lt
    (hB : IsBrownianReal X P) {t : ℝ≥0} {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) :
    P ({ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ∩ {ω | X t ω < x}) = P {ω | 2 * a - x < X t ω} := by
  obtain ⟨Y, hYm, hYB, hYX⟩ := exists_measurable_modification hB
  have h1 : {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} ∩ {ω | X t ω < x}
      =ᵐ[P] {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ Y s ω} ∩ {ω | Y t ω < x} := by
    filter_upwards [hYX] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hω]
  have h2 : {ω | 2 * a - x < X t ω} =ᵐ[P] {ω | 2 * a - x < Y t ω} := by
    filter_upwards [hYX] with ω hω
    simp only [Set.mem_setOf_eq, hω]
  rw [measure_congr h1, measure_congr h2]
  exact reflection_inter_of_measurable hYB hYm ha hx

/-- **The reflection principle** (Saporito, Theorem 5.1.7). For a Brownian motion `B`, a time
`t` and a level `a > 0`,

  `P(B_s ≥ a for some s ∈ [0, t]) = 2 · P(B_t ≥ a)`.

It is the case `x = a` of the joint reflection identity `IsBrownianReal.reflection_inter_lt`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.reflection_principle
    (hB : IsBrownianReal X P) {t : ℝ≥0} {a : ℝ}
    (ha : 0 < a) :
    P {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} = 2 * P {ω | a ≤ X t ω} := by
  obtain ⟨Y, hYm, hYB, hYX⟩ := exists_measurable_modification hB
  have h1 : {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ X s ω} =ᵐ[P] {ω | ∃ s : ℝ≥0, s ≤ t ∧ a ≤ Y s ω} := by
    filter_upwards [hYX] with ω hω
    simp only [Set.mem_setOf_eq, hω]
  have h2 : {ω | a ≤ X t ω} =ᵐ[P] {ω | a ≤ Y t ω} := by
    filter_upwards [hYX] with ω hω
    simp only [Set.mem_setOf_eq, hω]
  rw [measure_congr h1, measure_congr h2]
  exact reflection_of_measurable hYB hYm ha

/-- **The reflection principle for the passage above a level.** For a Brownian motion `B`, a time
`t` and a level `a > 0`, the probability that `B` exceeds `a` at some time `s ≤ t` is
`2 P(B t ≥ a)`, as for the event that `B` reaches `a`. In particular the maximum of `B` over
`[0, t]` has no atom at `a`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.reflection_principle_lt
    (hB : IsBrownianReal X P) {t : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ s : ℝ≥0, s ≤ t ∧ a < X s ω} = 2 * P {ω | a ≤ X t ω} := by
  -- both sides are limits from the right in the level
  have h1 := tendsto_measure_exists_ge_nhdsGT P X (Set.Iic t) a
  have h2 := tendsto_measure_exists_ge_nhdsGT P X {t} a
  simp only [Set.mem_singleton_iff, exists_eq_left] at h2
  rw [BrownianReflection.measure_Ici_eq_Ioi_of_pos hB.toIsPreBrownianReal t ha]
  refine tendsto_nhds_unique h1
    ((ENNReal.Tendsto.const_mul h2 (.inr ENNReal.ofNat_ne_top)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (hB.reflection_principle (ha.trans hb)).symm

end Main

end MathFinLib
