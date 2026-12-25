/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
public import MathFinLib.Probability.Martingales.Semimartingale.LeftPointSums
public import MathFinLib.Probability.Analysis.JointVersion
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
import MathFinLib.Probability.Analysis.MarginalIntegrals

/-!
# The stochastic Fubini theorem for integrators

Let `X` be an integrator, for instance a semimartingale with jumps, let `μ` be a finite measure on a
space of parameters `a`, and let `H (a, ·)` be bounded predictable integrands which are measurable
in `a` and the predictable variable together. Then
`∫ (∫₀ᵗ H (a, ·) dX) dμ(a) = ∫₀ᵗ (∫ H (a, ·) dμ(a)) dX` almost surely. The left side needs a version
of the integrals which is measurable in `(a, ω)`; its positive part is assumed to be `μ`-integrable,
which costs nothing when the integrals have a sign, and the integrability of the negative part is
then a conclusion.

The proof takes independent draws `a₀, a₁, …` from `μ` and applies the strong law of large numbers
twice. For the integrands, `(∑_{i < n} H (aᵢ, z)) / n → ∫ H (a, z) dμ(a)` for almost every `z` under
a control measure of `X`, so the integrals converge in probability. For the integrals themselves,
the averages tend to `∫ Y (a, ω) dμ(a)`. No decomposition of `X` into a local martingale and a
process of finite variation is used, no localisation, and no completeness of the filtration.

**What is not proved.** Protter and Veraar prove more in three respects.
* The integrability of the positive part of `Y · ω` is a hypothesis. The sources do not need it.
* The equation is for one time `t`. Nothing is said about the paths of `Y` as functions of `t`.
* The integrands are bounded. Protter asks only that `(∫ H² dμ)^(1/2)` be integrable against `X`,
  and Veraar, for a continuous `X = M + A`, that almost surely `∫ (∫ H² d[M])^(1/2) dμ` and
  `∫∫ |H| |dA| dμ` be finite.

For Itô integrals against Brownian motion `Probability/Brownian/Ito/StochasticFubiniProcess` has
another theorem of this name, `stochFubini_exists_versions`: the integrands are a Bochner integrable
family in `L²`, the versions are constructed, and the equation holds for all times at once. Neither
theorem is a case of the other.

Bounded integrands which depend measurably on a parameter have such a version `Y`
(`IsIntegralOperator.exists_measurable_version`), by a monotone class argument.

The tool for it is a version of a limit in probability which is measurable in a
parameter: if processes `Yn n a`, measurable in `(a, ω)`, converge for each `a` uniformly on bounded
time intervals in probability, then the limits have a version which is measurable in `(a, ω)`, and
each of its paths is a uniform limit of paths of a subsequence. Properties such as monotonicity and
continuity pass to all its paths. The local time is constructed in this way
(`Probability/Martingales/LocalTime/Tanaka`).

## Main results

* `IsIntegralOperator.stochFubini`: the stochastic Fubini theorem.
* `IsIntegralOperator.exists_measurable_version`: a jointly measurable version of the integrals.
* `exists_measurable_version_of_tendstoUcp`: a jointly measurable version of limits in probability.
* `ae_ae_tendsto_average`: the strong law of large numbers for a function with a parameter.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], §IV.6
* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012]

## Tags

stochastic Fubini theorem, integral with a parameter, jointly measurable version, strong law of
large numbers, control measure, MSC 60H05, MSC 28A35, MSC 60F15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-! ### Measurable versions of limits in probability -/

/-- Paths whose increments along a sequence are geometrically small converge uniformly on bounded
time intervals. -/
private theorem tendstoUniformlyOn_limUnder_of_supUpTo_lt {W : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ᶠ k : ℕ in atTop, supUpTo k (W (k + 1) - W k) ω < 2⁻¹ ^ k) (T : ℝ≥0) :
    TendstoUniformlyOn (fun k t ↦ W k t ω) (fun t ↦ limUnder atTop fun k ↦ W k t ω) atTop
      (Iic T) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  obtain ⟨m, hmT⟩ := exists_nat_ge T
  set M := max K m
  have hstep {t : ℝ≥0} (ht : t ≤ T) (j : ℕ) :
      edist (W (j + M) t ω) (W (j + 1 + M) t ω) ≤ 1 / 2 ^ j := by
    rw [edist_comm, eDist_eq_eNorm_sub, one_div, ENNReal.inv_pow]
    have h3 : t ≤ ((j + M : ℕ) : ℝ≥0) := (ht.trans hmT).trans
      (Nat.cast_le.2 ((le_max_right _ _).trans (Nat.le_add_left _ _)))
    have h4 := (enorm_le_supUpTo (W (j + M + 1) - W (j + M)) h3 ω).trans
      (hK (j + M) ((le_max_left _ _).trans (Nat.le_add_left _ _))).le
    rw [show j + 1 + M = j + M + 1 by ring]
    exact h4.trans (pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right _ _))
  have hlim {t : ℝ≥0} (ht : t ≤ T) : Tendsto (fun j ↦ W (j + M) t ω) atTop
      (𝓝 (limUnder atTop fun k ↦ W k t ω)) := by
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_edist_le_geometric_two 1 (by simp) (hstep ht))
    rwa [((tendsto_add_atTop_iff_nat (f := fun k ↦ W k t ω) M).1 hx).limUnder_eq]
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have h0 : Tendsto (fun j : ℕ ↦ 2 * (2⁻¹ : ℝ≥0∞) ^ j) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) (.inr (by simp))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h0.eventually (eventually_lt_nhds hε))
  filter_upwards [eventually_ge_atTop (J + M)] with k hk t ht
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h5 := edist_le_of_edist_le_geometric_two_of_tendsto 1 (hstep ht) (hlim ht) (J + j)
  rw [edist_comm, show J + M + j = J + j + M by ring]
  refine h5.trans_lt ?_
  rw [mul_one, div_eq_mul_inv, ENNReal.inv_pow]
  exact hJ _ (Nat.le_add_right _ _)

private theorem measurable_supUpTo_sub {Y Z : α → ℝ≥0 → Ω → ℝ}
    (hY : ∀ t, Measurable fun p : α × Ω ↦ Y p.1 t p.2) (hYc : ∀ a ω, IsRightContinuous (Y a · ω))
    (hZ : ∀ t, Measurable fun p : α × Ω ↦ Z p.1 t p.2) (hZc : ∀ a ω, IsRightContinuous (Z a · ω))
    (T : ℝ≥0) : Measurable fun p : α × Ω ↦ supUpTo T (Y p.1 - Z p.1) p.2 := by
  have h := measurable_uncurry_supUpTo (Z := fun t (p : α × Ω) ↦ Y p.1 t p.2 - Z p.1 t p.2)
    (fun t ↦ (hY t).sub (hZ t)) fun p ↦ (hYc p.1 p.2).sub (hZc p.1 p.2)
  exact h.comp (measurable_const (a := T).prodMk measurable_id)

/-- A subsequence which depends measurably on the parameter and along which the increments are
geometrically small in probability. -/
private theorem exists_measurable_subseq [SFinite P] {Yn : ℕ → α → ℝ≥0 → Ω → ℝ}
    {Z : α → ℝ≥0 → Ω → ℝ} (hm : ∀ n t, Measurable fun p : α × Ω ↦ Yn n p.1 t p.2)
    (hc : ∀ n a ω, IsRightContinuous (Yn n a · ω))
    (h : ∀ a, TendstoUcp P (fun n ↦ Yn n a) atTop (Z a)) :
    ∃ φ : ℕ → α → ℕ, (∀ k, Measurable (φ k)) ∧ (∀ a, Tendsto (φ · a) atTop atTop) ∧
      ∀ (k : ℕ) a, P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ supUpTo k (Yn (φ (k + 1) a) a - Yn (φ k a) a) ω}
        ≤ 2⁻¹ ^ k := by
  classical
  have h2 (k : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by simp) k
  have hex (k : ℕ) (a : α) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ supUpTo k (Yn m a - Yn n a) ω} ≤ 2⁻¹ ^ k := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h a).eventually_le k (ENNReal.half_pos (h2 k).ne')
      (ENNReal.half_pos (h2 k).ne'))
    refine ⟨N, fun m hmN n hnN ↦ ?_⟩
    have e : Yn m a - Yn n a = (Yn m a - Z a) + (Z a - Yn n a) := by abel
    rw [e]
    refine (measure_le_add_supUpTo_le _ _ _ _).trans ((add_le_add (hN m hmN) ?_).trans_eq
      (ENNReal.add_halves _))
    simpa only [supUpTo_sub_comm _ (Z a)] using hN n hnN
  have hqm (k : ℕ) : Measurable fun a ↦ Nat.find (hex k a) := by
    refine measurable_find _ fun N ↦ ?_
    simp only [ofPred_forall]
    refine .iInter fun m ↦ .iInter fun _ ↦ .iInter fun n ↦ .iInter fun _ ↦ ?_
    exact measurable_measure_prodMk_left (measurableSet_le measurable_const
      (measurable_supUpTo_sub (hm m) (hc m) (hm n) (hc n) k)) measurableSet_Iic
  have hq (k : ℕ) (a : α) {l : ℕ} (hl : k ≤ l) :
      Nat.find (hex k a) ≤ l + ∑ j ∈ Finset.range (l + 1), Nat.find (hex j a) :=
    (Finset.single_le_sum (f := fun j ↦ Nat.find (hex j a)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (Nat.le_add_left _ _)
  refine ⟨fun k a ↦ k + ∑ j ∈ Finset.range (k + 1), Nat.find (hex j a), fun k ↦
    measurable_const.add (Finset.measurable_fun_sum _ fun j _ ↦ hqm j),
    fun a ↦ tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ _) tendsto_id, fun k a ↦ ?_⟩
  exact Nat.find_spec (hex k a) _ (hq k a k.le_succ) _ (hq k a le_rfl)

/-- **A jointly measurable version of limits in probability.** Let the processes `Yn n a` be
measurable in the parameter `a` and the scenario together, with right-continuous paths, and let
`Yn n a` tend to `Z a` uniformly on bounded time intervals in probability, for each `a`. Then there
is a `Y` which is measurable in `(a, ω)` at each time and indistinguishable from `Z a` for each `a`.
Each path of `Y` is zero, or the locally uniform limit of the paths of `Yn` along a subsequence. -/
theorem exists_measurable_version_of_tendstoUcp [SFinite P] {Yn : ℕ → α → ℝ≥0 → Ω → ℝ}
    {Z : α → ℝ≥0 → Ω → ℝ} (hm : ∀ n t, Measurable fun p : α × Ω ↦ Yn n p.1 t p.2)
    (hc : ∀ n a ω, IsRightContinuous (Yn n a · ω))
    (h : ∀ a, TendstoUcp P (fun n ↦ Yn n a) atTop (Z a)) :
    ∃ Y : α → ℝ≥0 → Ω → ℝ, (∀ t, Measurable fun p : α × Ω ↦ Y p.1 t p.2) ∧
      (∀ a, ∀ᵐ ω ∂P, ∀ t, Y a t ω = Z a t ω) ∧
      ∀ a ω, (∀ t, Y a t ω = 0) ∨ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        ∀ T, TendstoUniformlyOn (fun k t ↦ Yn (φ k) a t ω) (Y a · ω) atTop (Iic T) := by
  classical
  obtain ⟨φ, hφm, hφt, hφ⟩ := exists_measurable_subseq hm hc h
  have hWm (k : ℕ) (t : ℝ≥0) : Measurable fun p : α × Ω ↦ Yn (φ k p.1) p.1 t p.2 :=
    ((stronglyMeasurable_uncurry_index (ρ := fun n (p : α × Ω) ↦ Yn n p.1 t p.2)
      (fun n ↦ (hm n t).stronglyMeasurable) ((hφm k).comp measurable_fst)).measurable).comp
        (measurable_id.prodMk measurable_id)
  set G : Set (α × Ω) := {p | ∀ᶠ k : ℕ in atTop,
    supUpTo k (Yn (φ (k + 1) p.1) p.1 - Yn (φ k p.1) p.1) p.2 < 2⁻¹ ^ k} with hG
  have hGm : MeasurableSet G := by
    have e : G = ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k),
        {p | supUpTo k (Yn (φ (k + 1) p.1) p.1 - Yn (φ k p.1) p.1) p.2 < 2⁻¹ ^ k} := by
      ext p
      simp [hG, eventually_atTop]
    rw [e]
    exact .iUnion fun K ↦ .iInter fun k ↦ .iInter fun _ ↦ measurableSet_lt
      (measurable_supUpTo_sub (Y := fun a ↦ Yn (φ (k + 1) a) a) (Z := fun a ↦ Yn (φ k a) a)
        (hWm (k + 1)) (fun a ↦ hc _ a) (hWm k) (fun a ↦ hc _ a) k) measurable_const
  have hGae (a : α) : ∀ᵐ ω ∂P, (a, ω) ∈ G := ae_eventually_lt_two_inv_pow (hφ · a)
  have hunif {a : α} {ω : Ω} (hp : (a, ω) ∈ G) (T : ℝ≥0) :
      TendstoUniformlyOn (fun k t ↦ Yn (φ k a) a t ω)
        (fun t ↦ limUnder atTop fun k ↦ Yn (φ k a) a t ω) atTop (Iic T) :=
    tendstoUniformlyOn_limUnder_of_supUpTo_lt (W := fun k ↦ Yn (φ k a) a) hp T
  refine ⟨fun a t ω ↦ G.indicator (fun p ↦ limUnder atTop fun k ↦ Yn (φ k p.1) p.1 t p.2) (a, ω),
    fun t ↦ ?_, fun a ↦ ?_, fun a ω ↦ ?_⟩
  · exact (StronglyMeasurable.limUnder (l := atTop)
      fun k ↦ (hWm k t).stronglyMeasurable).measurable.indicator hGm
  · refine (((h a).comp (hφt a)).ae_eq_of_tendsto ?_).mono fun ω hω t ↦ (hω t).symm
    filter_upwards [hGae a] with ω hω t
    rw [indicator_of_mem hω]
    exact (hunif hω t).tendsto_at (mem_Iic.2 le_rfl)
  · by_cases hω : (a, ω) ∈ G
    · refine .inr ⟨fun k ↦ φ k a, hφt a, fun T ↦ ?_⟩
      simp only [indicator_of_mem hω]
      exact hunif hω T
    · exact .inl fun t ↦ indicator_of_notMem hω _

/-! ### A measurable version of the integrals -/

/-- The integrand `H` is measurable and bounded, and its integrals have a version which is
measurable in the parameter and right-continuous in time. -/
private def HasMeasurableVersion [MeasurableSpace α] [MeasurableSpace (ℝ≥0 × Ω)] (P : Measure Ω)
    (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) (H : α × (ℝ≥0 × Ω) → ℝ) : Prop :=
  Measurable H ∧ (∃ c, ∀ p, |H p| ≤ c) ∧ ∃ Y : α → ℝ≥0 → Ω → ℝ,
    (∀ t, Measurable fun p : α × Ω ↦ Y p.1 t p.2) ∧ (∀ a ω, IsRightContinuous (Y a · ω)) ∧
    ∀ a, ∀ᵐ ω ∂P, ∀ t, Y a t ω = I (fun z ↦ H (a, z)) t ω

/-- **A jointly measurable version of the integrals.** Let `H` be bounded and measurable for the
product of the σ-algebra of the parameters with the predictable σ-algebra. Then there is a `Y`,
measurable in `(a, ω)` at each time and with right-continuous paths, such that `Y a` is
indistinguishable from `∫ H (a, ·) dX` for every `a`. -/
theorem IsIntegralOperator.exists_measurable_version [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P X I) {H : α × (ℝ≥0 × Ω) → ℝ}
    (hH : Measurable[mα.prod 𝓕.predictable] H) {c : ℝ} (hc : ∀ p, |H p| ≤ c) :
    ∃ Y : α → ℝ≥0 → Ω → ℝ, (∀ t, Measurable fun p : α × Ω ↦ Y p.1 t p.2) ∧
      (∀ a ω, IsRightContinuous (Y a · ω)) ∧
      ∀ a, ∀ᵐ ω ∂P, ∀ t, Y a t ω = I (fun z ↦ H (a, z)) t ω := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hsec {G : α × (ℝ≥0 × Ω) → ℝ} (hG : Measurable G) (x : α) :
      StronglyMeasurable[𝓕.predictable] fun z ↦ G (x, z) :=
    (hG.comp measurable_prodMk_left).stronglyMeasurable
  have hbd {G : α × (ℝ≥0 × Ω) → ℝ} {d : ℝ} (hG : ∀ p, |G p| ≤ d) (x : α) :
      IsLocallyBounded 𝓕 P fun z ↦ G (x, z) :=
    isLocallyBounded_of_bounded (c := d) fun z ↦ hG (x, z)
  -- linear combinations
  have hadd {G K : α × (ℝ≥0 × Ω) → ℝ} (r : ℝ) (hG : HasMeasurableVersion P I G)
      (hK : HasMeasurableVersion P I K) : HasMeasurableVersion P I fun p ↦ G p + r * K p := by
    obtain ⟨hGm, ⟨d, hd⟩, Y, hYm, hYc, hYe⟩ := hG
    obtain ⟨hKm, ⟨e, he⟩, Z, hZm, hZc, hZe⟩ := hK
    refine ⟨hGm.add (measurable_const.mul hKm), ⟨d + |r| * e, fun p ↦ ?_⟩,
      fun x t ω ↦ Y x t ω + r * Z x t ω, fun t ↦ (hYm t).add (measurable_const.mul (hZm t)),
      fun x ω t ↦ (hYc x ω t).add (continuousWithinAt_const.mul (hZc x ω t)), fun x ↦ ?_⟩
    · refine (abs_add_le _ _).trans (add_le_add (hd p) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he p) (abs_nonneg r)
    · filter_upwards [hYe x, hZe x, hI.add_smul r _ _ (hsec hGm x) (hbd hd x) (hsec hKm x)
        (hbd he x)] with ω h1 h2 h3 t
      rw [h1, h2]
      exact (h3 t).symm
  -- bounded pointwise limits
  have hlim {Gn : ℕ → α × (ℝ≥0 × Ω) → ℝ} {G : α × (ℝ≥0 × Ω) → ℝ} {d : ℝ}
      (hn : ∀ n, HasMeasurableVersion P I (Gn n)) (hGm : Measurable G) (hd : ∀ n p, |Gn n p| ≤ d)
      (hG : ∀ p, Tendsto (fun n ↦ Gn n p) atTop (𝓝 (G p))) : HasMeasurableVersion P I G := by
    choose hm _ Yn hYm hYc hYe using hn
    have hucp (x : α) : TendstoUcp P (fun n ↦ Yn n x) atTop (I fun z ↦ G (x, z)) :=
      (hI.tendsto (fun n z ↦ Gn n (x, z)) (fun z ↦ G (x, z)) (fun _ ↦ d)
        (fun n ↦ hsec (hm n) x) (hsec hGm x)
        (isLocallyBounded_of_bounded (c := |d|) fun _ ↦ le_rfl) (fun n z ↦ hd n (x, z))
        fun z ↦ hG (x, z)).congr (fun n ↦ (hYe n x).mono fun ω h t ↦ (h t).symm)
        (ae_of_all _ fun _ _ ↦ rfl)
    obtain ⟨Y, hm', he, hp⟩ := exists_measurable_version_of_tendstoUcp hYm hYc hucp
    refine ⟨hGm, ⟨d, fun p ↦ le_of_tendsto' (hG p).abs fun n ↦ hd n p⟩, Y, hm', fun x ω ↦ ?_, he⟩
    rcases hp x ω with h0 | ⟨φ, -, hU⟩
    · rw [funext h0]
      exact continuous_const.isRightContinuous
    intro t
    refine (continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt (s := Ici t)
      (mem_Ici.2 le_rfl) fun u hu ↦ ?_).mono Ioi_subset_Ici_self
    obtain ⟨k, hk⟩ := (hU (t + 1) u hu).exists
    exact ⟨Iic (t + 1), mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)),
      fun s ↦ Yn (φ k) x s ω, continuousWithinAt_Ioi_iff_Ici.1 (hYc (φ k) x ω t), hk⟩
  -- indicators of rectangles
  have hrect {s : Set α} (hs : MeasurableSet s) {u : Set (ℝ≥0 × Ω)} (hu : MeasurableSet u) :
      HasMeasurableVersion P I ((s ×ˢ u).indicator fun _ ↦ (1 : ℝ)) := by
    have hm : StronglyMeasurable[𝓕.predictable] (u.indicator fun _ ↦ (1 : ℝ)) :=
      (measurable_const.indicator hu).stronglyMeasurable
    have hb : IsLocallyBounded 𝓕 P (u.indicator fun _ ↦ (1 : ℝ)) := isLocallyBounded_indicator_one u
    refine ⟨measurable_const.indicator (hs.prod hu), ⟨1, fun p ↦ ?_⟩,
      fun x t ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) x * I (u.indicator fun _ ↦ 1) t ω,
      fun t ↦ ((measurable_const.indicator hs).comp measurable_fst).mul
        (((hI.adapted _ hm hb t).mono (𝓕.le t)).measurable.comp measurable_snd),
      fun x ω t ↦ continuousWithinAt_const.mul ((hI.cadlag _ hm hb ω).isRightContinuous t),
      fun x ↦ ?_⟩
    · by_cases hp : p ∈ s ×ˢ u <;> simp [hp]
    have e : (fun z ↦ (s ×ˢ u).indicator (fun _ ↦ (1 : ℝ)) (x, z))
        = s.indicator (fun _ ↦ (1 : ℝ)) x • u.indicator fun _ ↦ (1 : ℝ) := by
      funext z
      by_cases hx : x ∈ s <;> by_cases hz : z ∈ u <;> simp [hx, hz]
    filter_upwards [hI.smul_ae_eq (s.indicator (fun _ ↦ (1 : ℝ)) x) hm hb] with ω h t
    rw [e, h t]
  have hempty : HasMeasurableVersion P I ((∅ : Set (α × (ℝ≥0 × Ω))).indicator fun _ ↦ (1 : ℝ)) := by
    simpa using hrect (s := ∅) .empty (u := ∅) .empty
  -- indicators of measurable sets
  have hind (S : Set (α × (ℝ≥0 × Ω))) (hS : MeasurableSet S) :
      HasMeasurableVersion P I (S.indicator fun _ ↦ (1 : ℝ)) := by
    induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
    | empty => exact hempty
    | basic S hS =>
      obtain ⟨s, hs, u, hu, rfl⟩ := hS
      exact hrect hs hu
    | compl S hS ih =>
      have huniv := hrect (s := univ) .univ (u := univ) .univ
      rw [univ_prod_univ] at huniv
      convert hadd (-1) huniv ih using 1
      funext p
      by_cases hp : p ∈ S <;> simp [hp]
    | iUnion f hf hfm ih =>
      have hU (n : ℕ) : HasMeasurableVersion P I
          ((⋃ i ∈ Finset.range n, f i).indicator fun _ ↦ (1 : ℝ)) := by
        induction n with
        | zero => simpa using hempty
        | succ n hn =>
          have hdisj : Disjoint (⋃ i ∈ Finset.range n, f i) (f n) :=
            disjoint_iUnion₂_left.2 fun i hi ↦ hf (Finset.mem_range.1 hi).ne
          convert hadd 1 hn (ih n) using 1
          funext p
          rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
            indicator_union_of_disjoint hdisj, one_mul]
      refine hlim (d := 1) hU (measurable_const.indicator (.iUnion hfm)) (fun n p ↦ ?_) fun p ↦ ?_
      · exact (norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) p).trans_eq norm_one
      refine tendsto_const_nhds.congr' ?_
      by_cases hp : p ∈ ⋃ i, f i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        filter_upwards [eventually_gt_atTop i] with n hn
        dsimp only
        rw [indicator_of_mem hp, indicator_of_mem (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hn, hi⟩)]
      · refine .of_forall fun n ↦ ?_
        dsimp only
        rw [indicator_of_notMem hp, indicator_of_notMem fun h ↦ hp ?_]
        obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
        exact mem_iUnion.2 ⟨i, hi⟩
  -- simple integrands
  have hsimple (G : SimpleFunc (α × (ℝ≥0 × Ω)) ℝ) : HasMeasurableVersion P I G := by
    induction G using SimpleFunc.induction with
    | const r hS =>
      convert hadd r hempty (hind _ hS) using 1
      funext p
      rw [SimpleFunc.coe_piecewise]
      simp [Set.piecewise, Set.indicator]
    | add _ hG hK =>
      convert hadd 1 hG hK using 1
      funext p
      simp
  have hHs : StronglyMeasurable H := hH.stronglyMeasurable
  have hC (n : ℕ) (p : α × (ℝ≥0 × Ω)) : |hHs.approxBounded (max c 0) n p| ≤ max c 0 :=
    hHs.norm_approxBounded_le (le_max_right _ _) n p
  exact (hlim (fun n ↦ hsimple (hHs.approxBounded (max c 0) n)) hH hC fun p ↦
    hHs.tendsto_approxBounded_of_norm_le ((hc p).trans (le_max_left _ _))).2.2

/-! ### The strong law of large numbers with a parameter -/

/-- **The strong law of large numbers for a function with a parameter.** Let `μ` be a probability
measure and let `H (·, z)` be `μ`-integrable for `ν`-almost every `z`. For almost every sequence
`s` of independent draws from `μ`, the averages `(∑_{i < n} H (s i, z)) / n` tend to
`∫ H (a, z) dμ(a)` for `ν`-almost every `z`. -/
theorem ae_ae_tendsto_average {β : Type*} {mβ : MeasurableSpace β} (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] {H : α × β → ℝ} (hH : Measurable H)
    (hi : ∀ᵐ z ∂ν, Integrable (fun a ↦ H (a, z)) μ) :
    ∀ᵐ s ∂Measure.infinitePi fun _ : ℕ ↦ μ, ∀ᵐ z ∂ν,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, H (s i, z)) / n) atTop
        (𝓝 (∫ a, H (a, z) ∂μ)) := by
  refine (Measure.ae_ae_comm ?_).2 (hi.mono fun z hz ↦ ?_)
  · refine measurableSet_tendsto_fun (f := fun (n : ℕ) (x : (ℕ → α) × β) ↦
      (∑ i ∈ Finset.range n, H (x.1 i, x.2)) / n) (fun n ↦ ?_) ?_
    · exact (Finset.measurable_fun_sum _ fun i _ ↦ hH.comp (((measurable_pi_apply i).comp
        measurable_fst).prodMk measurable_snd)).div_const _
    · exact (hH.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.comp
        measurable_snd
  · have hm : Measurable fun a ↦ H (a, z) := hH.comp measurable_prodMk_right
    have hp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i
    have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun i s ↦ H (s i, z)) ((hp 0).integrable_comp_of_integrable hz)
      (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
        (X := fun _ a ↦ H (a, z)) fun _ ↦ hm).indepFun hij)
      fun i ↦ IdentDistrib.comp (u := fun a ↦ H (a, z)) ⟨(hp i).aemeasurable, (hp 0).aemeasurable,
        (hp i).map_eq.trans (hp 0).map_eq.symm⟩ hm
    have e := integral_map (hp 0).aemeasurable (f := fun a ↦ H (a, z)) hm.aestronglyMeasurable
    rw [(hp 0).map_eq] at e
    rwa [e]

/-! ### The stochastic Fubini theorem -/

/-- The integral of an average of integrands. -/
private theorem IsIntegralOperator.average_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    {G : ℕ → ℝ≥0 × Ω → ℝ} {c : ℝ} (hG : ∀ k, StronglyMeasurable[𝓕.predictable] (G k))
    (hc : ∀ k z, |G k z| ≤ c) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, I (fun z ↦ (∑ i ∈ Finset.range n, G i z) / n) t ω
      = (∑ i ∈ Finset.range n, I (G i) t ω) / n := by
  obtain ⟨h1, h2, h3⟩ := hI.sum_ae_eq (Finset.range n) (fun k _ ↦ hG k)
    fun k _ ↦ isLocallyBounded_of_bounded (hc k)
  have e : (fun z ↦ (∑ i ∈ Finset.range n, G i z) / n)
      = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, G i := by
    ext z
    simp [div_eq_inv_mul]
  rw [e]
  filter_upwards [h3, hI.smul_ae_eq (n : ℝ)⁻¹ h1 h2] with ω h4 h5 t
  rw [h5, h4, div_eq_inv_mul]

/-- Along almost every sequence of independent draws the averages of a version `Y a = I (H a) t`
tend to the integral of the averaged integrand, on a subsequence. -/
private theorem IsIntegralOperator.exists_draw
    (hI : IsIntegralOperator 𝓕 P X I) (hX : IsIntegrator 𝓕 P X) {μ : Measure α}
    [IsProbabilityMeasure μ] {H : α × (ℝ≥0 × Ω) → ℝ}
    (hH : Measurable[mα.prod 𝓕.predictable] H) {c : ℝ} (hc : ∀ p, |H p| ≤ c) {t : ℝ≥0}
    {Y : α → Ω → ℝ} (hY : ∀ᵐ a ∂μ, ∀ᵐ ω ∂P, Y a ω = I (fun z ↦ H (a, z)) t ω) :
    ∀ᵐ s ∂Measure.infinitePi fun _ : ℕ ↦ μ, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ (∑ i ∈ Finset.range (φ k), Y (s i) ω) / φ k) atTop
        (𝓝 (I (fun z ↦ ∫ a, H (a, z) ∂μ) t ω)) := by
  obtain ⟨ν, hν⟩ := hX.exists_control
  have := (hν 0).finite
  have hs (a : α) : StronglyMeasurable[𝓕.predictable] fun z ↦ H (a, z) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (hH.comp measurable_prodMk_left).stronglyMeasurable
  have hint : StronglyMeasurable[𝓕.predictable] fun z ↦ ∫ a, H (a, z) ∂μ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (hH.comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hav : ∀ᵐ s ∂Measure.infinitePi fun _ : ℕ ↦ μ, ∀ᵐ z ∂ν,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, H (s i, z)) / n) atTop
        (𝓝 (∫ a, H (a, z) ∂μ)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact ae_ae_tendsto_average μ ν hH (.of_forall fun z ↦ Integrable.of_bound
      (hH.comp measurable_prodMk_right).aestronglyMeasurable c (.of_forall fun a ↦ hc _))
  have hYs : ∀ᵐ s ∂Measure.infinitePi fun _ : ℕ ↦ μ, ∀ i : ℕ, ∀ᵐ ω ∂P,
      Y (s i) ω = I (fun z ↦ H (s i, z)) t ω := ae_all_iff.2 fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).quasiMeasurePreserving.ae hY
  filter_upwards [hav, hYs] with s h1 h2
  have h3 (n : ℕ) (z : ℝ≥0 × Ω) : |(∑ i ∈ Finset.range n, H (s i, z)) / n| ≤ |c| := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (Nat.cast_pos.2 hn)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ |c|
      fun i _ ↦ (hc _).trans (le_abs_self c)).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  have h4 := hI.tendstoUcp_of_ae_tendsto hν (c := |c|)
    (Hn := fun n z ↦ (∑ i ∈ Finset.range n, H (s i, z)) / n)
    (fun n ↦ ((Finset.measurable_fun_sum _ fun i _ ↦ (hs (s i)).measurable).div_const
      _).stronglyMeasurable) hint h3
    (fun z ↦ ?_) h1
  · obtain ⟨φ, hφ, h5⟩ := h4.exists_subseq_ae_tendsto
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [h5, ae_all_iff.2 h2, ae_all_iff.2 (hI.average_ae_eq (fun i ↦ hs (s i))
      fun i z ↦ hc (s i, z))] with ω h6 h7 h8
    refine (h6 t).congr fun k ↦ ?_
    rw [h8 (φ k) t]
    simp only [h7]
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := c) (.of_forall fun a ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact hc (a, z)
    · rw [probReal_univ, mul_one]
      exact le_abs_self c

private theorem IsIntegralOperator.stochFubini_of_isProbabilityMeasure [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P X I) (hX : IsIntegrator 𝓕 P X) {μ : Measure α}
    [IsProbabilityMeasure μ] {H : α × (ℝ≥0 × Ω) → ℝ}
    (hH : Measurable[mα.prod 𝓕.predictable] H) {c : ℝ} (hc : ∀ p, |H p| ≤ c) {t : ℝ≥0}
    {Y : α → Ω → ℝ} (hYm : Measurable fun p : α × Ω ↦ Y p.1 p.2)
    (hY : ∀ᵐ a ∂μ, ∀ᵐ ω ∂P, Y a ω = I (fun z ↦ H (a, z)) t ω)
    (hi : ∀ᵐ ω ∂P, Integrable (fun a ↦ max (Y a ω) 0) μ) :
    ∀ᵐ ω ∂P, Integrable (Y · ω) μ ∧
      ∫ a, Y a ω ∂μ = I (fun z ↦ ∫ a, H (a, z) ∂μ) t ω := by
  have hdraw := hI.exists_draw hX hH hc hY
  -- the negative part is integrable, because its averages have a finite limit
  have hint : ∀ᵐ ω ∂P, Integrable (Y · ω) μ := by
    have hV (N : ℕ) : Measurable fun p : α × Ω ↦ min (max (-Y p.1 p.2) 0) (N : ℝ) :=
      (hYm.neg.max measurable_const).min measurable_const
    have h0 (N : ℕ) (a : α) (ω : Ω) :
        ‖min (max (-Y a ω) 0) (N : ℝ)‖ = min (max (-Y a ω) 0) (N : ℝ) :=
      Real.norm_of_nonneg (le_min (le_max_right _ _) N.cast_nonneg)
    have hN (N : ℕ) (ω : Ω) : Integrable (fun a ↦ min (max (-Y a ω) 0) (N : ℝ)) μ :=
      Integrable.of_bound ((hV N).comp measurable_prodMk_right).aestronglyMeasurable N
        (.of_forall fun a ↦ (h0 N a ω).trans_le (min_le_right _ _))
    obtain ⟨s, ⟨φ, hφ, h1⟩, h2, h3⟩ := (hdraw.and ((ae_ae_tendsto_average μ P
      (H := fun p ↦ max (Y p.1 p.2) 0) (hYm.max measurable_const) hi).and
        (ae_all_iff.2 fun N : ℕ ↦ ae_ae_tendsto_average μ P
          (H := fun p ↦ min (max (-Y p.1 p.2) 0) N) (hV N) (.of_forall (hN N))))).exists
    filter_upwards [h1, h2, ae_all_iff.2 h3, hi] with ω h4 h5 h6 h7
    have h8 : Tendsto (fun k ↦ (∑ i ∈ Finset.range (φ k), max (-Y (s i) ω) 0) / φ k) atTop
        (𝓝 (∫ a, max (Y a ω) 0 ∂μ - I (fun z ↦ ∫ a, H (a, z) ∂μ) t ω)) :=
      ((h5.comp hφ).sub h4).congr fun k ↦ by
        simp only [Function.comp_apply, ← sub_div, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases le_total (Y (s i) ω) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub]
        · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_self]
    have h9 : Integrable (fun a ↦ max (-Y a ω) 0) μ :=
      integrable_of_tendsto_of_integral_norm_le (u := atTop)
        (F := fun (N : ℕ) a ↦ min (max (-Y a ω) 0) (N : ℝ))
        (K := ∫ a, max (Y a ω) 0 ∂μ - I (fun z ↦ ∫ a, H (a, z) ∂μ) t ω) (fun N ↦ hN N ω)
        (.of_forall fun a ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈max (-Y a ω) 0⌉₊)
          fun N h ↦ min_eq_left (Nat.ceil_le.1 h)) fun N ↦ by
        simp only [h0]
        exact le_of_tendsto_of_tendsto' ((h6 N).comp hφ) h8 fun k ↦
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ min_le_left _ _)
            (Nat.cast_nonneg _)
    refine (h7.sub h9).congr (.of_forall fun a ↦ ?_)
    simp only [Pi.sub_apply]
    rcases le_total (Y a ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  obtain ⟨s, ⟨φ, hφ, h1⟩, h2⟩ := (hdraw.and (ae_ae_tendsto_average μ P
    (H := fun p ↦ Y p.1 p.2) hYm hint)).exists
  filter_upwards [h1, h2, hint] with ω h3 h4 h5
  exact ⟨h5, tendsto_nhds_unique (h4.comp hφ) h3⟩

/-- **The stochastic Fubini theorem.** Let `X` be an integrator, let `μ` be a finite measure on the
parameters and let `H` be bounded and measurable for the product of the σ-algebra of the parameters
with the predictable σ-algebra. Let `Y a = ∫₀ᵗ H (a, ·) dX` almost surely, for `μ`-almost every `a`,
with `Y` jointly measurable, and let the positive part of `Y · ω` be `μ`-integrable for almost every
`ω`. Then almost surely `Y · ω` is `μ`-integrable, and
`∫ (∫₀ᵗ H (a, ·) dX) dμ(a) = ∫₀ᵗ (∫ H (a, ·) dμ(a)) dX`. -/
theorem IsIntegralOperator.stochFubini [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P X I) (hX : IsIntegrator 𝓕 P X) {μ : Measure α}
    [IsFiniteMeasure μ] {H : α × (ℝ≥0 × Ω) → ℝ}
    (hH : Measurable[mα.prod 𝓕.predictable] H) {c : ℝ} (hc : ∀ p, |H p| ≤ c) {t : ℝ≥0}
    {Y : α → Ω → ℝ} (hYm : Measurable fun p : α × Ω ↦ Y p.1 p.2)
    (hY : ∀ᵐ a ∂μ, ∀ᵐ ω ∂P, Y a ω = I (fun z ↦ H (a, z)) t ω)
    (hi : ∀ᵐ ω ∂P, Integrable (fun a ↦ max (Y a ω) 0) μ) :
    ∀ᵐ ω ∂P, Integrable (Y · ω) μ ∧
      ∫ a, Y a ω ∂μ = I (fun z ↦ ∫ a, H (a, z) ∂μ) t ω := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · filter_upwards [hI.zero_integrand_ae_eq] with ω h
    simp only [integral_zero_measure]
    exact ⟨integrable_zero_measure, (h t).symm⟩
  set r : ℝ := (μ univ)⁻¹.toReal with hr
  have hr0 : r ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top μ _),
    ENNReal.inv_ne_top.2 (NeZero.ne _)⟩
  have hac : (μ univ)⁻¹ • μ ≪ μ := Measure.smul_absolutelyContinuous
  have h := hI.stochFubini_of_isProbabilityMeasure hX (μ := (μ univ)⁻¹ • μ) hH hc (t := t) hYm
    (hac.ae_le hY) (hi.mono fun ω h ↦ h.smul_measure (ENNReal.inv_ne_top.2 (NeZero.ne _)))
  have hint : StronglyMeasurable[𝓕.predictable] fun z ↦ ∫ a, H (a, z) ∂μ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (hH.comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hb : IsLocallyBounded 𝓕 P fun z ↦ ∫ a, H (a, z) ∂μ :=
    isLocallyBounded_of_bounded (c := c * μ.real univ) fun z ↦ by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (.of_forall fun a ↦ by
        rw [Real.norm_eq_abs]
        exact hc (a, z))
  filter_upwards [h, hI.smul_ae_eq r hint hb] with ω ⟨h1, h2⟩ h3
  have e : r • (fun z ↦ ∫ a, H (a, z) ∂μ)
      = fun z ↦ ∫ a, H (a, z) ∂((μ univ)⁻¹ • μ) := by
    ext z
    simp [integral_smul_measure, hr]
  rw [← e, h3, integral_smul_measure, smul_eq_mul] at h2
  refine ⟨?_, mul_left_cancel₀ hr0 h2⟩
  have h5 := h1.smul_measure (measure_ne_top μ univ)
  rwa [smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top μ _), one_smul] at h5

end MathFinLib
