/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Jointly measurable versions of a measurable family of random elements

A family `F : A → Lp E p μ` of equivalence classes, indexed by a measurable space `A`, is a
family of functions only modulo `μ`-null sets, one null set for each `u`. A parameter integral
`∫ F u dν(u)` read pointwise in `ω` (stochastic Fubini, disintegration, Itô integrals depending on
a parameter) needs one function `f : A × Ω → E` that is measurable in `(u, ω)` jointly and
represents every `F u`. Neither Mathlib nor BrownianMotion has this for `Lp`-valued families at
the pinned versions.

`Lp.exists_jointVersion` proves it for a strongly measurable `F` (the `ν`-a.e. form for an
a.e. strongly measurable `F` is `Lp.exists_jointVersion_ae`). The proof selects, for each `k`,
the first element of a dense sequence of the (separable) range of `F` within `2⁻ᵏ` of `F u`;
the selection `u ↦ index` is measurable, so `(u, ω) ↦ (selected element)(ω)` is jointly strongly
measurable (`stronglyMeasurable_uncurry_index`), and for each `u` the selected elements form a
fast Cauchy sequence in `Lp`, which converges `μ`-a.e. to a representative of `F u`. The version
is the pointwise limit where it exists (`StronglyMeasurable.limUnder`). No finiteness of `μ` or of
any measure on `A` is used.

If moreover `F` is itself in `Lᵖ(ν; Lᵖ(μ))` with `p < ∞`, the version lies in `Lᵖ` of the product,
by Fubini's theorem for the `Lᵖ` seminorm (`eLpNorm_prod_rpow`). `Lp.exists_prod_sections` states
this with the parameter as the second coordinate, as for a process `(t, ω) ↦ U (t, ω)` whose path is
the value `F ω`.

For the stochastic-process use, `exists_measurable_continuousMap_version` upgrades a process
`X : K → Ω → ℝ` that is measurable for each `s` and almost surely continuous in `s ∈ K`
(`K` compact, second countable) to a *measurable* map `Ω → C(K, ℝ)` into the continuous
functions with the sup norm, equal to the path of `X` almost surely. That is the form in which
the path of a continuous process is an `Lp`-valued random element.

## Main results

* `MeasureTheory.stronglyMeasurable_uncurry_index`: `(u, ω) ↦ ρ (idx u) ω` is jointly strongly
  measurable for strongly measurable `ρ j` and measurable `idx : A → ℕ`.
* `MeasureTheory.Lp.exists_jointVersion`: for a complete normed `E`, `Fact (1 ≤ p)` and a
  strongly measurable `F : A → Lp E p μ` there is a strongly measurable `f : A × Ω → E` with
  `f (u, ·) =ᵐ[μ] F u` for **every** `u`.
* `MeasureTheory.Lp.exists_jointVersion_ae`: the same for an a.e. strongly measurable `F`,
  with the representation for `ν`-almost every `u`.
* `MeasureTheory.eLpNorm_prod_rpow`: Fubini's theorem for the `Lᵖ` seminorm.
* `MeasureTheory.Lp.exists_prod_sections`: every element of `Lᵖ(P; Lᵖ(ν))`, `p < ∞`, is given by the
  sections of an element of `Lᵖ(ν ⊗ P)`.
* `MeasureTheory.exists_measurable_continuousMap_version`: a measurable `Ω → C(K, ℝ)` that is
  almost surely the path of a process measurable at each `s` and a.s. continuous.

## References

* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], where jointly measurable
  versions of an `Lp`-valued family are the standing device

## Tags

jointly measurable version, Lp space, strongly measurable family, Banach-valued, continuous
modification, MSC 28A25, MSC 28A35, MSC 46E30
-/

@[expose] public section

open Filter Topology Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

section Index

variable {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- **A countable family selected by a measurable index is jointly strongly measurable.** If each
`ρ j` is strongly measurable and `idx : A → ℕ` is measurable, then `(u, ω) ↦ ρ (idx u) ω` is
strongly measurable on `A × Ω`: it is the pointwise limit of the finite sums
`∑_{j < N} 1_{idx u = j} ρ j ω`, which are eventually constant. -/
theorem stronglyMeasurable_uncurry_index {ρ : ℕ → Ω → E} (hρ : ∀ j, StronglyMeasurable (ρ j))
    {idx : A → ℕ} (hidx : Measurable idx) :
    StronglyMeasurable fun q : A × Ω ↦ ρ (idx q.1) q.2 := by
  refine stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
    (f := fun N q ↦ ∑ j ∈ Finset.range N, ((fun q : A × Ω ↦ idx q.1) ⁻¹' {j}).indicator
      (fun q : A × Ω ↦ ρ j q.2) q) (fun N ↦ ?_) (tendsto_pi_nhds.2 fun q ↦ ?_)
  · convert Finset.stronglyMeasurable_sum (Finset.range N) fun j _ ↦
      ((hρ j).comp_measurable measurable_snd).indicator
        ((measurableSet_singleton j).preimage (hidx.comp measurable_fst)) using 1
    ext q
    simp only [Finset.sum_apply]
    rfl
  · refine tendsto_atTop_of_eventually_const (i₀ := idx q.1 + 1) fun N hN ↦ ?_
    rw [Finset.sum_eq_single (idx q.1)]
    · simp [Set.indicator]
    · intro j _ hj
      simp [Set.indicator, hj.symm]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_of_succ_le hN)) h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}

/-- **Jointly measurable version of a strongly measurable `Lp`-valued family.** For a complete
normed `E`, `Fact (1 ≤ p)` and a strongly measurable `F : A → Lp E p μ` there is a strongly
measurable `f : A × Ω → E` such that, for **every** `u`, `ω ↦ f (u, ω)` represents `F u`. -/
theorem Lp.exists_jointVersion [CompleteSpace E] {F : A → Lp E p μ} (hF : StronglyMeasurable F) :
    ∃ f : A × Ω → E, StronglyMeasurable f ∧ ∀ u, (fun ω ↦ f (u, ω)) =ᵐ[μ] F u := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · exact ⟨fun _ ↦ 0, stronglyMeasurable_const, fun u ↦ isEmptyElim u⟩
  borelize ↥(Lp E p μ)
  have : SeparableSpace (range F) := hF.isSeparable_range.separableSpace
  have : Nonempty (range F) := ⟨⟨F hA.some, mem_range_self _⟩⟩
  -- a dense sequence of the range of `F`
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Lp E p μ, ∀ u, ∀ ε > 0, ∃ j, dist (d j) (F u) < ε := by
    obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (range F)
    refine ⟨fun j ↦ (s j).1, fun u ε hε ↦ ?_⟩
    obtain ⟨j, hj⟩ := hs.exists_dist_lt ⟨F u, mem_range_self u⟩ hε
    exact ⟨j, by rw [dist_comm]; exact hj⟩
  -- the first index of the dense sequence within `2⁻ᵏ` of `F u`
  obtain ⟨idx, hidx⟩ : ∃ idx : ℕ → A → ℕ, ∀ k u, dist (d (idx k u)) (F u) < (2⁻¹ : ℝ) ^ k ∧
      ∀ i < idx k u, ¬ dist (d i) (F u) < (2⁻¹ : ℝ) ^ k := by
    have hex (k : ℕ) (u : A) : ∃ j, dist (d j) (F u) < (2⁻¹ : ℝ) ^ k := hd u _ (by positivity)
    exact ⟨fun k u ↦ Nat.find (hex k u),
      fun k u ↦ ⟨Nat.find_spec (hex k u), fun i hi ↦ Nat.find_min (hex k u) hi⟩⟩
  have hidx_meas (k : ℕ) : Measurable (idx k) := by
    refine measurable_to_countable' fun j ↦ ?_
    have hdist (i : ℕ) : Measurable fun u ↦ dist (d i) (F u) :=
      (continuous_const.dist continuous_id).measurable.comp hF.measurable
    have hset : idx k ⁻¹' {j} = {u | dist (d j) (F u) < (2⁻¹ : ℝ) ^ k} ∩
        ⋂ i, ⋂ (_ : i < j), {u | dist (d i) (F u) < (2⁻¹ : ℝ) ^ k}ᶜ := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq, mem_iInter,
        mem_compl_iff]
      constructor
      · rintro rfl
        exact hidx k u
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy (idx k u) j with h | h | h
        · exact absurd (hidx k u).1 (h2 _ h)
        · exact h
        · exact absurd h1 ((hidx k u).2 j h)
    rw [hset]
    exact (measurableSet_lt (hdist j) measurable_const).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_lt (hdist i) measurable_const).compl)
  have hg (k : ℕ) : StronglyMeasurable fun q : A × Ω ↦ (d (idx k q.1) : Ω → E) q.2 :=
    stronglyMeasurable_uncurry_index (fun j ↦ Lp.stronglyMeasurable (d j)) (hidx_meas k)
  refine ⟨fun q ↦ limUnder atTop fun k ↦ (d (idx k q.1) : Ω → E) q.2,
    StronglyMeasurable.limUnder (l := atTop) hg, fun u ↦ ?_⟩
  -- for fixed `u` the selected elements converge a.e. to a representative of `F u`
  have hdist (k : ℕ) : dist (d (idx k u)) (F u) < (2⁻¹ : ℝ) ^ k := (hidx k u).1
  have hBsum : ∑' N : ℕ, ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ N) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)]
    exact ENNReal.ofReal_ne_top
  have hmeas (k : ℕ) : AEStronglyMeasurable (⇑(d (idx k u))) μ := Lp.aestronglyMeasurable _
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm ((fun k ↦ ⇑(d (idx k u))) n - (fun k ↦ ⇑(d (idx k u))) m) p μ
        < ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ N) := by
    intro N n m hn hm
    show eLpNorm (⇑(d (idx n u)) - ⇑(d (idx m u))) p μ < _
    rw [← Lp.edist_def, edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have h1 : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h2 : (2⁻¹ : ℝ) ^ m ≤ (2⁻¹) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith [dist_triangle_right (d (idx n u)) (d (idx m u)) (F u), hdist n, hdist m]
  have hae := ae_tendsto_of_cauchy_eLpNorm (p := p) hmeas Fact.out hBsum hcau
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ (d (idx k u) : Ω → E) ω) atTop
      (𝓝 (limUnder atTop fun k ↦ (d (idx k u) : Ω → E) ω)) :=
    hae.mono fun ω hω ↦ tendsto_nhds_limUnder hω
  have hL := cauchy_tendsto_of_tendsto (p := p) hmeas
    (fun ω ↦ limUnder atTop fun k ↦ (d (idx k u) : Ω → E) ω) hBsum hcau hlim
  have hF' : Tendsto (fun k ↦ eLpNorm (⇑(F u) - ⇑(d (idx k u))) p μ) atTop (𝓝 0) := by
    have hzero : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((2⁻¹ : ℝ) ^ k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
      rwa [ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun k ↦ zero_le) fun k ↦ ?_
    rw [← Lp.edist_def, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_comm]
    exact (hdist k).le
  have hL' : Tendsto (fun k ↦ eLpNorm ((fun ω ↦ limUnder atTop fun k ↦
      (d (idx k u) : Ω → E) ω) - ⇑(d (idx k u))) p μ) atTop (𝓝 0) :=
    hL.congr fun k ↦ eLpNorm_sub_comm _ _ _ _
  have hle (k : ℕ) : eLpNorm (⇑(F u) - fun ω ↦ limUnder atTop fun k ↦
      (d (idx k u) : Ω → E) ω) p μ ≤ eLpNorm (⇑(F u) - ⇑(d (idx k u))) p μ
        + eLpNorm ((fun ω ↦ limUnder atTop fun k ↦ (d (idx k u) : Ω → E) ω)
          - ⇑(d (idx k u))) p μ := by
    rw [← sub_sub_sub_cancel_right (⇑(F u)) (fun ω ↦ limUnder atTop fun k ↦
      (d (idx k u) : Ω → E) ω) (⇑(d (idx k u)))]
    exact eLpNorm_sub_le Fact.out
  have hzero : eLpNorm (⇑(F u) - fun ω ↦ limUnder atTop fun k ↦ (d (idx k u) : Ω → E) ω) p μ
      = 0 := by
    refine le_antisymm ?_ (zero_le)
    simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds (hF'.add hL') hle
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hae_eq := (eLpNorm_eq_zero_iff hp0).1 hzero
  filter_upwards [hae_eq] with ω hω
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hω
  exact hω.symm

/-- **Jointly measurable version, almost everywhere in the parameter.** For an a.e. strongly
measurable `F : A → Lp E p μ` there is a strongly measurable `f : A × Ω → E` representing `F u`
for `ν`-almost every `u`. -/
theorem Lp.exists_jointVersion_ae [CompleteSpace E] {ν : Measure A} {F : A → Lp E p μ}
    (hF : AEStronglyMeasurable F ν) :
    ∃ f : A × Ω → E, StronglyMeasurable f ∧ ∀ᵐ u ∂ν, (fun ω ↦ f (u, ω)) =ᵐ[μ] F u := by
  obtain ⟨f, hf, hfF⟩ := Lp.exists_jointVersion hF.stronglyMeasurable_mk
  exact ⟨f, hf, hF.ae_eq_mk.mono fun u hu ↦ by rw [hu]; exact hfF u⟩

end Index

section Prod

variable {α Ω E : Type*} {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω} {ν : Measure α}
  {P : Measure Ω} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- The `p`th power of the `Lᵖ` seminorm is the integral of the `p`th powers. -/
theorem eLpNorm_rpow_toReal (hp0 : p ≠ 0) (hp : p ≠ ∞) {v : α → E} (hv : AEStronglyMeasurable v ν) :
    eLpNorm v p ν ^ p.toReal = ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hv, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]

variable [SFinite ν] [SFinite P]

/-- What holds almost everywhere on the product holds for almost every `ω` at almost every `t`. -/
theorem ae_ae_swap_of_ae_prod {q : α × Ω → Prop} (h : ∀ᵐ z ∂ν.prod P, q z) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂ν, q (t, ω) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- **Fubini's theorem for the `Lᵖ` seminorm**: the `p`th power of the seminorm on a product is the
integral of the `p`th powers of the seminorms of the sections. -/
theorem eLpNorm_prod_rpow (hp0 : p ≠ 0) (hp : p ≠ ∞) {u : α × Ω → E}
    (hu : AEStronglyMeasurable u (ν.prod P)) :
    eLpNorm u p (ν.prod P) ^ p.toReal
      = ∫⁻ ω, eLpNorm (fun t ↦ u (t, ω)) p ν ^ p.toReal ∂P := by
  have hs : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t ↦ u (t, ω)) ν :=
    (hu.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := P) (ν := ν)).quasiMeasurePreserving).prodMk_left
  rw [eLpNorm_rpow_toReal hp0 hp hu, lintegral_prod_symm _ (hu.eNorm.pow_const _)]
  exact lintegral_congr_ae (hs.mono fun ω hω ↦ (eLpNorm_rpow_toReal hp0 hp hω).symm)

/-- **Every element of `Lᵖ(P; Lᵖ(ν))` is given by the sections of an element of `Lᵖ(ν ⊗ P)`**, for
`1 ≤ p < ∞`. -/
theorem Lp.exists_prod_sections [CompleteSpace E] [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (G : Lp (Lp E p ν) p P) :
    ∃ U : Lp E p (ν.prod P), ∀ᵐ ω ∂P, G ω =ᵐ[ν] fun t ↦ U (t, ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨f, hf, hfG⟩ := Lp.exists_jointVersion_ae (F := G) (Lp.aestronglyMeasurable G)
  have hu : StronglyMeasurable fun z : α × Ω ↦ f (z.2, z.1) := hf.comp_measurable measurable_swap
  have hmem : MemLp (fun z : α × Ω ↦ f (z.2, z.1)) p (ν.prod P) := by
    refine (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp0 hp)).1 ?_
    rw [eLpNorm_prod_rpow hp0 hp hu.aestronglyMeasurable,
      lintegral_congr_ae (g := fun ω ↦ ‖G ω‖ₑ ^ p.toReal) (hfG.mono fun ω hω ↦ by
        simp only [Lp.eNorm_def, eLpNorm_congr_ae hω]),
      ← eLpNorm_rpow_toReal hp0 hp (Lp.aestronglyMeasurable G)]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top G)
  refine ⟨hmem.toLp _, ?_⟩
  filter_upwards [hfG, ae_ae_swap_of_ae_prod hmem.coeFn_toLp] with ω h1 h2
  exact h1.symm.trans (h2.mono fun t ht ↦ ht.symm)

end Prod

section Path

variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace K] [CompactSpace K]
  [SecondCountableTopology K] [LocallyCompactSpace K]

omit [CompactSpace K] in
/-- **A process continuous in `s` has a measurable path map.** If `X : K → Ω → ℝ` is measurable
for each `s` in a compact second-countable `K` and `s ↦ X s ω` is continuous for `μ`-almost every
`ω`, then there is a measurable `g : Ω → C(K, ℝ)` (the continuous functions with the topology of
uniform convergence) with `g ω s = X s ω` for all `s`, for almost every `ω`. The measurable
structure on `C(K, ℝ)` is generated by the evaluations (`ContinuousMap.measurable_iff_eval`),
so measurability reduces to that of each `X s` once the exceptional null set is replaced by a
measurable one. -/
theorem exists_measurable_continuousMap_version {X : K → Ω → ℝ} (hX : ∀ s, Measurable (X s))
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω) :
    ∃ g : Ω → C(K, ℝ), Measurable g ∧ ∀ᵐ ω ∂μ, ∀ s, g ω s = X s ω := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  have hcont (ω : Ω) : Continuous fun s ↦ if ω ∈ N then (0 : ℝ) else X s ω := by
    by_cases h : ω ∈ N
    · simp only [h, ite_true]
      exact continuous_const
    · simp only [h, ite_false]
      by_contra hnc
      exact h (hN hnc)
  refine ⟨fun ω ↦ ContinuousMap.mkD (fun s ↦ if ω ∈ N then 0 else X s ω) 0, ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
    have : (fun ω ↦ ContinuousMap.mkD (fun s ↦ if ω ∈ N then (0 : ℝ) else X s ω) 0 s)
        = fun ω ↦ if ω ∈ N then 0 else X s ω :=
      funext fun ω ↦ ContinuousMap.mkD_apply_of_continuous (hcont ω)
    rw [this]
    exact Measurable.ite hNm measurable_const (hX s)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω s
    rw [ContinuousMap.mkD_apply_of_continuous (hcont ω)]
    simp [hω]

end Path

end MeasureTheory
