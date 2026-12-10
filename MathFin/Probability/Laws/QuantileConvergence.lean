/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Laws.Quantile
public import MathFin.Probability.Laws.MonteCarlo
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Convergence of quantiles and of empirical distribution functions

Limit theorems for the quantile layer of `Probability/Laws/Quantile.lean`.

* **Quantiles are continuous along weak convergence.** If the laws `μs i` converge weakly to `μ`
  then the `α`-quantiles converge to the `α`-quantile of `μ` at every level where the quantile
  function of `μ` is continuous (`tendsto_quantile_of_tendsto_probabilityMeasure`; for random
  variables `tendsto_quantile_of_tendstoInDistribution`, on Mathlib's `TendstoInDistribution`). The
  half below `q` and the half above it each pick an atomless point on the right side of `q`, where
  the portmanteau theorem makes the CDFs converge; continuity of the quantile function is exactly
  strictness of the quantile (`α < F(x)` for `x > q`).
* **Quantiles are continuous along almost-sure convergence.** If `X n → Y` almost surely and the
  `α`-quantile `q` of `Y` is *strict*, meaning `α < P(Y ≤ x)` for every `x > q`, then the
  `α`-quantiles of the `X n` converge to `q` (`tendsto_quantile_of_tendsto_ae`). The half below `q`
  needs nothing: there `P(Y ≤ x) < α` by the Galois connection, and continuity of `P` along the
  decreasing events `⋃_{n ≥ N} {X n ≤ x}` pushes the strict inequality onto the `X n`. The half
  above `q` runs the same argument with the increasing events `⋂_{n ≥ N} {X n ≤ x}`, and it is
  where strictness enters: across a flat stretch of the limit CDF at level `α` the quantiles of the
  `X n` are free to oscillate.
* **Glivenko–Cantelli.** For pairwise independent, identically distributed `εᵢ` with law `μ`,
  almost surely the empirical CDF `x ↦ (1/m) #{i < m | εᵢ ≤ x}` converges to `cdf μ` uniformly on
  `ℝ` (`tendstoUniformly_empiricalCDF_ae`), whether or not `μ` has atoms. The Monte Carlo strong
  law (`MonteCarlo.sampleMean_tendsto_ae`, Etemadi's) gives the convergence of the frequency of
  `(-∞, x]` and of `(-∞, x)` at each point of a finite quantile grid
  (`tendsto_empiricalFrequency_ae`); the grid cuts `cdf μ` into steps of height `1/(N+1)`, and
  monotonicity of the empirical CDF finishes the argument
  (`abs_sub_cdf_lt_of_quantile_grid`). Because the almost-sure event does not depend on `x`, the
  empirical CDF may be evaluated at a *random* point (`tendsto_empiricalCDF_ae`). This is the
  conditional law of large numbers behind the large-portfolio limit of
  `Risk/Credit/VasicekIRB.lean`.

## Main definitions

* `empiricalCDF`: the empirical CDF `x ↦ (1/m) #{i < m | ε i ω ≤ x}` of the first `m`
  observations.

## Main results

* `cdf_map_eq_measureReal`: the CDF of a pushforward law.
* `tendsto_quantile_of_tendsto_probabilityMeasure`, `tendsto_quantile_of_tendstoInDistribution`:
  quantiles converge along weak convergence, at continuity points of the limit quantile function.
* `tendsto_quantile_of_tendsto_ae`: quantiles converge along almost-sure convergence to a limit
  with a strict quantile.
* `empiricalCDF_mono`: the empirical distribution function is monotone.
* `tendstoUniformly_empiricalCDF_ae`: **the Glivenko–Cantelli theorem**, for pairwise independent
  observations with a common law, with no regularity of the law assumed.
* `tendsto_empiricalCDF_ae`: the pointwise form, at every `x` at once.

## References

* [van der Vaart (1998)][VanDerVaart1998], Lemma 21.2 and Theorem 19.1

## Tags

convergence of quantiles, empirical distribution function, Glivenko–Cantelli,
strong law of large numbers, large portfolio limit, empirical CDF, MSC 60F15, MSC 62G30
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The CDF of the law of `X` at `x` is the probability of `{X ≤ x}`. -/
lemma cdf_map_eq_measureReal [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (x : ℝ) : cdf (P.map X) x = P.real (X ⁻¹' Iic x) := by
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hX measurableSet_Iic]

/-! ### Quantiles along almost-sure convergence -/

/-- **Quantiles converge along almost-sure convergence.** If `X n → Y` almost surely and the
`α`-quantile of `Y` is strict (`α < P(Y ≤ x)` for every `x` above it), then the `α`-quantiles of the
laws of the `X n` converge to the `α`-quantile of the law of `Y`. -/
theorem tendsto_quantile_of_tendsto_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hstrict : ∀ x, quantile (P.map Y) α < x → α < cdf (P.map Y) x) :
    Tendsto (fun n ↦ quantile (P.map (X n)) α) atTop (𝓝 (quantile (P.map Y) α)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- below the quantile: `P(Y ≤ a) < α`, and the events `⋃_{n ≥ N} {X n ≤ a}` decrease into
    -- `{Y ≤ a}` up to a null set
    rw [lt_quantile_iff hα, cdf_map_eq_measureReal hY, measureReal_def] at ha
    have hYa := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 ha
    let B : ℕ → Set Ω := fun N ↦ ⋃ n ≥ N, X n ⁻¹' Iic a
    have hB : Antitone B := fun N M hNM ω hω ↦ by
      obtain ⟨n, hn, h⟩ := mem_iUnion₂.1 hω
      exact mem_iUnion₂.2 ⟨n, hNM.trans hn, h⟩
    have hBlim := tendsto_measure_iInter_atTop (fun N ↦ .iUnion fun n ↦ .iUnion fun _ ↦
      (hX n).nullMeasurableSet_preimage measurableSet_Iic) hB ⟨0, measure_ne_top _ _⟩
    have hinter : P (⋂ N, B N) ≤ P (Y ⁻¹' Iic a) := by
      refine measure_mono_ae <| hlim.mono fun ω hω hmem ↦ ?_
      change Y ω ≤ a
      by_contra! h
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.eventually (lt_mem_nhds h))
      obtain ⟨n, hn, hle⟩ := mem_iUnion₂.1 (mem_iInter.1 hmem N)
      exact (hN n hn).not_ge hle
    obtain ⟨N, hN⟩ := (hBlim.eventually (gt_mem_nhds (hinter.trans_lt hYa))).exists
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [lt_quantile_iff hα, cdf_map_eq_measureReal (hX n), measureReal_def,
      ← ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)]
    exact (measure_mono fun ω h ↦ mem_iUnion₂.2 ⟨n, hn, h⟩).trans_lt hN
  · -- above the quantile: take `q < c < b' < b`; strictness gives `α < P(Y ≤ c)`, and the events
    -- `⋂_{n ≥ N} {X n ≤ b'}` increase to a set containing `{Y ≤ c}` up to a null set
    obtain ⟨b', hqb', hb'b⟩ := exists_between hb
    obtain ⟨c, hqc, hcb'⟩ := exists_between hqb'
    have hYc := hstrict c hqc
    rw [cdf_map_eq_measureReal hY, measureReal_def] at hYc
    have hYc' := (ENNReal.ofReal_lt_iff_lt_toReal hα.1.le (measure_ne_top _ _)).2 hYc
    let A : ℕ → Set Ω := fun N ↦ ⋂ n ≥ N, X n ⁻¹' Iic b'
    have hA : Monotone A := fun N M hNM ω hω ↦
      mem_iInter₂.2 fun n hn ↦ mem_iInter₂.1 hω n (hNM.trans hn)
    have hunion : P (Y ⁻¹' Iic c) ≤ P (⋃ N, A N) := by
      refine measure_mono_ae <| hlim.mono fun ω hω (hYω : Y ω ≤ c) ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.eventually (gt_mem_nhds (hYω.trans_lt hcb')))
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn ↦ (hN n hn).le⟩
    obtain ⟨N, hN⟩ :=
      ((tendsto_measure_iUnion_atTop hA).eventually (lt_mem_nhds (hYc'.trans_le hunion))).exists
    filter_upwards [eventually_ge_atTop N] with n hn
    refine lt_of_le_of_lt ((quantile_le_iff hα).2 ?_) hb'b
    rw [cdf_map_eq_measureReal (hX n), measureReal_def]
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hα.1.le (measure_ne_top _ _)).1
      (hN.trans_le (measure_mono fun ω hω ↦ mem_iInter₂.1 hω n hn))).le

/-! ### Quantiles along convergence in distribution -/

/-- The CDF converges at every atomless point: if `μs → μ` weakly and `μ {x} = 0` then
`cdf (μs i) x → cdf μ x`. This is the portmanteau theorem for the half-line `(-∞, x]`, whose
boundary is `{x}`. -/
lemma tendsto_cdf_of_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (h : Tendsto μs L (𝓝 μ)) {x : ℝ}
    (hx : (μ : Measure ℝ) {x} = 0) :
    Tendsto (fun i ↦ cdf (μs i : Measure ℝ) x) L (𝓝 (cdf (μ : Measure ℝ) x)) := by
  simp only [cdf_eq_real, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
      (by rwa [frontier_Iic]))

/-- **Quantiles converge along weak convergence** (van der Vaart, Lemma 21.2). If the laws `μs i`
converge weakly to `μ`, then the `α`-quantiles of the `μs i` converge to the `α`-quantile of `μ`
at every level `α ∈ (0, 1)` at which the quantile function of `μ` is continuous. -/
theorem tendsto_quantile_of_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (h : Tendsto μs L (𝓝 μ))
    {α : ℝ} (hα : α ∈ Ioo 0 1) (hq : ContinuousAt (quantile (μ : Measure ℝ)) α) :
    Tendsto (fun i ↦ quantile (μs i : Measure ℝ) α) L (𝓝 (quantile (μ : Measure ℝ) α)) := by
  -- a law has countably many atoms, so every interval contains a point of no mass
  have hnull (u v : ℝ) (huv : u < v) : ∃ a ∈ Ioo u v, (μ : Measure ℝ) {a} = 0 := by
    have hcount : {a : ℝ | 0 < (μ : Measure ℝ) {a}}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (μ := (μ : Measure ℝ))
        (fun a ↦ measurableSet_singleton a) (fun a b hab ↦ Set.disjoint_singleton.2 hab)
    obtain ⟨a, ha, hmem⟩ :=
      (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 huv)
    exact ⟨a, hmem, by simpa using ha⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- below the quantile: `cdf μ a' < α` at an atomless `a' ∈ (a, q)`
    obtain ⟨a', ⟨haa', ha'q⟩, ha'0⟩ := hnull a _ ha
    have hlt : cdf (μ : Measure ℝ) a' < α := (lt_quantile_iff hα).1 ha'q
    filter_upwards [(tendsto_cdf_of_tendsto_probabilityMeasure h ha'0).eventually
      (gt_mem_nhds hlt)] with i hi
    exact haa'.trans ((lt_quantile_iff hα).2 hi)
  · -- above the quantile: `α < cdf μ c` at an atomless `c ∈ (q, b)`, by continuity of the quantile
    obtain ⟨c, ⟨hqc, hcb⟩, hc0⟩ := hnull _ b hb
    have hev := (hq.eventually (gt_mem_nhds hqc)).and (Ioo_mem_nhds hα.1 hα.2)
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
    obtain ⟨α', hαα', hα'u⟩ := exists_between hu
    obtain ⟨hα'c, hα'⟩ := hsub ⟨hl.trans hαα', hα'u⟩
    have hlt : α < cdf (μ : Measure ℝ) c :=
      hαα'.trans_le ((le_cdf_quantile (μ := (μ : Measure ℝ)) hα').trans (monotone_cdf _ hα'c.le))
    filter_upwards [(tendsto_cdf_of_tendsto_probabilityMeasure h hc0).eventually
      (lt_mem_nhds hlt)] with i hi
    exact lt_of_le_of_lt ((quantile_le_iff hα).2 hi.le) hcb

/-- **Quantiles converge in distribution.** If `X i` converges in distribution to `Z` (Mathlib's
`TendstoInDistribution`: weak convergence of the laws), then the `α`-quantiles of the laws of the
`X i` converge to the `α`-quantile of the law of `Z`, at every level `α ∈ (0, 1)` where the
quantile function of the law of `Z` is continuous. -/
theorem tendsto_quantile_of_tendstoInDistribution {ι : Type*} {L : Filter ι} {Ω' : ι → Type*}
    [∀ i, MeasurableSpace (Ω' i)] {Q : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (Q i)]
    {X : ∀ i, Ω' i → ℝ} {Z : Ω → ℝ} [IsProbabilityMeasure P]
    (h : TendstoInDistribution X L Z Q P) {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hq : ContinuousAt (quantile (P.map Z)) α) :
    Tendsto (fun i ↦ quantile ((Q i).map (X i)) α) L (𝓝 (quantile (P.map Z) α)) :=
  tendsto_quantile_of_tendsto_probabilityMeasure
    (μs := fun i ↦ ⟨(Q i).map (X i), Measure.isProbabilityMeasure_map (h.forall_aemeasurable i)⟩)
    (μ := ⟨P.map Z, Measure.isProbabilityMeasure_map h.aemeasurable_limit⟩) h.tendsto hα hq

/-! ### The strong law for the empirical CDF -/

/-- The **empirical CDF** of the first `m` observations `ε 0 ω, …, ε (m - 1) ω`, at `x`: the
fraction of them that are at most `x`. -/
noncomputable def empiricalCDF (ε : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (Iic x).indicator 1 (ε i ω)

/-- The empirical CDF is monotone in the evaluation point. -/
lemma empiricalCDF_mono (ε : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : Monotone (empiricalCDF ε m ω) :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    indicator_le_indicator_of_subset (Iic_subset_Iic.2 hxy) (fun _ ↦ zero_le_one) _)
    (inv_nonneg.2 m.cast_nonneg)

/-- The **empirical frequency** of a set `s` among the first `m` observations: the fraction of
`ε 0 ω, …, ε (m - 1) ω` that lie in `s`. The empirical CDF is its value on half-lines. -/
noncomputable def empiricalFrequency (ε : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) (s : Set ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, s.indicator 1 (ε i ω)

/-- The empirical CDF takes values in `[0, 1]`. -/
lemma empiricalCDF_mem_Icc (ε : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) (x : ℝ) :
    empiricalCDF ε m ω x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (inv_nonneg.2 m.cast_nonneg) (Finset.sum_nonneg fun i _ ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) _), ?_⟩
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [empiricalCDF]
  · calc empiricalCDF ε m ω x
        ≤ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            by_cases h : ε i ω ∈ Iic x <;> simp [h]) (inv_nonneg.2 m.cast_nonneg)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne')]

/-- The empirical CDF at `x` is at most the empirical frequency of `(-∞, y)` for `x < y`. -/
lemma empiricalCDF_le_empiricalFrequency_Iio (ε : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) {x y : ℝ}
    (hxy : x < y) : empiricalCDF ε m ω x ≤ empiricalFrequency ε m ω (Iio y) :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    indicator_le_indicator_of_subset (Iic_subset_Iio.2 hxy) (fun _ ↦ zero_le_one) _)
    (inv_nonneg.2 m.cast_nonneg)

/-- **The strong law for empirical frequencies.** If the `ε i` are pairwise independent with a
common law `μ`, then almost surely the frequency of every fixed measurable set `s` among the first
`m` observations converges to `μ s`. This is Etemadi's strong law
(`MonteCarlo.sampleMean_tendsto_ae`) for the indicator of `s`. -/
theorem tendsto_empiricalFrequency_ae [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hε : ∀ i, HasLaw (ε i) μ P)
    (hind : Pairwise fun i j ↦ ε i ⟂ᵢ[P] ε j) {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ empiricalFrequency ε m ω s) atTop (𝓝 (μ.real s)) := by
  have hf : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hs
  have hbound (y : ℝ) : ‖s.indicator (1 : ℝ → ℝ) y‖ ≤ 1 := by
    by_cases hy : y ∈ s <;> simp [hy]
  have hslln := MonteCarlo.sampleMean_tendsto_ae hf
    (.of_bound (hf.comp_aemeasurable (hε 0).aemeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ hbound (ε 0 ω)))
    (fun i ↦ (hε i).identDistrib (hε 0)) hind
  have hmean : P[fun ω ↦ s.indicator 1 (ε 0 ω)] = μ.real s := by
    rw [← Function.comp_def, (hε 0).integral_comp hf.aestronglyMeasurable,
      integral_indicator_one hs]
  filter_upwards [hslln] with ω hω
  simpa only [MonteCarlo.sampleMean, empiricalFrequency, hmean, div_eq_inv_mul] using hω

/-! ### Glivenko–Cantelli -/

variable {μ : Measure ℝ}

/-- **The quantile grid bound**, the deterministic core of Glivenko–Cantelli. Let `A` be a
monotone function with values in `[0, 1]` (an empirical CDF) and `B` a function with `A x ≤ B y`
for `x < y` (the empirical frequency of `(-∞, y)`). Suppose that on the grid of the `N` quantiles
of `μ` at levels `j/(N+1)`, `A` is within `η` of `cdf μ` and `B` is within `η` of the mass
`μ (-∞, ·)`. Then `A` is within `1/(N+1) + η` of `cdf μ` everywhere. The grid cuts `cdf μ` into
steps of height at most `1/(N+1)`, and jumps of `cdf μ` are no obstacle because the mass of the
open half-line is controlled too. -/
lemma abs_sub_cdf_lt_of_quantile_grid [IsProbabilityMeasure μ] {A B : ℝ → ℝ}
    (hA₀ : ∀ x, 0 ≤ A x) (hA₁ : ∀ x, A x ≤ 1) (hA : Monotone A)
    (hAB : ∀ x y, x < y → A x ≤ B y) {N : ℕ} {η : ℝ} (hη : 0 < η)
    (hgrid : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      |A (quantile μ (j / (N + 1))) - cdf μ (quantile μ (j / (N + 1)))| < η ∧
      |B (quantile μ (j / (N + 1))) - μ.real (Iio (quantile μ (j / (N + 1))))| < η) (x : ℝ) :
    |A x - cdf μ x| < 1 / (N + 1) + η := by
  set a := cdf μ x with ha
  have ha₀ : 0 ≤ a := cdf_nonneg μ x
  have ha₁ : a ≤ 1 := cdf_le_one μ x
  have hK : (0 : ℝ) < N + 1 := by positivity
  have hp : ∀ j : ℕ, 1 ≤ j → j ≤ N → (j : ℝ) / (N + 1) ∈ Ioo (0 : ℝ) 1 := fun j hj hjN ↦
    ⟨div_pos (by exact_mod_cast hj) hK, (div_lt_one hK).2 (by
      have : (j : ℝ) ≤ N := by exact_mod_cast hjN
      linarith)⟩
  -- the grid index just below `a`
  obtain ⟨j, hjN, hj₁, hj₂, hj₃⟩ : ∃ j : ℕ, j ≤ N ∧ (j : ℝ) ≤ (N + 1) * a ∧
      (N + 1) * a - 1 ≤ j ∧ (j + 1 ≤ N → (N + 1) * a < j + 1) := by
    have h0 : 0 ≤ (N + 1) * a := mul_nonneg hK.le ha₀
    rcases lt_or_ge ⌊(N + 1) * a⌋₊ N with hf | hf
    · exact ⟨_, hf.le, Nat.floor_le h0, by linarith [Nat.lt_floor_add_one ((N + 1) * a)],
        fun _ ↦ Nat.lt_floor_add_one _⟩
    · refine ⟨N, le_rfl, ((Nat.cast_le (α := ℝ)).2 hf).trans (Nat.floor_le h0), ?_,
        fun h ↦ absurd h (by omega)⟩
      have := mul_le_mul_of_nonneg_left ha₁ hK.le
      linarith
  rw [abs_lt]
  constructor
  · -- lower bound
    rcases Nat.eq_zero_or_pos j with h0 | hj
    · have hj0 : (j : ℝ) = 0 := by exact_mod_cast h0
      have : a ≤ 1 / ((N : ℝ) + 1) := (le_div_iff₀ hK).2 (by linarith)
      linarith [hA₀ x]
    · have hq := hp j hj hjN
      have hjx : quantile μ (j / (N + 1)) ≤ x :=
        (quantile_le_iff hq).2 ((div_le_iff₀ hK).2 (by linarith))
      have h1 := (abs_lt.1 (hgrid j hj hjN).1).1
      have h2 := le_cdf_quantile (μ := μ) hq
      have h3 := hA hjx
      have h4 : a ≤ ((j : ℝ) + 1) / (N + 1) := (le_div_iff₀ hK).2 (by linarith)
      rw [add_div] at h4
      linarith
  · -- upper bound
    rcases hjN.eq_or_lt with hjN' | hjN'
    · have hjR : (j : ℝ) = N := by exact_mod_cast hjN'
      have : 1 - a ≤ 1 / ((N : ℝ) + 1) := (le_div_iff₀ hK).2 (by linarith)
      linarith [hA₁ x]
    · have hj1 : j + 1 ≤ N := hjN'
      have hp' : ((j : ℝ) + 1) / (N + 1) ∈ Ioo (0 : ℝ) 1 := by
        have h := hp (j + 1) (by omega) hj1
        push_cast at h
        exact h
      have hg := hgrid (j + 1) (by omega) hj1
      push_cast at hg
      have hax : a < ((j : ℝ) + 1) / (N + 1) := (lt_div_iff₀ hK).2 (by linarith [hj₃ hj1])
      have hxq : x < quantile μ (((j : ℝ) + 1) / (N + 1)) := (lt_quantile_iff hp').2 hax
      have hmeas : μ.real (Iio (quantile μ (((j : ℝ) + 1) / (N + 1)))) ≤
          ((j : ℝ) + 1) / (N + 1) :=
        ENNReal.toReal_le_of_le_ofReal hp'.1.le (measure_Iio_quantile_le hp')
      have h1 := hAB x _ hxq
      have h2 := (abs_lt.1 hg.2).2
      have h3 : (j : ℝ) / (N + 1) ≤ a := (div_le_iff₀ hK).2 (by linarith)
      have h4 : ((j : ℝ) + 1) / (N + 1) = j / (N + 1) + 1 / (N + 1) := add_div ..
      linarith

/-- **The Glivenko–Cantelli theorem.** If the `ε i` are pairwise independent with a common law
`μ`, then almost surely the empirical CDF converges to `cdf μ` uniformly on `ℝ`. No regularity of
`μ` is assumed: atoms are allowed. The classical statement has i.i.d. observations; Etemadi's
strong law needs only pairwise independence.

The proof is the quantile grid argument. A finite grid of `μ`-quantiles cuts `cdf μ` into steps of
height `1/(N+1)` (`abs_sub_cdf_lt_of_quantile_grid`), and the strong law at the countably many
grid points, for the half-lines `(-∞, x]` and `(-∞, x)`, controls the empirical CDF on each
step. -/
theorem tendstoUniformly_empiricalCDF_ae [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μ] (hε : ∀ i, HasLaw (ε i) μ P)
    (hind : Pairwise fun i j ↦ ε i ⟂ᵢ[P] ε j) :
    ∀ᵐ ω ∂P, TendstoUniformly (fun m x ↦ empiricalCDF ε m ω x) (cdf μ) atTop := by
  have hgrid : ∀ᵐ ω ∂P, ∀ N j : ℕ,
      Tendsto (fun m ↦ empiricalCDF ε m ω (quantile μ (j / (N + 1)))) atTop
        (𝓝 (cdf μ (quantile μ (j / (N + 1))))) ∧
      Tendsto (fun m ↦ empiricalFrequency ε m ω (Iio (quantile μ (j / (N + 1))))) atTop
        (𝓝 (μ.real (Iio (quantile μ (j / (N + 1)))))) := by
    refine ae_all_iff.2 fun N ↦ ae_all_iff.2 fun j ↦ ?_
    filter_upwards [tendsto_empiricalFrequency_ae hε hind
      (measurableSet_Iic (a := quantile μ (j / (N + 1)))),
      tendsto_empiricalFrequency_ae hε hind
      (measurableSet_Iio (a := quantile μ (j / (N + 1))))] with ω h₁ h₂
    exact ⟨by rwa [cdf_eq_real], h₂⟩
  filter_upwards [hgrid] with ω hω
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
  have hev : ∀ᶠ m in atTop, ∀ j ∈ Finset.Icc 1 N,
      |empiricalCDF ε m ω (quantile μ (j / (N + 1))) - cdf μ (quantile μ (j / (N + 1)))| < δ / 3 ∧
      |empiricalFrequency ε m ω (Iio (quantile μ (j / (N + 1)))) -
        μ.real (Iio (quantile μ (j / (N + 1))))| < δ / 3 := by
    refine (Filter.eventually_all_finset _).2 fun j _ ↦ ?_
    have h := hω N j
    exact ((Metric.tendsto_nhds.1 h.1 (δ / 3) (by positivity)).and
      (Metric.tendsto_nhds.1 h.2 (δ / 3) (by positivity))).mono fun m hm ↦
        ⟨by simpa only [Real.dist_eq] using hm.1, by simpa only [Real.dist_eq] using hm.2⟩
  filter_upwards [hev] with m hm x
  rw [Real.dist_eq, abs_sub_comm]
  have := abs_sub_cdf_lt_of_quantile_grid (μ := μ) (A := empiricalCDF ε m ω)
    (B := fun y ↦ empiricalFrequency ε m ω (Iio y)) (fun x ↦ (empiricalCDF_mem_Icc ε m ω x).1)
    (fun x ↦ (empiricalCDF_mem_Icc ε m ω x).2) (empiricalCDF_mono ε m ω)
    (fun x y hxy ↦ empiricalCDF_le_empiricalFrequency_Iio ε m ω hxy) (N := N) (η := δ / 3)
    (by positivity) (fun j hj1 hjN ↦ hm j (Finset.mem_Icc.2 ⟨hj1, hjN⟩)) x
  linarith

/-- **The strong law for the empirical CDF.** If the `ε i` are pairwise independent with a common
law `μ`, then almost surely the empirical CDF converges to `cdf μ` at every point simultaneously.
This is the pointwise form of the Glivenko–Cantelli theorem
(`tendstoUniformly_empiricalCDF_ae`). Because the almost-sure event does not depend on `x`, the
empirical CDF may be evaluated at a random point. -/
theorem tendsto_empiricalCDF_ae [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μ] (hε : ∀ i, HasLaw (ε i) μ P)
    (hind : Pairwise fun i j ↦ ε i ⟂ᵢ[P] ε j) :
    ∀ᵐ ω ∂P, ∀ x, Tendsto (fun m ↦ empiricalCDF ε m ω x) atTop (𝓝 (cdf μ x)) := by
  filter_upwards [tendstoUniformly_empiricalCDF_ae hε hind] with ω hω x
  exact hω.tendsto_at x

end MathFin
