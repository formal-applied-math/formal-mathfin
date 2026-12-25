/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.MeasurableSubspaceField
public import MathFinLib.Probability.Analysis.SubsequenceInMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.Integral

/-!
# The vector integrals against fixed integrators are closed in the semimartingale topology

Let `S i`, for `i` in a finite type, be integrators, for a finite measure and a complete filtration.
If vector integrals `∫ Hₙ dS` tend to an adapted càdlàg process `Y` in the semimartingale topology,
then `Y = ∫ H dS` for some integrable `H` (`exists_isVectorIntegral_of_tendstoEmery`). For one
integrator the theorem is due to Mémin, for vectors to Jacod, as Chou, Meyer and Stricker report.

The proof uses no decomposition of the integrators.

* **Null integrands.** Fix a finite control measure `ν` of the integrators. The integrands with
  integral `0` form a module over the predictable scalar functions which is closed under limits
  `ν`-almost everywhere. So there is a predictable field `p` of orthogonal projections of `ℝ^ι` such
  that `∫ H dS = 0` exactly if `p H = H` almost everywhere
  (`exists_projection_isVectorIntegral_zero`).
* **Reduced integrands.** `H` and `H - p H` have the same integral. If `p Hₙ = 0` and `∫ Hₙ dS → 0`,
  then `Hₙ → 0` in the measure `ν` (`tendstoInMeasure_zero_of_tendstoEmery`). Otherwise bounded
  multiples of the `Hₙ`, with one component equal to `1` on sets of measure at least `δ`, have
  integrals which tend to `0` fast. Convex combinations of their tails converge almost everywhere to
  a null integrand `K` with `p K = 0`, so `K = 0`, but the component keeps the mass `δ`.
* **The limit.** So the reduced integrands of a convergent sequence of integrals form a Cauchy
  sequence in measure, a subsequence converges almost everywhere, and the integral of its limit is
  the limit of the integrals (`IsVectorIntegral.of_tendstoEmery_of_ae_tendsto`).

## Main results

* `IsIntegralOperator.ae_eq_of_isControlMeasure`, `IsVectorIntegral.congr_ae_integrand`: integrals
  do not see the null sets of a control measure.
* `IsVectorIntegral.of_tendstoEmery_of_ae_tendsto`: if the integrals converge in the semimartingale
  topology and the integrands almost everywhere, then the limits belong together.
* `exists_projection_isVectorIntegral_zero`: the integrands with integral `0`.
* `tendstoInMeasure_zero_of_tendstoEmery`: reduced integrands converge with their integrals.
* `TendstoEmery.exists_seq`: diagonal sequences for the convergence in the semimartingale topology.
* `exists_isVectorIntegral_tendsto_of_tendstoEmery`, `exists_isVectorIntegral_of_tendstoEmery`: the
  vector integrals are closed.
* `exists_isVectorIntegral_tendstoEmery_of_cauchy`: they are complete.
* `exists_isVectorIntegral_iff_exists_simpleProcess`: they are the closure of the elementary
  integrals.
* `exists_isVectorIntegral_cutIoc_of_tendstoEmery`: closedness up to a stopping time.

## References

* [J. Mémin, *Espaces de semi martingales et changement de probabilité*][Memin1980]
* [J. Jacod, *Intégrales stochastiques par rapport à une semi-martingale vectorielle et changements
  de filtration*][Jacod1980]
* [C. S. Chou, P.-A. Meyer and C. Stricker, *Sur les intégrales stochastiques de processus
  prévisibles non bornés*][ChouMeyerStricker1980], p. 137, for the history of the theorem and a
  sketch of a proof for one integrator
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

stochastic integral, vector integral, semimartingale topology, closedness, Mémin's theorem,
predictable process, convex combinations, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

variable {Ω ι κ : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {H G : ι → ℝ≥0 × Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ}
  {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} {τ : Ω → WithTop ℝ≥0}

/-! ### Null sets of a control measure -/

/-- **An integral does not see the null sets of a control measure**: locally bounded integrands
which agree almost everywhere for a control measure of the integrator have the same integral. -/
theorem IsIntegralOperator.ae_eq_of_isControlMeasure {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    {H G : ℝ≥0 × Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I) (hν : ∀ T, IsControlMeasure 𝓕 P X T ν)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hHb : IsLocallyBounded 𝓕 P H)
    (hG : StronglyMeasurable[𝓕.predictable] G) (hGb : IsLocallyBounded 𝓕 P G)
    (h : ∀ᵐ z ∂ν, H z = G z) : ∀ᵐ ω ∂P, ∀ t, I H t ω = I G t ω := by
  -- first for bounded integrands
  have key {H G : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ}
      (hHc : ∀ z, |H z| ≤ c) (hG : StronglyMeasurable[𝓕.predictable] G) {c' : ℝ}
      (hGc : ∀ z, |G z| ≤ c') (h : ∀ᵐ z ∂ν, H z = G z) : ∀ᵐ ω ∂P, ∀ t, I H t ω = I G t ω := by
    have hD : StronglyMeasurable[𝓕.predictable] (H + (-1 : ℝ) • G) := hH.add (hG.const_smul _)
    have hDc (z : ℝ≥0 × Ω) : |(H + (-1 : ℝ) • G) z| ≤ c + c' := by
      refine (abs_add_le _ _).trans (add_le_add (hHc z) ?_)
      simpa using hGc z
    have h0 : TendstoUcp P (fun _ : ℕ ↦ I (H + (-1 : ℝ) • G)) atTop 0 :=
      tendstoUcp_of_eventually_le fun T ε hε ↦ .of_forall fun _ ↦ by
        obtain ⟨δ, hδ, h1⟩ := hI.isBoundedIntegralOperator.exists_forall_measure_le hν T (c + c') hε
        rw [sub_zero]
        refine h1 _ hD hDc (le_of_eq_of_le ?_ hδ.le)
        refine (lintegral_congr_ae (g := fun _ ↦ 0) (h.mono fun z hz ↦ ?_)).trans lintegral_zero
        simp [hz]
    filter_upwards [(tendstoUcp_const _).ae_eq h0, hI.add_smul (-1) H G hH
      (isLocallyBounded_of_bounded hHc) hG (isLocallyBounded_of_bounded hGc)] with ω h1 h2 t
    have h3 := (h2 t).symm.trans (h1 t)
    rw [Pi.zero_apply, Pi.zero_apply] at h3
    linarith
  refine ((hI.tendstoUcp_clampM hH hHb).congr (fun n ↦ ?_) (.of_forall fun _ _ ↦ rfl)).ae_eq
    (hI.tendstoUcp_clampM hG hGb)
  exact key ((continuous_clampM n).comp_stronglyMeasurable hH)
    (fun z ↦ clampM_abs_le n.cast_nonneg (H z)) ((continuous_clampM n).comp_stronglyMeasurable hG)
    (fun z ↦ clampM_abs_le n.cast_nonneg (G z)) (h.mono fun z hz ↦ by rw [hz])

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **The vector integral does not see the null sets of a control measure** of the integrators. -/
theorem IsVectorIntegral.congr_ae_integrand (hY : IsVectorIntegral 𝓕 P S H Y)
    (hν : ∀ i T, IsControlMeasure 𝓕 P (S i) T ν)
    (hG : ∀ i, StronglyMeasurable[𝓕.predictable] (G i)) (h : ∀ᵐ z ∂ν, ∀ i, H i z = G i z) :
    IsVectorIntegral 𝓕 P S G Y := by
  refine ⟨hY.integrator, hG, hY.adapted, hY.cadlag,
    hY.tendstoEmery.congr (fun n ↦ ?_) (.of_forall fun _ _ ↦ rfl)⟩
  filter_upwards [ae_all_iff.2 fun i ↦
    (hY.integrator i).isIntegralOperator_stochInt.ae_eq_of_isControlMeasure (hν i)
      (predictable_truncate n hY.predictable i) (isLocallyBounded_truncate n H i)
      (predictable_truncate n hG i) (isLocallyBounded_truncate n G i) (h.mono fun z hz ↦ by
        simp only [truncate, indicator, mem_ofPred_eq, hz]
        congr)] with ω hω t
  simp only [sumInt, Finset.sum_apply, hω]

/-- Limits of integrals whose integrands converge everywhere. -/
private theorem IsVectorIntegral.of_tendstoEmery_of_tendsto {Hn : ℕ → ι → ℝ≥0 × Ω → ℝ}
    {Yn : ℕ → ℝ≥0 → Ω → ℝ} (hYn : ∀ n, IsVectorIntegral 𝓕 P S (Hn n) (Yn n))
    (h : TendstoEmery 𝓕 P Yn atTop Y) (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i))
    (hlim : ∀ i z, Tendsto (fun n ↦ Hn n i z) atTop (𝓝 (H i z))) :
    IsVectorIntegral 𝓕 P S H Y := by
  have hYi : IsIntegrator 𝓕 P Y := .of_tendstoEmery (fun n ↦ (hYn n).isIntegrator) h ha hc
  refine (isVectorIntegral_iff_forall (hYn 0).integrator hH).2
    ⟨hYi, ?_, fun φ hφ ⟨c, hφc⟩ ⟨c', hφH⟩ ↦ ?_⟩
  · obtain ⟨ns, -, hns⟩ := h.tendstoUcp.exists_subseq_ae_tendsto
    filter_upwards [hns, ae_all_iff.2 fun n ↦ (hYn n).zero_ae_eq] with ω h1 h2
    exact tendsto_nhds_unique (h1 0) (by simpa only [h2] using tendsto_const_nhds)
  -- cut `φ` off where one of the integrands is large
  let B (m : ℕ) : Set (ℝ≥0 × Ω) := {z | ∀ n i, |Hn n i z| ≤ m}
  have hB (m : ℕ) : MeasurableSet[𝓕.predictable] (B m) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    simp only [B, ofPred_forall]
    exact .iInter fun n ↦ .iInter fun i ↦
      measurableSet_le
      (continuous_abs.measurable.comp ((hYn n).predictable i).measurable) measurable_const
  have hχ (m : ℕ) : StronglyMeasurable[𝓕.predictable] ((B m).indicator φ) := hφ.indicator (hB m)
  have hχc (m : ℕ) (z : ℝ≥0 × Ω) : |(B m).indicator φ z| ≤ c :=
    (norm_indicator_le_norm_self φ z).trans (hφc z)
  have hχH (m : ℕ) (i : ι) (z : ℝ≥0 × Ω) : |((B m).indicator φ * H i) z| ≤ c' := by
    rw [Pi.mul_apply, abs_mul]
    refine (mul_le_mul_of_nonneg_right (norm_indicator_le_norm_self φ z) (abs_nonneg _)).trans ?_
    rw [Real.norm_eq_abs, ← abs_mul]
    exact hφH i z
  have hχHn (m n : ℕ) (i : ι) (z : ℝ≥0 × Ω) : |((B m).indicator φ * Hn n i) z| ≤ c * m := by
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hφc z)
    rw [Pi.mul_apply, abs_mul]
    by_cases hz : z ∈ B m
    · exact mul_le_mul (hχc m z) (hz n i) (abs_nonneg _) hc0
    · rw [indicator_of_notMem hz, abs_zero, zero_mul]
      positivity
  have key (m : ℕ) : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y ((B m).indicator φ) t ω
      = sumInt 𝓕 P S (fun i ↦ (B m).indicator φ * H i) t ω := by
    have h1 := h.stochInt_integrator (fun n ↦ (hYn n).isIntegrator) hYi (hχ m)
      (isLocallyBounded_of_bounded (hχc m))
    refine (h1.congr (fun n ↦ (hYn n).stochInt_ae_eq (hχ m) (isLocallyBounded_of_bounded (hχc m))
      fun i ↦ isLocallyBounded_of_bounded (hχHn m n i)) (.of_forall fun _ _ ↦ rfl)).ae_eq ?_
    refine tendstoEmery_sumInt S (K := fun _ _ ↦ c * m)
      (fun n i ↦ (hχ m).mul ((hYn n).predictable i)) (fun i ↦ (hχ m).mul (hH i))
      (fun i ↦ ?_) (fun n i z ↦ hχHn m n i z) fun i z ↦ (hlim i z).const_mul _
    exact isLocallyBounded_of_bounded (c := |c * m|) fun _ ↦ le_rfl
  -- and let the level tend to infinity
  have hev (z : ℝ≥0 × Ω) : ∀ᶠ m in atTop, z ∈ B m := by
    choose M hM using fun i ↦ (hlim i z).abs.bddAbove_range
    filter_upwards [eventually_all.2 fun i ↦
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (M i)] with m hm n i
    exact (hM i ⟨n, rfl⟩).trans (hm i)
  have hχφ (z : ℝ≥0 × Ω) : Tendsto (fun m ↦ (B m).indicator φ z) atTop (𝓝 (φ z)) :=
    tendsto_const_nhds.congr' ((hev z).mono fun m hm ↦ (indicator_of_mem hm φ).symm)
  refine ((tendstoEmery_stochInt Y hχ hφ (K := fun _ ↦ c)
    (isLocallyBounded_of_bounded (c := |c|) fun _ ↦ le_rfl) hχc hχφ).congr key
    (.of_forall fun _ _ ↦ rfl)).ae_eq ?_
  exact tendstoEmery_sumInt S (K := fun _ _ ↦ c') (fun m i ↦ (hχ m).mul (hH i))
    (fun i ↦ hφ.mul (hH i)) (fun i ↦ isLocallyBounded_of_bounded (c := |c'|) fun _ ↦ le_rfl) hχH
    fun i z ↦ (hχφ z).mul_const _

/-- **Limits of integrals with convergent integrands.** Let the integrals `Yₙ = ∫ Hₙ dS` tend to `Y`
in the semimartingale topology, and let `Hₙ` tend to `H` almost everywhere for a control measure of
the integrators. Then `Y = ∫ H dS`. No domination is asked. -/
theorem IsVectorIntegral.of_tendstoEmery_of_ae_tendsto {Hn : ℕ → ι → ℝ≥0 × Ω → ℝ}
    {Yn : ℕ → ℝ≥0 → Ω → ℝ} (hYn : ∀ n, IsVectorIntegral 𝓕 P S (Hn n) (Yn n))
    (hν : ∀ i T, IsControlMeasure 𝓕 P (S i) T ν) (h : TendstoEmery 𝓕 P Yn atTop Y)
    (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i))
    (hlim : ∀ᵐ z ∂ν, ∀ i, Tendsto (fun n ↦ Hn n i z) atTop (𝓝 (H i z))) :
    IsVectorIntegral 𝓕 P S H Y := by
  -- on a null set replace all integrands by `0`
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  obtain ⟨t, ht, htm, hνt⟩ := exists_measurable_superset_of_null (ae_iff.1 hlim)
  have hνt' : ∀ᵐ z ∂ν, z ∈ tᶜ := measure_eq_zero_iff_ae_notMem.1 hνt
  have hm {K : ι → ℝ≥0 × Ω → ℝ} (hK : ∀ i, StronglyMeasurable[𝓕.predictable] (K i)) (i : ι) :
      StronglyMeasurable[𝓕.predictable] (tᶜ.indicator (K i)) := (hK i).indicator htm.compl
  refine IsVectorIntegral.congr_ae_integrand (H := fun i ↦ tᶜ.indicator (H i))
    (.of_tendstoEmery_of_tendsto (Hn := fun n i ↦ tᶜ.indicator (Hn n i))
      (fun n ↦ (hYn n).congr_ae_integrand hν (hm (hYn n).predictable) ?_) h ha hc (hm hH)
      fun i z ↦ ?_) hν hH ?_
  · exact hνt'.mono fun z hz i ↦ (indicator_of_mem hz _).symm
  · by_cases hz : z ∈ tᶜ
    · simp only [indicator_of_mem hz]
      exact not_not.1 (fun h ↦ hz (ht h)) i
    · simp only [indicator_of_notMem hz]
      exact tendsto_const_nhds
  · exact hνt'.mono fun z hz i ↦ indicator_of_mem hz _

/-! ### Null integrands -/

/-- Integrals against the process `0` are `0`. -/
private theorem isVectorIntegral_zero_integrator {K : ℝ≥0 × Ω → ℝ}
    (hK : StronglyMeasurable[𝓕.predictable] K) :
    IsVectorIntegral 𝓕 P (fun _ : Unit ↦ (0 : ℝ≥0 → Ω → ℝ)) (fun _ ↦ K) 0 := by
  have hi : IsIntegrator 𝓕 P (0 : ℝ≥0 → Ω → ℝ) :=
    isIntegrator_const (ξ := 0) stronglyMeasurable_zero
  have h0 {φ : ℝ≥0 × Ω → ℝ} (hφ : StronglyMeasurable[𝓕.predictable] φ)
      (hb : IsLocallyBounded 𝓕 P φ) : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P 0 φ t ω = 0 := by
    simpa only [sub_self] using hi.stochInt_sub_ae_eq hi hφ hb
  refine (isVectorIntegral_iff_forall (fun _ ↦ hi) fun _ ↦ hK).2
    ⟨hi, .of_forall fun _ ↦ rfl, fun φ hφ ⟨c, hφc⟩ ⟨c', hφK⟩ ↦ ?_⟩
  filter_upwards [h0 hφ (isLocallyBounded_of_bounded hφc),
    h0 (hφ.mul hK) (isLocallyBounded_of_bounded (hφK ()))] with ω h1 h2 t
  simp only [h1, h2, sumInt, Finset.sum_apply, Finset.sum_const_zero]

/-- The integral of `0` is `0`. -/
private theorem isVectorIntegral_zero (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    IsVectorIntegral 𝓕 P S 0 0 := by
  refine (isVectorIntegral_sumInt hS (H := 0) (fun _ ↦ stronglyMeasurable_zero) fun _ ↦
    isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp).congr_ae (stronglyAdapted_zero _ _)
    (fun _ ↦ .const) ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (hS i).isIntegralOperator_stochInt.zero_integrand_ae_eq]
    with ω hω t
  simp only [sumInt, Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ hω i t

/-- The integrands with integral `0` form a closed module. -/
private theorem isClosedMeasurableModule_null (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hν : ∀ i T, IsControlMeasure 𝓕 P (S i) T ν) :
    @IsClosedMeasurableModule _ _ 𝓕.predictable ν
      {f | IsVectorIntegral 𝓕 P S (fun i z ↦ f z i) 0} := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine ⟨fun f hf ↦ .of_eval fun i ↦ (hf.predictable i).measurable, isVectorIntegral_zero hS,
    fun f hf g hg ↦ ?_, fun φ hφ f hf ↦ ?_, fun fn f hfn hf hlim ↦ ?_⟩
  · have h := IsVectorIntegral.add_smul hf hg 1
    rwa [smul_zero, add_zero, one_smul] at h
  · exact (IsVectorIntegral.assoc hf hφ.stronglyMeasurable).1
      (isVectorIntegral_zero_integrator hφ.stronglyMeasurable)
  · exact .of_tendstoEmery_of_ae_tendsto hfn hν (tendstoEmery_const 0)
      (stronglyAdapted_zero _ _) (fun _ ↦ .const)
      (fun i ↦ ((measurable_pi_apply i).comp hf).stronglyMeasurable)
      (hlim.mono fun z hz ↦ tendsto_pi_nhds.1 hz)

/-- **The integrands with integral `0`** are the sections of a predictable field of subspaces of
`ℝ^ι`: there are predictable orthogonal projections `p z` such that `∫ H dS = 0` exactly if
`p z (H z) = H z` for almost all `z`, for a control measure `ν` of the integrators. -/
theorem exists_projection_isVectorIntegral_zero (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hν : ∀ i T, IsControlMeasure 𝓕 P (S i) T ν) :
    ∃ p : ℝ≥0 × Ω → Matrix ι ι ℝ, Measurable[𝓕.predictable] p ∧
      (∀ z, (p z).IsSymm ∧ IsIdempotentElem (p z)) ∧
      ∀ H : ι → ℝ≥0 × Ω → ℝ, (∀ i, StronglyMeasurable[𝓕.predictable] (H i)) →
        (IsVectorIntegral 𝓕 P S H 0 ↔ ∀ᵐ z ∂ν, (p z *ᵥ fun i ↦ H i z) = fun i ↦ H i z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have key {μ : Measure (ℝ≥0 × Ω)} [IsFiniteMeasure μ]
      (hμ : ∀ i T, IsControlMeasure 𝓕 P (S i) T μ) : ∃ p : ℝ≥0 × Ω → Matrix ι ι ℝ, Measurable p ∧
        (∀ z, (p z).IsSymm ∧ IsIdempotentElem (p z)) ∧
        ∀ H : ι → ℝ≥0 × Ω → ℝ, (∀ i, StronglyMeasurable (H i)) →
          (IsVectorIntegral 𝓕 P S H 0 ↔ ∀ᵐ z ∂μ, (p z *ᵥ fun i ↦ H i z) = fun i ↦ H i z) := by
    obtain ⟨p, hpm, hp, hpC⟩ := isClosedMeasurableModule_iff_exists_projection.1
      (isClosedMeasurableModule_null hS hμ)
    refine ⟨p, hpm, hp, fun H hH ↦ ?_⟩
    have h := Set.ext_iff.1 hpC fun z i ↦ H i z
    exact h.trans (and_iff_right (.of_eval fun i ↦ (hH i).measurable))
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · -- without integrators there is nothing to control
    obtain ⟨p, hpm, hp, h⟩ := key (μ := 0) hι.elim
    exact ⟨p, hpm, hp, fun H hH ↦ (h H hH).trans (iff_of_true (by simp)
      (.of_forall fun z ↦ Subsingleton.elim _ _))⟩
  · have := (hν i 0).finite
    exact key hν

/-- Finite linear combinations of vector integrals. -/
private theorem isVectorIntegral_sum_smul (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (s : Finset κ)
    (w : κ → ℝ) {Hk : κ → ι → ℝ≥0 × Ω → ℝ} {Zk : κ → ℝ≥0 → Ω → ℝ}
    (h : ∀ k, IsVectorIntegral 𝓕 P S (Hk k) (Zk k)) :
    IsVectorIntegral 𝓕 P S (∑ k ∈ s, w k • Hk k) (∑ k ∈ s, w k • Zk k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isVectorIntegral_zero hS
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_comm, add_comm (w k • Zk k)]
    exact ih.add_smul (h k) (w k)

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- Convex combinations of the tails of a sequence which tends to `0` fast enough tend to `0`. -/
private theorem tendstoEmery_convexCombination {Zk : ℕ → ℝ≥0 → Ω → ℝ}
    (hZ0 : ∀ k, ∀ᵐ ω ∂P, Zk k 0 ω = 0)
    (hZ : ∀ k : ℕ, emerySup 𝓕 P k (2⁻¹ ^ k) (Zk k) ≤ 2⁻¹ ^ k) {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ n, ∀ k ∈ s n, n ≤ k ∧ 0 ≤ w n k) (hw1 : ∀ n, ∑ k ∈ s n, w n k = 1) :
    TendstoEmery 𝓕 P (fun n ↦ ∑ k ∈ s n, w n k • Zk k) atTop 0 := by
  have hq : Tendsto (fun n ↦ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k + n)) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add _ (by
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top)
  have hq' := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ .of_forall fun n ↦ ?_
  · obtain ⟨m, hm⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop m, ENNReal.tendsto_nhds_zero.1 hq ε hε,
      ENNReal.tendsto_nhds_zero.1 hq' ε hε] with n hn h1 h2
    rw [sub_zero]
    refine (emerySup_sum_smul_le (s n) (fun k hk ↦ (hw n k hk).2) (hw1 n).le Zk T hε).trans
      (le_trans ?_ h1)
    calc ∑ k ∈ s n, emerySup 𝓕 P T ε (Zk k) ≤ ∑ k ∈ s n, 2⁻¹ ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hnk := (hw n k hk).1
          refine ((emerySup_mono_time (hm.trans (Nat.cast_le.2 (hn.trans hnk))) ε _).trans
            (emerySup_anti _ (le_trans ?_ h2) _)).trans (hZ k)
          exact pow_le_pow_right_of_le_one' (ENNReal.inv_lt_one.2 ENNReal.one_lt_two).le hnk
      _ = ∑ k ∈ s n, 2⁻¹ ^ (k - n + n) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (hw n k hk).1]
      _ = ∑ j ∈ (s n).image (· - n), 2⁻¹ ^ (j + n) := by
          refine (Finset.sum_image (f := fun j ↦ (2⁻¹ : ℝ≥0∞) ^ (j + n)) ?_).symm
          exact fun a ha b hb hab ↦ (tsub_left_inj (hw n a ha).1 (hw n b hb).1).1 hab
      _ ≤ ∑' k, 2⁻¹ ^ (k + n) := sum_le_tsum _
  · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
    filter_upwards [ae_all_iff.2 hZ0] with ω hω h
    refine hε.not_ge (le_trans h ?_)
    simp [Finset.sum_apply, hω]

/-- The main step of `tendstoInMeasure_zero_of_tendstoEmery`: the sets where the component `i` of
the integrand is the largest and at least `ε` are small. -/
private theorem tendsto_measure_dominant [IsFiniteMeasure ν]
    (hν : ∀ i T, IsControlMeasure 𝓕 P (S i) T ν) {p : ℝ≥0 × Ω → Matrix ι ι ℝ}
    (hp : ∀ H : ι → ℝ≥0 × Ω → ℝ, (∀ i, StronglyMeasurable[𝓕.predictable] (H i)) →
      IsVectorIntegral 𝓕 P S H 0 → ∀ᵐ z ∂ν, (p z *ᵥ fun i ↦ H i z) = fun i ↦ H i z)
    {Hn : ℕ → ι → ℝ≥0 × Ω → ℝ} {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, IsVectorIntegral 𝓕 P S (Hn n) (Yn n)) (h : TendstoEmery 𝓕 P Yn atTop 0)
    (hp0 : ∀ n, ∀ᵐ z ∂ν, (p z *ᵥ fun i ↦ Hn n i z) = 0) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν {z | ε ≤ |Hn n i z| ∧ ∀ j, |Hn n j z| ≤ |Hn n i z|}) atTop (𝓝 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  set A : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ {z | ε ≤ |Hn n i z| ∧ ∀ j, |Hn n j z| ≤ |Hn n i z|}
    with hAdef
  have habs (n : ℕ) (j : ι) : Measurable fun z ↦ |Hn n j z| :=
    continuous_abs.measurable.comp ((hYn n).predictable j).measurable
  have hA (n : ℕ) : MeasurableSet (A n) := by
    simp only [hAdef, ofPred_and, ofPred_forall]
    exact (measurableSet_le measurable_const (habs n i)).inter
      (.iInter fun j ↦ measurableSet_le (habs n j) (habs n i))
  -- divide by the component `i`
  let ψ (n : ℕ) : ℝ≥0 × Ω → ℝ := (A n).indicator fun z ↦ (Hn n i z)⁻¹
  have hψ (n : ℕ) : StronglyMeasurable (ψ n) :=
    (((hYn n).predictable i).measurable.inv.indicator (hA n)).stronglyMeasurable
  have hψb (n : ℕ) (z : ℝ≥0 × Ω) : |ψ n z| ≤ ε⁻¹ := by
    by_cases hz : z ∈ A n
    · simp only [ψ, indicator_of_mem hz, abs_inv]
      exact inv_anti₀ hε hz.1
    · simp only [ψ, indicator_of_notMem hz, abs_zero]
      exact (inv_pos.2 hε).le
  let Z (n : ℕ) : ℝ≥0 → Ω → ℝ := stochInt 𝓕 P (Yn n) (ψ n)
  have hZ : TendstoEmery 𝓕 P Z atTop 0 :=
    h.stochInt_zero (fun n ↦ (hYn n).isIntegrator) hψ (K := fun _ ↦ ε⁻¹)
      (isLocallyBounded_of_bounded (c := |ε⁻¹|) fun _ ↦ le_rfl) hψb
  let x (n : ℕ) : ι → ℝ≥0 × Ω → ℝ := fun j ↦ ψ n * Hn n j
  have hx (n : ℕ) : IsVectorIntegral 𝓕 P S (x n) (Z n) :=
    (hYn n).mul_left (hψ n) (isLocallyBounded_of_bounded (hψb n))
  have hx1 (n : ℕ) (j : ι) (z : ℝ≥0 × Ω) : |x n j z| ≤ 1 := by
    by_cases hz : z ∈ A n
    · simp only [x, ψ, Pi.mul_apply, indicator_of_mem hz, abs_mul, abs_inv]
      exact inv_mul_le_one_of_le₀ (hz.2 j) (abs_nonneg _)
    · simp [x, ψ, indicator_of_notMem hz]
  have hxi (n : ℕ) : x n i = (A n).indicator 1 := by
    ext z
    by_cases hz : z ∈ A n
    · simp only [x, ψ, Pi.mul_apply, indicator_of_mem hz, Pi.one_apply]
      exact inv_mul_cancel₀ (abs_pos.1 (hε.trans_le hz.1))
    · simp [x, ψ, indicator_of_notMem hz]
  have hpx (n : ℕ) : ∀ᵐ z ∂ν, (p z *ᵥ fun j ↦ x n j z) = 0 := (hp0 n).mono fun z hz ↦ by
    rw [show (fun j ↦ x n j z) = ψ n z • fun j ↦ Hn n j z from rfl, Matrix.mulVec_smul, hz,
      smul_zero]
  by_contra hcon
  rw [ENNReal.tendsto_nhds_zero] at hcon
  push Not at hcon
  obtain ⟨δ, hδ, hfr⟩ := hcon
  have hsm (k : ℕ) : ∀ᶠ n in atTop, emerySup 𝓕 P k (2⁻¹ ^ k) (Z n) ≤ 2⁻¹ ^ k := by
    have h2 : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by simp) k
    simpa only [sub_zero] using ENNReal.tendsto_nhds_zero.1 (hZ k _ h2).1 _ h2
  obtain ⟨ns, -, hns⟩ := extraction_forall_of_frequently fun k ↦ hfr.and_eventually (hsm k)
  -- convex combinations of the tails converge almost everywhere
  let f (k : ℕ) (z : ℝ≥0 × Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ x (ns k) j z
  have hf (k : ℕ) : StronglyMeasurable (f k) := ((WithLp.measurable_toLp 2 _).comp
    (.of_eval fun j ↦ ((hx (ns k)).predictable j).measurable)).stronglyMeasurable
  obtain ⟨s, w, g, hsw, hw1, hg, hlim⟩ := exists_convexCombination_ae_tendsto_of_norm_le (ν := ν)
    (fun k ↦ (hf k).aestronglyMeasurable) (c := √(Fintype.card ι)) fun k ↦ .of_forall fun z ↦ by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans (by simp))
      exact pow_le_one₀ (norm_nonneg _) (hx1 (ns k) j z)
  let y (n : ℕ) : ι → ℝ≥0 × Ω → ℝ := ∑ k ∈ s n, w n k • x (ns k)
  have hyx (n : ℕ) (j : ι) (z : ℝ≥0 × Ω) : y n j z = ∑ k ∈ s n, w n k * x (ns k) j z := by
    simp [y, Finset.sum_apply]
  have hy (n : ℕ) := isVectorIntegral_sum_smul (hYn 0).integrator (s n) (w n) fun k ↦ hx (ns k)
  have hcont (j : ι) : Continuous fun v : EuclideanSpace ℝ ι ↦ v j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ)
  have hyg : ∀ᵐ z ∂ν, ∀ j, Tendsto (fun n ↦ y n j z) atTop (𝓝 (g z j)) := hlim.mono fun z hz j ↦ by
    refine (((hcont j).tendsto _).comp hz).congr fun n ↦ ?_
    simp [hyx, f, Finset.sum_apply]
  -- their limit is a null integrand which is reduced, so it is `0`
  have hg0 : IsVectorIntegral 𝓕 P S (fun j z ↦ g z j) 0 :=
    .of_tendstoEmery_of_ae_tendsto hy hν (tendstoEmery_convexCombination
      (fun k ↦ (hx (ns k)).zero_ae_eq) (fun k ↦ (hns k).2) hsw hw1) (stronglyAdapted_zero _ _)
      (fun _ ↦ .const) (fun j ↦ (hcont j).comp_stronglyMeasurable hg) hyg
  have hgz : ∀ᵐ z ∂ν, (fun j ↦ g z j) = 0 := by
    filter_upwards [hp _ hg0.predictable hg0, hyg, ae_all_iff.2 hpx] with z h1 h2 h3
    have h4 : Continuous (p z *ᵥ ·) := continuous_const.matrix_mulVec continuous_id
    rw [← h1]
    refine tendsto_nhds_unique ((h4.tendsto _).comp (tendsto_pi_nhds.2 h2))
      (tendsto_const_nhds.congr fun n ↦ ?_)
    have e : (fun j ↦ y n j z) = ∑ k ∈ s n, w n k • fun j ↦ x (ns k) j z := by
      ext j
      simp [hyx, Finset.sum_apply]
    rw [Function.comp_apply, e, Matrix.mulVec_sum]
    exact (Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.mulVec_smul, h3, smul_zero]).symm
  -- but the component `i` keeps its mass
  have hy1 (n : ℕ) (z : ℝ≥0 × Ω) : ‖y n i z‖ ≤ 1 := by
    rw [hyx, ← hw1 n]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hsw n k hk).2]
    exact mul_le_of_le_one_right (hsw n k hk).2 (hx1 (ns k) i z)
  have hint : Tendsto (fun n ↦ ∫ z, y n i z ∂ν) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun n z ↦ y n i z)
      (f := fun _ ↦ 0) (fun _ ↦ 1) (fun n ↦ ((hy n).predictable i).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall (hy1 n)) (by
        filter_upwards [hyg, hgz] with z h1 h2
        simpa only [congrFun h2 i, Pi.zero_apply] using h1 i)
    simpa using h1
  have hxint (k : ℕ) : ∫ z, x (ns k) i z ∂ν = ν.real (A (ns k)) := by
    rw [hxi, integral_indicator_one (hA _)]
  have hge (n : ℕ) : δ.toReal ≤ ∫ z, y n i z ∂ν := by
    simp only [hyx]
    rw [integral_finsetSum _ fun k _ ↦ (Integrable.of_bound
      ((hx (ns k)).predictable i).aestronglyMeasurable 1 (.of_forall (hx1 (ns k) i))).const_mul _]
    simp only [integral_const_mul, hxint]
    calc δ.toReal = ∑ k ∈ s n, w n k * δ.toReal := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono (measure_ne_top _ _) (hns k).1.le) (hsw n k hk).2
  exact absurd (ge_of_tendsto' hint hge)
    (not_le.2 (ENNReal.toReal_pos hδ.ne' (ne_top_of_lt (hns 0).1)))

/-- **Reduced integrands converge with their integrals.** Let `p` be the field of projections on the
integrands with integral `0`. If the integrals `∫ Hₙ dS` tend to `0` in the semimartingale topology
and `p z (Hₙ z) = 0` almost everywhere, then `Hₙ → 0` in the control measure. -/
theorem tendstoInMeasure_zero_of_tendstoEmery (hν : ∀ i T, IsControlMeasure 𝓕 P (S i) T ν)
    {p : ℝ≥0 × Ω → Matrix ι ι ℝ}
    (hp : ∀ H : ι → ℝ≥0 × Ω → ℝ, (∀ i, StronglyMeasurable[𝓕.predictable] (H i)) →
      IsVectorIntegral 𝓕 P S H 0 → ∀ᵐ z ∂ν, (p z *ᵥ fun i ↦ H i z) = fun i ↦ H i z)
    {Hn : ℕ → ι → ℝ≥0 × Ω → ℝ} {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, IsVectorIntegral 𝓕 P S (Hn n) (Yn n)) (h : TendstoEmery 𝓕 P Yn atTop 0)
    (hp0 : ∀ n, ∀ᵐ z ∂ν, (p z *ᵥ fun i ↦ Hn n i z) = 0) :
    @TendstoInMeasure _ _ _ _ 𝓕.predictable ν (fun n z i ↦ Hn n i z) atTop 0 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · have e (n : ℕ) : {z : ℝ≥0 × Ω | ε ≤ ‖(fun i ↦ Hn n i z) - (0 : ℝ≥0 × Ω → ι → ℝ) z‖} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ hε.not_ge (le_trans hz ?_)
      rw [Subsingleton.elim (_ - _) 0, norm_zero]
    simp only [e, measure_empty, tendsto_const_nhds]
  have := (hν hι.some 0).finite
  have h1 := tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_measure_dominant hν hp hYn h hp0 i hε
  rw [Finset.sum_const_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun n ↦ (measure_mono fun z hz ↦ ?_).trans (measure_iUnion_fintype_le ν _)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |Hn n i z|
  refine mem_iUnion.2 ⟨i, le_trans hz ?_, hi⟩
  rw [Pi.zero_apply, sub_zero]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi

/-! ### The closedness theorem -/

omit [Fintype ι] [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- Finitely many integrators have one finite control measure for all time intervals. -/
private theorem exists_isFiniteMeasure_isControlMeasure [Finite ι]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    ∃ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable, @IsFiniteMeasure _ 𝓕.predictable ν ∧
      ∀ i T, IsControlMeasure 𝓕 P (S i) T ν := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨0, inferInstance, hι.elim⟩
  obtain ⟨ν, hν⟩ := exists_forall_isControlMeasure (Y := fun q : ι × ℕ ↦ S q.1) (S := fun q ↦ q.2)
    fun q ↦ (hS q.1).control q.2
  exact ⟨ν, (hν (i, 0)).finite, fun i T ↦
    have ⟨n, hn⟩ := exists_nat_ge T
    (hν (i, n)).mono_time hn⟩

omit [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- Processes at a distance of at most `2⁻ⁿ` from `Zₙ` have the same Émery limit as the `Zₙ`. -/
private theorem TendstoEmery.of_two_inv_pow {Yn Zn : ℕ → ℝ≥0 → Ω → ℝ}
    (hZ : TendstoEmery 𝓕 P Zn atTop Y)
    (h : ∀ n : ℕ, emerySup 𝓕 P n (2⁻¹ ^ n) (Yn n - Zn n) ≤ 2⁻¹ ^ n)
    (h0 : ∀ n : ℕ, P {ω | 2⁻¹ ^ n ≤ ‖(Yn n - Zn n) 0 ω‖ₑ} ≤ 2⁻¹ ^ n) :
    TendstoEmery 𝓕 P Yn atTop Y := by
  have hq := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  have h1 : TendstoEmery 𝓕 P (fun n ↦ Yn n - Zn n) atTop 0 := by
    refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ ?_
    · obtain ⟨m, hm⟩ := exists_nat_ge T
      filter_upwards [eventually_ge_atTop m, ENNReal.tendsto_nhds_zero.1 hq ε hε] with n hn h1
      rw [sub_zero]
      exact ((emerySup_mono_time (hm.trans (Nat.cast_le.2 hn)) ε _).trans
        (emerySup_anti _ h1 _)).trans ((h n).trans h1)
    · filter_upwards [ENNReal.tendsto_nhds_zero.1 hq ε hε] with n h1
      rw [sub_zero]
      exact (measure_mono fun ω hω ↦ h1.trans hω).trans ((h0 n).trans h1)
  simpa only [sub_add_cancel, zero_add] using h1.add hZ

omit [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- **Diagonal sequences for the Émery convergence**: if `Zₙ → Y` along a sequence, and each `Zₙ` is
the limit of a family `Yₙ` along a filter, then `Y` is the limit of a sequence with one member of
each family. -/
theorem TendstoEmery.exists_seq {l : ℕ → Filter κ} [∀ n, (l n).NeBot]
    {Yn : ℕ → κ → ℝ≥0 → Ω → ℝ} {Zn : ℕ → ℝ≥0 → Ω → ℝ} (hZ : TendstoEmery 𝓕 P Zn atTop Y)
    (h : ∀ n, TendstoEmery 𝓕 P (Yn n) (l n) (Zn n)) :
    ∃ k : ℕ → κ, TendstoEmery 𝓕 P (fun n ↦ Yn n (k n)) atTop Y := by
  have h2 (n : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ n := ENNReal.pow_pos (by simp) n
  choose k hk hk0 using fun n : ℕ ↦
    ((ENNReal.tendsto_nhds_zero.1 (h n n _ (h2 n)).1 _ (h2 n)).and
      (ENNReal.tendsto_nhds_zero.1 (h n n _ (h2 n)).2 _ (h2 n))).exists
  exact ⟨k, hZ.of_two_inv_pow hk hk0⟩

/-- **Mémin's theorem with convergence of the integrands.** Let the integrals `Yₙ = ∫ Hₙ dS` tend to
the adapted càdlàg process `Y` in the semimartingale topology. Then there are integrands `Gₙ` with
the same integrals `∫ Gₙ dS = Yₙ`, of which a subsequence converges pointwise to some `H`, and
`Y = ∫ H dS`. -/
theorem exists_isVectorIntegral_tendsto_of_tendstoEmery
    {Hn : ℕ → ι → ℝ≥0 × Ω → ℝ} {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, IsVectorIntegral 𝓕 P S (Hn n) (Yn n)) (h : TendstoEmery 𝓕 P Yn atTop Y)
    (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω)) :
    ∃ (G : ℕ → ι → ℝ≥0 × Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (φ : ℕ → ℕ),
      (∀ n, IsVectorIntegral 𝓕 P S (G n) (Yn n)) ∧ StrictMono φ ∧
      (∀ i z, Tendsto (fun k ↦ G (φ k) i z) atTop (𝓝 (H i z))) ∧ IsVectorIntegral 𝓕 P S H Y := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hS := (hYn 0).integrator
  obtain ⟨ν, hνf, hν⟩ := exists_isFiniteMeasure_isControlMeasure hS
  obtain ⟨p, hpm, hp, hpN⟩ := exists_projection_isVectorIntegral_zero hS hν
  -- subtract the part of the integrands with integral `0`
  let N (n : ℕ) : ι → ℝ≥0 × Ω → ℝ := fun i z ↦ (p z *ᵥ fun j ↦ Hn n j z) i
  have hN (n : ℕ) : IsVectorIntegral 𝓕 P S (N n) 0 := by
    refine (hpN _ fun i ↦ ?_).2 (.of_forall fun z ↦ ?_)
    · refine (Finset.measurable_fun_sum _ fun j _ ↦ ?_).stronglyMeasurable
      exact hpm.eval_matrix.mul ((hYn n).predictable j).measurable
    · change p z *ᵥ (p z *ᵥ fun j ↦ Hn n j z) = _
      rw [Matrix.mulVec_mulVec, (hp z).2]
  let G (n : ℕ) : ι → ℝ≥0 × Ω → ℝ := Hn n + (-1 : ℝ) • N n
  have hG (n : ℕ) : IsVectorIntegral 𝓕 P S (G n) (Yn n) := by
    simpa only [smul_zero, add_zero] using (hYn n).add_smul (hN n) (-1)
  have hpG (n : ℕ) (z : ℝ≥0 × Ω) : (p z *ᵥ fun i ↦ G n i z) = 0 := by
    have e : (fun i ↦ G n i z) = (fun i ↦ Hn n i z) - p z *ᵥ fun i ↦ Hn n i z := by
      ext i
      simp [G, N, sub_eq_add_neg]
    rw [e, Matrix.mulVec_sub, Matrix.mulVec_mulVec, (hp z).2, sub_self]
  -- the reduced integrands are Cauchy in measure
  have hcau (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ν {z | ε ≤ ‖(fun i ↦ G m i z) - fun i ↦ G n i z‖ₑ} ≤ ε := by
    by_contra! hcon
    choose a ha b hb hab using hcon
    have h1 := (h.comp (tendsto_atTop_mono ha tendsto_id)).add
      ((h.comp (tendsto_atTop_mono hb tendsto_id)).const_smul (-1))
    rw [neg_one_smul, add_neg_cancel] at h1
    have h2 := tendstoInMeasure_zero_of_tendstoEmery hν (fun H hH ↦ (hpN H hH).1)
      (Hn := fun k ↦ G (a k) + (-1 : ℝ) • G (b k)) (fun k ↦ (hG _).add_smul (hG _) (-1)) h1
      fun k ↦ .of_forall fun z ↦ by
        have e : (fun i ↦ (G (a k) + (-1 : ℝ) • G (b k)) i z)
            = (fun i ↦ G (a k) i z) - fun i ↦ G (b k) i z := by
          ext i
          simp [sub_eq_add_neg]
        rw [e, Matrix.mulVec_sub, hpG, hpG, sub_zero]
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (h2 ε hε) ε hε).exists
    refine (hab k).not_ge (le_of_eq_of_le (congrArg ν ?_) hk)
    ext z
    simp only [mem_ofPred_eq, Pi.zero_apply, edist_zero_right]
    rw [show (fun i ↦ (G (a k) + (-1 : ℝ) • G (b k)) i z)
      = (fun i ↦ G (a k) i z) - fun i ↦ G (b k) i z by ext i; simp [sub_eq_add_neg]]
  obtain ⟨φ, hφ, hφlim⟩ := exists_subseq_ae_tendsto_of_cauchy hcau
  -- on the null set without convergence replace them by `0`
  obtain ⟨t, ht, htm, hνt⟩ := exists_measurable_superset_of_null (ae_iff.1 hφlim)
  have hGt (n : ℕ) : IsVectorIntegral 𝓕 P S (fun i ↦ tᶜ.indicator (G n i)) (Yn n) := by
    refine (hG n).congr_ae_integrand hν (fun i ↦ ((hG n).predictable i).indicator htm.compl) ?_
    exact (measure_eq_zero_iff_ae_notMem.1 hνt).mono fun z hz i ↦
      (indicator_of_mem (mem_compl hz) _).symm
  have hlim (z : ℝ≥0 × Ω) :
      ∃ a : ι → ℝ, ∀ i, Tendsto (fun k ↦ tᶜ.indicator (G (φ k) i) z) atTop (𝓝 (a i)) := by
    by_cases hz : z ∈ tᶜ
    · obtain ⟨a, ha⟩ := not_not.1 fun h ↦ hz (ht h)
      simp only [indicator_of_mem hz]
      exact ⟨a, tendsto_pi_nhds.1 ha⟩
    · simp only [indicator_of_notMem hz]
      exact ⟨0, fun _ ↦ tendsto_const_nhds⟩
  choose H hH using hlim
  refine ⟨fun n i ↦ tᶜ.indicator (G n i), fun i z ↦ H z i, φ, hGt, hφ, fun i z ↦ hH z i, ?_⟩
  exact .of_tendstoEmery_of_tendsto (fun k ↦ hGt (φ k)) (h.comp hφ.tendsto_atTop) ha hc
    (fun i ↦ stronglyMeasurable_of_tendsto atTop (fun k ↦ (hGt (φ k)).predictable i)
      (tendsto_pi_nhds.2 fun z ↦ hH z i)) fun i z ↦ hH z i

/-- **The stochastic integrals against `S` are closed in the semimartingale topology** (Mémin). Let
`S i`, for `i` in a finite type, be integrators (this is part of `hYn`), for a finite measure and a
complete filtration. If the vector integrals `∫ Hₖ dS` tend to an adapted càdlàg process `Y` in the
semimartingale topology, then `Y = ∫ H dS` for some integrable `H`. For semimartingales `S i` it is
the same theorem, since they are integrators (`IsSemimartingale.isIntegrator`). -/
theorem exists_isVectorIntegral_of_tendstoEmery {l : Filter κ} [l.NeBot] {Yn : κ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ k, ∃ H, IsVectorIntegral 𝓕 P S H (Yn k)) (h : TendstoEmery 𝓕 P Yn l Y)
    (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω)) : ∃ H, IsVectorIntegral 𝓕 P S H Y := by
  obtain ⟨k, hk⟩ := (tendstoEmery_const Y).exists_seq fun _ : ℕ ↦ h
  choose H hH using hYn
  obtain ⟨-, G, -, -, -, -, hG⟩ :=
    exists_isVectorIntegral_tendsto_of_tendstoEmery (fun n ↦ hH (k n)) hk ha hc
  exact ⟨G, hG⟩

/-- **The stochastic integrals against `S` are complete** for the semimartingale topology: a Cauchy
sequence of vector integrals has a vector integral as its limit. -/
theorem exists_isVectorIntegral_tendstoEmery_of_cauchy {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, ∃ H, IsVectorIntegral 𝓕 P S H (Yn n))
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      emerySup 𝓕 P T ε (Yn m - Yn n) ≤ ε) :
    ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧ TendstoEmery 𝓕 P Yn atTop Y := by
  choose H hH using hYn
  obtain ⟨Y, ha, hc, hY⟩ := exists_tendstoEmery_of_cauchy (fun n ↦ (hH n).adapted)
    (fun n ↦ (hH n).cadlag) fun T ε hε ↦ (h T ε hε).imp fun N hN m hm n hn ↦
      ⟨hN m hm n hn, le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 (by
        filter_upwards [(hH m).zero_ae_eq, (hH n).zero_ae_eq] with ω h1 h2 h3
        refine hε.not_ge (le_trans h3 ?_)
        simp [h1, h2])) zero_le⟩
  obtain ⟨G, hG⟩ := exists_isVectorIntegral_of_tendstoEmery (fun n ↦ ⟨H n, hH n⟩) hY ha hc
  exact ⟨G, Y, hG, hY⟩

/-- Integrals of bounded integrands are limits of elementary integrals. -/
private theorem exists_simpleProcess_tendstoEmery (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) {c : ℝ} (hc : ∀ i z, |H i z| ≤ c) :
    ∃ V : ℕ → ι → SimpleProcess ℝ 𝓕,
      TendstoEmery 𝓕 P (fun n ↦ ∑ i, simpleInt (V n i) (S i)) atTop (sumInt 𝓕 P S H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  obtain ⟨ν, hνf, hν⟩ := exists_isFiniteMeasure_isControlMeasure hS
  have h2 (n : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ n := ENNReal.pow_pos (by simp) n
  choose V hVc hV using fun (n : ℕ) i ↦ exists_simpleProcess_lintegral_sub_le ν (hH i) (hc i) (h2 n)
  have hlim : ∀ᵐ z ∂ν, ∀ i, Tendsto (fun n ↦ V n i z.1 z.2) atTop (𝓝 (H i z)) := by
    refine ae_all_iff.2 fun i ↦ ?_
    refine (ae_tendsto_zero_of_tsum_lintegral_ne_top
      (fun n ↦ (measurable_enorm_simpleProcess_sub (V n i) (hH i)).aemeasurable)
      (ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ hV n i))).mono fun z hz ↦ ?_
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · simpa only [tendsto_iff_edist_tendsto_0, eDist_eq_eNorm_sub] using hz
  obtain ⟨t, ht, htm, hνt⟩ := exists_measurable_superset_of_null (ae_iff.1 hlim)
  -- off a null set the simple integrands converge everywhere
  have hcut {K : ι → ℝ≥0 × Ω → ℝ} (hK : ∀ i, StronglyMeasurable (K i)) (hKc : ∀ i z, |K i z| ≤ c) :
      ∀ᵐ ω ∂P, ∀ t', ∀ i, stochInt 𝓕 P (S i) (tᶜ.indicator (K i)) t' ω
        = stochInt 𝓕 P (S i) (K i) t' ω := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (hS i).isIntegralOperator_stochInt.ae_eq_of_isControlMeasure (hν i)
        ((hK i).indicator htm.compl) (isLocallyBounded_of_bounded fun z ↦
          (norm_indicator_le_norm_self (K i) z).trans (hKc i z)) (hK i)
        (isLocallyBounded_of_bounded (hKc i)) ((measure_eq_zero_iff_ae_notMem.1 hνt).mono
          fun z hz ↦ indicator_of_mem (mem_compl hz) _)] with ω hω t' i using hω i t'
  have hVm (n : ℕ) (i : ι) : StronglyMeasurable (Function.uncurry ⇑(V n i)) :=
    (V n i).isStronglyPredictable
  refine ⟨V, (tendstoEmery_sumInt S (Hn := fun n i ↦ tᶜ.indicator (Function.uncurry ⇑(V n i)))
    (H := fun i ↦ tᶜ.indicator (H i)) (K := fun _ _ ↦ c) (fun n i ↦ (hVm n i).indicator htm.compl)
    (fun i ↦ (hH i).indicator htm.compl)
    (fun i ↦ isLocallyBounded_of_bounded (c := |c|) fun _ ↦ le_rfl)
    (fun n i z ↦ (norm_indicator_le_norm_self (Function.uncurry ⇑(V n i)) z).trans
      (hVc n i z.1 z.2)) fun i z ↦ ?_).congr (fun n ↦ ?_) ?_⟩
  · by_cases hz : z ∈ tᶜ
    · simp only [indicator_of_mem hz]
      exact not_not.1 (fun h ↦ hz (ht h)) i
    · simp only [indicator_of_notMem hz]
      exact tendsto_const_nhds
  · filter_upwards [hcut (hVm n) fun i z ↦ hVc n i z.1 z.2, ae_all_iff.2 fun i ↦
      (hS i).isIntegralOperator_stochInt.simple (V n i)] with ω h1 h2 t'
    simp only [sumInt, Finset.sum_apply, h1, h2]
  · filter_upwards [hcut hH hc] with ω h1 t'
    simp only [sumInt, Finset.sum_apply, h1]

/-- **The vector integrals are the closure of the elementary integrals**: a process is `∫ H dS` for
some integrable `H` exactly if it is adapted and càdlàg and the limit, in the semimartingale
topology, of sums `∑ i, ∫ Vₙ i dS i` with simple processes `Vₙ i`. -/
theorem exists_isVectorIntegral_iff_exists_simpleProcess (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    (∃ H, IsVectorIntegral 𝓕 P S H Y) ↔ StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∃ V : ℕ → ι → SimpleProcess ℝ 𝓕,
        TendstoEmery 𝓕 P (fun n ↦ ∑ i, simpleInt (V n i) (S i)) atTop Y := by
  refine ⟨fun ⟨H, hY⟩ ↦ ⟨hY.adapted, hY.cadlag, ?_⟩, fun ⟨ha, hc, V, hV⟩ ↦ ?_⟩
  · choose V hV using fun n ↦ exists_simpleProcess_tendstoEmery hS
      (predictable_truncate n hY.predictable) (abs_truncate_apply_le n H)
    obtain ⟨k, hk⟩ := hY.tendstoEmery.exists_seq hV
    exact ⟨fun n ↦ V n (k n), hk⟩
  · refine exists_isVectorIntegral_of_tendstoEmery (fun n ↦ ⟨_, isVectorIntegral_sumInt hS
      (H := fun i ↦ Function.uncurry ⇑(V n i)) (fun i ↦ (V n i).isStronglyPredictable)
      fun i ↦ isLocallyBounded_simpleProcess (V n i)⟩) (hV.congr (fun n ↦ ?_)
      (.of_forall fun _ _ ↦ rfl)) ha hc
    filter_upwards [ae_all_iff.2 fun i ↦ (hS i).isIntegralOperator_stochInt.simple (V n i)]
      with ω hω t
    simp only [sumInt, Finset.sum_apply, hω]

/-- **Closedness up to a stopping time**: a limit of vector integrals stopped at `τ` is the integral
of an integrand which is `0` outside of `(0, τ]`. -/
theorem exists_isVectorIntegral_cutIoc_of_tendstoEmery (hτ : IsStoppingTime 𝓕 τ) {l : Filter κ}
    [l.NeBot] {Yn : κ → ℝ≥0 → Ω → ℝ} (hYn : ∀ k, ∃ H, IsVectorIntegral 𝓕 P S H (Yn k))
    (h : TendstoEmery 𝓕 P (fun k ↦ stoppedProcess (Yn k) τ) l Y) (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) :
    ∃ H : ι → ℝ≥0 × Ω → ℝ, IsVectorIntegral 𝓕 P S (fun i ↦ cutIoc τ (H i)) Y := by
  obtain ⟨H, hH⟩ := exists_isVectorIntegral_of_tendstoEmery
    (fun k ↦ have ⟨_, hG⟩ := hYn k; ⟨_, hG.stoppedProcess hτ⟩) h ha hc
  have h1 := h.stoppedProcess τ
  simp only [stoppedProcess_stoppedProcess, inf_idem] at h1
  exact ⟨H, (hH.stoppedProcess hτ).congr_ae ha hc (h1.ae_eq h)⟩

end MathFinLib
