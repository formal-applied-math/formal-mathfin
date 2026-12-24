/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegral

/-!
# Rules for the vector stochastic integral

Rules for the vector integral `∫ H dS` of `VectorIntegral`, whose integrands are predictable and
need not be bounded.

* **Other measures and filtrations.** An integral for `P` and `𝓕` is an integral for each `Q ≪ P`,
  and for each smaller filtration for which the integrands are still predictable and the
  integrators still adapted. The converse for the filtration is false: [ChouMeyerStricker1980],
  pp. 134–135, report a counterexample of Jeulin. It is not proved here.
* **Locality.** `Y` is `∫ H dS` if and only if it is so up to each time of a localizing sequence,
  and `H` is integrable if and only if all its restrictions to `(0, σ n]` are.
* **Domination.** For one integrator `X`, a predictable `φ` with `|φ| ≤ |K|` is integrable if `K`
  is.
* **The components need not be integrable.** For `S = (X, -X)` the integral of `(K, K)` is `0` for
  every predictable `K`. With `X t = t` and `K t = 1 / t` neither component is integrable. So the
  vector integral is not a sum of integrals, and domination in each component does not suffice.

All measures are finite. The filtration is complete; when the filtration and the measure change, it
is enough that the smaller filtration is complete for the new measure.

## Main results

* `IsVectorIntegral.of_le_of_absolutelyContinuous`, `isVectorIntegral_iff_of_absolutelyContinuous`:
  smaller filtrations and other measures.
* `isVectorIntegral_iff_stoppedProcess`, `isVectorIntegrable_iff_cutIoc`: locality.
* `IsVectorIntegral.ae_eq_of_ae_eqOn`: integrands which agree along almost all paths have the same
  integral.
* `isVectorIntegral_single`, `isVectorIntegral_simple`: the integrals of unit vectors and of simple
  processes.
* `IsVectorIntegral.exists_smul`, `IsVectorIntegral.exists_between`,
  `IsVectorIntegral.exists_mul_after`: multiples of an integral are integrals, and so are its
  increments between two times on an event known at the first, and its increments after a time
  multiplied by a factor known then.
* `IsVectorIntegral.add_integrator`, `IsVectorIntegral.const_smul_integrator`,
  `isVectorIntegral_congr_integrator`: changes of the integrators.
* `IsVectorIntegral.isVectorIntegrable_of_abs_le`, `IsVectorIntegral.tendstoEmery_of_abs_le`:
  domination and dominated convergence for one integrator.
* `isVectorIntegral_self_neg`, `exists_isVectorIntegrable_not_component`: an integrable vector whose
  components are not integrable.

## References

* [C.-S. Chou, P.-A. Meyer and C. Stricker, *Sur les intégrales stochastiques de processus
  prévisibles non bornés*][ChouMeyerStricker1980], pp. 130–137
* [J. Jacod, *Intégrales stochastiques par rapport à une semi-martingale vectorielle et changements
  de filtration*][Jacod1980], pp. 165–169
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter IV

## Tags

stochastic integral, vector integral, change of measure, change of filtration, localization,
dominated convergence, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {H G : ι → ℝ≥0 × Ω → ℝ} {X Y Z : ℝ≥0 → Ω → ℝ}
  {φ ψ K : ℝ≥0 × Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-! ### Smaller filtrations and other measures -/

/-- **Smaller filtrations and absolutely continuous measures keep the integral.** Let `𝓖 ≤ 𝓕`
and `Q ≪ P`, let the `S i` be adapted to `𝓖` and the `H i` predictable for `𝓖`, and let `𝓖` be
complete for `Q`. The integral of `H` for `𝓕` and `P` is the integral for `𝓖` and `Q`. -/
theorem IsVectorIntegral.of_le_of_absolutelyContinuous [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [𝓖.IsComplete Q] (hY : IsVectorIntegral 𝓕 P S H Y)
    (hle : 𝓖 ≤ 𝓕) (hQ : Q ≪ P) (hSa : ∀ i, StronglyAdapted 𝓖 (S i))
    (hH : ∀ i, StronglyMeasurable[𝓖.predictable] (H i)) : IsVectorIntegral 𝓖 Q S H Y := by
  have : 𝓕.IsComplete P := ⟨fun s hs t ↦ hle t s
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓖) (hQ hs) t)⟩
  have hS := hY.integrator
  have hSQ (i : ι) : IsIntegrator 𝓖 Q (S i) :=
    ((hS i).of_le hle (hSa i)).of_absolutelyContinuous hQ
  have h : TendstoEmery 𝓖 Q (fun n ↦ sumInt 𝓖 Q S (truncate n H)) atTop Y := by
    refine ((hY.tendstoEmery.of_le hle).of_absolutelyContinuous hQ).congr (fun n ↦ ?_)
      (.of_forall fun _ _ ↦ rfl)
    filter_upwards [ae_all_iff.2 fun i ↦
      (hS i).isIntegralOperator_stochInt.ae_eq_of_le_of_absolutelyContinuous
        (hSQ i).isIntegralOperator_stochInt hle hQ (predictable_truncate n hH i)
        (isLocallyBounded_truncate n H i) (isLocallyBounded_truncate n H i)] with ω h t
    simp only [sumInt, Finset.sum_apply, h]
  refine ⟨hSQ, hH, fun t ↦ ?_, hY.cadlag, h⟩
  obtain ⟨φ, -, h1⟩ := h.tendstoUcp.exists_subseq_ae_tendsto
  have h2 (k : ℕ) := (isIntegrator_sumInt hSQ (predictable_truncate (φ k) hH)
    (isLocallyBounded_truncate (φ k) H)).adapted t
  have h3 : StronglyMeasurable[𝓖 t] fun ω ↦
      limUnder atTop fun k ↦ sumInt 𝓖 Q S (truncate (φ k) H) t ω :=
    @StronglyMeasurable.limUnder ℕ Ω ℝ (𝓖 t) _ _ _ _ _ _ _ h2
  have h4 : Y t =ᵐ[Q] fun ω ↦ limUnder atTop fun k ↦ sumInt 𝓖 Q S (truncate (φ k) H) t ω :=
    h1.mono fun ω h1 ↦ (h1 t).limUnder_eq.symm
  exact Measurable.stronglyMeasurable fun s hs ↦
    Filtration.IsComplete.measurableSet_of_ae_eq (h3.measurable hs) (h4.preimage s)

/-- **Equivalent measures give the same vector integrals.** Let `P` and `Q` be finite with `Q ≪ P`
and `P ≪ Q`, and the filtration complete for `P`. Then `Y` is `∫ H dS` for `Q` exactly if it is for
`P`. -/
theorem isVectorIntegral_iff_of_absolutelyContinuous [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [𝓕.IsComplete P] (hQ : Q ≪ P) (hP : P ≪ Q) :
    IsVectorIntegral 𝓕 Q S H Y ↔ IsVectorIntegral 𝓕 P S H Y := by
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hP
  exact ⟨fun h ↦ h.of_le_of_absolutelyContinuous le_rfl hP (fun i ↦ (h.integrator i).adapted)
      h.predictable,
    fun h ↦ h.of_le_of_absolutelyContinuous le_rfl hQ (fun i ↦ (h.integrator i).adapted)
      h.predictable⟩

section Complete

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-! ### Locality -/

omit [Fintype ι] mΩ in
private theorem truncate_cutIoc (n : ℕ) (τ : Ω → WithTop ℝ≥0) (H : ι → ℝ≥0 × Ω → ℝ) :
    truncate n (fun i ↦ cutIoc τ (H i)) = fun i ↦ cutIoc τ (truncate n H i) := by
  classical
  funext i z
  by_cases hz : 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2
  · have e (K : ℝ≥0 × Ω → ℝ) : cutIoc τ K z = K z := cutIoc_of_le hz.1 hz.2
    simp only [truncate, indicator_apply, mem_ofPred_eq, e]
  · have e (K : ℝ≥0 × Ω → ℝ) : cutIoc τ K z = 0 := indicator_of_notMem hz K
    simp only [truncate, indicator_apply, e, ite_self]

private theorem sumInt_truncate_cutIoc_ae_eq (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, sumInt 𝓕 P S (truncate n fun i ↦ cutIoc τ (H i)) t ω
      = stoppedProcess (sumInt 𝓕 P S (truncate n H)) τ t ω := by
  filter_upwards [ae_all_iff.2 fun i ↦ (hS i).isIntegralOperator_stochInt.stoppedProcess_ae_eq hτ
    (predictable_truncate n hH i) (isLocallyBounded_truncate n H i)] with ω h t
  rw [truncate_cutIoc]
  simp only [sumInt, Finset.sum_apply, h, stoppedProcess]

/-- **The vector integral is determined locally**: let the stopping times `τ k` tend to `∞`. An
adapted càdlàg process `Y` is `∫ H dS` exactly if, for every `k`, it is the integral of `H` cut to
`(0, τ k]` once it is stopped at `τ k`. -/
theorem isVectorIntegral_iff_stoppedProcess
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsPreLocalizingSequence 𝓕 τ P) :
    IsVectorIntegral 𝓕 P S H Y ↔
      ∀ k, IsVectorIntegral 𝓕 P S (fun i ↦ cutIoc (τ k) (H i)) (stoppedProcess Y (τ k)) :=
  ⟨fun hY k ↦ hY.stoppedProcess (hτ.isStoppingTime k), fun h ↦ ⟨(h 0).integrator, hH, ha, hc,
    (tendstoEmery_iff_stoppedProcess hτ).2 fun k ↦ (h k).tendstoEmery.congr
      (sumInt_truncate_cutIoc_ae_eq (h 0).integrator hH (hτ.isStoppingTime k))
      (.of_forall fun _ _ ↦ rfl)⟩⟩

/-- **Integrability is a local property**: `H` is integrable against `S` exactly if all
`H 1_(0, τ k]` are, for one sequence of stopping times `τ k` which tends to `∞`. -/
theorem isVectorIntegrable_iff_cutIoc
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsPreLocalizingSequence 𝓕 τ P) :
    IsVectorIntegrable 𝓕 P S H ↔
      ∀ k, IsVectorIntegrable 𝓕 P S fun i ↦ cutIoc (τ k) (H i) := by
  refine ⟨fun ⟨Y, hY⟩ k ↦ ⟨_, hY.stoppedProcess (hτ.isStoppingTime k)⟩, fun h ↦ ?_⟩
  have hS := (h 0).choose_spec.integrator
  refine (isVectorIntegrable_iff_cauchy hS hH).2 fun T ε hε ↦ ?_
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hτ.tendsto_measure_le T) _ hε2).exists
  have hτk := hτ.isStoppingTime k
  obtain ⟨N, hN⟩ := (isVectorIntegrable_iff_cauchy hS fun i ↦
    stronglyMeasurable_cutIoc hτk (hH i)).1 (h k) T _ hε2
  refine ⟨N, fun m hm n hn ↦ (emerySup_le_add_of_agree (ρ := τ k) ?_ T ε).trans ((add_le_add hk
    ((emerySup_anti T ENNReal.half_le_self _).trans (hN m hm n hn))).trans_eq
      (ENNReal.add_halves ε))⟩
  filter_upwards [sumInt_truncate_cutIoc_ae_eq hS hH hτk m,
    sumInt_truncate_cutIoc_ae_eq hS hH hτk n] with ω h1 h2 t ht
  simp only [Pi.sub_apply, h1, h2, stoppedProcess_eq_of_le ht]

private theorem IsVectorIntegral.ae_eq_zero (hY : IsVectorIntegral 𝓕 P S H Y)
    (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → ∀ i, H i (t, ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Y t ω = 0 := by
  have hS := hY.integrator
  obtain ⟨φ, -, h1⟩ := hY.tendstoEmery.tendstoUcp.exists_subseq_ae_tendsto
  have h2 (n : ℕ) (i : ι) := (hS i).isIntegralOperator_stochInt.ae_eq_of_ae_eqOn hτ
    (predictable_truncate n hY.predictable i) (isLocallyBounded_truncate n H i)
    stronglyMeasurable_zero (isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp)
    (h.mono fun ω h t h0 ht ↦ by simp [truncate, h t h0 ht])
  filter_upwards [h1, ae_all_iff.2 fun k ↦ ae_all_iff.2 (h2 (φ k)), ae_all_iff.2 fun i ↦
    (hS i).isIntegralOperator_stochInt.zero_integrand_ae_eq] with ω h1 h2 h3 t ht
  refine tendsto_nhds_unique (h1 t) (tendsto_const_nhds.congr fun k ↦ ?_)
  simp only [sumInt, Finset.sum_apply, h2 k _ t ht, h3, Finset.sum_const_zero]

/-- **Integrands which agree on `(0, τ]` have integrals which agree on `[0, τ]`**, almost surely,
for a stopping time `τ`. -/
theorem IsVectorIntegral.ae_eq_of_ae_eqOn (hY : IsVectorIntegral 𝓕 P S H Y)
    (hZ : IsVectorIntegral 𝓕 P S G Z) (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → ∀ i, H i (t, ω) = G i (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Y t ω = Z t ω := by
  filter_upwards [(hY.add_smul hZ (-1)).ae_eq_zero hτ
    (h.mono fun ω h t h0 ht i ↦ by simp [h t h0 ht])] with ω h t ht
  have h1 := h t ht
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  linarith

/-- **Indistinguishable integrands have the same integrals.** The values at the time `0` do not
matter. -/
theorem IsVectorIntegral.congr_integrand (hY : IsVectorIntegral 𝓕 P S H Y)
    (hG : ∀ i, StronglyMeasurable[𝓕.predictable] (G i))
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∀ i, H i (t, ω) = G i (t, ω)) :
    IsVectorIntegral 𝓕 P S G Y := by
  classical
  refine ⟨hY.integrator, hG, hY.adapted, hY.cadlag,
    hY.tendstoEmery.congr (fun n ↦ ?_) (.of_forall fun _ _ ↦ rfl)⟩
  filter_upwards [ae_all_iff.2 fun i ↦
    (hY.integrator i).isIntegralOperator_stochInt.ae_eq_of_indistinguishable
    (predictable_truncate n hY.predictable i) (isLocallyBounded_truncate n H i)
    (predictable_truncate n hG i) (isLocallyBounded_truncate n G i)
    (h.mono fun ω h t h0 ↦ by simp [truncate, indicator_apply, h t h0])] with ω h t
  simp only [sumInt, Finset.sum_apply, h]

/-! ### Multiples, unit vectors, and integration after a time -/

/-- Multiples of vector integrals are vector integrals. -/
theorem IsVectorIntegral.exists_smul (hY : IsVectorIntegral 𝓕 P S H Y) (c : ℝ) :
    ∃ G, IsVectorIntegral 𝓕 P S G (c • Y) :=
  ⟨_, (show Y + (c - 1) • Y = c • Y by module) ▸ hY.add_smul hY (c - 1)⟩

/-- **Holding one unit** of `S i`: the integral of the `i`-th unit vector is `S i t - S i 0`. -/
theorem isVectorIntegral_single [DecidableEq ι] (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (i : ι) :
    IsVectorIntegral 𝓕 P S (Pi.single i 1) fun t ω ↦ S i t ω - S i 0 ω := by
  have hI (j : ι) := isIntegralOperator_stochInt (hS j).exists_isIntegralOperator
  have hm (j : ι) : StronglyMeasurable[𝓕.predictable] ((Pi.single i 1 : ι → ℝ≥0 × Ω → ℝ) j) := by
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same]
      exact stronglyMeasurable_const
    · rw [Pi.single_eq_of_ne h]
      exact stronglyMeasurable_const
  have hb (j : ι) : IsLocallyBounded 𝓕 P ((Pi.single i 1 : ι → ℝ≥0 × Ω → ℝ) j) := by
    refine isLocallyBounded_of_bounded (c := 1) fun z ↦ ?_
    by_cases h : j = i
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h]
      simp
  -- the integral of `0` is `0`, and that of `1` is the increment
  have h0 : ∀ᵐ ω ∂P, ∀ j t, stochInt 𝓕 P (S j) 0 t ω = 0 := ae_all_iff.2 fun j ↦ by
    have hb0 : IsLocallyBounded 𝓕 P (0 : ℝ≥0 × Ω → ℝ) :=
      isLocallyBounded_of_bounded (c := 0) (by simp)
    filter_upwards [(hI j).add_smul (-1) 0 0 stronglyMeasurable_const hb0 stronglyMeasurable_const
      hb0] with ω h t
    have h1 := h t
    rw [smul_zero, add_zero] at h1
    linarith
  have h1 : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P (S i) 1 t ω = S i t ω - S i 0 ω := by
    have h1b : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
      isLocallyBounded_of_bounded (c := 1) (by simp)
    choose V hV hVi using fun n : ℕ ↦ exists_simpleProcess_Ioc_zero 𝓕 (n : ℝ≥0)
    filter_upwards [ae_all_iff.2 fun n ↦ (hI i).simple (V n), ae_all_iff.2 fun n : ℕ ↦
      (hI i).stoppedProcess_ae_eq (H := 1) (isStoppingTime_const 𝓕 (n : ℝ≥0))
        stronglyMeasurable_const h1b] with ω h2 h3 t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have e : cutIoc (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) (1 : ℝ≥0 × Ω → ℝ)
        = Function.uncurry ⇑(V n) := by
      funext z
      rw [Function.uncurry, hV, cutIoc]
      simp only [indicator, mem_Ioc, WithTop.coe_le_coe, mem_ofPred_eq, Pi.one_apply]
    rw [← stoppedProcess_eq_of_le (u := stochInt 𝓕 P (S i) 1)
      (τ := fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 hn), ← h3 n t, e, h2 n t, hVi,
      min_eq_right hn]
  refine (isVectorIntegral_sumInt hS hm hb).congr_ae
    (fun t ↦ ((hS i).adapted t).sub (((hS i).adapted 0).mono (𝓕.mono zero_le)))
    (fun ω ↦ ((hS i).cadlag ω).sub .const) ?_
  filter_upwards [h0, h1] with ω h0 h1 t
  rw [sumInt, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i, Pi.single_eq_same, h1]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, h0]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- **Simple integrands**: the vector integral of simple processes `V i` is the sum of their
elementary integrals. -/
theorem isVectorIntegral_simple (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (V : ι → SimpleProcess ℝ 𝓕) :
    IsVectorIntegral 𝓕 P S (fun i ↦ Function.uncurry ⇑(V i)) (∑ i, simpleInt (V i) (S i)) := by
  refine (isVectorIntegral_sumInt hS (fun i ↦ (V i).isStronglyPredictable)
    fun i ↦ isLocallyBounded_simpleProcess (V i)).congr_ae (fun t ↦ ?_) (fun ω ↦ ?_) ?_
  · rw [Finset.sum_apply]
    exact Finset.stronglyMeasurable_sum _ fun i _ ↦
      stronglyAdapted_simpleInt (V i) (hS i).adapted t
  · rw [show (fun t ↦ (∑ i, simpleInt (V i) (S i)) t ω)
      = ∑ i, fun t ↦ simpleInt (V i) (S i) t ω by ext t; simp only [Finset.sum_apply]]
    exact Finset.sum_induction _ IsCadlag (fun _ _ ↦ .add) .const
      fun i _ ↦ isCadlag_simpleInt (V i) ((hS i).cadlag ω)
  · filter_upwards [ae_all_iff.2 fun i ↦ (hS i).isIntegralOperator_stochInt.simple (V i)] with ω h t
    simp only [sumInt, Finset.sum_apply, h]

/-- **Integration between two dates**: if `Y = ∫ H dS` and the event `A` is known at the time `s`,
then the integral of `H` after `s` and up to `u`, on the event `A` only, is
`1_A (Y (min t u) - Y (min t s))`. -/
theorem IsVectorIntegral.exists_between (hY : IsVectorIntegral 𝓕 P S H Y) {s u : ℝ≥0}
    (hsu : s ≤ u) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∃ G Z, IsVectorIntegral 𝓕 P S G Z ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = A.indicator (fun ω ↦ Y (min t u) ω - Y (min t s) ω) ω := by
  let V : SimpleProcess ℝ 𝓕 := (ElementaryPredictableSet.IocProd s u hA).indicator (1 : ℝ)
  refine ⟨_, _, hY.mul_left V.isStronglyPredictable (isLocallyBounded_simpleProcess V), ?_⟩
  filter_upwards [hY.isIntegrator.isIntegralOperator_stochInt.simple V] with ω hω t
  rw [hω t, simpleInt, ElementaryPredictableSet.integral_indicator_apply]
  simp only [ElementaryPredictableSet.IocProd, ite_eq_left hsu, Finset.sum_singleton,
    ContinuousLinearMap.mul_apply', one_mul, MeasureTheory.stoppedProcess, ← WithTop.coe_min,
    coe_untopA, min_comm t]

/-- **Rescaling an integrand from a time `s` on**: if `Y = ∫ H dS` and the random variable `η` is
known at the time `s`, then the integral of `η H` after `s` is `η (Y - Y^s)`. -/
theorem IsVectorIntegral.exists_mul_after (hY : IsVectorIntegral 𝓕 P S H Y) {s : ℝ≥0}
    {η : Ω → ℝ} (hη : StronglyMeasurable[𝓕 s] η) :
    ∃ G Z, IsVectorIntegral 𝓕 P S G Z ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = η ω * (Y t ω - Y (min s t) ω) := by
  have h := hY.isIntegrator.isIntegralOperator_stochInt.afterTime_ae_eq hη.measurable
  exact ⟨_, _, hY.mul_left h.1 (isLocallyBounded_afterTime hη.measurable), h.2⟩

/-! ### Changes of the integrators -/

/-- **The integral is additive in the integrators**: if `H` is integrable against `S` and against
`S'`, it is integrable against `S + S'`. -/
theorem IsVectorIntegral.add_integrator {S' : ι → ℝ≥0 → Ω → ℝ} (hY : IsVectorIntegral 𝓕 P S H Y)
    (hZ : IsVectorIntegral 𝓕 P S' H Z) : IsVectorIntegral 𝓕 P (S + S') H (Y + Z) := by
  have hS := hY.integrator
  have hS' := hZ.integrator
  refine ⟨fun i ↦ (hS i).add (hS' i), hY.predictable, hY.adapted.add hZ.adapted,
    fun ω ↦ (hY.cadlag ω).add (hZ.cadlag ω),
    (hY.tendstoEmery.add hZ.tendstoEmery).congr (fun n ↦ ?_) (.of_forall fun _ _ ↦ rfl)⟩
  filter_upwards [ae_all_iff.2 fun i ↦ ((hS i).isIntegralOperator_stochInt.add
    (hS' i).isIntegralOperator_stochInt).ae_eq ((hS i).add (hS' i)).isIntegralOperator_stochInt
      (predictable_truncate n hY.predictable i) (isLocallyBounded_truncate n H i)] with ω h t
  simp only [Pi.add_apply] at h
  simp only [sumInt, Pi.add_apply, Finset.sum_apply, ← h, Finset.sum_add_distrib]

theorem IsVectorIntegral.const_smul_integrator (hY : IsVectorIntegral 𝓕 P S H Y)
    (a : ℝ) : IsVectorIntegral 𝓕 P (a • S) H (a • Y) := by
  have hS := hY.integrator
  refine ⟨fun i ↦ (hS i).const_smul a, hY.predictable, fun t ↦ (hY.adapted t).const_smul a,
    fun ω ↦ (hY.cadlag ω).const_smul a,
    (hY.tendstoEmery.const_smul a).congr (fun n ↦ ?_) (.of_forall fun _ _ ↦ rfl)⟩
  filter_upwards [ae_all_iff.2 fun i ↦ ((hS i).isIntegralOperator_stochInt.const_smul a).ae_eq
    ((hS i).const_smul a).isIntegralOperator_stochInt
      (predictable_truncate n hY.predictable i) (isLocallyBounded_truncate n H i)] with ω h t
  simp only [Pi.smul_apply] at h
  simp only [sumInt, Pi.smul_apply, Finset.sum_apply, ← h, Finset.smul_sum]

/-- **The integral sees only the increments of the integrators.** -/
theorem isVectorIntegral_congr_integrator {S' : ι → ℝ≥0 → Ω → ℝ}
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (hS' : ∀ i, IsIntegrator 𝓕 P (S' i))
    (h : ∀ i, ∀ᵐ ω ∂P, ∀ t, S i t ω - S i 0 ω = S' i t ω - S' i 0 ω) :
    IsVectorIntegral 𝓕 P S H Y ↔ IsVectorIntegral 𝓕 P S' H Y := by
  have key {S S' : ι → ℝ≥0 → Ω → ℝ} (hS : ∀ i, IsIntegrator 𝓕 P (S i))
      (hS' : ∀ i, IsIntegrator 𝓕 P (S' i))
      (h : ∀ i, ∀ᵐ ω ∂P, ∀ t, S i t ω - S i 0 ω = S' i t ω - S' i 0 ω)
      (hY : IsVectorIntegral 𝓕 P S H Y) : IsVectorIntegral 𝓕 P S' H Y := by
    refine ⟨hS', hY.predictable, hY.adapted, hY.cadlag, hY.tendstoEmery.congr (fun n ↦ ?_)
      (.of_forall fun _ _ ↦ rfl)⟩
    filter_upwards [ae_all_iff.2 fun i ↦
      (((hS i).isIntegralOperator_stochInt.iff_of_sub_zero).2 (h i)).ae_eq
        (hS' i).isIntegralOperator_stochInt (predictable_truncate n hY.predictable i)
        (isLocallyBounded_truncate n H i)] with ω h t
    simp only [sumInt, Finset.sum_apply, h]
  exact ⟨key hS hS' h, key hS' hS fun i ↦ (h i).mono fun _ h t ↦ (h t).symm⟩

/-! ### Domination, for one integrator -/

/-- **Domination, for one integrator**: if `K` is integrable, so is each predictable `φ` with
`|φ| ≤ |K|`. For vectors, domination in each component is not enough, see
`exists_isVectorIntegrable_not_component`. -/
theorem IsVectorIntegral.isVectorIntegrable_of_abs_le
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ K) Y)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (h : ∀ z, |φ z| ≤ |K z|) :
    IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ X) fun _ ↦ φ := by
  have h1 := hY.mul_left (hφ.div (hY.predictable ()))
    (isLocallyBounded_of_bounded (c := 1) fun z ↦ by
      rw [Pi.div_apply, abs_div]
      exact div_le_one_of_le₀ (h z) (abs_nonneg _))
  rw [show φ / K * K = φ from funext fun z ↦ div_mul_cancel_of_imp fun h0 ↦
    abs_nonpos_iff.1 ((h z).trans_eq (by rw [h0, abs_zero]))] at h1
  exact ⟨_, h1⟩

/-- **Dominated convergence, for one integrator**: let `K` be integrable against `X`, and let
predictable `φ n` with `|φ n| ≤ |K|` tend to `ψ` pointwise. Then `∫ φ n dX` tends to `∫ ψ dX` in the
semimartingale topology. -/
theorem IsVectorIntegral.tendstoEmery_of_abs_le
    (hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ K) Y)
    {φ : ℕ → ℝ≥0 × Ω → ℝ} (hle : ∀ n z, |φ n z| ≤ |K z|)
    (hlim : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (ψ z))) {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ φ n) (Yn n))
    (hZ : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ ψ) Z) :
    TendstoEmery 𝓕 P Yn atTop Z := by
  have hψ (z : ℝ≥0 × Ω) : |ψ z| ≤ |K z| := le_of_tendsto' (hlim z).abs fun n ↦ hle n z
  have hK := hY.predictable ()
  have hc {θ : ℝ≥0 × Ω → ℝ} (h : ∀ z, |θ z| ≤ |K z|) : θ / K * K = θ :=
    funext fun z ↦ div_mul_cancel_of_imp fun h0 ↦
      abs_nonpos_iff.1 ((h z).trans_eq (by rw [h0, abs_zero]))
  refine hY.tendstoEmery_mul_left (φ := fun n ↦ φ n / K) (ψ := ψ / K)
    (K := fun _ ↦ 1) (fun n ↦ ((hYn n).predictable ()).div hK) ((hZ.predictable ()).div hK)
    (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp) (fun n z ↦ ?_)
    (fun z ↦ (hlim z).div_const (K z)) (fun n ↦ ?_) ?_
  · rw [Pi.div_apply, abs_div]
    exact div_le_one_of_le₀ (hle n z) (abs_nonneg _)
  · simpa only [hc (hle n)] using hYn n
  · simpa only [hc hψ] using hZ

/-! ### The components need not be integrable -/

/-- Against `(X, -X)` each vector `(K, K)` with a predictable `K` is integrable, with the integral
`0`. -/
theorem isVectorIntegral_self_neg (hX : IsIntegrator 𝓕 P X)
    (hK : StronglyMeasurable[𝓕.predictable] K) :
    IsVectorIntegral 𝓕 P ![X, -X] (fun _ ↦ K) 0 := by
  refine ⟨Fin.forall_fin_two.2 ⟨hX, neg_one_smul ℝ X ▸ hX.const_smul (-1)⟩, fun _ ↦ hK,
    fun _ ↦ stronglyMeasurable_zero, fun _ ↦ .const,
    (tendstoEmery_const 0).congr (fun n ↦ ?_) (.of_forall fun _ _ ↦ rfl)⟩
  have h := hX.isIntegralOperator_stochInt.const_smul (-1)
  have h1 := (hX.const_smul (-1)).isIntegralOperator_stochInt
  rw [neg_one_smul] at h h1
  filter_upwards [h.ae_eq h1 (predictable_truncate n (fun _ : Fin 2 ↦ hK) 1)
    (isLocallyBounded_truncate n (fun _ : Fin 2 ↦ K) 1)] with ω h2 t
  have h3 := h2 t
  simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul] at h3
  simp only [sumInt, Fin.sum_univ_two, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← h3, Pi.zero_apply]
  exact (add_neg_cancel _).symm

omit [𝓕.IsComplete P] in
/-- The process `c t`. -/
private theorem isIntegrator_const_mul (c : ℝ) :
    IsIntegrator 𝓕 P fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ) :=
  isIntegrator_time.const_smul c

/-- `1 / t` is not integrable against `c t` for `c ≠ 0`: the integrals of `φ n = (n + 1) t` on
`(0, 1 / (n + 1)]` against an integral `Y` would tend to `0`, and they are `c` at the time `1`. -/
private theorem not_isVectorIntegrable_inv [NeZero P] {c : ℝ} (hc : c ≠ 0) :
    ¬IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ))
      fun _ z ↦ (z.1 : ℝ)⁻¹ := by
  rintro ⟨Y, hY⟩
  have hX : IsIntegrator 𝓕 P fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ) := isIntegrator_const_mul c
  choose V hV hVi using fun n : ℕ ↦ exists_simpleProcess_Ioc_zero 𝓕 ((n : ℝ≥0) + 1)⁻¹
  set W : ℕ → SimpleProcess ℝ 𝓕 := fun n ↦ ((n : ℝ) + 1) • V n
  have hW (n : ℕ) (z : ℝ≥0 × Ω) :
      Function.uncurry ⇑(W n) z = if z.1 ∈ Ioc 0 ((n : ℝ≥0) + 1)⁻¹ then (n : ℝ) + 1 else 0 := by
    simp [W, Function.uncurry, SimpleProcess.coe_smul, hV, indicator_apply]
  set φ : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ Function.uncurry ⇑(W n) * fun z ↦ (z.1 : ℝ)
  have hφ (n : ℕ) : StronglyMeasurable[𝓕.predictable] (φ n) :=
    StronglyMeasurable.mul (W n).isStronglyPredictable <|
      StronglyAdapted.isStronglyPredictable_of_leftContinuous (𝓕 := 𝓕)
        (X := fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) (fun _ ↦ stronglyMeasurable_const)
        fun _ _ ↦ NNReal.continuous_coe.continuousWithinAt
  have hφ1 (n : ℕ) (z : ℝ≥0 × Ω) : |φ n z| ≤ 1 := by
    simp only [φ, Pi.mul_apply, hW]
    split_ifs with h
    · have h1 := (NNReal.le_inv_iff_mul_le (by positivity)).1 h.2
      have h2 : (z.1 : ℝ) * ((n : ℝ) + 1) ≤ 1 := by exact_mod_cast h1
      rw [abs_of_nonneg (by positivity)]
      linarith
    · simp
  have hφK (n : ℕ) : φ n * (fun z ↦ (z.1 : ℝ)⁻¹) = Function.uncurry ⇑(W n) := by
    funext z
    simp only [φ, Pi.mul_apply, hW]
    split_ifs with h
    · rw [mul_assoc, mul_inv_cancel₀ (NNReal.coe_ne_zero.2 h.1.ne'), mul_one]
    · simp
  have hφ0 (z : ℝ≥0 × Ω) : Tendsto (fun n ↦ φ n z) atTop (𝓝 ((0 : ℝ≥0 × Ω → ℝ) z)) := by
    refine tendsto_const_nhds.congr' ?_
    rcases eq_or_ne z.1 0 with h0 | h0
    · exact .of_forall fun n ↦ by simp [φ, h0]
    · have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      filter_upwards [h1.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h0))] with n hn
      simp [φ, hW, hn.not_ge, -NNReal.inv_le]
  have h1 : IsLocallyBounded 𝓕 P fun _ : ℝ≥0 × Ω ↦ (1 : ℝ) :=
    isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp
  obtain ⟨ns, -, h2⟩ := (tendstoEmery_stochInt Y hφ stronglyMeasurable_zero h1 hφ1
    hφ0).tendstoUcp.exists_subseq_ae_tendsto
  have h3 (n : ℕ) := hY.stochInt_ae_eq (hφ n) (isLocallyBounded_of_bounded (hφ1 n))
    fun _ ↦ by rw [hφK]; exact isLocallyBounded_simpleProcess _
  refine NeZero.ne P (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 ?_))
  filter_upwards [h2, ae_all_iff.2 h3, ae_all_iff.2 fun n ↦ hX.isIntegralOperator_stochInt.simple
    (W n), hY.isIntegrator.isIntegralOperator_stochInt.zero_integrand_ae_eq]
    with ω h2 h3 h4 h5
  refine hc (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ ?_) (h5 1 ▸ h2 1))
  have h6 : ((ns k : ℝ≥0) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  simp only [h3, sumInt, Finset.univ_unique, Finset.sum_singleton, hφK, h4]
  simp only [W, simpleInt, SimpleProcess.integral_smul_left]
  have h7 := hVi (ns k) (fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ)) 1 ω
  rw [simpleInt] at h7
  rw [Pi.smul_apply, Pi.smul_apply, h7, min_eq_left h6, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The components need not be integrable**: the converse of `isVectorIntegral_sum` fails. For
each finite measure `P ≠ 0` and each complete filtration there are two integrators, one the negative
of the other, and an integrable vector of two integrands, none of which is integrable against its
integrator. (Take `S = (t, -t)` and `H = (1 / t, 1 / t)`.) -/
theorem exists_isVectorIntegrable_not_component (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] [NeZero P] :
    ∃ (S : Fin 2 → ℝ≥0 → Ω → ℝ) (H : Fin 2 → ℝ≥0 × Ω → ℝ), (∀ i, IsIntegrator 𝓕 P (S i)) ∧
      S 1 = -S 0 ∧ IsVectorIntegrable 𝓕 P S H ∧
        ∀ i, ¬IsVectorIntegrable 𝓕 P (fun _ : Unit ↦ S i) fun _ ↦ H i := by
  have hc (c : ℝ) : IsIntegrator 𝓕 P fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ) := isIntegrator_const_mul c
  set X : ℝ≥0 → Ω → ℝ := fun t _ ↦ 1 * (t : ℝ)
  have e : -X = fun (t : ℝ≥0) (_ : Ω) ↦ -1 * (t : ℝ) := by
    funext t ω
    simp [X]
  have ht : StronglyMeasurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (𝓕 := 𝓕)
      (X := fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ NNReal.continuous_coe.continuousWithinAt
  refine ⟨![X, -X], fun _ z ↦ (z.1 : ℝ)⁻¹, ?_, rfl,
    ⟨0, isVectorIntegral_self_neg (hc 1) ht.inv₀⟩, ?_⟩
  · rw [Fin.forall_fin_two, e]
    exact ⟨hc 1, hc (-1)⟩
  · rw [Fin.forall_fin_two, e]
    exact ⟨not_isVectorIntegrable_inv one_ne_zero,
      not_isVectorIntegrable_inv (neg_ne_zero.2 one_ne_zero)⟩

end Complete

end MathFinLib
