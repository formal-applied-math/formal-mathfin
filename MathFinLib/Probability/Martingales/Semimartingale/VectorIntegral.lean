/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.EmeryTopology
public import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules

/-!
# The vector stochastic integral of general predictable integrands

Let `S i`, for `i` in a finite type, be integrators and `H i` predictable processes, neither bounded
nor locally bounded. `H` is cut off where one component exceeds `n` in absolute value. If the
integrals `∑ i, ∫ Hⁿ i dS i` of the truncations converge in the semimartingale topology, their limit
is the **vector integral** `∫ H dS` (`IsVectorIntegral`). The components need not be integrable one
by one: `exists_isVectorIntegrable_not_component` in `VectorIntegralRules` is an example with two
integrators.

The integral does not depend on the choice of the truncations
(`isVectorIntegral_iff_of_tendsto_one`, `isVectorIntegral_iff_indicator`). An integrator `Y` from
`0` is `∫ H dS` exactly if `∫ φ dY = ∑ i, ∫ φ H i dS i` for the bounded predictable `φ` which make
`φ H` bounded, and one such `φ` without zeros is enough. The rules below rest on these two facts.
They are proved for a finite measure and a complete filtration.

**Other definitions.** For one integrator this is the definition of Chou, Meyer and Stricker
([ChouMeyerStricker1980], p. 130). Their theorem 1 (pp. 131–132) shows that it is equivalent to the
one by decompositions: `S = M + A` with a local martingale `M` and `A` of finite variation, such
that `∫ H dM` and `∫ H dA` exist in the usual sense. Jacod defines the integral of a vector by such
decompositions ([Jacod1980], p. 165, formulas (13) and (14)). This equivalence is not proved here.
For one continuous semimartingale and its continuous parts, `VectorIntegralCriteria` proves it.

## Main definitions

* `truncate`: a vector of integrands, set to `0` where one component exceeds `n`.
* `sumInt`: the integral of a vector of locally bounded integrands.
* `IsVectorIntegral`, `IsVectorIntegrable`: the integral of a vector of predictable integrands.
* `normalizer`: the integrand `1 / (1 + ∑ i, |H i|)`, which makes `H` bounded.

## Main results

* `isVectorIntegral_iff_of_tendsto_one`, `isVectorIntegral_iff_indicator`: the truncations may be
  replaced, by other levels, another norm, or any predictable sets.
* `isVectorIntegral_iff_forall`, `isVectorIntegral_iff_of_ne_zero`: the characterisations by test
  integrands.
* `IsVectorIntegral.ae_eq`: uniqueness.
* `isVectorIntegrable_iff_cauchy`, `isVectorIntegrable_iff_tail`: criteria for integrability.
* `isVectorIntegral_sumInt`, `isVectorIntegral_stochInt`: agreement with the integral of locally
  bounded integrands.
* `isVectorIntegral_iff_sum_mul`, `IsVectorIntegral.assoc`: associativity, as an equivalence.
* `IsVectorIntegral.add_smul`: linearity.
* `isVectorIntegral_sum`: integrability of the components is sufficient.
* `IsVectorIntegral.tendstoEmery_mul_left`: dominated convergence.
* `IsVectorIntegral.stoppedProcess`, `isVectorIntegral_stoppedProcess_iff`: stopping.
* `IsVectorIntegral.jump_ae_eq`, `IsVectorIntegral.ae_continuous`: the jumps `ΔY = ∑ i, H i ΔS i`.

## References

* [C.-S. Chou, P.-A. Meyer and C. Stricker, *Sur les intégrales stochastiques de processus
  prévisibles non bornés*][ChouMeyerStricker1980], pp. 129–133
* [J. Jacod, *Intégrales stochastiques par rapport à une semi-martingale vectorielle et changements
  de filtration*][Jacod1980], pp. 161–167
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter IV

## Tags

stochastic integral, vector integral, semimartingale topology, predictable process, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {H G : ι → ℝ≥0 × Ω → ℝ} {X Y Z : ℝ≥0 → Ω → ℝ}
  {φ ψ K : ℝ≥0 × Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-! ### Definitions -/

/-- The vector `H` of integrands where all components are at most `n` in absolute value, and `0`
elsewhere. -/
noncomputable def truncate (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) : ι → ℝ≥0 × Ω → ℝ :=
  fun i ↦ {z | ∀ j, |H j z| ≤ n}.indicator (H i)

/-- The integral `∑ i, ∫ H i dS i` of a vector of locally bounded predictable integrands. -/
noncomputable def sumInt (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (H : ι → ℝ≥0 × Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  ∑ i, stochInt 𝓕 P (S i) (H i)

/-- `Y` is the **vector integral** `∫ H dS` of the predictable processes `H i` against the
integrators `S i`: adapted, càdlàg, and the limit of the integrals of the truncations of `H` in the
semimartingale topology.

That the `S i` are integrators is part of the definition. `stochInt` is `0` against a process
without an integral operator, so otherwise every predictable `H` would have the integral `0` against
such a process. Now nothing is integrable if one `S i` is not an integrator, not even `H = 0`.

The limit forces `Y 0 = 0` almost surely (`IsVectorIntegral.zero_ae_eq`): `∫ H dS` is the gain from
the time `0` on, without the term `H₀ S₀` of the convention in which the integral starts at
`H₀ S₀`. -/
structure IsVectorIntegral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop where
  integrator : ∀ i, IsIntegrator 𝓕 P (S i)
  predictable : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)
  adapted : StronglyAdapted 𝓕 Y
  cadlag : ∀ ω, IsCadlag (Y · ω)
  tendstoEmery : TendstoEmery 𝓕 P (fun n : ℕ ↦ sumInt 𝓕 P S (truncate n H)) atTop Y

/-- The vector `H` of predictable processes is **integrable** against the integrators `S i`. -/
def IsVectorIntegrable (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (H : ι → ℝ≥0 × Ω → ℝ) : Prop :=
  ∃ Y, IsVectorIntegral 𝓕 P S H Y

/-! ### Levels -/

/-- The indicator of the set where all processes `H j` are at most `n` in absolute value. -/
private noncomputable def level (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  {z | ∀ j, |H j z| ≤ n}.indicator 1

omit [Fintype ι] in
private theorem truncate_eq (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) :
    truncate n H = fun i ↦ level n H * H i := by
  funext i z
  by_cases hz : z ∈ {z | ∀ j, |H j z| ≤ n}
  · simp only [truncate, level, Pi.mul_apply, indicator_of_mem hz, Pi.one_apply, one_mul]
  · simp only [truncate, level, Pi.mul_apply, indicator_of_notMem hz, zero_mul]

omit [Fintype ι] in
private theorem stronglyMeasurable_level [Finite ι] (n : ℕ)
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) :
    StronglyMeasurable[𝓕.predictable] (level n H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine stronglyMeasurable_one.indicator ?_
  simp only [ofPred_forall]
  exact .iInter fun j ↦ measurableSet_le (hH j).norm.measurable measurable_const

omit [Fintype ι] in
private theorem abs_level_le (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) : |level n H z| ≤ 1 := by
  by_cases hz : z ∈ {z | ∀ j, |H j z| ≤ n} <;> simp [level, hz]

omit [Fintype ι] in
private theorem abs_level_mul_le (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) (i : ι) (z : ℝ≥0 × Ω) :
    |(level n H * H i) z| ≤ n := by
  by_cases hz : z ∈ {z | ∀ j, |H j z| ≤ n}
  · simpa only [level, Pi.mul_apply, indicator_of_mem hz, Pi.one_apply, one_mul] using hz i
  · simp [level, indicator_of_notMem hz]

omit [Fintype ι] in
private theorem tendsto_level [Finite ι] (H : ι → ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) :
    Tendsto (fun n ↦ level n H z) atTop (𝓝 1) := by
  have := Fintype.ofFinite ι
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ j, |H j z|)] with n hn
  exact (indicator_of_mem (s := {z | ∀ j, |H j z| ≤ n}) (f := (1 : ℝ≥0 × Ω → ℝ)) (fun j ↦
    (Finset.single_le_sum (f := fun j ↦ |H j z|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans hn)).symm

omit [Fintype ι] in
/-- The truncations of predictable processes are predictable. -/
theorem predictable_truncate [Finite ι] (n : ℕ) (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i))
    (i : ι) : StronglyMeasurable[𝓕.predictable] (truncate n H i) := by
  rw [truncate_eq]
  exact (stronglyMeasurable_level n hH).mul (hH i)

omit [Fintype ι] mΩ in
theorem abs_truncate_apply_le (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) (i : ι) (z : ℝ≥0 × Ω) :
    |truncate n H i z| ≤ n := by
  rw [truncate_eq]
  exact abs_level_mul_le n H i z

omit [Fintype ι] in
theorem isLocallyBounded_truncate (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) (i : ι) :
    IsLocallyBounded 𝓕 P (truncate n H i) :=
  isLocallyBounded_of_bounded (abs_truncate_apply_le n H i)

private theorem isLocallyBounded_one : IsLocallyBounded 𝓕 P (1 : ℝ≥0 × Ω → ℝ) :=
  isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp

/-! ### Finite sums of integrators -/

/-- The integral operator of a finite sum of integrators. -/
theorem isIntegralOperator_sum {κ : Type*} (s : Finset κ) {X : κ → ℝ≥0 → Ω → ℝ}
    {I : κ → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (h : ∀ k ∈ s, IsIntegralOperator 𝓕 P (X k) (I k)) :
    IsIntegralOperator 𝓕 P (∑ k ∈ s, X k) fun H ↦ ∑ k ∈ s, I k H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ _ _ _ ↦ stronglyMeasurable_zero, fun _ _ _ _ ↦ .const, fun V ↦ ?_,
      fun a _ _ _ _ _ _ ↦ .of_forall fun _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ ↦ tendstoUcp_const 0⟩
    exact .of_forall fun ω t ↦ by simp [simpleInt, simpleIntegral_apply]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem isIntegrator_sum {κ : Type*} (s : Finset κ) {X : κ → ℝ≥0 → Ω → ℝ}
    (h : ∀ k ∈ s, IsIntegrator 𝓕 P (X k)) : IsIntegrator 𝓕 P (∑ k ∈ s, X k) :=
  Finset.sum_induction _ _ (fun _ _ ↦ .add) (isIntegrator_const stronglyMeasurable_zero) h

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The function `stochInt` is an integral operator of every integrator. -/
theorem IsIntegrator.isIntegralOperator_stochInt (hX : IsIntegrator 𝓕 P X) :
    IsIntegralOperator 𝓕 P X (stochInt 𝓕 P X) :=
  MathFinLib.isIntegralOperator_stochInt hX.exists_isIntegralOperator

/-- Integrals against indistinguishable integrators are indistinguishable. -/
theorem stochInt_congr_integrator (hX : IsIntegrator 𝓕 P X) (hY : IsIntegrator 𝓕 P Y)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) (hφ : StronglyMeasurable[𝓕.predictable] φ)
    (hb : IsLocallyBounded 𝓕 P φ) :
    ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P X φ t ω = stochInt 𝓕 P Y φ t ω :=
  ((hX.isIntegralOperator_stochInt.iff_of_sub_zero (Y := Y)).2
    (h.mono fun ω h t ↦ by rw [h, h])).ae_eq hY.isIntegralOperator_stochInt hφ hb

section sumInt

variable (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i))
  (hb : ∀ i, IsLocallyBounded 𝓕 P (H i))

include hS hH hb

theorem isIntegrator_sumInt : IsIntegrator 𝓕 P (sumInt 𝓕 P S H) :=
  isIntegrator_sum _ fun i _ ↦ (hS i).isIntegralOperator_stochInt.isIntegrator (hS i) (hH i) (hb i)

theorem sumInt_zero_ae_eq : ∀ᵐ ω ∂P, sumInt 𝓕 P S H 0 ω = 0 := by
  filter_upwards [ae_all_iff.2 fun i ↦
    (hS i).isIntegralOperator_stochInt.zero_ae_eq (hH i) (hb i)] with ω h
  simp only [sumInt, Finset.sum_apply, h, Finset.sum_const_zero]

/-- **Associativity for locally bounded vectors.** -/
theorem stochInt_sumInt_ae_eq (hφ : StronglyMeasurable[𝓕.predictable] φ)
    (hφb : IsLocallyBounded 𝓕 P φ) : ∀ᵐ ω ∂P, ∀ t,
      stochInt 𝓕 P (sumInt 𝓕 P S H) φ t ω = sumInt 𝓕 P S (fun i ↦ φ * H i) t ω :=
  (isIntegrator_sumInt hS hH hb).isIntegralOperator_stochInt.ae_eq
    (isIntegralOperator_sum _ fun i _ ↦
      (hS i).isIntegralOperator_stochInt.assoc (hH i) (hb i)) hφ hφb

end sumInt

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- **Dominated convergence for vectors of locally bounded integrands.** -/
theorem tendstoEmery_sumInt (S : ι → ℝ≥0 → Ω → ℝ) {Hn : ℕ → ι → ℝ≥0 × Ω → ℝ}
    {K : ι → ℝ≥0 × Ω → ℝ} (hHn : ∀ n i, StronglyMeasurable[𝓕.predictable] (Hn n i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) (hK : ∀ i, IsLocallyBounded 𝓕 P (K i))
    (hle : ∀ n i z, |Hn n i z| ≤ K i z)
    (hlim : ∀ i z, Tendsto (fun n ↦ Hn n i z) atTop (𝓝 (H i z))) :
    TendstoEmery 𝓕 P (fun n ↦ sumInt 𝓕 P S (Hn n)) atTop (sumInt 𝓕 P S H) :=
  tendstoEmery_finsetSum _ fun i _ ↦ tendstoEmery_stochInt (S i) (fun n ↦ hHn n i) (hH i) (hK i)
    (fun n ↦ hle n i) (hlim i)

/-! ### The characterisations -/

/-- What a convergent sequence of integrals `∫ φ n H dS` with `φ n → 1` says about its limit. -/
private theorem forall_of_tendstoEmery (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) {φ : ℕ → ℝ≥0 × Ω → ℝ}
    (hφ : ∀ n, StronglyMeasurable[𝓕.predictable] (φ n)) (hK : IsLocallyBounded 𝓕 P K)
    (hφK : ∀ n z, |φ n z| ≤ K z) (hφ1 : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 1))
    (hφH : ∀ n i, IsLocallyBounded 𝓕 P (φ n * H i)) (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω))
    (h : TendstoEmery 𝓕 P (fun n ↦ sumInt 𝓕 P S fun i ↦ φ n * H i) atTop Y) :
    IsIntegrator 𝓕 P Y ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧ ∀ ψ : ℝ≥0 × Ω → ℝ,
      StronglyMeasurable[𝓕.predictable] ψ → IsLocallyBounded 𝓕 P ψ →
        (∀ i, IsLocallyBounded 𝓕 P (ψ * H i)) →
          ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y ψ t ω = sumInt 𝓕 P S (fun i ↦ ψ * H i) t ω := by
  have hm (n : ℕ) (i : ι) := (hφ n).mul (hH i)
  have hn (n : ℕ) := isIntegrator_sumInt hS (hm n) (hφH n)
  have hY : IsIntegrator 𝓕 P Y := .of_tendstoEmery hn h ha hc
  refine ⟨hY, ?_, fun ψ hψ hψb hψH ↦ ?_⟩
  · obtain ⟨ns, -, h1⟩ := h.tendstoUcp.exists_subseq_ae_tendsto
    filter_upwards [h1, ae_all_iff.2 fun n ↦ sumInt_zero_ae_eq hS (hm n) (hφH n)] with ω h1 h2
    refine tendsto_nhds_unique (h1 0) ?_
    simp only [h2, tendsto_const_nhds]
  · refine ((h.stochInt_integrator hn hY hψ hψb).congr (Zn := fun n ↦
      sumInt 𝓕 P S fun i ↦ ψ * (φ n * H i)) (fun n ↦ stochInt_sumInt_ae_eq hS (hm n) (hφH n) hψ hψb)
      (.of_forall fun _ _ ↦ rfl)).ae_eq (tendstoEmery_sumInt S (K := fun i z ↦ K z * |(ψ * H i) z|)
        (fun n i ↦ hψ.mul (hm n i)) (fun i ↦ hψ.mul (hH i)) (fun i ↦ ?_) (fun n i z ↦ ?_)
        fun i z ↦ ?_)
    · exact (hK.mul (hψH i)).of_abs_le fun z ↦ (by rw [abs_mul, abs_abs, Pi.mul_apply K, abs_mul])
    · rw [mul_left_comm, Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right (hφK n z) (abs_nonneg _)
    · simpa only [Pi.mul_apply, one_mul] using ((hφ1 z).mul_const (H i z)).const_mul (ψ z)

/-- An integrator `Y` from `0` with `∫ ψ dY = ∫ ψ H dS` for all `ψ` is the limit of `∫ φ n H dS`. -/
private theorem tendstoEmery_of_forall (hY : IsIntegrator 𝓕 P Y) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (h : ∀ ψ : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] ψ → IsLocallyBounded 𝓕 P ψ →
      (∀ i, IsLocallyBounded 𝓕 P (ψ * H i)) →
        ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y ψ t ω = sumInt 𝓕 P S (fun i ↦ ψ * H i) t ω)
    {φ : ℕ → ℝ≥0 × Ω → ℝ}
    (hφ : ∀ n, StronglyMeasurable[𝓕.predictable] (φ n)) (hK : IsLocallyBounded 𝓕 P K)
    (hφK : ∀ n z, |φ n z| ≤ K z) (hφ1 : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 1))
    (hφH : ∀ n i, IsLocallyBounded 𝓕 P (φ n * H i)) :
    TendstoEmery 𝓕 P (fun n ↦ sumInt 𝓕 P S fun i ↦ φ n * H i) atTop Y := by
  refine (tendstoEmery_stochInt Y hφ (stronglyMeasurable_one (β := ℝ)) hK hφK hφ1).congr
    (fun n ↦ h _ (hφ n) (hK.of_abs_le fun z ↦ (hφK n z).trans (le_abs_self _)) (hφH n)) ?_
  filter_upwards [hY.isIntegralOperator_stochInt.one_ae_eq, h0] with ω h1 h2 t
  rw [h1, h2, sub_zero]

/-- One test integrand without zeros decides about all. -/
private theorem forall_of_ne_zero (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) (hY : IsIntegrator 𝓕 P Y)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφ0 : ∀ z, φ z ≠ 0)
    (hφb : IsLocallyBounded 𝓕 P φ) (hφH : ∀ i, IsLocallyBounded 𝓕 P (φ * H i))
    (h : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y φ t ω = sumInt 𝓕 P S (fun i ↦ φ * H i) t ω)
    (hψ : StronglyMeasurable[𝓕.predictable] ψ) (hψb : IsLocallyBounded 𝓕 P ψ)
    (hψH : ∀ i, IsLocallyBounded 𝓕 P (ψ * H i)) :
    ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y ψ t ω = sumInt 𝓕 P S (fun i ↦ ψ * H i) t ω := by
  -- cut off where `1 / φ` is large
  set F : Unit → ℝ≥0 × Ω → ℝ := fun _ ↦ φ⁻¹
  have hF : ∀ u, StronglyMeasurable[𝓕.predictable] (F u) := fun _ ↦ hφ.inv₀
  have hL (n : ℕ) := stronglyMeasurable_level n hF
  have hG (n : ℕ) : StronglyMeasurable[𝓕.predictable] (level n F * φ⁻¹ * ψ) :=
    ((hL n).mul (hF ())).mul hψ
  have hGb (n : ℕ) : IsLocallyBounded 𝓕 P (level n F * φ⁻¹ * ψ) :=
    (isLocallyBounded_of_bounded (abs_level_mul_le n F ())).mul hψb
  have e (n : ℕ) : level n F * φ⁻¹ * ψ * φ = level n F * ψ := by
    funext z
    simp only [Pi.mul_apply, Pi.inv_apply]
    field_simp [hφ0 z]
  have hYo := hY.isIntegralOperator_stochInt
  have hYφ := hYo.isIntegrator hY hφ hφb
  have h1 (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y (level n F * ψ) t ω
      = sumInt 𝓕 P S (fun i ↦ level n F * ψ * H i) t ω := by
    filter_upwards [(hYo.assoc hφ hφb).ae_eq hYφ.isIntegralOperator_stochInt (hG n) (hGb n),
      stochInt_congr_integrator hYφ (isIntegrator_sumInt hS (fun i ↦ hφ.mul (hH i)) hφH) h
        (hG n) (hGb n),
      stochInt_sumInt_ae_eq hS (fun i ↦ hφ.mul (hH i)) hφH (hG n) (hGb n)] with ω h1 h2 h3 t
    simp only [← mul_assoc, e] at h1 h3
    rw [h1, h2, h3]
  have hlim (z : ℝ≥0 × Ω) := tendsto_level F z
  refine ((tendstoEmery_stochInt Y (K := fun z ↦ |ψ z|) (fun n ↦ (hL n).mul hψ) hψ
    (hψb.of_abs_le fun z ↦ (abs_abs _).le) (fun n z ↦ ?_) fun z ↦ ?_).congr h1
      (.of_forall fun _ _ ↦ rfl)).ae_eq (tendstoEmery_sumInt S (K := fun i z ↦ |(ψ * H i) z|)
        (fun n i ↦ ((hL n).mul hψ).mul (hH i)) (fun i ↦ hψ.mul (hH i))
        (fun i ↦ (hψH i).of_abs_le fun z ↦ (abs_abs _).le) (fun n i z ↦ ?_) fun i z ↦ ?_)
  · rw [Pi.mul_apply, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_level_le n F z)
  · simpa only [one_mul, Pi.mul_apply] using (hlim z).mul_const (ψ z)
  · rw [mul_assoc, Pi.mul_apply, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_level_le n F z)
  · simpa only [mul_assoc, Pi.mul_apply, one_mul] using (hlim z).mul_const (ψ z * H i z)

omit [Fintype ι] [IsFiniteMeasure P] [𝓕.IsComplete P] in
private theorem isLocallyBounded_level_mul (n : ℕ) (H : ι → ℝ≥0 × Ω → ℝ) (i : ι) :
    IsLocallyBounded 𝓕 P (level n H * H i) :=
  isLocallyBounded_of_bounded (abs_level_mul_le n H i)

private theorem IsVectorIntegral.forall' (hY : IsVectorIntegral 𝓕 P S H Y) :
    IsIntegrator 𝓕 P Y ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧ ∀ ψ : ℝ≥0 × Ω → ℝ,
      StronglyMeasurable[𝓕.predictable] ψ → IsLocallyBounded 𝓕 P ψ →
        (∀ i, IsLocallyBounded 𝓕 P (ψ * H i)) →
          ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y ψ t ω = sumInt 𝓕 P S (fun i ↦ ψ * H i) t ω := by
  have h := hY.tendstoEmery
  simp only [truncate_eq] at h
  exact forall_of_tendstoEmery hY.integrator hY.predictable
    (fun n ↦ stronglyMeasurable_level n hY.predictable) isLocallyBounded_one (abs_level_le · H)
    (tendsto_level H) (isLocallyBounded_level_mul · H) hY.adapted hY.cadlag h

/-- The vector integral is an integrator. -/
theorem IsVectorIntegral.isIntegrator (hY : IsVectorIntegral 𝓕 P S H Y) : IsIntegrator 𝓕 P Y :=
  hY.forall'.1

/-- The vector integral is `0` at the time `0`. -/
theorem IsVectorIntegral.zero_ae_eq (hY : IsVectorIntegral 𝓕 P S H Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 0 :=
  hY.forall'.2.1

/-- **Integration against the vector integral**: `∫ φ d(∫ H dS) = ∑ i, ∫ φ H i dS i` for each
locally bounded predictable `φ` such that all `φ H i` are locally bounded. -/
theorem IsVectorIntegral.stochInt_ae_eq (hY : IsVectorIntegral 𝓕 P S H Y)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφb : IsLocallyBounded 𝓕 P φ)
    (hφH : ∀ i, IsLocallyBounded 𝓕 P (φ * H i)) :
    ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y φ t ω = sumInt 𝓕 P S (fun i ↦ φ * H i) t ω :=
  hY.forall'.2.2 φ hφ hφb hφH

private theorem isVectorIntegral_of_forall (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i))
    (hY : IsIntegrator 𝓕 P Y) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (h : ∀ ψ : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] ψ → IsLocallyBounded 𝓕 P ψ →
      (∀ i, IsLocallyBounded 𝓕 P (ψ * H i)) →
        ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y ψ t ω = sumInt 𝓕 P S (fun i ↦ ψ * H i) t ω) :
    IsVectorIntegral 𝓕 P S H Y := by
  refine ⟨hS, hH, hY.adapted, hY.cadlag, ?_⟩
  simp only [truncate_eq]
  exact tendstoEmery_of_forall hY h0 h (fun n ↦ stronglyMeasurable_level n hH)
    isLocallyBounded_one (abs_level_le · H) (tendsto_level H) (isLocallyBounded_level_mul · H)

/-- **The truncations may be replaced.** Let `φ n` be predictable with a common locally bounded
bound `K` and tend to `1` pointwise, and let all `φ n * H i` be locally bounded. An adapted càdlàg
process `Y` is the vector integral of `H` exactly if the integrals of `φ n * H` tend to `Y` in the
semimartingale topology. -/
theorem isVectorIntegral_iff_of_tendsto_one (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) {φ : ℕ → ℝ≥0 × Ω → ℝ}
    (hφ : ∀ n, StronglyMeasurable[𝓕.predictable] (φ n)) (hK : IsLocallyBounded 𝓕 P K)
    (hφK : ∀ n z, |φ n z| ≤ K z) (hφ1 : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 1))
    (hφH : ∀ n i, IsLocallyBounded 𝓕 P (φ n * H i)) :
    IsVectorIntegral 𝓕 P S H Y ↔ StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      TendstoEmery 𝓕 P (fun n ↦ sumInt 𝓕 P S fun i ↦ φ n * H i) atTop Y := by
  refine ⟨fun hY ↦ ⟨hY.adapted, hY.cadlag, ?_⟩, fun ⟨ha, hc, h⟩ ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hY.forall'
    exact tendstoEmery_of_forall h1 h2 h3 hφ hK hφK hφ1 hφH
  · obtain ⟨h1, h2, h3⟩ := forall_of_tendstoEmery hS hH hφ hK hφK hφ1 hφH ha hc h
    exact isVectorIntegral_of_forall hS hH h1 h2 h3

/-- **Neither the levels nor the norm matter**: the sets `{|H j| ≤ n for all j}` may be replaced by
any predictable sets `C n` on which `H` is bounded, if each point lies in `C n` for all large
`n`. -/
theorem isVectorIntegral_iff_indicator (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) {C : ℕ → Set (ℝ≥0 × Ω)}
    (hC : ∀ n, MeasurableSet[𝓕.predictable] (C n)) (hHC : ∀ n, ∃ c, ∀ z ∈ C n, ∀ i, |H i z| ≤ c)
    (hlim : ∀ z, ∀ᶠ n in atTop, z ∈ C n) :
    IsVectorIntegral 𝓕 P S H Y ↔ StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      TendstoEmery 𝓕 P (fun n ↦ sumInt 𝓕 P S fun i ↦ (C n).indicator (H i)) atTop Y := by
  have e (n : ℕ) (i : ι) : (C n).indicator (H i) = (C n).indicator 1 * H i := by
    funext z
    by_cases hz : z ∈ C n <;> simp [hz]
  simp only [e]
  refine isVectorIntegral_iff_of_tendsto_one hS hH (fun n ↦ stronglyMeasurable_one.indicator (hC n))
    isLocallyBounded_one (fun n z ↦ ?_) (fun z ↦ ?_) fun n i ↦ ?_
  · by_cases hz : z ∈ C n <;> simp [hz]
  · refine tendsto_const_nhds.congr' ((hlim z).mono fun n hn ↦ ?_)
    exact (indicator_of_mem hn (1 : ℝ≥0 × Ω → ℝ)).symm
  · obtain ⟨c, hc⟩ := hHC n
    refine isLocallyBounded_of_bounded (c := max c 0) fun z ↦ ?_
    by_cases hz : z ∈ C n
    · simpa [hz] using Or.inl (hc z hz i)
    · simp [hz]

/-- **One test integrand is enough**: let `φ` be predictable, locally bounded and nowhere `0`, with
all `φ H i` locally bounded, for example `φ = 1 / (1 + ∑ i, |H i|)`. Then `Y` is `∫ H dS` exactly if
`Y` is an integrator from `0` with `∫ φ dY = ∑ i, ∫ φ H i dS i`. -/
theorem isVectorIntegral_iff_of_ne_zero (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i))
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφ0 : ∀ z, φ z ≠ 0)
    (hφb : IsLocallyBounded 𝓕 P φ) (hφH : ∀ i, IsLocallyBounded 𝓕 P (φ * H i)) :
    IsVectorIntegral 𝓕 P S H Y ↔ IsIntegrator 𝓕 P Y ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y φ t ω = sumInt 𝓕 P S (fun i ↦ φ * H i) t ω :=
  ⟨fun hY ↦ ⟨hY.isIntegrator, hY.zero_ae_eq, hY.stochInt_ae_eq hφ hφb hφH⟩,
    fun ⟨hY, h0, h⟩ ↦ isVectorIntegral_of_forall hS hH hY h0 fun _ hψ hψb hψH ↦
      forall_of_ne_zero hS hH hY hφ hφ0 hφb hφH h hψ hψb hψH⟩

/-- For each vector of processes, a positive scalar process which makes it bounded. -/
noncomputable def normalizer (H : ι → ℝ≥0 × Ω → ℝ) : ℝ≥0 × Ω → ℝ := fun z ↦ (1 + ∑ i, |H i z|)⁻¹

omit mΩ in
theorem normalizer_pos (H : ι → ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) : 0 < normalizer H z := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (H i z)
  rw [normalizer]
  positivity

omit mΩ in
theorem abs_normalizer_le (H : ι → ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) : |normalizer H z| ≤ 1 := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (H i z)
  rw [abs_of_pos (normalizer_pos H z), normalizer]
  exact inv_le_one_of_one_le₀ (by linarith)

omit mΩ in
theorem abs_normalizer_mul_le (H : ι → ℝ≥0 × Ω → ℝ) (i : ι) (z : ℝ≥0 × Ω) :
    |(normalizer H * H i) z| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun i ↦ |H i z|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)
  have h0 : 0 < 1 + ∑ i, |H i z| := by linarith [abs_nonneg (H i z)]
  rw [Pi.mul_apply, abs_mul, abs_of_pos (normalizer_pos H z), normalizer, inv_mul_le_iff₀ h0]
  linarith

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
theorem stronglyMeasurable_normalizer (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) :
    StronglyMeasurable[𝓕.predictable] (normalizer H) :=
  (stronglyMeasurable_const.add
    (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hH i).norm)).inv₀

/-- **Characterisation of the vector integral**: `Y` is `∫ H dS` exactly if `Y` is an integrator
from `0` with `∫ φ dY = ∑ i, ∫ φ H i dS i` for all bounded predictable `φ` such that the `φ H i` are
bounded. -/
theorem isVectorIntegral_iff_forall (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) :
    IsVectorIntegral 𝓕 P S H Y ↔ IsIntegrator 𝓕 P Y ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
      ∀ φ : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] φ → (∃ c, ∀ z, |φ z| ≤ c) →
        (∃ c, ∀ i z, |φ z * H i z| ≤ c) →
          ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P Y φ t ω = sumInt 𝓕 P S (fun i ↦ φ * H i) t ω := by
  refine ⟨fun hY ↦ ⟨hY.isIntegrator, hY.zero_ae_eq, fun φ hφ ⟨_, hc⟩ ⟨_, hc'⟩ ↦
    hY.stochInt_ae_eq hφ (isLocallyBounded_of_bounded hc) fun i ↦
      isLocallyBounded_of_bounded (hc' i)⟩, fun ⟨hY, h0, h⟩ ↦ ?_⟩
  have hφ := stronglyMeasurable_normalizer hH
  exact (isVectorIntegral_iff_of_ne_zero hS hH hφ (fun z ↦ (normalizer_pos H z).ne')
    (isLocallyBounded_of_bounded (abs_normalizer_le H)) fun i ↦
      isLocallyBounded_of_bounded (abs_normalizer_mul_le H i)).2
        ⟨hY, h0, h _ hφ ⟨1, abs_normalizer_le H⟩ ⟨1, abs_normalizer_mul_le H⟩⟩

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- Two vector integrals of `H` against `S` are indistinguishable. -/
theorem IsVectorIntegral.ae_eq (hY : IsVectorIntegral 𝓕 P S H Y)
    (hZ : IsVectorIntegral 𝓕 P S H Z) : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω :=
  hY.tendstoEmery.ae_eq hZ.tendstoEmery

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- An adapted càdlàg process which is indistinguishable from `∫ H dS` is `∫ H dS`. -/
theorem IsVectorIntegral.congr_ae (hY : IsVectorIntegral 𝓕 P S H Y) (ha : StronglyAdapted 𝓕 Z)
    (hc : ∀ ω, IsCadlag (Z · ω)) (h : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) :
    IsVectorIntegral 𝓕 P S H Z :=
  ⟨hY.integrator, hY.predictable, ha, hc,
    hY.tendstoEmery.congr (fun _ ↦ .of_forall fun _ _ ↦ rfl) h⟩

/-- **Existence by a Cauchy condition**: `H` is integrable exactly if the integrals of the
truncations form a Cauchy sequence for the semimartingale topology. -/
theorem isVectorIntegrable_iff_cauchy (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) :
    IsVectorIntegrable 𝓕 P S H ↔ ∀ T, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      emerySup 𝓕 P T ε (sumInt 𝓕 P S (truncate m H) - sumInt 𝓕 P S (truncate n H)) ≤ ε := by
  refine ⟨fun ⟨Y, hY⟩ T ε hε ↦ ?_, fun h ↦ ?_⟩
  · have hε2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1
      (hY.tendstoEmery T (ε / 2) hε2).1 (ε / 2) hε2)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [← sub_add_sub_cancel _ Y]
    refine (emerySup_add_le T ε _ _).trans ((add_le_add (hN m hm) ?_).trans_eq
      (ENNReal.add_halves ε))
    rw [emerySup_sub_comm]
    exact hN n hn
  · have hm (n : ℕ) := predictable_truncate n hH
    have hb (n : ℕ) (i : ι) : IsLocallyBounded 𝓕 P (truncate n H i) :=
      isLocallyBounded_truncate n H i
    have hn (n : ℕ) := isIntegrator_sumInt hS (hm n) (hb n)
    have h0 {ε : ℝ≥0∞} (hε : 0 < ε) (m n : ℕ) : P {ω | ε ≤ ‖(sumInt 𝓕 P S (truncate m H)
        - sumInt 𝓕 P S (truncate n H)) 0 ω‖ₑ} ≤ ε := by
      refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
      filter_upwards [sumInt_zero_ae_eq hS (hm m) (hb m), sumInt_zero_ae_eq hS (hm n) (hb n)]
        with ω h1 h2
      simp [h1, h2, hε.ne']
    obtain ⟨Y, ha, hc, hY⟩ := exists_tendstoEmery_of_cauchy (P := P) (fun n ↦ (hn n).adapted)
      (fun n ↦ (hn n).cadlag) fun T ε hε ↦ (h T ε hε).imp fun N hN m hm' n hn' ↦
        ⟨hN m hm' n hn', h0 hε m n⟩
    exact ⟨Y, hS, hH, ha, hc, hY⟩

omit [Fintype ι] mΩ in
private theorem level_eq_one {n : ℕ} {z : ℝ≥0 × Ω} (h : ∀ i, |H i z| ≤ n) : level n H z = 1 :=
  indicator_of_mem (s := {z | ∀ j, |H j z| ≤ n}) h _

/-- **Integrability by small tails**: `H` is integrable against `S` exactly if, on bounded time
intervals and in probability, the integrals `∑ i, ∫ θ H i dS i` over the part where a component of
`H` exceeds `N` in absolute value are small for large `N`, uniformly over the predictable `θ` with
`|θ| ≤ 1` for which `θ H` is bounded. -/
theorem isVectorIntegrable_iff_tail (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) :
    IsVectorIntegrable 𝓕 P S H ↔ ∀ T, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ θ : ℝ≥0 × Ω → ℝ,
      StronglyMeasurable[𝓕.predictable] θ → (∀ z, |θ z| ≤ 1) →
        (∀ z, (∀ i, |H i z| ≤ N) → θ z = 0) → (∃ c, ∀ i z, |θ z * H i z| ≤ c) →
          P {ω | ε ≤ supUpTo T (sumInt 𝓕 P S fun i ↦ θ * H i) ω} ≤ ε := by
  have hL (n : ℕ) := stronglyMeasurable_level n hH
  refine ⟨fun ⟨Y, hY⟩ T ε hε ↦ ?_, fun h ↦ (isVectorIntegrable_iff_cauchy hS hH).2 fun T ε hε ↦ ?_⟩
  · have hD (n : ℕ) (z : ℝ≥0 × Ω) : |(1 - level n H) z| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (by simp) (abs_level_le n H z)).trans_eq one_add_one_eq_two)
    have hlim (z : ℝ≥0 × Ω) : Tendsto (fun n ↦ (1 - level n H) z) atTop (𝓝 0) := by
      simpa using (tendsto_level H z).const_sub 1
    obtain ⟨N, hN⟩ := (hY.isIntegrator.isIntegralOperator_stochInt.eventually_forall_measure_le
      (fun n ↦ stronglyMeasurable_one.sub (hL n)) (isLocallyBounded_of_bounded (c := 2) fun _ ↦
        by simp) hD hlim T hε hε).exists
    refine ⟨N, fun θ hθ hθ1 hθ0 ⟨c, hc⟩ ↦ (measure_congr ?_).trans_le (hN θ hθ hθ1)⟩
    have e : θ * (1 - level N H) = θ := by
      funext z
      by_cases hz : ∀ i, |H i z| ≤ N
      · simp [hθ0 z hz]
      · have h0 : level N H z = 0 := indicator_of_notMem (s := {z | ∀ j, |H j z| ≤ N}) hz _
        simp [h0]
    rw [e]
    filter_upwards [hY.stochInt_ae_eq hθ (isLocallyBounded_of_bounded hθ1) fun i ↦
      isLocallyBounded_of_bounded (hc i)] with ω h
    refine iff_of_eq (congrArg (ε ≤ ·) ?_)
    simp only [supUpTo, h]
  · obtain ⟨N, hN⟩ := h T ε hε
    refine ⟨N, fun m hm n hn ↦ emerySup_le_iff.2 fun V hV ↦ ?_⟩
    have hd (z : ℝ≥0 × Ω) : |level m H z - level n H z| ≤ 1 := by
      by_cases h1 : z ∈ {z | ∀ j, |H j z| ≤ m} <;> by_cases h2 : z ∈ {z | ∀ j, |H j z| ≤ n} <;>
        simp [level, h1, h2]
    have hb (n : ℕ) (i : ι) : IsLocallyBounded 𝓕 P (level n H * H i) :=
      isLocallyBounded_of_bounded (abs_level_mul_le n H i)
    have hDc (i : ι) (z : ℝ≥0 × Ω) : |((level m H - level n H) * H i) z| ≤ m + n := by
      rw [sub_mul, Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add (abs_level_mul_le m H i z) (abs_level_mul_le n H i z))
    have hDb (i : ι) : IsLocallyBounded 𝓕 P ((level m H - level n H) * H i) :=
      isLocallyBounded_of_bounded (hDc i)
    have hDm (i : ι) := ((hL m).sub (hL n)).mul (hH i)
    have hVm : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑V) := V.isStronglyPredictable
    refine (measure_congr ?_).trans_le (hN (Function.uncurry ⇑V * (level m H - level n H))
      (hVm.mul ((hL m).sub (hL n))) (fun z ↦ ?_) (fun z hz ↦ ?_) ⟨m + n, fun i z ↦ ?_⟩)
    · filter_upwards [ae_all_iff.2 fun i ↦ (hS i).isIntegralOperator_stochInt.add_smul (-1) _ _
        ((hL m).mul (hH i)) (hb m i) ((hL n).mul (hH i)) (hb n i),
        (isIntegrator_sumInt hS hDm hDb).isIntegralOperator_stochInt.simple V,
        stochInt_sumInt_ae_eq hS hDm hDb hVm (isLocallyBounded_simpleProcess V)] with ω h1 h2 h3
      have e (i : ι) : level m H * H i + (-1 : ℝ) • (level n H * H i)
          = (level m H - level n H) * H i := by
        rw [neg_one_smul, ← sub_eq_add_neg, sub_mul]
      simp only [e] at h1
      refine iff_of_eq (congrArg (ε ≤ ·) ?_)
      simp only [mul_assoc, supUpTo] at h2 h3 ⊢
      simp only [← h3, h2]
      refine iSup_congr fun t ↦ congrArg _ ?_
      simp only [simpleInt, simpleIntegral_apply, truncate_eq, Pi.sub_apply, sumInt,
        Finset.sum_apply, h1, ← Finset.sum_sub_distrib]
      simp only [neg_one_mul, sub_eq_add_neg]
    · rw [Pi.mul_apply, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hV z.1 z.2)).trans (hd z)
    · have h1 (k : ℕ) (hk : N ≤ k) : level k H z = 1 :=
        level_eq_one fun i ↦ (hz i).trans (Nat.cast_le.2 hk)
      simp [h1 m hm, h1 n hn]
    · rw [← Pi.mul_apply, mul_assoc, Pi.mul_apply, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hV z.1 z.2)).trans (hDc i z)

/-! ### Locally bounded integrands -/

/-- **For a locally bounded vector** the vector integral is `∑ i, ∫ H i dS i`. -/
theorem isVectorIntegral_sumInt (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (H i)) : IsVectorIntegral 𝓕 P S H (sumInt 𝓕 P S H) :=
  isVectorIntegral_of_forall hS hH (isIntegrator_sumInt hS hH hb) (sumInt_zero_ae_eq hS hH hb)
    fun _ hψ hψb _ ↦ stochInt_sumInt_ae_eq hS hH hb hψ hψb

/-- The vector integral of a locally bounded scalar integrand is `stochInt`. -/
theorem isVectorIntegral_stochInt (hX : IsIntegrator 𝓕 P X)
    (hK : StronglyMeasurable[𝓕.predictable] K) (hb : IsLocallyBounded 𝓕 P K) :
    IsVectorIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ K) (stochInt 𝓕 P X K) := by
  simpa only [sumInt, Finset.univ_unique, Finset.sum_singleton] using
    isVectorIntegral_sumInt (fun _ : Unit ↦ hX) (fun _ ↦ hK) fun _ ↦ hb

/-! ### Associativity and linearity -/

/-- **Associativity**, as an equivalence. Let `Y j` be the vector integral of `H j` against `S`, for
finitely many `j`. A vector `K` of predictable processes is integrable against `Y` exactly if the
vector `∑ j, K j H j` is integrable against `S`, with the same integral. That the `S i` are
integrators has to be asked only for the case without any `j`. -/
theorem isVectorIntegral_iff_sum_mul {Y : κ → ℝ≥0 → Ω → ℝ} {H : κ → ι → ℝ≥0 × Ω → ℝ}
    {K : κ → ℝ≥0 × Ω → ℝ} (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hY : ∀ j, IsVectorIntegral 𝓕 P S (H j) (Y j))
    (hK : ∀ j, StronglyMeasurable[𝓕.predictable] (K j)) :
    IsVectorIntegral 𝓕 P Y K Z ↔ IsVectorIntegral 𝓕 P S (fun i ↦ ∑ j, K j * H j i) Z := by
  -- all processes of the statement are bounded on the levels of `F`
  set F : κ ⊕ κ × ι → ℝ≥0 × Ω → ℝ := Sum.elim K fun p ↦ H p.1 p.2
  have hF : ∀ a, StronglyMeasurable[𝓕.predictable] (F a) := by
    rintro (j | p)
    exacts [hK j, (hY p.1).predictable p.2]
  have hL (n : ℕ) := stronglyMeasurable_level n hF
  have hLb (n : ℕ) : IsLocallyBounded 𝓕 P (level n F) :=
    isLocallyBounded_of_bounded (abs_level_le n F)
  have hKb (n : ℕ) (j : κ) : IsLocallyBounded 𝓕 P (level n F * K j) :=
    isLocallyBounded_level_mul n F (.inl j)
  have hHb (n : ℕ) (j : κ) (i : ι) : IsLocallyBounded 𝓕 P (level n F * H j i) :=
    isLocallyBounded_level_mul n F (.inr (j, i))
  have hKHb (n : ℕ) (j : κ) (i : ι) : IsLocallyBounded 𝓕 P (level n F * K j * H j i) := by
    refine ((hKb n j).mul (hHb n j i)).of_abs_le fun z ↦ le_of_eq (congrArg _ ?_)
    by_cases hz : z ∈ {z | ∀ a, |F a z| ≤ n}
    · simp only [level, Pi.mul_apply, indicator_of_mem hz, Pi.one_apply, one_mul]
    · simp only [level, Pi.mul_apply, indicator_of_notMem hz, zero_mul]
  have hs (n : ℕ) (i : ι) := (((hS i).isIntegralOperator_stochInt).sum_ae_eq Finset.univ
    (fun j _ ↦ ((hL n).mul (hK j)).mul ((hY j).predictable i)) fun j _ ↦ hKHb n j i)
  have e (n : ℕ) (i : ι) : level n F * ∑ j, K j * H j i = ∑ j, level n F * K j * H j i := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [isVectorIntegral_iff_of_tendsto_one (fun j ↦ (hY j).isIntegrator) hK hL
      isLocallyBounded_one (abs_level_le · F) (tendsto_level F) hKb,
    isVectorIntegral_iff_of_tendsto_one hS (fun i ↦ Finset.stronglyMeasurable_sum _ fun j _ ↦
      (hK j).mul ((hY j).predictable i)) hL isLocallyBounded_one (abs_level_le · F)
      (tendsto_level F) fun n i ↦ by rw [e]; exact (hs n i).2.1]
  have h (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, sumInt 𝓕 P Y (fun j ↦ level n F * K j) t ω
      = sumInt 𝓕 P S (fun i ↦ level n F * ∑ j, K j * H j i) t ω := by
    filter_upwards [ae_all_iff.2 fun j ↦ (hY j).stochInt_ae_eq ((hL n).mul (hK j)) (hKb n j)
      (hKHb n j), ae_all_iff.2 fun i ↦ (hs n i).2.2] with ω h1 h2 t
    simp only [sumInt, Finset.sum_apply, e, h2] at h1 ⊢
    simp only [h1]
    exact Finset.sum_comm
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h1 ↦ h1.congr h (.of_forall fun _ _ ↦ rfl),
      fun h1 ↦ h1.congr (fun n ↦ (h n).mono fun _ h t ↦ (h t).symm) (.of_forall fun _ _ ↦ rfl)⟩

/-- **Associativity for a scalar integrand**: `∫ K d(∫ H dS) = ∫ K H dS`, and one side exists
exactly if the other does. -/
theorem IsVectorIntegral.assoc (hY : IsVectorIntegral 𝓕 P S H Y)
    (hK : StronglyMeasurable[𝓕.predictable] K) :
    IsVectorIntegral 𝓕 P (fun _ : Unit ↦ Y) (fun _ ↦ K) Z
      ↔ IsVectorIntegral 𝓕 P S (fun i ↦ K * H i) Z := by
  simpa only [Finset.univ_unique, Finset.sum_singleton] using
    isVectorIntegral_iff_sum_mul (K := fun _ : Unit ↦ K) hY.integrator (fun _ ↦ hY) fun _ ↦ hK

/-- **Scaling down**: if `H` is integrable and `φ` predictable and locally bounded, then `φ H` is
integrable with the integral `∫ φ d(∫ H dS)`. -/
theorem IsVectorIntegral.mul_left (hY : IsVectorIntegral 𝓕 P S H Y)
    (hφ : StronglyMeasurable[𝓕.predictable] φ) (hφb : IsLocallyBounded 𝓕 P φ) :
    IsVectorIntegral 𝓕 P S (fun i ↦ φ * H i) (stochInt 𝓕 P Y φ) :=
  (hY.assoc hφ).1 (isVectorIntegral_stochInt hY.isIntegrator hφ hφb)

/-- **The integral is linear**: if `H` and `G` are integrable, so is `H + a G`. -/
theorem IsVectorIntegral.add_smul (hY : IsVectorIntegral 𝓕 P S H Y)
    (hZ : IsVectorIntegral 𝓕 P S G Z) (a : ℝ) :
    IsVectorIntegral 𝓕 P S (H + a • G) (Y + a • Z) := by
  have hYi := hY.isIntegrator
  have hZi := hZ.isIntegrator
  have hc (c : ℝ) : IsLocallyBounded 𝓕 P fun _ : ℝ≥0 × Ω ↦ c :=
    isLocallyBounded_of_bounded (c := |c|) fun _ ↦ le_rfl
  have h := (isVectorIntegral_iff_sum_mul (Y := fun b : Bool ↦ bif b then Y else Z)
    (H := fun b ↦ bif b then H else G) (K := fun b _ ↦ bif b then 1 else a) hY.integrator
    (by rintro (_ | _); exacts [hZ, hY]) fun _ ↦ stronglyMeasurable_const).1
      (isVectorIntegral_sumInt (by rintro (_ | _); exacts [hZi, hYi])
        (fun _ ↦ stronglyMeasurable_const) fun b ↦ hc _)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h
  refine (show (fun i ↦ (fun _ ↦ (1 : ℝ)) * H i + (fun _ ↦ a) * G i) = H + a • G from ?_) ▸
    h.congr_ae (hYi.adapted.add (hZi.const_smul a).adapted)
      (fun ω ↦ (hYi.cadlag ω).add ((hZi.const_smul a).cadlag ω)) ?_
  · funext i z
    simp
  · have h1 := hYi.isIntegralOperator_stochInt
    have h2 := hZi.isIntegralOperator_stochInt
    have h3 := h2.add_smul a 0 1 stronglyMeasurable_zero (hc 0) stronglyMeasurable_one (hc 1)
    filter_upwards [h1.one_ae_eq, h2.one_ae_eq, h3, h2.zero_integrand_ae_eq, hY.zero_ae_eq,
      hZ.zero_ae_eq] with ω h4 h5 h6 h7 h8 h9 t
    have e : (0 : ℝ≥0 × Ω → ℝ) + a • 1 = fun _ ↦ a := by
      funext z
      simp
    rw [e] at h6
    simp only [sumInt, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h6, h7, h5, h9]
    have h10 : stochInt 𝓕 P Y (fun _ ↦ 1) t ω = Y t ω - Y 0 ω := h4 t
    rw [h10, h8]
    ring

/-- **Componentwise integrability is sufficient**: if each `H i` is integrable against `S i`, then
`H` is integrable against `S`, and its integral is the sum. -/
theorem isVectorIntegral_sum {Y : ι → ℝ≥0 → Ω → ℝ}
    (hY : ∀ i, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ S i) (fun _ ↦ H i) (Y i)) :
    IsVectorIntegral 𝓕 P S H (∑ i, Y i) := by
  have hS (i : ι) := (hY i).integrator ()
  have hH (i : ι) := (hY i).predictable ()
  have hYi := isIntegrator_sum Finset.univ fun i _ ↦ (hY i).isIntegrator
  refine (isVectorIntegral_iff_of_tendsto_one hS hH (fun n ↦ stronglyMeasurable_level n hH)
    isLocallyBounded_one (abs_level_le · H) (tendsto_level H)
    (isLocallyBounded_level_mul · H)).2 ⟨hYi.adapted, hYi.cadlag,
      tendstoEmery_finsetSum _ fun i _ ↦ ?_⟩
  simpa only [sumInt, Finset.univ_unique, Finset.sum_singleton] using
    ((isVectorIntegral_iff_of_tendsto_one (fun _ : Unit ↦ hS i) (fun _ ↦ hH i)
      (fun n ↦ stronglyMeasurable_level n hH) isLocallyBounded_one (abs_level_le · H)
      (tendsto_level H) fun n _ ↦ isLocallyBounded_level_mul n H i).1 (hY i)).2.2

/-! ### Dominated convergence -/

/-- **Dominated convergence for general integrands**: let `H` be integrable, and let the predictable
`φ n` have a common locally bounded bound and tend to `ψ` pointwise. Then the integrals of `φ n H`
tend to that of `ψ H` in the semimartingale topology. -/
theorem IsVectorIntegral.tendstoEmery_mul_left (hY : IsVectorIntegral 𝓕 P S H Y)
    {φ : ℕ → ℝ≥0 × Ω → ℝ}
    (hφ : ∀ n, StronglyMeasurable[𝓕.predictable] (φ n)) (hψ : StronglyMeasurable[𝓕.predictable] ψ)
    (hK : IsLocallyBounded 𝓕 P K) (hφK : ∀ n z, |φ n z| ≤ K z)
    (hlim : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (ψ z))) {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, IsVectorIntegral 𝓕 P S (fun i ↦ φ n * H i) (Yn n))
    (hZ : IsVectorIntegral 𝓕 P S (fun i ↦ ψ * H i) Z) : TendstoEmery 𝓕 P Yn atTop Z :=
  (tendstoEmery_stochInt Y hφ hψ hK hφK hlim).congr
    (fun n ↦ (hY.mul_left (hφ n) (hK.of_abs_le fun z ↦
      (hφK n z).trans (le_abs_self _))).ae_eq (hYn n))
    ((hY.mul_left hψ (hK.of_tendsto hφK hlim)).ae_eq hZ)

/-! ### Stopping and jumps -/

omit [Fintype ι] mΩ in
private theorem cutIoc_eq_mul (τ : Ω → WithTop ℝ≥0) (K : ℝ≥0 × Ω → ℝ) :
    cutIoc τ K = cutIoc τ 1 * K := by
  rw [mul_comm, ← cutIoc_mul, mul_one]

/-- **Stopping the integral cuts the integrand.** -/
theorem IsVectorIntegral.stoppedProcess (hY : IsVectorIntegral 𝓕 P S H Y)
    (hτ : IsStoppingTime 𝓕 τ) :
    IsVectorIntegral 𝓕 P S (fun i ↦ cutIoc τ (H i)) (stoppedProcess Y τ) := by
  have hYi := hY.isIntegrator
  have hYs := hYi.stoppedProcess hτ
  have h1 : StronglyMeasurable[𝓕.predictable] (cutIoc τ (1 : ℝ≥0 × Ω → ℝ)) :=
    stronglyMeasurable_cutIoc hτ stronglyMeasurable_one
  have h := hY.mul_left h1 (isLocallyBounded_one.of_abs_le fun z ↦ abs_cutIoc_le τ 1 z)
  simp only [← cutIoc_eq_mul] at h
  refine h.congr_ae hYs.adapted hYs.cadlag ?_
  filter_upwards [hYi.isIntegralOperator_stochInt.stoppedProcess_ae_eq hτ stronglyMeasurable_one
    isLocallyBounded_one, hYi.isIntegralOperator_stochInt.one_ae_eq, hY.zero_ae_eq]
    with ω h1 h2 h3 t
  rw [h1]
  simp only [MeasureTheory.stoppedProcess, h2, h3, sub_zero]

/-- **Stopping the integrators cuts the integrand**, as an equivalence. -/
theorem isVectorIntegral_stoppedProcess_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hH : ∀ i, StronglyMeasurable[𝓕.predictable] (H i)) (hτ : IsStoppingTime 𝓕 τ) :
    IsVectorIntegral 𝓕 P (fun i ↦ MeasureTheory.stoppedProcess (S i) τ) H Z
      ↔ IsVectorIntegral 𝓕 P S (fun i ↦ cutIoc τ (H i)) Z := by
  have hL (n : ℕ) := stronglyMeasurable_level n hH
  have hSs (i : ι) := (hS i).stoppedProcess hτ
  have hb (n : ℕ) (i : ι) : IsLocallyBounded 𝓕 P (level n H * cutIoc τ (H i)) := by
    rw [← cutIoc_mul]
    exact (isLocallyBounded_level_mul n H i).of_abs_le fun z ↦ abs_cutIoc_le τ _ z
  rw [isVectorIntegral_iff_of_tendsto_one hSs hH hL isLocallyBounded_one (abs_level_le · H)
      (tendsto_level H) (isLocallyBounded_level_mul · H),
    isVectorIntegral_iff_of_tendsto_one hS (fun i ↦ stronglyMeasurable_cutIoc hτ (hH i)) hL
      isLocallyBounded_one (abs_level_le · H) (tendsto_level H) hb]
  have h (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      sumInt 𝓕 P (fun i ↦ MeasureTheory.stoppedProcess (S i) τ) (fun i ↦ level n H * H i) t ω
        = sumInt 𝓕 P S (fun i ↦ level n H * cutIoc τ (H i)) t ω := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (hS i).isIntegralOperator_stochInt.ae_eq_cutIoc_of_stopped
        (hSs i).isIntegralOperator_stochInt hτ ((hL n).mul (hH i))
        (isLocallyBounded_level_mul n H i)] with ω h1 t
    simp only [sumInt, Finset.sum_apply, h1, cutIoc_mul]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h1 ↦ h1.congr h (.of_forall fun _ _ ↦ rfl),
      fun h1 ↦ h1.congr (fun n ↦ (h n).mono fun _ h t ↦ (h t).symm) (.of_forall fun _ _ ↦ rfl)⟩

/-- **The jumps of the vector integral**: almost surely `ΔY = ∑ i, H i ΔS i` at all times. -/
theorem IsVectorIntegral.jump_ae_eq (hY : IsVectorIntegral 𝓕 P S H Y) : ∀ᵐ ω ∂P, ∀ t,
      Y t ω - Function.leftLim (Y · ω) t
        = ∑ i, H i (t, ω) * (S i t ω - Function.leftLim (S i · ω) t) := by
  have hS := hY.integrator
  have hφ := stronglyMeasurable_normalizer hY.predictable
  have hφb : IsLocallyBounded 𝓕 P (normalizer H) :=
    isLocallyBounded_of_bounded (abs_normalizer_le H)
  have hφH (i : ι) : IsLocallyBounded 𝓕 P (normalizer H * H i) :=
    isLocallyBounded_of_bounded (abs_normalizer_mul_le H i)
  have hm (i : ι) := hφ.mul (hY.predictable i)
  filter_upwards [hY.stochInt_ae_eq hφ hφb hφH,
    hY.isIntegrator.isIntegralOperator_stochInt.jump_ae_eq hφ hφb,
    ae_all_iff.2 fun i ↦ (hS i).isIntegralOperator_stochInt.jump_ae_eq (hm i) (hφH i)]
    with ω h1 h2 h3 t
  -- the left limit of a finite sum of càdlàg paths is the sum of the left limits
  have h4 : Function.leftLim (fun s ↦ ∑ i, stochInt 𝓕 P (S i) (normalizer H * H i) s ω) t
      = ∑ i, Function.leftLim (stochInt 𝓕 P (S i) (normalizer H * H i) · ω) t := by
    rcases eq_or_neBot (𝓝[<] t) with h0 | h0
    · simp only [leftLim_eq_of_eq_bot _ h0]
    · exact leftLim_eq_of_tendsto (tendsto_finsetSum _ fun i _ ↦
        ((hS i).isIntegralOperator_stochInt.cadlag _ (hm i) (hφH i) ω).tendsto_nhdsLT_leftLim t)
  refine mul_left_cancel₀ (normalizer_pos H (t, ω)).ne' ?_
  rw [← h2, Finset.mul_sum]
  simp only [h1, sumInt, Finset.sum_apply]
  rw [h4, ← Finset.sum_sub_distrib]
  simp only [h3, Pi.mul_apply, mul_assoc]

/-- The vector integral against integrators with almost surely continuous paths has almost surely
continuous paths. -/
theorem IsVectorIntegral.ae_continuous (hY : IsVectorIntegral 𝓕 P S H Y)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (S i · ω)) :
    ∀ᵐ ω ∂P, Continuous (Y · ω) := by
  filter_upwards [hY.jump_ae_eq, ae_all_iff.2 hc] with ω h1 h2
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have h3 := h1 t
  simp only [(h2 _).continuousAt.continuousWithinAt.leftLim_eq, sub_self, mul_zero,
    Finset.sum_const_zero] at h3
  have h4 := (hY.cadlag ω).tendsto_nhdsLT_leftLim t
  rw [← sub_eq_zero.1 h3] at h4
  exact continuousAt_iff_continuous_left'_right'.2 ⟨h4, (hY.cadlag ω).isRightContinuous t⟩

end MathFinLib
