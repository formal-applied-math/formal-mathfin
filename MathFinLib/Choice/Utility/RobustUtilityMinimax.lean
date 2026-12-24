/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.UtilityDualityOptimisers
public import MathFinLib.Probability.Analysis.Exhaustion

/-!
# Robust utility maximisation: minimax and the least favourable prior

An investor judges a wealth by its worst expected utility over a set `𝒬` of priors
(`Choice/Utility/RobustUtilityDuality`). This module compares the value `u(x)` of this investor with
the values `u_Q(x)` of investors who believe in one prior `Q`.

* **A least favourable prior.** For each `x > 0` one prior `Q` of the set has `u(x) = u_Q(x)`. So
  `u(x) = inf_Q u_Q(x)`, that is, the supremum over the wealths and the infimum over the priors can
  be exchanged. This needs no finiteness and no condition on the utility beyond Inada's.
* **Equivalent priors suffice.** The least favourable prior may have more null sets than `P`, and
  then it can happen that no equivalent prior attains `u(x)` (Schied and Wu, Example 2.5; not
  formalised). If the value under some prior equivalent to `P` is finite, then `u(x)` is also the
  infimum of `u_Q(x)` over the priors equivalent to `P`. The robust dual value `v(y)` is the infimum
  of `v_Q(y)` over the equivalent priors if this infimum is finite. If the value under some
  equivalent prior is finite, this is so at each `y` such that `v` is finite at some `z < y`, and at
  all `y > 0` if the asymptotic elasticity of `U` is below one.

The least favourable prior comes from the dual problem: `u(x) = v(p) + x p` for a slope `p` of `u`
at `x`, and the prior is the one which attains the robust dual value `v(p)`. It may depend on `x`.
That some wealth attains the robust value is not stated here.

**Finitely many models.** Doubt about finitely many models is doubt about their mixtures, and the
mixtures are a set of priors. So the robust value for finitely many models is the value under one
mixture of them.

Schied and Wu do not assume an equivalent prior but that an event is null under `P` if it is null
under every prior. For a convex set of priors with closed densities this is the same
(`isPriorSet_iff`).

## Main definitions

* `mixtureSet`: the mixtures of finitely many measures.

## Main results

* `IsPriorSet.exists_robustUtilityValue_eq`: a least favourable prior exists.
* `IsPriorSet.robustUtilityValue_eq_iInf_primalUtilityValue`: minimax.
* `IsPriorSet.robustUtilityValue_eq_iInf_equivalent`,
  `IsPriorSet.robustDualValue_eq_iInf_equivalent`,
  `IsPriorSet.robustDualValue_eq_iInf_equivalent_of_lt`: the equivalent priors suffice.
* `IsPriorSet.robustDualValue_lt_top`: the robust dual value is finite for `AE(U) < 1`.
* `IsPriorSet.robustUtilityValue_eq_iInf_dualUtilityValue_equivalent`: conjugacy with the dual value
  over the equivalent priors.
* `isPriorSet_mixtureSet`, `exists_robustUtilityValue_range_eq`: finitely many models.
* `isPriorSet_iff`: the assumptions on the priors in terms of null events.
* `exists_absolutelyContinuous_of_forall_measure_eq_zero`: the existence of an equivalent prior.

## References

* [A. Schied and C.-T. Wu, *Duality theory for optimal investments under model
  uncertainty*][SchiedWu2005], Assumption 2.1 and Example 2.5

## Tags

robust utility maximisation, model uncertainty, ambiguity, multiple priors, least favourable
measure, minimax, convex duality, MSC 91G10, MSC 91B16, MSC 91B06, MSC 90C25, JEL G11, JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {C D : Set (Ω → ℝ)}
  {𝒬 : Set (Measure Ω)} {U : ℝ → ℝ} {x y : ℝ}

/-! ### Null events of a set of priors -/

/-- A closed convex set of probability densities contains a countable mixture of each sequence, so
an element which is positive where some element of the sequence is. -/
private theorem exists_mem_forall_pos {𝒵 : Set (Ω → ℝ)} (hsub : 𝒵 ⊆ nonnegL0 P)
    (hint : ∀ Z ∈ 𝒵, ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = 1) (hconv : Convex ℝ 𝒵)
    (hclosed : ∀ (Z : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, Z n ∈ 𝒵) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (f ω))) → f ∈ 𝒵)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Z n ∈ 𝒵) :
    ∃ Y ∈ 𝒵, ∀ᵐ ω ∂P, ∀ n, 0 < Z n ω → 0 < Y ω := by
  have h0 : ∀ᵐ ω ∂P, ∀ n, 0 ≤ Z n ω := ae_all_iff.2 fun n ↦ (hsub (hZ n)).2
  -- the partial sums, with the missing weight on the first element
  let S : ℕ → Ω → ℝ := fun n ω ↦
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) * Z i ω + (1 / 2 : ℝ) ^ n * Z 0 ω
  have hS (n) : S n ∈ 𝒵 := by
    have hw (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) + (1 / 2 : ℝ) ^ n = 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        refine Eq.trans ?_ ih
        rw [Finset.sum_range_succ]
        ring
    have h1 := hconv.sum_mem (t := Finset.range (n + 1))
      (w := fun i ↦ if i = n then (1 / 2 : ℝ) ^ n else (1 / 2 : ℝ) ^ (i + 1))
      (z := fun i ↦ if i = n then Z 0 else Z i) (fun i _ ↦ by positivity) (by
        refine Eq.trans ?_ (hw n)
        rw [Finset.sum_range_succ, ite_eq_left rfl]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_range.1 hi).ne)
      (fun i _ ↦ by split_ifs; exacts [hZ 0, hZ i])
    convert h1 using 1
    ext ω
    rw [Finset.sum_range_succ, Pi.add_apply, Finset.sum_apply]
    simp only [S, ite_true, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.1 hi).ne]
  have hfin : ∀ᵐ ω ∂P, ∑' i, ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1) * Z i ω) < ∞ := by
    have hm (i : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1) * Z i ω)) P :=
      ((hsub (hZ i)).1.const_mul _).ennreal_ofReal
    refine ae_lt_top' (.tsum hm) ?_
    rw [lintegral_tsum hm]
    have h1 (i : ℕ) : ∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1) * Z i ω) ∂P =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) := by
      simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (1 / 2) ^ (i + 1) by positivity)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint _ (hZ i), mul_one]
    simp_rw [h1]
    exact (((summable_nat_add_iff 1).2 summable_geometric_two).tsum_ofReal_ne_top)
  have hsum : ∀ᵐ ω ∂P, Summable fun i ↦ (1 / 2 : ℝ) ^ (i + 1) * Z i ω := by
    filter_upwards [h0, hfin] with ω h1 h2
    refine (ENNReal.summable_toReal h2.ne).congr fun i ↦ ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) (h1 i))
  refine ⟨fun ω ↦ ∑' i, (1 / 2 : ℝ) ^ (i + 1) * Z i ω, hclosed S _ hS ?_, ?_⟩
  · filter_upwards [hsum] with ω hω
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (Z 0 ω)
    rw [zero_mul] at h1
    simpa only [add_zero] using hω.hasSum.tendsto_sum_nat.add h1
  · filter_upwards [h0, hsum] with ω h1 h2 n hn
    exact h2.tsum_pos (fun i ↦ mul_nonneg (by positivity) (h1 i)) n (mul_pos (by positivity) hn)

/-- For a nonempty convex set of probability measures `Q ≪ P` with closed densities: if every event
which is null under all of them is null under `P`, one of them is equivalent to `P`. -/
theorem exists_absolutelyContinuous_of_forall_measure_eq_zero [IsFiniteMeasure P]
    (hne : 𝒬.Nonempty) (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (hac : ∀ Q ∈ 𝒬, Q ≪ P)
    (hconv : Convex ℝ≥0∞ 𝒬)
    (hclosed : ∀ (Z : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, Z n ∈ lawDensities P 𝒬) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (f ω))) → f ∈ lawDensities P 𝒬)
    (hnull : ∀ A, MeasurableSet A → (∀ Q ∈ 𝒬, Q A = 0) → P A = 0) : ∃ Q ∈ 𝒬, P ≪ Q := by
  -- the largest event on which the density of some prior is positive
  obtain ⟨B, ⟨hB, Z, hZ, hBZ⟩, hmax⟩ := exists_mem_forall_ae_le (μ := P)
    (𝒮 := {B | MeasurableSet B ∧ ∃ Z ∈ lawDensities P 𝒬, ∀ᵐ ω ∂P, ω ∈ B → 0 < Z ω})
    (by
      obtain ⟨Q, hQ⟩ := hne
      have := hprob Q hQ
      obtain ⟨Z, hZ, -⟩ := exists_mem_lawDensities hQ (hac Q hQ)
      exact ⟨∅, .empty, Z, hZ, by simp⟩)
    (fun _ h ↦ h.1) fun B hB ↦ by
      choose hBm Z hZ hBZ using hB
      obtain ⟨Y, hY, hpos⟩ := exists_mem_forall_pos lawDensities_subset
        (fun Z hZ ↦ lintegral_eq_one_of_mem_lawDensities hprob hZ) (convex_lawDensities hconv)
        hclosed hZ
      refine ⟨.iUnion hBm, Y, hY, ?_⟩
      filter_upwards [hpos, ae_all_iff.2 hBZ] with ω h1 h2 h3
      obtain ⟨n, hn⟩ := mem_iUnion.1 h3
      exact h1 n (h2 n hn)
  have hBc : P Bᶜ = 0 := hnull _ hB.compl fun Q hQ ↦ by
    have := hprob Q hQ
    obtain ⟨Y, hY, rfl⟩ := exists_mem_lawDensities hQ (hac Q hQ)
    have hYm := hY.1.1
    have h1 : {ω | 0 < hYm.mk Y ω} ≤ᵐ[P] B :=
      hmax _ ⟨measurableSet_lt measurable_const hYm.measurable_mk, Y, hY, by
        filter_upwards [hYm.ae_eq_mk] with ω h1 h2
        exact h1 ▸ h2⟩
    rw [withDensity_apply _ hB.compl, lintegral_eq_zero_iff' hYm.ennreal_ofReal.restrict]
    refine (ae_restrict_iff' hB.compl).2 ?_
    filter_upwards [h1, hYm.ae_eq_mk] with ω h2 h3 h4
    refine ENNReal.ofReal_eq_zero.2 (not_lt.1 fun h5 ↦ h4 (h2 ?_))
    exact h3 ▸ h5
  refine ⟨_, hZ.2, withDensity_absolutelyContinuous' hZ.1.1.ennreal_ofReal ?_⟩
  filter_upwards [hBZ, measure_eq_zero_iff_ae_notMem.1 hBc] with ω h1 h2
  exact (ENNReal.ofReal_pos.2 (h1 (not_not.1 h2))).ne'

/-- **The assumptions on a set of priors as in the paper of Schied and Wu** (Assumption 2.1). For a
finite nonzero measure `P`, a set of measures is a set of priors if and only if it is a convex set
of probability measures, its densities with respect to `P` are closed in probability, and an event
is null under `P` exactly if it is null under all of them. -/
theorem isPriorSet_iff [IsFiniteMeasure P] [NeZero P] : IsPriorSet P 𝒬 ↔
    (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧ Convex ℝ≥0∞ 𝒬 ∧
    (∀ (Z : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, Z n ∈ lawDensities P 𝒬) →
      TendstoInMeasure P Z atTop f → f ∈ lawDensities P 𝒬) ∧
    ∀ A, MeasurableSet A → (P A = 0 ↔ ∀ Q ∈ 𝒬, Q A = 0) := by
  rw [← forall_tendsto_ae_iff_forall_tendstoInMeasure lawDensities_subset]
  refine ⟨fun h ↦ ?_, fun ⟨hprob, hconv, hclosed, hnull⟩ ↦ ?_⟩
  · obtain ⟨Q, hQ, hPQ⟩ := h.exists_absolutelyContinuous
    exact ⟨h.isProbabilityMeasure, h.convex, h.closed, fun A _ ↦
      ⟨fun hA R hR ↦ h.absolutelyContinuous R hR hA, fun hA ↦ hPQ (hA Q hQ)⟩⟩
  · have hne : 𝒬.Nonempty := by
      by_contra h
      exact NeZero.ne P
        (Measure.measure_univ_eq_zero.1 ((hnull univ .univ).2 fun Q hQ ↦ (h ⟨Q, hQ⟩).elim))
    have hac (Q) (hQ : Q ∈ 𝒬) : Q ≪ P := .mk fun A hA h0 ↦ (hnull A hA).1 h0 Q hQ
    exact ⟨hprob, hac, hconv, hclosed, exists_absolutelyContinuous_of_forall_measure_eq_zero hne
      hprob hac hconv hclosed fun A hA ↦ (hnull A hA).2⟩

/-! ### Mixtures of two measures -/

/-- The primal value is convex in the measure where it is finite. -/
private theorem primalUtilityValue_add_smul_le {μ ν : Measure Ω} {s t p q : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hp : primalUtilityValue μ U C x ≤ p) (hq : primalUtilityValue ν U C x ≤ q) :
    primalUtilityValue (ENNReal.ofReal s • μ + ENNReal.ofReal t • ν) U C x ≤
      ((s * p + t * q : ℝ) : EReal) := by
  refine iSup₂_le fun g hg ↦ ?_
  rw [erealIntegral_add_measure, erealIntegral_smul_measure ENNReal.ofReal_ne_top,
    erealIntegral_smul_measure ENNReal.ofReal_ne_top, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hs, max_eq_left ht]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((le_primalUtilityValue hg x).trans hp) (EReal.coe_nonneg.2 hs))
    (mul_le_mul_of_nonneg_left ((le_primalUtilityValue hg x).trans hq) (EReal.coe_nonneg.2 ht))

namespace IsPriorSet

/-! ### Minimax and the least favourable prior -/

section Minimax

variable [IsProbabilityMeasure P] (h𝒬 : IsPriorSet P 𝒬) (hCD : IsUtilityDualPair P C D)
  (hU : IsInadaUtility U)
include h𝒬 hCD hU

/-- **A least favourable prior exists**: for some `Q` in the set, `u(x) = u_Q(x)`. The investor who
fears every prior of the set reaches the same value as the one who believes in `Q`. No finiteness is
assumed. The theorem does not say that `Q` is equivalent to `P`; for this see Example 2.5 of Schied
and Wu. -/
theorem exists_robustUtilityValue_eq (hx : 0 < x) :
    ∃ Q ∈ 𝒬, robustUtilityValue 𝒬 U C x = primalUtilityValue Q U C x := by
  rcases eq_top_or_lt_top (robustUtilityValue 𝒬 U C x) with h | h
  · obtain ⟨Q, hQ⟩ := h𝒬.exists_mem
    exact ⟨Q, hQ, (robustUtilityValue_le hQ U C x).antisymm (h ▸ le_top)⟩
  · obtain ⟨p, hp, heq⟩ := h𝒬.exists_robustUtilityValue_eq_add hCD hU ⟨x, hx, h⟩ hx
    obtain ⟨Q, hQ, hv⟩ := h𝒬.exists_robustDualValue_eq_dualUtilityValue hCD hU hp
    have := h𝒬.isProbabilityMeasure Q hQ
    refine ⟨Q, hQ, (robustUtilityValue_le hQ U C x).antisymm ?_⟩
    rw [heq, hv]
    exact hCD.primalUtilityValue_le_add_of_absolutelyContinuous (h𝒬.absolutelyContinuous Q hQ)
      hx hp

/-- **Minimax**: `sup_g inf_Q E_Q[U(x g)] = inf_Q sup_g E_Q[U(x g)]`, the supremum over `C` and the
infimum over the priors. No finiteness is assumed. -/
theorem robustUtilityValue_eq_iInf_primalUtilityValue (hx : 0 < x) :
    robustUtilityValue 𝒬 U C x = ⨅ Q ∈ 𝒬, primalUtilityValue Q U C x := by
  refine le_antisymm (le_iInf₂ fun Q hQ ↦ robustUtilityValue_le hQ U C x) ?_
  obtain ⟨Q, hQ, h⟩ := h𝒬.exists_robustUtilityValue_eq hCD hU hx
  exact iInf₂_le_of_le Q hQ h.ge

/-! ### Restriction to the equivalent priors -/

omit [IsProbabilityMeasure P] hCD hU in
/-- The mixture of a prior with an equivalent one is an equivalent prior. -/
private theorem mix_mem {Q₀ : Measure Ω} (hQ : Q ∈ 𝒬) (hQ₀ : Q₀ ∈ 𝒬) (hPQ₀ : P ≪ Q₀) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    ENNReal.ofReal (1 - t) • Q + ENNReal.ofReal t • Q₀ ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q} := by
  refine ⟨h𝒬.convex hQ hQ₀ zero_le zero_le ?_, hPQ₀.trans ?_⟩
  · rw [← ENNReal.ofReal_add (sub_nonneg.2 ht1.le) ht0.le, sub_add_cancel, ENNReal.ofReal_one]
  · rw [add_comm]
    exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 ht0).ne').add_right _

omit [IsProbabilityMeasure P] hCD hU in
/-- Let a function of the measure lie below the chord on the mixtures of a prior with an equivalent
one. Then its infimum over the equivalent priors is at most the value of the chord at the prior. -/
private theorem iInf_equivalent_le {F : Measure Ω → EReal} {Q₀ : Measure Ω} (hQ : Q ∈ 𝒬)
    (hQ₀ : Q₀ ∈ 𝒬) (hPQ₀ : P ≪ Q₀) {p q : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → F (ENNReal.ofReal (1 - t) • Q + ENNReal.ofReal t • Q₀) ≤
      (((1 - t) * p + t * q : ℝ) : EReal)) :
    ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, F Q ≤ p := by
  have h1 : Tendsto (fun t : ℝ ↦ (((1 - t) * p + t * q : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (p : EReal)) :=
    ((continuous_coe_real_ereal.comp (by fun_prop :
      Continuous fun t : ℝ ↦ (1 - t) * p + t * q)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    using iInf₂_le_of_le _ (h𝒬.mix_mem hQ hQ₀ hPQ₀ ht.1 ht.2) (h t ht.1 ht.2)

/-- **The equivalent priors suffice.** If some equivalent prior has a finite value somewhere, the
robust value is the infimum of the values under the priors with the null sets of `P`. -/
theorem robustUtilityValue_eq_iInf_equivalent
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ primalUtilityValue Q U C x < ⊤) (hx : 0 < x) :
    robustUtilityValue 𝒬 U C x = ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, primalUtilityValue Q U C x := by
  refine le_antisymm (le_iInf₂ fun Q hQ ↦ robustUtilityValue_le hQ.1 U C x) ?_
  obtain ⟨Q₀, hQ₀, hPQ₀, hfin⟩ := hfin
  have := h𝒬.isProbabilityMeasure Q₀ hQ₀
  have hpair := hCD.of_equivalent (h𝒬.absolutelyContinuous Q₀ hQ₀) hPQ₀
  have hc := hpair.coe_toReal_primalUtilityValue hU hfin hx
  obtain ⟨Q, hQ, h⟩ := h𝒬.exists_robustUtilityValue_eq hCD hU hx
  have hfin' : ∃ x, 0 < x ∧ robustUtilityValue 𝒬 U C x < ⊤ := ⟨x, hx,
    (robustUtilityValue_le hQ₀ U C x).trans_lt (hpair.primalUtilityValue_lt_top hU hfin hx)⟩
  have hb := h𝒬.coe_toReal_robustUtilityValue hCD hU hfin' hx
  rw [← hb]
  exact h𝒬.iInf_equivalent_le hQ hQ₀ hPQ₀ fun t ht0 ht1 ↦
    primalUtilityValue_add_smul_le (sub_nonneg.2 ht1.le) ht0.le (hb.trans h).ge hc.ge

omit [IsProbabilityMeasure P] hU in
/-- A finite dual value under a prior bounds the values under this prior by an affine function. -/
private theorem exists_primalUtilityValue_le [SigmaFinite P] (hQ : Q ∈ 𝒬) (hy : 0 < y)
    (hlt : dualUtilityValue Q U (polarL0 Q C) y < ⊤) :
    ∃ r : ℝ, dualUtilityValue Q U (polarL0 Q C) y = r ∧
      ∀ x, 0 < x → primalUtilityValue Q U C x ≤ ((r + x * y : ℝ) : EReal) := by
  have := h𝒬.isProbabilityMeasure Q hQ
  have hQP := h𝒬.absolutelyContinuous Q hQ
  have h1 := (hCD.of_absolutelyContinuous hQP).coe_toReal_dualUtilityValue hy hlt
  refine ⟨_, h1.symm, fun x hx ↦ ?_⟩
  rw [EReal.coe_add, h1]
  exact hCD.primalUtilityValue_le_add_of_absolutelyContinuous hQP hx hy

/-- The equivalent priors suffice for the dual value at `y`, if some equivalent prior has a finite
dual value at `y`. -/
theorem robustDualValue_eq_iInf_equivalent
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ dualUtilityValue Q U (polarL0 Q C) y < ⊤) (hy : 0 < y) :
    robustDualValue 𝒬 U C y =
      ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, dualUtilityValue Q U (polarL0 Q C) y := by
  refine le_antisymm (le_iInf₂ fun Q hQ ↦ robustDualValue_le hQ.1 U C y) ?_
  obtain ⟨Q₀, hQ₀, hPQ₀, hfin⟩ := hfin
  obtain ⟨Q, hQ, h⟩ := h𝒬.exists_robustDualValue_eq_dualUtilityValue hCD hU hy
  obtain ⟨c, -, hcx⟩ := h𝒬.exists_primalUtilityValue_le hCD hQ₀ hy hfin
  obtain ⟨b, hb, hbx⟩ := h𝒬.exists_primalUtilityValue_le hCD hQ hy
    (h ▸ (robustDualValue_le hQ₀ U C y).trans_lt hfin)
  rw [h, hb]
  refine h𝒬.iInf_equivalent_le hQ hQ₀ hPQ₀ (q := c) fun t ht0 ht1 ↦ ?_
  have hR := h𝒬.mix_mem hQ hQ₀ hPQ₀ ht0 ht1
  have := h𝒬.isProbabilityMeasure _ hR.1
  rw [(hCD.of_equivalent (h𝒬.absolutelyContinuous _ hR.1) hR.2).dualUtilityValue_eq_iSup hU hy]
  refine iSup₂_le fun x hx ↦ ?_
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  refine (primalUtilityValue_add_smul_le (sub_nonneg.2 ht1.le) ht0.le (hbx x hx)
    (hcx x hx)).trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
  ring

/-- Let the value under some equivalent prior be finite somewhere, and let the robust dual value be
finite at some `z < y`. Then some equivalent prior has a finite dual value at `y`. -/
private theorem exists_equivalent_dualUtilityValue_lt_top
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ primalUtilityValue Q U C x < ⊤) {z : ℝ} (hz : 0 < z)
    (hzy : z < y) (hv : robustDualValue 𝒬 U C z < ⊤) :
    ∃ Q ∈ 𝒬, P ≪ Q ∧ dualUtilityValue Q U (polarL0 Q C) y < ⊤ := by
  obtain ⟨Q₀, hQ₀, hPQ₀, hfin⟩ := hfin
  have := h𝒬.isProbabilityMeasure Q₀ hQ₀
  obtain ⟨w, hw, hw'⟩ := (hCD.of_equivalent (h𝒬.absolutelyContinuous Q₀ hQ₀)
    hPQ₀).exists_forall_dualUtilityValue_lt_top hU hfin
  obtain ⟨Q, hQ, h⟩ := h𝒬.exists_robustDualValue_eq_dualUtilityValue hCD hU hz
  obtain ⟨b, -, hb⟩ := h𝒬.exists_primalUtilityValue_le hCD hQ hz (h ▸ hv)
  obtain ⟨c, -, hc⟩ := h𝒬.exists_primalUtilityValue_le hCD hQ₀ hw (hw' w le_rfl)
  -- a small weight `t` of `Q₀`, with `(1 - t) z + t w ≤ y`
  have hd := sub_pos.2 hzy
  have ht0 : 0 < (y - z) / (y - z + w) := by positivity
  have ht1 : (y - z) / (y - z + w) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have htw : (y - z) / (y - z + w) * w ≤ y - z := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set t := (y - z) / (y - z + w)
  have hR := h𝒬.mix_mem hQ hQ₀ hPQ₀ ht0 ht1
  refine ⟨_, hR.1, hR.2, ?_⟩
  have := h𝒬.isProbabilityMeasure _ hR.1
  rw [(hCD.of_equivalent (h𝒬.absolutelyContinuous _ hR.1) hR.2).dualUtilityValue_eq_iSup hU
    (hz.trans hzy)]
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_) (EReal.coe_lt_top ((1 - t) * b + t * c))
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  refine (primalUtilityValue_add_smul_le (sub_nonneg.2 ht1.le) ht0.le (hb x hx)
    (hc x hx)).trans (EReal.coe_le_coe_iff.2 ?_)
  have h1 : (1 - t) * z + t * w ≤ y := by linarith [mul_pos ht0 hz]
  linarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hx)]

/-- The equivalent priors suffice for the dual value at `y`, if some equivalent prior has a finite
value for some wealth and the robust dual value is finite at some `z < y`. -/
theorem robustDualValue_eq_iInf_equivalent_of_lt
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ primalUtilityValue Q U C x < ⊤) {z : ℝ} (hz : 0 < z)
    (hzy : z < y) (hv : robustDualValue 𝒬 U C z < ⊤) :
    robustDualValue 𝒬 U C y =
      ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, dualUtilityValue Q U (polarL0 Q C) y :=
  h𝒬.robustDualValue_eq_iInf_equivalent hCD hU
    (h𝒬.exists_equivalent_dualUtilityValue_lt_top hCD hU hfin hz hzy hv) (hz.trans hzy)

/-- **The robust value is the conjugate of the dual value over the equivalent priors**, if the value
under some equivalent prior is finite somewhere. No condition on the asymptotic elasticity is
assumed. -/
theorem robustUtilityValue_eq_iInf_dualUtilityValue_equivalent
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ primalUtilityValue Q U C x < ⊤) (hx : 0 < x) :
    robustUtilityValue 𝒬 U C x = ⨅ y ∈ Ioi (0 : ℝ),
      ((⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, dualUtilityValue Q U (polarL0 Q C) y) +
        ((x * y : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf₂ fun y hy ↦ ?_) ?_
  · refine (h𝒬.robustUtilityValue_le_add hCD hx hy).trans (add_le_add_left ?_ _)
    exact le_iInf₂ fun Q hQ ↦ robustDualValue_le hQ.1 U C y
  · rw [h𝒬.robustUtilityValue_eq_iInf_equivalent hCD hU hfin hx]
    refine le_iInf₂ fun Q hQ ↦ ?_
    have := h𝒬.isProbabilityMeasure Q hQ.1
    rw [(hCD.of_equivalent (h𝒬.absolutelyContinuous Q hQ.1) hQ.2).primalUtilityValue_eq_iInf hU hx]
    exact iInf₂_mono fun y _ ↦ add_le_add_left (iInf₂_le Q hQ) _

/-- With `AE(U) < 1` and a finite value for one equivalent prior, the robust dual value is finite
everywhere. -/
theorem robustDualValue_lt_top (hAE : asymptoticElasticity U < 1)
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ primalUtilityValue Q U C x < ⊤) (hy : 0 < y) :
    robustDualValue 𝒬 U C y < ⊤ := by
  obtain ⟨Q, hQ, hPQ, hfin⟩ := hfin
  have := h𝒬.isProbabilityMeasure Q hQ
  exact (robustDualValue_le hQ U C y).trans_lt ((hCD.of_equivalent
    (h𝒬.absolutelyContinuous Q hQ) hPQ).dualUtilityValue_lt_top hU hAE hfin hy)

/-- With `AE(U) < 1` and a finite value for one equivalent prior, the robust dual value is the
infimum of the dual values under the priors with the null sets of `P`, at every `y > 0`. -/
theorem robustDualValue_eq_iInf_equivalent_of_asymptoticElasticity_lt_one
    (hAE : asymptoticElasticity U < 1)
    (hfin : ∃ Q ∈ 𝒬, P ≪ Q ∧ ∃ x, 0 < x ∧ primalUtilityValue Q U C x < ⊤) (hy : 0 < y) :
    robustDualValue 𝒬 U C y =
      ⨅ Q ∈ {Q | Q ∈ 𝒬 ∧ P ≪ Q}, dualUtilityValue Q U (polarL0 Q C) y := by
  obtain ⟨Q, hQ, hPQ, hfin⟩ := hfin
  have := h𝒬.isProbabilityMeasure Q hQ
  exact h𝒬.robustDualValue_eq_iInf_equivalent hCD hU ⟨Q, hQ, hPQ, (hCD.of_equivalent
    (h𝒬.absolutelyContinuous Q hQ) hPQ).dualUtilityValue_lt_top hU hAE hfin hy⟩ hy

end Minimax

end IsPriorSet

/-! ### Finitely many models -/

/-- The mixtures `∑ i, w i R i` of finitely many measures, with weights `w i ≥ 0` of sum one. -/
noncomputable def mixtureSet {ι : Type*} [Fintype ι] (R : ι → Measure Ω) : Set (Measure Ω) :=
  (fun w : ι → ℝ≥0∞ ↦ ∑ i, w i • R i) '' {w | ∑ i, w i = 1}

section Finite

variable {ι : Type*} [Fintype ι] {R : ι → Measure Ω}

/-- Each of the measures is a mixture. -/
theorem mem_mixtureSet (R : ι → Measure Ω) (i : ι) : R i ∈ mixtureSet R := by
  classical
  refine ⟨Pi.single i 1, by simp, ?_⟩
  simp [Pi.single_apply, ite_smul]

/-- The integral in `EReal` under a mixture is at least the smallest integral under the measures. -/
theorem iInf_le_erealIntegral_sum {w : ι → ℝ≥0∞} (hw : ∑ i, w i = 1) (f : Ω → EReal) :
    ⨅ i, erealIntegral (R i) f ≤ erealIntegral (∑ i, w i • R i) f := by
  have key (s : Finset ι) : ((∑ i ∈ s, w i : ℝ≥0∞) : EReal) * ⨅ i, erealIntegral (R i) f ≤
      erealIntegral (∑ i ∈ s, w i • R i) f := by
    induction s using Finset.cons_induction with
    | empty => simp [erealIntegral]
    | cons i s hi ih =>
      have hwi : w i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
        (hw ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
      rw [Finset.sum_cons, Finset.sum_cons, erealIntegral_add_measure,
        erealIntegral_smul_measure hwi, EReal.coe_ennreal_add, EReal.right_distrib_of_nonneg
          (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (iInf_le _ i) (EReal.coe_ennreal_nonneg _)) ih
  simpa [hw] using key Finset.univ

/-- Doubt about finitely many models is doubt about their mixtures: the worst expectation is the
same. -/
theorem iInf_erealIntegral_mixtureSet (R : ι → Measure Ω) (f : Ω → EReal) :
    ⨅ Q ∈ mixtureSet R, erealIntegral Q f = ⨅ Q ∈ range R, erealIntegral Q f := by
  refine le_antisymm (le_iInf₂ ?_) (le_iInf₂ ?_)
  · rintro _ ⟨i, rfl⟩
    exact iInf₂_le (R i) (mem_mixtureSet R i)
  · rintro _ ⟨w, hw, rfl⟩
    rw [iInf_range]
    exact iInf_le_erealIntegral_sum hw f

/-- **The mixtures of finitely many models are a set of priors**, if the models are probability
measures `R i ≪ P` and an event which is null under all of them is null under `P`. -/
theorem isPriorSet_mixtureSet [IsFiniteMeasure P] [Nonempty ι]
    (hR : ∀ i, IsProbabilityMeasure (R i)) (hRP : ∀ i, R i ≪ P)
    (hnull : ∀ A, MeasurableSet A → (∀ i, R i A = 0) → P A = 0) : IsPriorSet P (mixtureSet R) := by
  have hprob : ∀ Q ∈ mixtureSet R, IsProbabilityMeasure Q := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨by simpa using hw⟩
  have hac : ∀ Q ∈ mixtureSet R, Q ≪ P := by
    rintro _ ⟨w, -, rfl⟩
    exact .mk fun A _ hA ↦ by simp [hRP _ hA]
  have hconv : Convex ℝ≥0∞ (mixtureSet R) :=
    Convex.is_linear_image (fun v hv w hw a b _ _ hab ↦ by
      have hv : ∑ i, v i = 1 := hv
      have hw : ∑ i, w i = 1 := hw
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv, hw, hab])
      ⟨fun v w ↦ by simp [add_smul, Finset.sum_add_distrib],
        fun c w ↦ by simp [mul_smul, Finset.smul_sum]⟩
  have hclosed : ∀ (Z : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, Z n ∈ lawDensities P (mixtureSet R)) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (f ω))) → f ∈ lawDensities P (mixtureSet R) := by
    -- the weights have a convergent subsequence, and the density is linear in the weights
    intro Z f hZ hf
    choose Y hY hYR using fun i ↦ exists_mem_lawDensities (mem_singleton (R i)) (hRP i)
    have hY0 : ∀ᵐ ω ∂P, ∀ i, 0 ≤ Y i ω := ae_all_iff.2 fun i ↦ (hY i).1.2
    have htop {w : ι → ℝ≥0∞} (hw : ∑ i, w i = 1) (i) : w i ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (hw ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    have hden {w : ι → ℝ≥0∞} (hw : ∑ i, w i = 1) :
        (fun ω ↦ ∑ i, (w i).toReal * Y i ω) ∈ nonnegL0 P ∧
          P.withDensity (fun ω ↦ ENNReal.ofReal (∑ i, (w i).toReal * Y i ω)) =
            ∑ i, w i • R i := by
      refine ⟨⟨Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY i).1.1.const_mul _, ?_⟩, ?_⟩
      · filter_upwards [hY0] with ω h
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (h i)
      · ext s hs
        rw [withDensity_apply _ hs, sum_apply]
        simp only [smul_apply, smul_eq_mul]
        calc ∫⁻ ω in s, ENNReal.ofReal (∑ i, (w i).toReal * Y i ω) ∂P
            = ∫⁻ ω in s, ∑ i, w i * ENNReal.ofReal (Y i ω) ∂P := by
              refine lintegral_congr_ae (ae_restrict_of_ae ?_)
              filter_upwards [hY0] with ω h
              rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (h i)]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop hw i)]
          _ = ∑ i, w i * R i s := by
              rw [lintegral_finsetSum' _ fun i _ ↦
                ((hY i).1.1.ennreal_ofReal.const_mul _).restrict]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [lintegral_const_mul' _ _ (htop hw i), ← withDensity_apply _ hs, hYR i]
    have hcomp : IsCompact {w : ι → ℝ≥0∞ | ∑ i, w i = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).isCompact
    choose w hw hwZ using fun n ↦ (hZ n).2
    obtain ⟨r, hr, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hw
    have hZae (n) : Z n =ᵐ[P] fun ω ↦ ∑ i, (w n i).toReal * Y i ω := by
      have h3 := (hden (hw n)).2.trans (hwZ n)
      have h4 := (withDensity_eq_iff_of_sigmaFinite (hden (hw n)).1.1.ennreal_ofReal
        (hZ n).1.1.ennreal_ofReal).1 h3
      filter_upwards [h4, (hden (hw n)).1.2, (hZ n).1.2] with ω h5 h6 h7
      exact ((ENNReal.ofReal_eq_ofReal_iff h6 h7).1 h5).symm
    have hfae : f =ᵐ[P] fun ω ↦ ∑ i, (r i).toReal * Y i ω := by
      filter_upwards [hf, ae_all_iff.2 hZae] with ω h3 h4
      refine tendsto_nhds_unique (h3.comp hφ.tendsto_atTop) ?_
      refine Tendsto.congr (fun n ↦ (h4 (φ n)).symm) ?_
      exact tendsto_finsetSum _ fun i _ ↦ ((ENNReal.tendsto_toReal (htop hr i)).comp
        (tendsto_pi_nhds.1 hlim i)).mul_const _
    refine ⟨⟨(hden hr).1.1.congr hfae.symm, (hden hr).1.2.trans hfae.symm.le⟩, r, hr, ?_⟩
    exact ((withDensity_congr_ae (hfae.mono fun ω h ↦ by simp only [h])).trans (hden hr).2).symm
  exact ⟨hprob, hac, hconv, hclosed, exists_absolutelyContinuous_of_forall_measure_eq_zero
    ⟨_, mem_mixtureSet R (Classical.arbitrary ι)⟩ hprob hac hconv hclosed fun A hA h ↦
      hnull A hA fun i ↦ h _ (mem_mixtureSet R i)⟩

/-- **Finitely many models.** Let `R i` be finitely many probability measures `R i ≪ P` such that an
event which is null under all of them is null under `P`. The robust value for these models is the
value under one of their mixtures. No finiteness is assumed. -/
theorem exists_robustUtilityValue_range_eq [IsProbabilityMeasure P] [Nonempty ι]
    (hR : ∀ i, IsProbabilityMeasure (R i)) (hRP : ∀ i, R i ≪ P)
    (hnull : ∀ A, MeasurableSet A → (∀ i, R i A = 0) → P A = 0) (hCD : IsUtilityDualPair P C D)
    (hU : IsInadaUtility U) (hx : 0 < x) :
    ∃ Q ∈ mixtureSet R, robustUtilityValue (range R) U C x = primalUtilityValue Q U C x := by
  obtain ⟨Q, hQ, h⟩ :=
    (isPriorSet_mixtureSet hR hRP hnull).exists_robustUtilityValue_eq hCD hU hx
  refine ⟨Q, hQ, h ▸ ?_⟩
  simp only [robustUtilityValue, iInf_erealIntegral_mixtureSet]

end Finite

end MathFinLib
