/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Jumps.PoissonPgf
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson random measure and the compensated increment

A *Poisson random measure* `N` of intensity `m` on a measurable space `S` is a random measure such
that the number `N(·, B)` of points in `B` is `Poisson`-distributed with mean `m(B)`, and the
numbers of points in disjoint sets are independent (`IsPoissonRandomMeasure`).

On the time-mark space `[0, ∞) × E` with σ-finite mark-intensity `ν` it is the driving object of
Lévy-driven stochastic calculus (`PoissonRandomMeasure`): the intensity is
`ν̂ := Leb[0,∞) ⊗ ν`, and `N((s, t] × A)` is the number of jumps in `(s, t]` with a mark in `A`. The
*compensated* measure `Ñ(B) := N(B) − ν̂(B)` is the mean-zero, `L²` object one integrates against.

This module defines the two objects and proves the two Poisson moment facts the isometry needs —
`𝔼[N(B)] = ν̂(B)` and `𝔼[N(B)²] = ν̂(B)² + ν̂(B)` — hence `𝔼[Ñ(B)] = 0`, `𝔼[Ñ(B)²] = ν̂(B)`. That
Poisson random measures exist is in `Probability/Jumps/PoissonRandomMeasureExistence`, their Laplace
functional in `Probability/Jumps/PoissonRandomMeasureLaplace`, and the Poisson processes which count
the jumps in `Probability/Jumps/PoissonRandomMeasureCounts`.

Mathlib carries the Poisson law (`poissonMeasure`, `integral_poissonMeasure`)
but *not* its mean or variance; we derive them here from the total-mass identity by a single
index shift (`(n+1)·pmf(n+1) = r·pmf(n)`), with no exp-series differentiation.

## Provenance

The field shape of the structure is consulted from
`cgarryZA/LevyStochCalc` (Apache-2.0), itself a faithful rendering of Applebaum Def. 2.3.1;
the isometry developed on top (see `PoissonCompensatedIsometryAdapted` / `…IntegralL2`) is our
own. LevyStochCalc v0.1.1 also proves the process isometry (`itoLevyIsometry`).

## Main definitions

* `IsPoissonRandomMeasure`: a random measure `N` on any measurable space with
  `N(·, B) ∼ Poisson(m B)`, where `Poisson(∞)` is the point mass at `∞`, and with the counts on
  the sets disjoint from `D` jointly independent of the count on `D`.
* `referenceIntensity`: the product measure `Leb[0, ∞) ⊗ ν` on the time-mark space `ℝ × E`.
* `PoissonRandomMeasure`: a Poisson random measure of this intensity, as an object with its family
  `N ω` of measures on `ℝ × E`.
* `PoissonRandomMeasure.compensated`: the compensated increment `Ñ(B) = N(B) − ν̂(B)`.
* `poissonMeasureENN`: the Poisson law pushed to `ℝ≥0∞`.

## Main results

* `poissonMeasure_integral_id`, `poissonMeasure_integral_sq`: the Poisson mean `r` and second
  moment `r² + r`.
* `PoissonRandomMeasure.measureReal_count_eq_zero`: the probability `exp(-ν̂(B))` of no jump in `B`.
* `compensated_integral_zero`: `𝔼[Ñ(B)] = 0` for measurable `B` of finite intensity.
* `compensated_integral_sq`: `𝔼[Ñ(B)²] = ν̂(B)` for measurable `B` of finite intensity.
* `memLp_compensated`: `Ñ(D) ∈ L²(P)` for measurable `D` of finite intensity.
* `hasLaw_tsum_poissonMeasureENN`: a countable sum of independent Poisson variables is a Poisson
  variable, and the parameters add, if their sum is finite.
* `ae_eq_top_of_hasLaw_poissonMeasureENN_le`: a variable above Poisson variables of arbitrarily
  large mean is almost surely infinite.

## References

* [D. Applebaum, *Lévy Processes and Stochastic Calculus*][Applebaum2009], Definition 2.3.1 and
  Theorem 4.2.3
* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Definition 3.1

## Tags

Poisson random measure, compensated measure, Lévy-driven calculus, mark intensity, Applebaum,
jump measure, MSC 60G55, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ## §1  Moments of the scalar Poisson law (Mathlib gap-fill) -/

/-- The Poisson pmf weight `c_r(n) = e^{-r} · r^n / n!`. Reducible so it folds/unfolds
cheaply against the summand of `integral_poissonMeasure` / `hasSum_one_poissonMeasure`. -/
@[reducible] private noncomputable def pw (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial

/-- The pmf weights sum to one. -/
private theorem hasSum_pw (r : ℝ≥0) : HasSum (pw r) 1 :=
  hasSum_one_poissonMeasure r

/-- **Shift identity** `(n+1)·c_r(n+1) = r·c_r(n)` — the engine of both moments. -/
private theorem pw_succ_mul (r : ℝ≥0) (n : ℕ) :
    ((n : ℝ) + 1) * pw r (n + 1) = (r : ℝ) * pw r n := by
  change ((n : ℝ) + 1) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / (n + 1).factorial)
      = (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial)
  rw [Nat.factorial_succ]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- **First moment sum**: `HasSum (fun n => c_r(n)·n) r`. -/
private theorem hasSum_pw_mul_id (r : ℝ≥0) :
    HasSum (fun n => pw r n * (n : ℝ)) (r : ℝ) := by
  have hshift : HasSum (fun n => pw r (n + 1) * ((n : ℝ) + 1)) (r : ℝ) := by
    have hbase : HasSum (fun n => (r : ℝ) * pw r n) (r : ℝ) := by
      simpa using (hasSum_pw r).mul_left (r : ℝ)
    have hfun : (fun n => pw r (n + 1) * ((n : ℝ) + 1)) = (fun n => (r : ℝ) * pw r n) := by
      funext n; rw [mul_comm (pw r (n + 1)) _, pw_succ_mul r n]
    rw [hfun]; exact hbase
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using hshift

/-- **Poisson mean**: `∫ n, (n : ℝ) ∂poissonMeasure r = r`. -/
theorem poissonMeasure_integral_id (r : ℝ≥0) :
    ∫ n, (n : ℝ) ∂(poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (hasSum_pw_mul_id r).tsum_eq

/-- The mean of the Poisson law of parameter `r` is `r`, as an integral with values in `[0, ∞]`. -/
theorem lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = r := by
  have h := ofReal_integral_eq_lintegral_ofReal (PoissonPgf.integrable_natCast_poissonMeasure r)
    (ae_of_all _ fun n ↦ n.cast_nonneg)
  rw [poissonMeasure_integral_id, ENNReal.ofReal_coe_nnreal] at h
  simpa using h.symm

/-- **Second-moment sum**: `HasSum (fun n => c_r(n)·n²) (r² + r)` — via `n² = n(n-1) + n`,
using the same `(n+1)·c_r(n+1) = r·c_r(n)` shift twice. -/
private theorem hasSum_pw_mul_sq (r : ℝ≥0) :
    HasSum (fun n => pw r n * (n : ℝ) ^ 2) ((r : ℝ) ^ 2 + (r : ℝ)) := by
  have hsum1 : HasSum (fun n => pw r n * (n : ℝ) + pw r n) ((r : ℝ) + 1) := by
    simpa using (hasSum_pw_mul_id r).add (hasSum_pw r)
  have hshift : HasSum (fun n => pw r (n + 1) * ((n : ℝ) + 1) ^ 2) ((r : ℝ) ^ 2 + (r : ℝ)) := by
    have hbase : HasSum (fun n => (r : ℝ) * (pw r n * (n : ℝ) + pw r n))
        ((r : ℝ) ^ 2 + (r : ℝ)) := by
      have := hsum1.mul_left (r : ℝ)
      have hval : (r : ℝ) * ((r : ℝ) + 1) = (r : ℝ) ^ 2 + (r : ℝ) := by ring
      rwa [hval] at this
    have hfun : (fun n => pw r (n + 1) * ((n : ℝ) + 1) ^ 2)
        = (fun n => (r : ℝ) * (pw r n * (n : ℝ) + pw r n)) := by
      funext n
      have hps := pw_succ_mul r n
      have hexp : pw r (n + 1) * ((n : ℝ) + 1) ^ 2
          = ((n : ℝ) + 1) * (((n : ℝ) + 1) * pw r (n + 1)) := by ring
      rw [hexp, hps]; ring
    rw [hfun]; exact hbase
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using hshift

/-- **Poisson second moment**: `∫ n, (n : ℝ)^2 ∂poissonMeasure r = r^2 + r`. -/
theorem poissonMeasure_integral_sq (r : ℝ≥0) :
    ∫ n, (n : ℝ) ^ 2 ∂(poissonMeasure r) = (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (hasSum_pw_mul_sq r).tsum_eq

/-! ## §2  The Poisson random measure and its compensated increment -/

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]

/-- The Poisson law `Poisson(μ)` pushed to `ℝ≥0∞` (via `ℕ ↪ ℝ≥0∞`) — the law of the
extended-real count `N(·, B)`. -/
noncomputable def poissonMeasureENN (μ : ℝ≥0) : Measure ℝ≥0∞ :=
  (poissonMeasure μ).map (fun n : ℕ => (n : ℝ≥0∞))

/-! ### Sums of independent Poisson variables -/

section Sums

open Set Filter Topology

variable {P : Measure Ω}

/-- The distribution function of the Poisson law on `[0, ∞]`. -/
private lemma poissonMeasureENN_Iic (r : ℝ≥0) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    poissonMeasureENN r (Iic a)
      = ∑ k ∈ Finset.range (⌊a.toNNReal⌋₊ + 1),
          ENNReal.ofReal (Real.exp (-r) * r ^ k / k.factorial) := by
  lift a to ℝ≥0 using ha
  have h : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' Iic (a : ℝ≥0∞) = ↑(Finset.range (⌊a⌋₊ + 1)) := by
    ext n
    simp only [mem_preimage, mem_Iic, Finset.coe_range, mem_Iio, Nat.lt_succ_iff,
      Nat.le_floor_iff (zero_le (a := a)), ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
  rw [poissonMeasureENN, Measure.map_apply (by fun_prop) measurableSet_Iic, h, ENNReal.toNNReal_coe,
    ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun k _ ↦ poissonMeasure_singleton r k

private lemma continuous_poissonMeasureENN_Iic (a : ℝ≥0∞) :
    Continuous fun r : ℝ≥0 ↦ poissonMeasureENN r (Iic a) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have h (r : ℝ≥0) : IsProbabilityMeasure (poissonMeasureENN r) :=
      inferInstanceAs (IsProbabilityMeasure ((poissonMeasure r).map _))
    simp [continuous_const]
  · simp_rw [poissonMeasureENN_Iic _ ha]
    exact continuous_finsetSum _ fun k _ ↦ ENNReal.continuous_ofReal.comp (by fun_prop)

private lemma tendsto_poissonMeasureENN_Iic {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    Tendsto (fun r : ℝ≥0 ↦ poissonMeasureENN r (Iic a)) atTop (𝓝 0) := by
  simp_rw [poissonMeasureENN_Iic _ ha]
  rw [show (0 : ℝ≥0∞) = ∑ k ∈ Finset.range (⌊a.toNNReal⌋₊ + 1), ENNReal.ofReal 0 by simp]
  refine tendsto_finsetSum _ fun k _ ↦ (ENNReal.continuous_ofReal.tendsto 0).comp ?_
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (NNReal.tendsto_coe_atTop.2 tendsto_id)).div_const (k.factorial : ℝ)
  simp only [zero_div] at h
  exact h.congr fun r ↦ by simp [mul_comm]

/-- **A variable above Poisson variables of arbitrarily large mean is infinite.** If `Z i ≤ Y`, the
law of `Z i` is the Poisson law of parameter `Λ i`, and `Λ i → ∞`, then `Y = ∞` almost surely. -/
theorem ae_eq_top_of_hasLaw_poissonMeasureENN_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {Y : Ω → ℝ≥0∞} {Z : ι → Ω → ℝ≥0∞} {Λ : ι → ℝ≥0}
    (hZ : ∀ i, HasLaw (Z i) (poissonMeasureENN (Λ i)) P) (hle : ∀ i ω, Z i ω ≤ Y ω)
    (hΛ : Tendsto Λ l atTop) : ∀ᵐ ω ∂P, Y ω = ⊤ := by
  have h (n : ℕ) : P {ω | Y ω ≤ n} = 0 := by
    refine le_antisymm (ge_of_tendsto' ((tendsto_poissonMeasureENN_Iic
      (ENNReal.natCast_ne_top n)).comp hΛ) fun i ↦ ?_) zero_le
    rw [Function.comp_apply, ← (hZ i).map_eq,
      Measure.map_apply_of_aemeasurable (hZ i).aemeasurable measurableSet_Iic]
    exact measure_mono fun ω hω ↦ (hle i ω).trans hω
  filter_upwards [ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (h n)] with ω hω
  by_contra h1
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h1
  exact hω n hn.le

/-- A finite sum of independent Poisson variables. -/
theorem hasLaw_finsetSum_poissonMeasureENN {ι : Type*} {X : ι → Ω → ℝ≥0∞} {Λ : ι → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (poissonMeasureENN (Λ i)) P) (hind : iIndepFun X P) (F : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ F, X i ω) (poissonMeasureENN (∑ i ∈ F, Λ i)) P := by
  classical
  have := hind.isProbabilityMeasure
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨by fun_prop, ?_⟩
    simp only [Finset.sum_empty, poissonMeasureENN, poissonMeasure_zero]
    rw [Measure.map_dirac' (f := fun n : ℕ ↦ (n : ℝ≥0∞)) (by fun_prop), Measure.map_const]
    simp
  | insert i F hi ih =>
    have h1 : (∑ j ∈ F, X j) = fun ω ↦ ∑ j ∈ F, X j ω := Finset.sum_fn _ _
    have h := (h1 ▸ hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX i).aemeasurable) hi
      ).symm.hasLaw_add_map_cast_poissonMeasure (hX i) ih
    simp only [Finset.sum_insert hi]
    exact h

/-- **A countable sum of independent Poisson variables** is a Poisson variable, and the parameters
add, if their sum is finite. -/
theorem hasLaw_tsum_poissonMeasureENN {ι : Type*} [Countable ι] {X : ι → Ω → ℝ≥0∞} {Λ : ι → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (poissonMeasureENN (Λ i)) P) (hind : iIndepFun X P)
    (hΛ : Summable Λ) : HasLaw (fun ω ↦ ∑' i, X i ω) (poissonMeasureENN (∑' i, Λ i)) P := by
  have := hind.isProbabilityMeasure
  have hS : AEMeasurable (fun ω ↦ ∑' i, X i ω) P := .tsum fun i ↦ (hX i).aemeasurable
  refine ⟨hS, Measure.ext_of_Iic _ _ fun a ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hS measurableSet_Iic]
  have h1 : (fun ω ↦ ∑' i, X i ω) ⁻¹' Iic a = ⋂ F : Finset ι, {ω | ∑ i ∈ F, X i ω ≤ a} := by
    ext ω
    simp [tsum_eq_iSup_sum]
  have h2 := tendsto_measure_iInter_atTop (μ := P)
    (s := fun F : Finset ι ↦ {ω | ∑ i ∈ F, X i ω ≤ a})
    (fun F ↦ (hasLaw_finsetSum_poissonMeasureENN hX hind F).aemeasurable.nullMeasurableSet_preimage
      measurableSet_Iic)
    (fun F F' hF ω (hω : _ ≤ a) ↦ (Finset.sum_le_sum_of_subset hF).trans hω)
    ⟨∅, measure_ne_top _ _⟩
  rw [h1]
  refine tendsto_nhds_unique h2 (((continuous_poissonMeasureENN_Iic a).tendsto _).comp
    hΛ.hasSum |>.congr fun F ↦ ?_)
  have h3 := hasLaw_finsetSum_poissonMeasureENN hX hind F
  rw [Function.comp_apply, ← h3.map_eq, Measure.map_apply_of_aemeasurable h3.aemeasurable
    measurableSet_Iic]
  rfl

end Sums

/-! ### Definition -/

/-- A **Poisson random measure** `N` of intensity `m` on a measurable space `S`, under `P`. The
number `N ω B` of points in a measurable set `B` has the Poisson law of mean `m B`, which is the
point mass at `∞` if `m B = ∞`, and the numbers of points in disjoint sets are independent.

This is the definition of the textbooks, where independence is stated for the numbers of points in
finitely many pairwise disjoint sets (Last and Penrose, Definition 3.1): the two are equivalent
(`isPoissonRandomMeasure_iff_iIndepFun_count`), and an `N` with the textbook properties is one by
`IsPoissonRandomMeasure.of_iIndepFun_count`.

The measures `N ω` are not assumed to be sums of point masses, as they are in that book. For each
`B` of finite intensity the law says that `N ω B` is almost surely a natural number. For the
intensity `dt ⊗ ν` on the time axis with marks in a standard Borel space, where `ν` is σ-finite,
almost every `N ω` is such a sum (`IsPoissonRandomMeasure.ae_exists_eq_count_restrict`).

The intensity is an arbitrary measure. If it is σ-finite, then the field `ae_eq_top` follows from
the others (`IsPoissonRandomMeasure.of_sigmaFinite`), and if it is a countable sum of finite
measures, then such an `N` exists (`exists_isPoissonRandomMeasure`). -/
structure IsPoissonRandomMeasure {S : Type*} [MeasurableSpace S] (N : Ω → Measure S)
    (m : Measure S) (P : Measure Ω) : Prop where
  /-- Each evaluation `ω ↦ N ω B` is measurable. -/
  measurable_eval : ∀ {B : Set S}, MeasurableSet B → Measurable fun ω ↦ N ω B
  /-- The number of points in `B` has the Poisson law of mean `m B`, if `m B` is finite. -/
  poisson_law : ∀ {B : Set S}, MeasurableSet B → m B ≠ ⊤ →
    P.map (fun ω ↦ N ω B) = poissonMeasureENN (m B).toNNReal
  /-- If `m B` is infinite, there are almost surely infinitely many points in `B`. -/
  ae_eq_top : ∀ {B : Set S}, MeasurableSet B → m B = ⊤ → ∀ᵐ ω ∂P, N ω B = ⊤
  /-- **Independent scattering**, in its `σ`-algebra form: the numbers of points in *all* measurable
  sets disjoint from `D`, jointly, are independent of the number of points in `D`. For time-mark
  space this contains both the independence of the counts of disjoint boxes and the independence of
  future and past. -/
  indep_of_disjoint_region : ∀ {D : Set S}, MeasurableSet D →
    Indep (⨆ C ∈ {C : Set S | Disjoint C D ∧ MeasurableSet C},
        MeasurableSpace.comap (fun ω ↦ N ω C) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ N ω D) inferInstance) P

/-- The reference intensity `Leb[0,∞) ⊗ ν` on the time-mark space `ℝ × E`. -/
noncomputable def referenceIntensity (ν : Measure E) : Measure (ℝ × E) :=
  (volume.restrict (Set.Ici (0 : ℝ))).prod ν

instance (ν : Measure E) [SigmaFinite ν] : SigmaFinite (referenceIntensity ν) :=
  inferInstanceAs (SigmaFinite ((volume.restrict (Set.Ici (0 : ℝ))).prod ν))

/-- The reference intensity of a box `(a, b] × A` after the time `0` is `(b - a) ν(A)`. -/
theorem referenceIntensity_box {ν : Measure E} [SigmaFinite ν] {a b : ℝ} (ha : 0 ≤ a) (A : Set E) :
    referenceIntensity ν (Set.Ioc a b ×ˢ A) = ENNReal.ofReal (b - a) * ν A := by
  rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 fun _ (h : _ ∈ Set.Ioc a b) ↦ ha.trans h.1.le, Real.volume_Ioc]

/-- The reference intensity on a box `(0, t] × A` is the product of the restrictions. -/
theorem referenceIntensity_restrict_Ioc_prod (ν : Measure E) [SFinite ν] (t : ℝ) (A : Set E) :
    (referenceIntensity ν).restrict (Set.Ioc 0 t ×ˢ A)
      = (volume.restrict (Set.Ioc 0 t)).prod (ν.restrict A) := by
  rw [referenceIntensity, ← Measure.prod_restrict, Measure.restrict_restrict_of_subset
    (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)]

/-- **Poisson random measure on `[0,∞) × E`** with σ-finite mark-intensity `ν`, over a
probability space `(Ω, P)`: a Poisson random measure of intensity `ν̂ = Leb[0,∞) ⊗ ν` on the
time-mark space. Its properties are those of Applebaum, Def. 2.3.1: `N(·, B)` is
`Poisson(ν̂(B))`-distributed (`poisson_law`), and `N` scatters independently
(`indep_of_disjoint_region`), which unifies disjoint-box independence with past/future increment
independence. Field shape consulted from `cgarryZA/LevyStochCalc` (cited); the isometry built on it
is our own. For every σ-finite `ν` there is one (`exists_poissonRandomMeasure`).

This is the bundled form of `IsPoissonRandomMeasure` for the one intensity `ν̂`. -/
structure PoissonRandomMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [SigmaFinite ν] where
  /-- The family `N ω` of measures on the time-mark space `ℝ × E`. -/
  N : Ω → Measure (ℝ × E)
  /-- It is a Poisson random measure of intensity `Leb[0,∞) ⊗ ν`. -/
  isPoissonRandomMeasure : IsPoissonRandomMeasure N (referenceIntensity ν) P

namespace PoissonRandomMeasure

variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- Each evaluation `ω ↦ N(ω, B)` is measurable. -/
theorem measurable_eval (N : PoissonRandomMeasure P ν) {B : Set (ℝ × E)} (hB : MeasurableSet B) :
    Measurable (fun ω => N.N ω B) :=
  N.isPoissonRandomMeasure.measurable_eval hB

/-- `N(·, B)` has `Poisson(ν̂ B)` law under `P`, for finite-intensity `B`. -/
theorem poisson_law (N : PoissonRandomMeasure P ν) {B : Set (ℝ × E)} (hB : MeasurableSet B)
    (hfin : referenceIntensity ν B ≠ ⊤) :
    P.map (fun ω => N.N ω B) = poissonMeasureENN (referenceIntensity ν B).toNNReal :=
  N.isPoissonRandomMeasure.poisson_law hB hfin

/-- **Independent scattering** (the defining Poisson-random-measure property, Applebaum
Def. 2.3.1(2), in its `σ`-algebra form): the counts `N(·, C)` on *all* measurable regions
`C` disjoint from `D`, jointly, are independent of the count `N(·, D)`. This single property
drives every cross-term of the Itô–Lévy isometry: it subsumes both count-independence on
disjoint boxes (take a two-element family) and past/future increment independence (the past
at `s` lives on `(-∞,s] × E`, disjoint from any future box `(s,t] × A`). -/
theorem indep_of_disjoint_region (N : PoissonRandomMeasure P ν) {D : Set (ℝ × E)}
    (hD : MeasurableSet D) :
    Indep
      (⨆ C ∈ {C : Set (ℝ × E) | Disjoint C D ∧ MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω C) inferInstance)
      (MeasurableSpace.comap (fun ω => N.N ω D) inferInstance) P :=
  N.isPoissonRandomMeasure.indep_of_disjoint_region hD

end PoissonRandomMeasure

/-- The **compensated increment** `Ñ(B) := N(B) − ν̂(B)` (a real number for finite-intensity
`B`) — the mean-zero, `L²` object one integrates against. -/
noncomputable def PoissonRandomMeasure.compensated {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν] (N : PoissonRandomMeasure P ν)
    (B : Set (ℝ × E)) (ω : Ω) : ℝ :=
  (N.N ω B).toReal - (referenceIntensity ν B).toReal

/-- The compensated increment `Ñ(B)` is measurable. -/
theorem PoissonRandomMeasure.measurable_compensated {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν] (N : PoissonRandomMeasure P ν) {B : Set (ℝ × E)}
    (hB : MeasurableSet B) : Measurable (N.compensated B) :=
  ((N.measurable_eval hB).ennreal_toReal).sub measurable_const

/-! ### Compensated-increment moments (transport of the scalar moments through `poisson_law`) -/

/-- Integral against `poissonMeasureENN` reduces to a `ℕ`-integral against `poissonMeasure`. -/
private theorem integral_poissonMeasureENN (μ : ℝ≥0) (g : ℝ≥0∞ → ℝ) (hg : Measurable g) :
    ∫ y, g y ∂(poissonMeasureENN μ) = ∫ n : ℕ, g (n : ℝ≥0∞) ∂(poissonMeasure μ) := by
  unfold poissonMeasureENN
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- **The void probability**: a set `B` of finite intensity contains no jump with probability
`exp(-ν̂(B))`. -/
theorem PoissonRandomMeasure.measureReal_count_eq_zero (N : PoissonRandomMeasure P ν)
    {B : Set (ℝ × E)} (hB : MeasurableSet B) (hfin : referenceIntensity ν B ≠ ⊤) :
    P.real {ω | N.N ω B = 0} = Real.exp (-(referenceIntensity ν B).toReal) := by
  have h : P {ω | N.N ω B = 0} = poissonMeasure (referenceIntensity ν B).toNNReal {0} := by
    have h' := congrArg (fun m : Measure ℝ≥0∞ ↦ m {0}) (N.poisson_law hB hfin)
    simp only [poissonMeasureENN] at h'
    rw [Measure.map_apply (N.measurable_eval hB) (measurableSet_singleton 0),
      Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h'
    have e : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {0} = {0} := by
      ext n
      simp
    rwa [e] at h'
  rw [measureReal_def, h, ← measureReal_def, poissonMeasure_real_singleton,
    ENNReal.coe_toNNReal_eq_toReal]
  simp

/-- Transport `∫ g(N(B)) ∂P` to a Poisson `ℕ`-integral, via the `poisson_law` field. -/
private theorem integral_count_g (N : PoissonRandomMeasure P ν) {B : Set (ℝ × E)}
    (hB : MeasurableSet B) (hfin : referenceIntensity ν B ≠ ⊤)
    (g : ℝ≥0∞ → ℝ) (hg : Measurable g) :
    ∫ ω, g (N.N ω B) ∂P
      = ∫ n : ℕ, g (n : ℝ≥0∞) ∂(poissonMeasure (referenceIntensity ν B).toNNReal) := by
  have h1 : ∫ ω, g (N.N ω B) ∂P = ∫ y, g y ∂(P.map (fun ω => N.N ω B)) :=
    (integral_map (N.measurable_eval hB).aemeasurable hg.aestronglyMeasurable).symm
  rw [h1, N.poisson_law hB hfin, integral_poissonMeasureENN _ _ hg]

/-- **Compensated first moment `HasSum`**: `∑' n, c_r(n)·(n − r) = 0`. -/
private theorem hasSum_pw_compensated (r : ℝ≥0) :
    HasSum (fun n => pw r n * ((n : ℝ) - (r : ℝ))) 0 := by
  have h : HasSum (fun n => pw r n * (n : ℝ) - (r : ℝ) * pw r n) ((r : ℝ) - (r : ℝ) * 1) :=
    (hasSum_pw_mul_id r).sub ((hasSum_pw r).mul_left (r : ℝ))
  rw [show (r : ℝ) - (r : ℝ) * 1 = 0 from by ring] at h
  have hfun : (fun n => pw r n * ((n : ℝ) - (r : ℝ)))
      = (fun n => pw r n * (n : ℝ) - (r : ℝ) * pw r n) := by funext n; ring
  rw [hfun]; exact h

/-- **Compensated second moment `HasSum`**: `∑' n, c_r(n)·(n − r)² = r`. -/
private theorem hasSum_pw_compensated_sq (r : ℝ≥0) :
    HasSum (fun n => pw r n * ((n : ℝ) - (r : ℝ)) ^ 2) (r : ℝ) := by
  have h : HasSum
      (fun n => pw r n * (n : ℝ) ^ 2 - 2 * (r : ℝ) * (pw r n * (n : ℝ)) + (r : ℝ) ^ 2 * pw r n)
      ((r : ℝ) ^ 2 + (r : ℝ) - 2 * (r : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 * 1) :=
    ((hasSum_pw_mul_sq r).sub ((hasSum_pw_mul_id r).mul_left (2 * (r : ℝ)))).add
      ((hasSum_pw r).mul_left ((r : ℝ) ^ 2))
  rw [show (r : ℝ) ^ 2 + (r : ℝ) - 2 * (r : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 * 1 = (r : ℝ) from by ring]
    at h
  have hfun : (fun n => pw r n * ((n : ℝ) - (r : ℝ)) ^ 2)
      = (fun n => pw r n * (n : ℝ) ^ 2 - 2 * (r : ℝ) * (pw r n * (n : ℝ)) + (r : ℝ) ^
          2 * pw r n) := by
    funext n; ring
  rw [hfun]; exact h

/-- **Compensated increment is mean-zero**: `𝔼[Ñ(B)] = 0` (finite-intensity `B`). -/
theorem compensated_integral_zero (N : PoissonRandomMeasure P ν) {B : Set (ℝ × E)}
    (hB : MeasurableSet B) (hfin : referenceIntensity ν B ≠ ⊤) :
    ∫ ω, N.compensated B ω ∂P = 0 := by
  simp only [PoissonRandomMeasure.compensated]
  rw [integral_count_g N hB hfin
        (fun x => x.toReal - (referenceIntensity ν B).toReal) (by fun_prop)]
  simp only [ENNReal.toReal_natCast]
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (hasSum_pw_compensated (referenceIntensity ν B).toNNReal).tsum_eq

/-- **Compensated increment second moment**: `𝔼[Ñ(B)²] = ν̂(B)` (finite-intensity `B`) —
this is the diagonal energy the Itô–Lévy isometry sums. -/
theorem compensated_integral_sq (N : PoissonRandomMeasure P ν) {B : Set (ℝ × E)}
    (hB : MeasurableSet B) (hfin : referenceIntensity ν B ≠ ⊤) :
    ∫ ω, (N.compensated B ω) ^ 2 ∂P = (referenceIntensity ν B).toReal := by
  simp only [PoissonRandomMeasure.compensated]
  rw [integral_count_g N hB hfin
        (fun x => (x.toReal - (referenceIntensity ν B).toReal) ^ 2) (by fun_prop)]
  simp only [ENNReal.toReal_natCast]
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (hasSum_pw_compensated_sq (referenceIntensity ν B).toNNReal).tsum_eq

/-- **The compensated increment is `L²`**: `Ñ(D) ∈ L²(P)` for finite-intensity `D`. Its law is
`Poisson(ν̂ D)` pushed through `n ↦ n − ν̂ D`, whose second moment is finite — concretely
`∑ₙ c_r(n)·(n − r)² = r < ∞` (`hasSum_pw_compensated_sq`). This is the `L²`-membership each
simple-integrand term of the Itô–Lévy isometry needs. -/
theorem memLp_compensated (N : PoissonRandomMeasure P ν) {D : Set (ℝ × E)}
    (hD : MeasurableSet D) (hfin : referenceIntensity ν D ≠ ⊤) :
    MemLp (N.compensated D) 2 P := by
  refine (memLp_two_iff_integrable_sq (N.measurable_compensated hD).aestronglyMeasurable).mpr ?_
  have hrw : (fun ω => (N.compensated D ω) ^ 2)
      = (fun x : ℝ≥0∞ => (x.toReal - (referenceIntensity ν D).toReal) ^ 2) ∘
          (fun ω => N.N ω D) := rfl
  rw [hrw, ← integrable_map_measure (by fun_prop) (N.measurable_eval hD).aemeasurable,
      N.poisson_law hD hfin, poissonMeasureENN,
      integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop)),
      integrable_poissonMeasure_iff]
  refine ((hasSum_pw_compensated_sq (referenceIntensity ν D).toNNReal).summable).congr fun n => ?_
  simp only [Function.comp_apply, ENNReal.toReal_natCast, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _)]
  rfl

end MathFinLib
