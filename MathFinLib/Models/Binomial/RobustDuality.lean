/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Models.Binomial.PathMeasure
public import MathFinLib.Probability.Analysis.UniversallyMeasurable
public import MathFinLib.Probability.Laws.NondominatedDuality
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Independence.InfinitePi

/-!
# The duality `l(L^∞) = E'` in the robust binomial model with `T` steps

In the robust binomial model of Blanchard and Carassus the stock moves by a factor `Y_{t+1}` in
step `t + 1`. Given the history `ω`, the factor equals `u` with probability `p` and `d` with
probability `1 - p`, where `u`, `d` and `p` are only known to lie in intervals that depend on `ω`.
The one-step priors at `ω` are the convex combinations of such laws, and a law up to time `T` is a
composition of universally measurable kernels of one-step priors.

The file decides when the duality `l(L^∞) = E'` holds for the set of these laws, for every horizon
`T : ℕ`, when the outcome spaces of the steps are standard Borel. The answer has two parts.

* The duality holds on some extension of the Borel σ-algebra if and only if it holds on the
  completion for the laws, if and only if every level set `{Y_{t+1} = y}` is countable, for each
  move `y` that the box allows at a reachable history. This is the case when the factor maps are
  injective. One uncountable level is enough for failure on every extension.
* On the Borel σ-algebra, and on every extension inside the universal completion, the duality holds
  if and only if, in addition, the box leaves only one up move and one down move at every reachable
  history.

Blanchard and Carassus ask only that the factor maps are onto `(0, ∞)`, and so does the model here.
The other three papers below take them bijective. For bijective maps the duality holds on the
completion, which is then the power set, and it fails on the Borel σ-algebra unless the box is as in
the second part.

The set of laws is convex (`convex_laws`), so the space `E` consists of the signed measures that
are dominated by a law of the model (`mem_dominatedSpace_laws`). The classical binomial law, i.i.d.
flips with fixed moves inside the box, is a law of the model (`map_coinHistory_mem_laws`).

## Main definitions

* `History X t`: the product `X 0 × ⋯ × X (t - 1)`, the space of histories up to time `t`.
* `RobustBinomialModel X`: the factor maps and the parameter box.
* `RobustBinomialModel.stepPriors`, `RobustBinomialModel.laws`: the one-step priors and the laws on
  the path space.
* `RobustBinomialModel.reachable`: the histories whose factors all lie in the box.
* `RobustBinomialModel.HasCountableLevels`, `RobustBinomialModel.IsDegenerate`: the two conditions
  above.

## Main results

* `RobustBinomialModel.hasLInftyDuality_tfae`: the first part of the answer.
* `RobustBinomialModel.hasLInftyDuality_iff_of_measurableSet_subset`: the first part for a single
  extension in which every set of reachable histories is measurable.
* `RobustBinomialModel.hasLInftyDuality_iff_of_le_universalCompletion`: the second part.
* `RobustBinomialModel.hasLInftyDuality_completedFamily_of_injective`,
  `RobustBinomialModel.not_hasLInftyDuality_of_lt`,
  `RobustBinomialModel.not_hasLInftyDuality_of_uncountable_level`: the special cases.
* `RobustBinomialModel.map_coinHistory_mem_laws`: i.i.d. coin flips give a law of the model.
* `duality_halfLineModel`, `not_duality_realLineModel`: a model for each of the two cases.

## References

* [R. Blanchard and L. Carassus, *No-arbitrage with multiple-priors in discrete
  time*][BlanchardCarassus2020], §4.1
* [C. Cuchiero, I. Klein, G. Köstenberger and T. Schmidt, *Quantitative Halmos-Savage theorems and
  robust large financial markets*][CuchieroKleinKostenbergerSchmidt2026], Remark 4.8
* [I. Klein and G. Köstenberger, *Can the L¹-L^∞ duality be restored for non-dominated families of
  probability measures?*][KleinKostenberger2026], §5.3
* [F.-B. Liebrich, M. Maggis and G. Svindland, *Model uncertainty: a reverse
  approach*][LiebrichMaggisSvindland2022], §3.2.5

## Tags

robust binomial model, multiple priors, nondominated family, duality, JEL D81, JEL G13, MSC 28A33,
MSC 91G20
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace MathFinLib

/-! ### The densities of the two parts of a measure -/

/-- The two parts of a finite measure `P = P₁ + P₂` have densities `f` and `1 - f`. -/
theorem exists_withDensity_eq_of_eq_add {Ω : Type*} {m : MeasurableSpace Ω} {P P₁ P₂ : Measure Ω}
    [IsFiniteMeasure P] (h : P = P₁ + P₂) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∀ ω, f ω ≤ 1) ∧ P.withDensity f = P₁ ∧
      P.withDensity (fun ω ↦ 1 - f ω) = P₂ := by
  have hle : P₁ ≤ P := h ▸ Measure.le_add_right le_rfl
  have : IsFiniteMeasure P₁ := isFiniteMeasure_of_le P hle
  let f : Ω → ℝ≥0∞ := fun ω ↦ min (P₁.rnDeriv P ω) 1
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).min measurable_const
  have h1 : P.withDensity f = P₁ := by
    rw [← Measure.withDensity_rnDeriv_eq P₁ P (Measure.absolutelyContinuous_of_le hle)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with ω hω
    simpa [f] using hω
  refine ⟨f, hf, fun ω ↦ min_le_right _ _, h1, ?_⟩
  have h2 : P.withDensity f + P.withDensity (fun ω ↦ 1 - f ω) = P₁ + P₂ := by
    rw [← withDensity_add_left hf, ← h]
    have : (f + fun ω ↦ 1 - f ω) = 1 := by
      ext ω; exact add_tsub_cancel_of_le (min_le_right _ _)
    rw [this, withDensity_one]
  rw [h1] at h2
  refine Measure.ext fun s hs ↦ ?_
  have h3 := congrArg (fun ν : Measure Ω ↦ ν s) h2
  exact (ENNReal.add_right_inj (measure_ne_top P₁ s)).1 (by simpa using h3)

/-! ### The model -/

/-- The histories up to time `t`: the product `X 0 × ⋯ × X (t - 1)`, built one step at a time from
a one-point space. -/
def History (X : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | t + 1 => History X t × X t

namespace History

variable {X : ℕ → Type u}

instance instMeasurableSpace [∀ t, MeasurableSpace (X t)] : ∀ t, MeasurableSpace (History X t)
  | 0 => (inferInstance : MeasurableSpace PUnit)
  | t + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpace t) _

instance instStandardBorelSpace [∀ t, MeasurableSpace (X t)] [∀ t, StandardBorelSpace (X t)] :
    ∀ t, StandardBorelSpace (History X t)
  | 0 => (inferInstance : StandardBorelSpace PUnit)
  | t + 1 => @StandardBorelSpace.prod _ _ _ _ (instStandardBorelSpace t) _

end History

/-- The data of the robust binomial model. The space `X t` carries the outcome of step `t + 1`,
and `factor t` is the factor `Y_{t+1}` of the stock price in that step. The six functions on
`History X t` are the end points of the intervals for the up move `u`, the down move `d` and the
probability `p` of an up move. The conditions on them are those of Blanchard and Carassus,
Assumption 4.2. -/
structure RobustBinomialModel (X : ℕ → Type u) [∀ t, MeasurableSpace (X t)] where
  /-- The factor by which the stock price moves in step `t + 1`. -/
  factor : ∀ t, X t → ℝ
  measurable_factor : ∀ t, Measurable (factor t)
  /-- The factor map is onto `(0, ∞)`. -/
  range_factor : ∀ t, range (factor t) = Ioi 0
  /-- The smallest up move. -/
  uLo : ∀ t, History X t → ℝ
  /-- The largest up move. -/
  uHi : ∀ t, History X t → ℝ
  /-- The smallest down move. -/
  dLo : ∀ t, History X t → ℝ
  /-- The largest down move. -/
  dHi : ∀ t, History X t → ℝ
  /-- The smallest probability of an up move. -/
  pLo : ∀ t, History X t → ℝ
  /-- The largest probability of an up move. -/
  pHi : ∀ t, History X t → ℝ
  measurable_uLo : ∀ t, Measurable (uLo t)
  measurable_uHi : ∀ t, Measurable (uHi t)
  measurable_dLo : ∀ t, Measurable (dLo t)
  measurable_dHi : ∀ t, Measurable (dHi t)
  measurable_pLo : ∀ t, Measurable (pLo t)
  measurable_pHi : ∀ t, Measurable (pHi t)
  uLo_le_uHi : ∀ t ω, uLo t ω ≤ uHi t ω
  dLo_le_dHi : ∀ t ω, dLo t ω ≤ dHi t ω
  pLo_le_pHi : ∀ t ω, pLo t ω ≤ pHi t ω
  pLo_nonneg : ∀ t ω, 0 ≤ pLo t ω
  pHi_le_one : ∀ t ω, pHi t ω ≤ 1
  pLo_lt_one : ∀ t ω, pLo t ω < 1
  pHi_pos : ∀ t ω, 0 < pHi t ω
  dLo_pos : ∀ t ω, 0 < dLo t ω
  dLo_lt_one : ∀ t ω, dLo t ω < 1
  one_lt_uHi : ∀ t ω, 1 < uHi t ω

namespace RobustBinomialModel

variable {X : ℕ → Type u} [∀ t, MeasurableSpace (X t)] (M : RobustBinomialModel X)

/-- The binomial laws at the history `ω`: the factor is `u` with probability `p` and `d` with
probability `1 - p`, for some `u`, `d`, `p` in the intervals at `ω`. -/
noncomputable def binomialPriors (t : ℕ) (ω : History X t) : Set (Measure (X t)) :=
  {q | ∃ u ∈ Icc (M.uLo t ω) (M.uHi t ω), ∃ d ∈ Icc (M.dLo t ω) (M.dHi t ω),
    ∃ p ∈ Icc (M.pLo t ω) (M.pHi t ω), q.map (M.factor t) =
      ENNReal.ofReal p • Measure.dirac u + ENNReal.ofReal (1 - p) • Measure.dirac d}

/-- The one-step priors at the history `ω`: the convex combinations of the binomial laws. -/
noncomputable def stepPriors (t : ℕ) (ω : History X t) : Set (Measure (X t)) :=
  convexHull ℝ≥0∞ (M.binomialPriors t ω)

/-- The laws of the model on the histories up to time `t`. A law up to time `t + 1` is composed of
a law `P` up to time `t` and a universally measurable kernel `κ` with `κ ω` a one-step prior at
every history `ω`. Its value at a Borel set `S` is `∫ κ ω (S_ω) P(dω)`, with `S_ω = {x | (ω, x) ∈
S}`. -/
noncomputable def laws : ∀ t, Set (Measure (History X t))
  | 0 => {Measure.dirac PUnit.unit}
  | t + 1 => {R | ∃ P ∈ laws t,
      ∃ κ : Kernel[universalCompletion (History X t)] (History X t) (X t),
        (∀ ω, κ ω ∈ M.stepPriors t ω) ∧
        ∀ S : Set (History X t × X t), MeasurableSet S →
          R S = ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' S) ∂P}

/-- The factors that the box allows at the history `ω`. -/
def moves (t : ℕ) (ω : History X t) : Set ℝ :=
  Icc (M.uLo t ω) (M.uHi t ω) ∪ Icc (M.dLo t ω) (M.dHi t ω)

/-- The histories in which every factor is allowed by the box. -/
def reachable : ∀ t, Set (History X t)
  | 0 => univ
  | t + 1 => {ω : History X t × X t | ω.1 ∈ reachable t ∧ M.factor t ω.2 ∈ M.moves t ω.1}

/-- For each move that the box allows at a reachable history before time `T`, the factor map takes
this value at countably many points only. -/
def HasCountableLevels (T : ℕ) : Prop :=
  ∀ t < T, ∀ ω ∈ M.reachable t, ∀ y ∈ M.moves t ω, (M.factor t ⁻¹' {y}).Countable

/-- At each reachable history before time `T` the box contains one up move and one down move. The
probability `p` may still vary. -/
def IsDegenerate (T : ℕ) : Prop :=
  ∀ t < T, ∀ ω ∈ M.reachable t, M.uLo t ω = M.uHi t ω ∧ M.dLo t ω = M.dHi t ω

variable {M} {t : ℕ}

theorem mem_laws_succ {R : Measure (History X t × X t)} :
    R ∈ M.laws (t + 1) ↔ ∃ P ∈ M.laws t,
      ∃ κ : Kernel[universalCompletion (History X t)] (History X t) (X t),
        (∀ ω, κ ω ∈ M.stepPriors t ω) ∧
        ∀ S, MeasurableSet S → R S = ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' S) ∂P := Iff.rfl

/-! ### One step -/

theorem isProbabilityMeasure_of_mem_stepPriors {ω : History X t} {q : Measure (X t)}
    (hq : q ∈ M.stepPriors t ω) : IsProbabilityMeasure q := by
  refine convexHull_min (t := {q | IsProbabilityMeasure q}) ?_ ?_ hq
  · rintro q ⟨u, -, d, -, p, hp, h⟩
    refine (Measure.isProbabilityMeasure_map_iff (M.measurable_factor t).aemeasurable).1
      ⟨?_⟩
    have hp0 := (M.pLo_nonneg t ω).trans hp.1
    have hp1 := hp.2.trans (M.pHi_le_one t ω)
    rw [h]
    simp [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]
  · intro q hq q' hq' a b _ _ hab
    have : IsProbabilityMeasure q := hq
    have : IsProbabilityMeasure q' := hq'
    exact ⟨by simp [hab]⟩

/-- A one-step prior puts no mass on factors outside the box. -/
theorem measure_factor_preimage_compl_moves {ω : History X t} {q : Measure (X t)}
    (hq : q ∈ M.stepPriors t ω) : q (M.factor t ⁻¹' (M.moves t ω)ᶜ) = 0 := by
  refine convexHull_min (t := {q | q (M.factor t ⁻¹' (M.moves t ω)ᶜ) = 0}) ?_ ?_ hq
  · rintro q ⟨u, hu, d, hd, p, hp, h⟩
    have hm : MeasurableSet (M.moves t ω)ᶜ := (measurableSet_Icc.union measurableSet_Icc).compl
    rw [mem_ofPred_eq, ← Measure.map_apply (M.measurable_factor t) hm, h]
    have hu' : u ∈ M.moves t ω := .inl hu
    have hd' : d ∈ M.moves t ω := .inr hd
    simp [hm, hu', hd']
  · intro q hq q' hq' a b _ _ hab
    rw [mem_ofPred_eq] at hq hq' ⊢
    rw [add_apply, smul_apply, smul_apply, hq, hq', smul_zero, smul_zero, add_zero]

/-- The laws of the model are probability measures. -/
theorem isProbabilityMeasure_of_mem_laws : ∀ {t : ℕ} {P : Measure (History X t)},
    P ∈ M.laws t → IsProbabilityMeasure P
  | 0, P, hP => by
    obtain rfl : P = Measure.dirac PUnit.unit := hP
    exact Measure.dirac.isProbabilityMeasure
  | t + 1, R, ⟨P, hP, κ, hκ, hR⟩ => by
    have := isProbabilityMeasure_of_mem_laws hP
    have hκ' := fun ω ↦ isProbabilityMeasure_of_mem_stepPriors (hκ ω)
    refine ⟨(hR univ MeasurableSet.univ).trans ?_⟩
    simp

theorem isFiniteMeasure_of_mem_laws {P : Measure (History X t)} (hP : P ∈ M.laws t) :
    IsFiniteMeasure P := by
  have := isProbabilityMeasure_of_mem_laws hP
  infer_instance

/-! ### Reachable histories -/

/-- The set of reachable histories is Borel. -/
theorem measurableSet_reachable : ∀ t, MeasurableSet (M.reachable t)
  | 0 => MeasurableSet.univ
  | t + 1 => by
    have h1 : Measurable fun ω : History X t × X t ↦ M.factor t ω.2 :=
      (M.measurable_factor t).comp measurable_snd
    have h2 : M.reachable (t + 1) = Prod.fst ⁻¹' M.reachable t ∩
        (({ω | M.uLo t ω.1 ≤ M.factor t ω.2} ∩ {ω | M.factor t ω.2 ≤ M.uHi t ω.1}) ∪
        ({ω | M.dLo t ω.1 ≤ M.factor t ω.2} ∩ {ω | M.factor t ω.2 ≤ M.dHi t ω.1})) := rfl
    rw [h2]
    refine (measurable_fst (measurableSet_reachable t)).inter
      (.union (.inter ?_ ?_) (.inter ?_ ?_))
    · exact measurableSet_le ((M.measurable_uLo t).comp measurable_fst) h1
    · exact measurableSet_le h1 ((M.measurable_uHi t).comp measurable_fst)
    · exact measurableSet_le ((M.measurable_dLo t).comp measurable_fst) h1
    · exact measurableSet_le h1 ((M.measurable_dHi t).comp measurable_fst)

/-- Every law of the model gives full mass to the reachable histories. -/
theorem measure_compl_reachable : ∀ {t : ℕ} {P : Measure (History X t)},
    P ∈ M.laws t → P (M.reachable t)ᶜ = 0
  | 0, P, _ => by simp [reachable]
  | t + 1, R, ⟨P, hP, κ, hκ, hR⟩ => by
    refine (hR _ (measurableSet_reachable (t + 1)).compl).trans ?_
    have h0 : ∀ᵐ ω ∂P, ω ∈ M.reachable t := by
      rw [ae_iff]; exact measure_compl_reachable hP
    rw [← lintegral_zero (μ := P)]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with ω hω
    refine measure_mono_null (fun x hx ↦ ?_) (measure_factor_preimage_compl_moves (hκ ω))
    exact fun h ↦ hx ⟨hω, h⟩

theorem nonempty_X (M : RobustBinomialModel X) (t : ℕ) : Nonempty (X t) := by
  obtain ⟨x, -⟩ : (1 : ℝ) ∈ range (M.factor t) := by rw [M.range_factor]; simp
  exact ⟨x⟩

theorem exists_factor_eq (M : RobustBinomialModel X) (t : ℕ) {y : ℝ} (hy : 0 < y) :
    ∃ x, M.factor t x = y := by
  rw [← mem_range, M.range_factor]; exact hy

/-- A law on the up move `u` can be used with weight `pHi`. -/
theorem up_mem_binomialPriors {ω : History X t} {u : ℝ}
    (hu : u ∈ Icc (M.uLo t ω) (M.uHi t ω)) {ν : Measure (X t)}
    (hν : ν.map (M.factor t) = Measure.dirac u) {x : X t} (hx : M.factor t x = M.dLo t ω) :
    ENNReal.ofReal (M.pHi t ω) • ν + ENNReal.ofReal (1 - M.pHi t ω) • Measure.dirac x ∈
      M.binomialPriors t ω := by
  refine ⟨u, hu, M.dLo t ω, ⟨le_rfl, M.dLo_le_dHi t ω⟩, M.pHi t ω, ⟨M.pLo_le_pHi t ω, le_rfl⟩, ?_⟩
  rw [Measure.map_add _ _ (M.measurable_factor t), Measure.map_smul, Measure.map_smul, hν,
    Measure.map_dirac' (M.measurable_factor t), hx]
  all_goals exact (M.measurable_factor t).aemeasurable

/-- A law on the down move `d` can be used with weight `1 - pLo`. -/
theorem down_mem_binomialPriors {ω : History X t} {d : ℝ}
    (hd : d ∈ Icc (M.dLo t ω) (M.dHi t ω)) {ν : Measure (X t)}
    (hν : ν.map (M.factor t) = Measure.dirac d) {x : X t} (hx : M.factor t x = M.uHi t ω) :
    ENNReal.ofReal (M.pLo t ω) • Measure.dirac x + ENNReal.ofReal (1 - M.pLo t ω) • ν ∈
      M.binomialPriors t ω := by
  refine ⟨M.uHi t ω, ⟨M.uLo_le_uHi t ω, le_rfl⟩, d, hd, M.pLo t ω, ⟨le_rfl, M.pLo_le_pHi t ω⟩, ?_⟩
  rw [Measure.map_add _ _ (M.measurable_factor t), Measure.map_smul, Measure.map_smul, hν,
    Measure.map_dirac' (M.measurable_factor t), hx]
  all_goals exact (M.measurable_factor t).aemeasurable

/-- Every law whose factor is a move `y` of the box is dominated by a one-step prior. -/
theorem exists_mem_stepPriors_smul_le {ω : History X t} {y : ℝ} (hy : y ∈ M.moves t ω)
    {ν : Measure (X t)} (hν : ν.map (M.factor t) = Measure.dirac y) :
    ∃ q ∈ M.stepPriors t ω, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • ν ≤ q := by
  rcases hy with hy | hy
  · obtain ⟨x, hx⟩ := M.exists_factor_eq t (M.dLo_pos t ω)
    exact ⟨_, subset_convexHull _ _ (up_mem_binomialPriors hy hν hx), _,
      (ENNReal.ofReal_pos.2 (M.pHi_pos t ω)).ne', Measure.le_add_right le_rfl⟩
  · obtain ⟨x, hx⟩ := M.exists_factor_eq t (zero_lt_one.trans (M.one_lt_uHi t ω))
    exact ⟨_, subset_convexHull _ _ (down_mem_binomialPriors hy hν hx), _,
      (ENNReal.ofReal_pos.2 (sub_pos.2 (M.pLo_lt_one t ω))).ne', Measure.le_add_left le_rfl⟩

/-- When the outcome spaces are standard Borel, there is a universally measurable kernel of one-step
priors. The proof uses a universally
measurable right inverse of the factor map. -/
theorem exists_kernel [∀ t, StandardBorelSpace (X t)] (M : RobustBinomialModel X) (t : ℕ) :
    ∃ κ : Kernel[universalCompletion (History X t)] (History X t) (X t),
      ∀ ω, κ ω ∈ M.stepPriors t ω := by
  have := M.nonempty_X t
  obtain ⟨g, hg, hgY⟩ := exists_universallyMeasurable_section (M.measurable_factor t)
  have hle : (inferInstance : MeasurableSpace (History X t)) ≤ universalCompletion (History X t) :=
    le_familyCompletion _
  have hsec : ∀ y, 0 < y → M.factor t (g y) = y := fun y hy ↦ hgY y (by
    rw [M.range_factor]; exact hy)
  have hδ : ∀ {f : History X t → ℝ}, Measurable f →
      Measurable[universalCompletion (History X t)] fun ω ↦ Measure.dirac (g (f ω)) := fun hf ↦
    Measure.measurable_dirac.comp (hg.comp (measurable_universalCompletion hf))
  have hp := (M.measurable_pHi t).mono hle le_rfl
  refine ⟨@Kernel.mk _ _ (universalCompletion (History X t)) _ (fun ω ↦
    ENNReal.ofReal (M.pHi t ω) • Measure.dirac (g (M.uHi t ω)) +
      ENNReal.ofReal (1 - M.pHi t ω) • Measure.dirac (g (M.dLo t ω)))
    (measurable_smul_add_smul hp.ennreal_ofReal (measurable_const.sub hp).ennreal_ofReal
      (hδ (M.measurable_uHi t)) (hδ (M.measurable_dLo t))), fun ω ↦ ?_⟩
  refine subset_convexHull _ _ (up_mem_binomialPriors (u := M.uHi t ω)
    ⟨M.uLo_le_uHi t ω, le_rfl⟩ ?_ (hsec _ (M.dLo_pos t ω)))
  rw [Measure.map_dirac' (M.measurable_factor t), hsec _ (zero_lt_one.trans (M.one_lt_uHi t ω))]

/-- A law up to time `t` and a kernel of one-step priors give a law up to time `t + 1`. -/
theorem exists_mem_laws_of_kernel {P : Measure (History X t)} (hP : P ∈ M.laws t)
    (κ : Kernel[universalCompletion (History X t)] (History X t) (X t))
    (hκ : ∀ ω, κ ω ∈ M.stepPriors t ω) :
    ∃ R : Measure (History X t × X t), R ∈ M.laws (t + 1) ∧ ∀ S, MeasurableSet S →
      R S = ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' S) ∂P := by
  have := isProbabilityMeasure_of_mem_laws hP
  have : IsMarkovKernel κ := ⟨fun ω ↦ isProbabilityMeasure_of_mem_stepPriors (hκ ω)⟩
  obtain ⟨R, hR⟩ := exists_measure_prod_eq_lintegral P κ
  exact ⟨R, ⟨P, hP, κ, hκ, hR⟩, hR⟩

/-- A kernel of one-step priors can take any prescribed one-step prior at one history. -/
theorem exists_kernel_eq [∀ t, StandardBorelSpace (X t)] {a : History X t} {q : Measure (X t)}
    (hq : q ∈ M.stepPriors t a) :
    ∃ κ : Kernel[universalCompletion (History X t)] (History X t) (X t),
      κ a = q ∧ ∀ ω, κ ω ∈ M.stepPriors t ω := by
  classical
  obtain ⟨κ₀, hκ₀⟩ := M.exists_kernel t
  have ha : MeasurableSet[universalCompletion (History X t)] {a} :=
    le_familyCompletion _ _ (measurableSet_singleton a)
  let mu : MeasurableSpace (History X t) := universalCompletion (History X t)
  let κ : Kernel (History X t) (X t) := Kernel.piecewise ha (Kernel.const _ q) κ₀
  have hκa : κ a = q := by simp [κ, Kernel.piecewise_apply]
  refine ⟨κ, hκa, fun ω ↦ ?_⟩
  by_cases h : ω = a
  · subst h; rwa [hκa]
  · simpa [κ, Kernel.piecewise_apply, h] using hκ₀ ω

/-- A law up to time `t` has a continuation that uses the prior `q` at the history `a`. -/
theorem exists_mem_laws_succ [∀ t, StandardBorelSpace (X t)] {P : Measure (History X t)}
    (hP : P ∈ M.laws t) {a : History X t} {q : Measure (X t)} (hq : q ∈ M.stepPriors t a) :
    ∃ R : Measure (History X t × X t), R ∈ M.laws (t + 1) ∧ ∀ S, MeasurableSet S →
      P {a} * q (Prod.mk a ⁻¹' S) ≤ R S := by
  obtain ⟨κ, hκa, hκ⟩ := exists_kernel_eq hq
  obtain ⟨R, hR, hRS⟩ := exists_mem_laws_of_kernel hP κ hκ
  refine ⟨R, hR, fun S hS ↦ ?_⟩
  rw [hRS S hS]
  calc P {a} * q (Prod.mk a ⁻¹' S) = ∫⁻ ω in {a}, κ ω (Prod.mk ω ⁻¹' S) ∂P := by
        rw [lintegral_singleton, hκa, mul_comm]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- There is a law at every time. -/
theorem laws_nonempty [∀ t, StandardBorelSpace (X t)] (M : RobustBinomialModel X) :
    ∀ t, (M.laws t).Nonempty
  | 0 => ⟨_, rfl⟩
  | t + 1 => by
    obtain ⟨P, hP⟩ := laws_nonempty M t
    obtain ⟨κ, hκ⟩ := M.exists_kernel t
    obtain ⟨R, hR, -⟩ := exists_mem_laws_of_kernel hP κ hκ
    exact ⟨R, hR⟩

/-- Every reachable history has positive mass under some law of the model. -/
theorem exists_mem_laws_singleton_ne_zero [∀ t, StandardBorelSpace (X t)] :
    ∀ {t : ℕ} {a : History X t}, a ∈ M.reachable t → ∃ P ∈ M.laws t, P {a} ≠ 0
  | 0, a, _ => ⟨_, rfl, by
      have : ({a} : Set (History X 0)) = univ := by
        ext b; exact ⟨fun _ ↦ trivial, fun _ ↦ (rfl : (b : PUnit) = a)⟩
      rw [this, (isProbabilityMeasure_of_mem_laws (M := M) (t := 0) rfl).measure_univ]
      exact one_ne_zero⟩
  | t + 1, (a, x), ⟨ha, hx⟩ => by
    obtain ⟨P, hP, hPa⟩ := exists_mem_laws_singleton_ne_zero ha
    obtain ⟨q, hq, c, hc, hcq⟩ := exists_mem_stepPriors_smul_le hx
      (Measure.map_dirac' (M.measurable_factor t) x)
    obtain ⟨R, hR, hRS⟩ := exists_mem_laws_succ hP hq
    refine ⟨R, hR, fun h0 ↦ ?_⟩
    have h1 := hRS {(a, x)} (measurableSet_singleton _)
    have h2 : Prod.mk a ⁻¹' {(a, x)} = {x} := by ext; simp
    have h3 : c ≤ q {x} := by simpa using hcq {x}
    rw [h2] at h1
    exact mul_ne_zero hPa (fun h ↦ hc (nonpos_iff_eq_zero.1 (h ▸ h3)))
      (nonpos_iff_eq_zero.1 (h1.trans_eq h0))

/-- The charged points of the model are the reachable histories. -/
theorem chargedPoints_laws [∀ t, StandardBorelSpace (X t)] (M : RobustBinomialModel X) (t : ℕ) :
    chargedPoints (M.laws t) = M.reachable t := by
  ext a
  refine ⟨fun ⟨P, hP, hPa⟩ ↦ ?_, fun ha ↦ exists_mem_laws_singleton_ne_zero ha⟩
  by_contra ha
  exact hPa (measure_mono_null (singleton_subset_iff.2 ha) (measure_compl_reachable hP))

theorem ae_mem_chargedPoints [∀ t, StandardBorelSpace (X t)] (M : RobustBinomialModel X) (t : ℕ) :
    ∀ P ∈ M.laws t, ∀ᵐ ω ∂P, ω ∈ chargedPoints (M.laws t) := fun P hP ↦ by
  rw [chargedPoints_laws, ae_iff]
  exact measure_compl_reachable hP

section Structure

variable [∀ t, StandardBorelSpace (X t)]

/-! ### Purely atomic laws -/

omit [∀ t, StandardBorelSpace (X t)] in
theorem isPurelyAtomic_of_mem_stepPriors {ω : History X t}
    (h : ∀ y ∈ M.moves t ω, (M.factor t ⁻¹' {y}).Countable) {q : Measure (X t)}
    (hq : q ∈ M.stepPriors t ω) : IsPurelyAtomic q := by
  refine convexHull_min (t := {q | IsPurelyAtomic q}) ?_ ?_ hq
  · rintro q ⟨u, hu, d, hd, p, -, hq⟩
    refine ⟨M.factor t ⁻¹' {u} ∪ M.factor t ⁻¹' {d}, (h u (.inl hu)).union (h d (.inr hd)), ?_⟩
    have hm : MeasurableSet ({u, d} : Set ℝ)ᶜ := (toFinite _).measurableSet.compl
    have : (M.factor t ⁻¹' {u} ∪ M.factor t ⁻¹' {d})ᶜ = M.factor t ⁻¹' {u, d}ᶜ := by
      ext; simp
    rw [this, ← Measure.map_apply (M.measurable_factor t) hm, hq]
    simp [hm]
  · rintro q ⟨C, hC, hqC⟩ q' ⟨C', hC', hqC'⟩ a b _ _ _
    refine ⟨C ∪ C', hC.union hC', ?_⟩
    rw [add_apply, smul_apply, smul_apply,
      measure_mono_null (compl_subset_compl.2 subset_union_left) hqC,
      measure_mono_null (compl_subset_compl.2 subset_union_right) hqC', smul_zero, smul_zero,
      add_zero]

/-- If the levels are countable, every law of the model is purely atomic. -/
theorem HasCountableLevels.isPurelyAtomic : ∀ {T : ℕ}, M.HasCountableLevels T →
    ∀ P ∈ M.laws T, IsPurelyAtomic P
  | 0, _, P, _ => ⟨univ, by
      have : Subsingleton (History X 0) := inferInstanceAs (Subsingleton PUnit)
      exact Set.subsingleton_univ.countable, by simp⟩
  | t + 1, h, R, ⟨P, hP, κ, hκ, hR⟩ => by
    obtain ⟨C, hC, hPC⟩ := HasCountableLevels.isPurelyAtomic
      (fun s hs ↦ h s (hs.trans t.lt_succ_self)) P hP
    have h1 : ∀ ω ∈ M.reachable t, ∃ D : Set (X t), D.Countable ∧ κ ω Dᶜ = 0 := fun ω hω ↦
      isPurelyAtomic_of_mem_stepPriors (h t t.lt_succ_self ω hω) (hκ ω)
    choose! D hD hκD using h1
    have hE : (⋃ ω ∈ C ∩ M.reachable t, Prod.mk ω '' D ω : Set (History X t × X t)).Countable :=
      (hC.mono inter_subset_left).biUnion fun ω hω ↦ (hD ω hω.2).image _
    refine ⟨_, hE, (hR _ hE.measurableSet.compl).trans ?_⟩
    rw [← lintegral_zero (μ := P)]
    refine lintegral_congr_ae ?_
    have h2 : ∀ᵐ ω ∂P, ω ∈ C := by rw [ae_iff]; exact hPC
    have h3 : ∀ᵐ ω ∂P, ω ∈ M.reachable t := by rw [ae_iff]; exact measure_compl_reachable hP
    filter_upwards [h2, h3] with ω hω hω'
    refine measure_mono_null (fun x hx ↦ ?_) (hκD ω hω')
    exact fun hxD ↦ hx (mem_biUnion (show ω ∈ C ∩ M.reachable t from ⟨hω, hω'⟩) ⟨x, hxD, rfl⟩)

/-- An uncountable level gives a law that is not purely atomic. -/
theorem exists_not_isPurelyAtomic_succ {a : History X t} (ha : a ∈ M.reachable t) {y : ℝ}
    (hy : y ∈ M.moves t a) (hunc : ¬ (M.factor t ⁻¹' {y}).Countable) :
    ∃ R ∈ M.laws (t + 1), ¬ IsPurelyAtomic R := by
  obtain ⟨ν, hν, hνL, hν0⟩ :=
    exists_isProbabilityMeasure_null_singletons
      (M.measurable_factor t (measurableSet_singleton y)) hunc
  have hνy : ν.map (M.factor t) = Measure.dirac y := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (M.measurable_factor t) hs, Measure.dirac_apply' _ hs]
    by_cases hys : y ∈ s
    · rw [indicator_of_mem hys, Pi.one_apply, ← measure_univ (μ := ν)]
      refine measure_congr (ae_eq_univ.2 (measure_mono_null (fun x hx ↦ ?_) hνL))
      exact fun hxy ↦ hx (by rwa [mem_preimage, show M.factor t x = y from hxy])
    · rw [indicator_of_notMem hys]
      refine measure_mono_null (fun x hx ↦ ?_) hνL
      exact fun hxy ↦ hys (by rwa [mem_preimage, show M.factor t x = y from hxy] at hx)
  obtain ⟨q, hq, c, hc, hcq⟩ := exists_mem_stepPriors_smul_le hy hνy
  obtain ⟨P, hP, hPa⟩ := exists_mem_laws_singleton_ne_zero ha
  obtain ⟨R, hR, hRS⟩ := exists_mem_laws_succ hP hq
  refine ⟨R, hR, fun ⟨E, hE, hRE⟩ ↦ ?_⟩
  have h1 : P {a} * q (Prod.mk a ⁻¹' E)ᶜ ≤ 0 := (hRS Eᶜ hE.measurableSet.compl).trans_eq hRE
  have h2 : (Prod.mk a ⁻¹' E).Countable := hE.preimage (Prod.mk_right_injective a)
  have h3 : ν (Prod.mk a ⁻¹' E) = 0 := (measure_null_iff_singleton h2).2 fun x _ ↦ hν0 x
  have h4 : ν (Prod.mk a ⁻¹' E)ᶜ = 1 := by
    rw [prob_compl_eq_one_sub h2.measurableSet, h3, tsub_zero]
  have h5 : c ≤ q (Prod.mk a ⁻¹' E)ᶜ := by simpa [h4] using hcq (Prod.mk a ⁻¹' E)ᶜ
  exact mul_ne_zero hPa (fun h ↦ hc (nonpos_iff_eq_zero.1 (h ▸ h5))) (nonpos_iff_eq_zero.1 h1)

/-- A law that is not purely atomic has continuations that are not purely atomic. -/
theorem exists_not_isPurelyAtomic_of_le {s T : ℕ} (hsT : s ≤ T)
    (h : ∃ R ∈ M.laws s, ¬ IsPurelyAtomic R) : ∃ R ∈ M.laws T, ¬ IsPurelyAtomic R := by
  induction T, hsT using Nat.le_induction with
  | base => exact h
  | succ T _ ih =>
    obtain ⟨P, hP, hPat⟩ := ih
    obtain ⟨κ, hκ⟩ := M.exists_kernel T
    obtain ⟨R, hR, hRS⟩ := exists_mem_laws_of_kernel hP κ hκ
    refine ⟨R, hR, fun ⟨E, hE, hRE⟩ ↦ hPat ⟨Prod.fst '' E, hE.image _, ?_⟩⟩
    have hm : MeasurableSet (Prod.fst '' E)ᶜ := (hE.image _).measurableSet.compl
    have h1 := hRS (Prod.fst ⁻¹' (Prod.fst '' E)ᶜ) (measurable_fst hm)
    have h2 : R (Prod.fst ⁻¹' (Prod.fst '' E)ᶜ) = 0 :=
      measure_mono_null (fun x hx ↦ fun hxE ↦ hx ⟨x, hxE, rfl⟩) hRE
    rw [h2] at h1
    rw [← lintegral_indicator_one hm, h1]
    refine lintegral_congr fun ω ↦ ?_
    have := isProbabilityMeasure_of_mem_stepPriors (hκ ω)
    by_cases hω : ω ∈ (Prod.fst '' E)ᶜ
    · have : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' (Prod.fst '' E)ᶜ) = (univ : Set (X T)) := by
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
      rw [this, measure_univ, indicator_of_mem hω, Pi.one_apply]
    · have : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' (Prod.fst '' E)ᶜ) = (∅ : Set (X T)) := by
        ext x; exact ⟨fun h ↦ hω h, fun h ↦ h.elim⟩
      rw [this, measure_empty, indicator_of_notMem hω]

/-- The laws of the model are purely atomic exactly when the levels are countable. -/
theorem forall_isPurelyAtomic_iff {T : ℕ} :
    (∀ P ∈ M.laws T, IsPurelyAtomic P) ↔ M.HasCountableLevels T := by
  refine ⟨fun h t ht ω hω y hy ↦ ?_, HasCountableLevels.isPurelyAtomic⟩
  by_contra hunc
  obtain ⟨R, hR, hRat⟩ :=
    exists_not_isPurelyAtomic_of_le ht (exists_not_isPurelyAtomic_succ hω hy hunc)
  exact hRat (h R hR)

/-! ### Countably many reachable histories -/

omit [∀ t, StandardBorelSpace (X t)] in
theorem image_fst_reachable_succ (M : RobustBinomialModel X) (t : ℕ) :
    Prod.fst '' (M.reachable (t + 1) : Set (History X t × X t)) = M.reachable t := by
  ext ω
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha.1
  · intro hω
    obtain ⟨x, hx⟩ := M.exists_factor_eq t (zero_lt_one.trans (M.one_lt_uHi t ω))
    exact ⟨(ω, x), ⟨hω, .inl ⟨by rw [hx]; exact M.uLo_le_uHi t ω, hx.le⟩⟩, rfl⟩

omit [∀ t, StandardBorelSpace (X t)] in
theorem countable_reachable_of_le {s T : ℕ} (hsT : s ≤ T) (h : (M.reachable T).Countable) :
    (M.reachable s).Countable := by
  induction T, hsT using Nat.le_induction with
  | base => exact h
  | succ T _ ih => exact ih (M.image_fst_reachable_succ T ▸ h.image Prod.fst)

omit [∀ t, StandardBorelSpace (X t)] in
/-- The set of reachable histories is countable exactly when the box leaves one pair of moves and
the levels are countable. -/
theorem countable_reachable_iff {T : ℕ} :
    (M.reachable T).Countable ↔ M.IsDegenerate T ∧ M.HasCountableLevels T := by
  constructor
  · intro h
    -- an interval with countably many positive points and a positive right end is a point
    have point : ∀ a b : ℝ, a ≤ b → 0 < b → (Icc a b ∩ Ioi 0).Countable → a = b := by
      intro a b hab hb hc
      by_contra hne
      have hlt : max a 0 < b := max_lt (lt_of_le_of_ne hab hne) hb
      refine Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hlt) (hc.mono fun x hx ↦ ?_)
      exact ⟨⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩, (le_max_right _ _).trans_lt hx.1⟩
    have key : ∀ t < T, ∀ ω ∈ M.reachable t, (M.factor t ⁻¹' M.moves t ω).Countable := by
      intro t ht ω hω
      have h1 : (M.reachable (t + 1) : Set (History X t × X t)).Countable :=
        countable_reachable_of_le ht h
      refine (h1.preimage (Prod.mk_right_injective ω)).mono
        (show M.factor t ⁻¹' M.moves t ω ⊆ {x | (ω, x) ∈ M.reachable (t + 1)} from ?_)
      exact fun x hx ↦ ⟨hω, hx⟩
    refine ⟨fun t ht ω hω ↦ ?_, fun t ht ω hω y hy ↦ (key t ht ω hω).mono fun x hx ↦ ?_⟩
    · have h2 : (M.moves t ω ∩ Ioi 0).Countable := by
        rw [← M.range_factor t, ← image_preimage_eq_inter_range]
        exact (key t ht ω hω).image _
      exact ⟨point _ _ (M.uLo_le_uHi t ω) (zero_lt_one.trans (M.one_lt_uHi t ω))
          (h2.mono (inter_subset_inter_left _ subset_union_left)),
        point _ _ (M.dLo_le_dHi t ω) ((M.dLo_pos t ω).trans_le (M.dLo_le_dHi t ω))
          (h2.mono (inter_subset_inter_left _ subset_union_right))⟩
    · rw [mem_preimage, mem_singleton_iff] at hx
      rwa [mem_preimage, hx]
  · rintro ⟨hdeg, hlev⟩
    induction T with
    | zero =>
      have : Subsingleton (History X 0) := inferInstanceAs (Subsingleton PUnit)
      exact Set.subsingleton_univ.countable
    | succ t ih =>
      have h1 := ih (fun s hs ↦ hdeg s (hs.trans t.lt_succ_self))
        fun s hs ↦ hlev s (hs.trans t.lt_succ_self)
      have h2 : ∀ ω ∈ M.reachable t, (Prod.mk ω '' (M.factor t ⁻¹' M.moves t ω)).Countable := by
        intro ω hω
        obtain ⟨hu, hd⟩ := hdeg t t.lt_succ_self ω hω
        have h3 : M.factor t ⁻¹' M.moves t ω =
            M.factor t ⁻¹' {M.uHi t ω} ∪ M.factor t ⁻¹' {M.dHi t ω} := by
          rw [moves, hu, hd, Icc_self, Icc_self, preimage_union]
        rw [h3]
        exact ((hlev t t.lt_succ_self ω hω _ (.inl ⟨M.uLo_le_uHi t ω, le_rfl⟩)).union
          (hlev t t.lt_succ_self ω hω _ (.inr ⟨M.dLo_le_dHi t ω, le_rfl⟩))).image _
      refine (h1.biUnion h2).mono ?_
      rintro ⟨ω, x⟩ ⟨hω, hx⟩
      exact mem_biUnion hω ⟨x, hx, rfl⟩

end Structure

/-! ### Convexity -/

/-- The set of laws of the model is convex. -/
theorem convex_laws (M : RobustBinomialModel X) : ∀ t, Convex ℝ≥0∞ (M.laws t)
  | 0 => by
    rintro P hP Q hQ a b _ _ hab
    obtain rfl : P = Q := (show P = Measure.dirac PUnit.unit from hP).trans
      (show Q = Measure.dirac PUnit.unit from hQ).symm
    rw [← add_smul, hab, one_smul]
    exact hQ
  | t + 1 => by
    rintro R₁ ⟨P₁, hP₁, κ₁, hκ₁, hR₁⟩ R₂ ⟨P₂, hP₂, κ₂, hκ₂, hR₂⟩ a b ha hb hab
    have hP := convex_laws M t hP₁ hP₂ ha hb hab
    have := isProbabilityMeasure_of_mem_laws hP
    obtain ⟨f, hf, hf1, h1, h2⟩ := exists_withDensity_eq_of_eq_add (P := a • P₁ + b • P₂) rfl
    have hle : (inferInstance : MeasurableSpace (History X t)) ≤
      universalCompletion (History X t) := le_familyCompletion _
    have hf' := hf.mono hle le_rfl
    have : IsMarkovKernel κ₁ := ⟨fun ω ↦ isProbabilityMeasure_of_mem_stepPriors (hκ₁ ω)⟩
    have : IsMarkovKernel κ₂ := ⟨fun ω ↦ isProbabilityMeasure_of_mem_stepPriors (hκ₂ ω)⟩
    refine ⟨a • P₁ + b • P₂, hP, @Kernel.mk _ _ (universalCompletion (History X t)) _
      (fun ω ↦ f ω • κ₁ ω + (1 - f ω) • κ₂ ω)
      (measurable_smul_add_smul hf' (measurable_const.sub hf') (Kernel.measurable κ₁)
        (Kernel.measurable κ₂)),
      fun ω ↦ convex_convexHull _ _ (hκ₁ ω) (hκ₂ ω) zero_le zero_le
        (add_tsub_cancel_of_le (hf1 ω)), fun S hS ↦ ?_⟩
    calc (a • R₁ + b • R₂) S
        = a * ∫⁻ ω, κ₁ ω (Prod.mk ω ⁻¹' S) ∂P₁ + b * ∫⁻ ω, κ₂ ω (Prod.mk ω ⁻¹' S) ∂P₂ := by
          rw [← hR₁ S hS, ← hR₂ S hS]; rfl
      _ = ∫⁻ ω, κ₁ ω (Prod.mk ω ⁻¹' S) ∂(a • P₁) + ∫⁻ ω, κ₂ ω (Prod.mk ω ⁻¹' S) ∂(b • P₂) := by
          rw [lintegral_smul_measure, lintegral_smul_measure]; rfl
      _ = ∫⁻ ω, f ω * κ₁ ω (Prod.mk ω ⁻¹' S) ∂(a • P₁ + b • P₂) +
          ∫⁻ ω, (1 - f ω) * κ₂ ω (Prod.mk ω ⁻¹' S) ∂(a • P₁ + b • P₂) := by
          have e₁ := lintegral_withDensity_eq_lintegral_mul₀ hf.aemeasurable
            (aemeasurable_kernel_prodMk (a • P₁ + b • P₂) κ₁ hS)
          have e₂ := lintegral_withDensity_eq_lintegral_mul₀
            (f := fun ω ↦ 1 - f ω) (measurable_const.sub hf).aemeasurable
            (aemeasurable_kernel_prodMk (a • P₁ + b • P₂) κ₂ hS)
          rw [h1] at e₁
          rw [h2] at e₂
          rw [e₁, e₂]; rfl
      _ = ∫⁻ ω, (f ω * κ₁ ω (Prod.mk ω ⁻¹' S) + (1 - f ω) * κ₂ ω (Prod.mk ω ⁻¹' S))
            ∂(a • P₁ + b • P₂) := (lintegral_add_left'
            (hf.aemeasurable.mul (aemeasurable_kernel_prodMk _ κ₁ hS)) _).symm

/-! ### When the duality holds -/

variable [∀ t, StandardBorelSpace (X t)]

/-- The space `E` of the model is the set of the signed measures dominated by a law of the model.
-/
theorem mem_dominatedSpace_laws (M : RobustBinomialModel X) (T : ℕ)
    {μ : SignedMeasure (History X T)} :
    μ ∈ dominatedSpace (M.laws T) ↔ ∃ P ∈ M.laws T, μ.totalVariation ≪ P :=
  mem_dominatedSpace (M.convex_laws T) (M.laws_nonempty T)

/-- **Duality in the robust binomial model.** Let the outcome spaces be standard Borel. The duality
holds on some extension of the Borel σ-algebra if and only if it holds on the completion for the
laws of the model, if and only if every law of the model is purely atomic, if and only if the factor
maps take each move that the box allows at a reachable history at countably many points only. -/
theorem hasLInftyDuality_tfae (M : RobustBinomialModel X) (T : ℕ) :
    List.TFAE [∃ (m' : MeasurableSpace (History X T)) (𝒬' : Set (Measure[m'] (History X T))),
        IsExtension (M.laws T) 𝒬' ∧ HasLInftyDuality 𝒬',
      HasLInftyDuality (completedFamily (M.laws T)),
      ∀ P ∈ M.laws T, IsPurelyAtomic P,
      M.HasCountableLevels T] := by
  have h := MathFinLib.hasLInftyDuality_tfae (𝒬 := M.laws T)
    (fun _ ↦ isFiniteMeasure_of_mem_laws) (M.ae_mem_chargedPoints T)
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := forall_isPurelyAtomic_iff
  tfae_finish

/-- If the factor maps are injective and the outcome spaces are standard Borel, the duality holds on
the completion for the laws of the model. -/
theorem hasLInftyDuality_completedFamily_of_injective (M : RobustBinomialModel X)
    (hY : ∀ t, Function.Injective (M.factor t)) (T : ℕ) :
    HasLInftyDuality (completedFamily (M.laws T)) := by
  have h : M.HasCountableLevels T := fun t _ _ _ _ _ ↦
    (subsingleton_singleton.preimage (hY t)).countable
  exact ((M.hasLInftyDuality_tfae T).out 2 4).2 h

/-- Let the outcome spaces be standard Borel. On an extension in which every set of reachable
histories is measurable, the duality holds if and only if the factor maps take each move that the
box allows at a reachable history at countably many points only. -/
theorem hasLInftyDuality_iff_of_measurableSet_subset (M : RobustBinomialModel X) (T : ℕ)
    {m' : MeasurableSpace (History X T)} {𝒬' : Set (Measure[m'] (History X T))}
    (hext : IsExtension (M.laws T) 𝒬') (hsub : ∀ B ⊆ M.reachable T, MeasurableSet[m'] B) :
    HasLInftyDuality 𝒬' ↔ M.HasCountableLevels T := by
  rw [← forall_isPurelyAtomic_iff]
  exact hasLInftyDuality_iff_isPurelyAtomic (fun _ ↦ isFiniteMeasure_of_mem_laws)
    (M.ae_mem_chargedPoints T) hext (by rwa [chargedPoints_laws])

/-- If the factor map takes a move that is allowed at a reachable history at uncountably many
points, the duality fails on every extension. -/
theorem not_hasLInftyDuality_of_uncountable_level (M : RobustBinomialModel X) {t T : ℕ}
    (ht : t < T) {ω : History X t} (hω : ω ∈ M.reachable t) {y : ℝ} (hy : y ∈ M.moves t ω)
    (hunc : ¬ (M.factor t ⁻¹' {y}).Countable) {m' : MeasurableSpace (History X T)}
    {𝒬' : Set (Measure[m'] (History X T))} (hext : IsExtension (M.laws T) 𝒬') :
    ¬ HasLInftyDuality 𝒬' := fun hd ↦ by
  have h : M.HasCountableLevels T := forall_isPurelyAtomic_iff.1 (isPurelyAtomic_of_isExtension
    (fun _ ↦ isFiniteMeasure_of_mem_laws) (M.ae_mem_chargedPoints T) hext hd)
  exact hunc (h t ht ω hω y hy)

/-- **Duality on the Borel σ-algebra.** Let the outcome spaces be standard Borel. On the Borel
σ-algebra, and on every extension inside the universal completion of the Borel σ-algebra, the
duality holds if and only if the box contains one up move and one down move at every reachable
history, and the factor maps take these values at countably many points only. -/
theorem hasLInftyDuality_iff_of_le_universalCompletion (M : RobustBinomialModel X) (T : ℕ)
    {m' : MeasurableSpace (History X T)} {𝒬' : Set (Measure[m'] (History X T))}
    (hext : IsExtension (M.laws T) 𝒬')
    (hle : m' ≤ @universalCompletion _ (History.instMeasurableSpace T)) :
    HasLInftyDuality 𝒬' ↔ M.IsDegenerate T ∧ M.HasCountableLevels T := by
  rw [hasLInftyDuality_iff_countable hext hle (by
    rw [chargedPoints_laws]; exact measurableSet_reachable T) (M.ae_mem_chargedPoints T),
    chargedPoints_laws, countable_reachable_iff]

/-- The case of the Borel σ-algebra itself. -/
theorem hasLInftyDuality_laws_iff (M : RobustBinomialModel X) (T : ℕ) :
    HasLInftyDuality (M.laws T) ↔ M.IsDegenerate T ∧ M.HasCountableLevels T :=
  M.hasLInftyDuality_iff_of_le_universalCompletion T (isExtension_refl _) le_universalCompletion

/-- If the box contains two up moves or two down moves at a reachable history before time `T`, the
duality fails on the Borel σ-algebra and on every extension inside the universal completion. At
`t = 0` the only history is `PUnit.unit`, and it is reachable. -/
theorem not_hasLInftyDuality_of_lt (M : RobustBinomialModel X) {t T : ℕ} (ht : t < T)
    {ω : History X t} (hω : ω ∈ M.reachable t)
    (hbox : M.uLo t ω < M.uHi t ω ∨ M.dLo t ω < M.dHi t ω) {m' : MeasurableSpace (History X T)}
    {𝒬' : Set (Measure[m'] (History X T))} (hext : IsExtension (M.laws T) 𝒬')
    (hle : m' ≤ @universalCompletion _ (History.instMeasurableSpace T)) :
    ¬ HasLInftyDuality 𝒬' := fun hd ↦ by
  have h := ((M.hasLInftyDuality_iff_of_le_universalCompletion T hext hle).1 hd).1 t ht ω hω
  exact hbox.elim (fun hu ↦ hu.ne h.1) fun hd' ↦ hd'.ne h.2

end RobustBinomialModel

/-! ### The classical binomial law -/

section CoinFlips

variable {X : ℕ → Type u} [∀ t, MeasurableSpace (X t)]

/-- The history up to time `t` along a sequence of coin flips: the outcome of step `s + 1` is `a s`
on heads and `b s` on tails. -/
def coinHistory (a b : ∀ t, X t) : ∀ t, (ℕ → Bool) → History X t
  | 0 => fun _ ↦ PUnit.unit
  | t + 1 => fun ω ↦ (coinHistory a b t ω, if ω t then a t else b t)

/-- The history along the flips is a measurable function of the flips. -/
theorem measurable_coinHistory (a b : ∀ t, X t) : ∀ t, Measurable (coinHistory a b t)
  | 0 => measurable_const
  | t + 1 => (measurable_coinHistory a b t).prodMk
      ((measurable_of_countable fun c : Bool ↦ if c then a t else b t).comp (measurable_pi_apply t))

omit [∀ t, MeasurableSpace (X t)] in
/-- The history up to time `t` depends on the first `t` flips only. -/
theorem coinHistory_congr (a b : ∀ t, X t) : ∀ {t : ℕ} {ω ω' : ℕ → Bool},
    (∀ s < t, ω s = ω' s) → coinHistory a b t ω = coinHistory a b t ω'
  | 0, _, _, _ => rfl
  | t + 1, ω, ω', h => by
    change (coinHistory a b t ω, if ω t then a t else b t) =
      (coinHistory a b t ω', if ω' t then a t else b t)
    rw [coinHistory_congr a b fun s hs ↦ h s (hs.trans t.lt_succ_self), h t t.lt_succ_self]

/-- The history up to time `t` is independent of the next flip. -/
theorem indepFun_coinHistory (a b : ∀ t, X t) (q : ℝ≥0) (hq : q ≤ 1) (t : ℕ) :
    IndepFun (coinHistory a b t) (fun ω ↦ ω t) (coinFlipMeasure q hq) := by
  classical
  have h := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ coinMeasure q hq) (X := fun _ c ↦ c)
    fun _ ↦ measurable_id).indepFun_finset (Finset.range t) {t} (by simp)
    fun _ ↦ measurable_pi_apply _
  let e : (Finset.range t → Bool) → ℕ → Bool := fun c i ↦ if hi : i ∈ Finset.range t then c ⟨i, hi⟩
    else false
  have he : Measurable e := Measurable.of_eval fun i ↦ by
    by_cases hi : i ∈ Finset.range t
    · simpa only [e, hi, dite_true] using measurable_pi_apply _
    · simp only [e, hi, dite_false, measurable_const]
  have h' := h.comp ((measurable_coinHistory a b t).comp he)
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
  refine h'.congr (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ rfl)
  exact coinHistory_congr a b fun s hs ↦ by simp [e, hs]

/-- **The classical binomial law is a law of the robust model.** Let `a t` be an outcome with a
factor in the up interval and `b t` one with a factor in the down interval, at every history, and
let `q` lie in the interval for the probability. If the outcome of step `t + 1` is `a t` on heads
and `b t` on tails, then i.i.d. `Bernoulli(q)` flips give a law of the model. -/
theorem RobustBinomialModel.map_coinHistory_mem_laws (M : RobustBinomialModel X) {a b : ∀ t, X t}
    {q : ℝ≥0} (hq : q ≤ 1) (ha : ∀ t ω, M.factor t (a t) ∈ Icc (M.uLo t ω) (M.uHi t ω))
    (hb : ∀ t ω, M.factor t (b t) ∈ Icc (M.dLo t ω) (M.dHi t ω))
    (hp : ∀ t ω, (q : ℝ) ∈ Icc (M.pLo t ω) (M.pHi t ω)) :
    ∀ t, (coinFlipMeasure q hq).map (coinHistory a b t) ∈ M.laws t
  | 0 => by
    change Measure.map (fun _ ↦ PUnit.unit) _ = Measure.dirac PUnit.unit
    rw [Measure.map_const, measure_univ, one_smul]
  | t + 1 => by
    let step : Bool → X t := fun c ↦ if c then a t else b t
    have hstep : Measurable step := measurable_of_countable _
    let ν : Measure (X t) := (coinMeasure q hq).map step
    have hν' : ν = ENNReal.ofReal q • Measure.dirac (a t) +
        ENNReal.ofReal (1 - q) • Measure.dirac (b t) := by
      ext s hs
      rw [Measure.map_apply hstep hs, ← lintegral_indicator_one (hstep hs), lintegral_fintype]
      by_cases h1 : a t ∈ s <;> by_cases h2 : b t ∈ s <;>
        simp [step, coinMeasure_singleton, indicator, h1, h2, hs, ENNReal.ofReal_sub]
    have hflip : (coinFlipMeasure q hq).map (fun ω ↦ ω t) = coinMeasure q hq :=
      Measure.infinitePi_map_eval _ t
    refine ⟨_, map_coinHistory_mem_laws M hq ha hb hp t,
      @Kernel.const _ _ (universalCompletion (History X t)) _ ν, fun ω ↦ ?_, fun S hS ↦ ?_⟩
    · refine subset_convexHull _ _ ⟨_, ha t ω, _, hb t ω, q, hp t ω, ?_⟩
      change ν.map _ = _
      rw [hν', Measure.map_add _ _ (M.measurable_factor t), Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' (M.measurable_factor t), Measure.map_dirac' (M.measurable_factor t)]
      all_goals exact (M.measurable_factor t).aemeasurable
    · have hind := (indepFun_coinHistory a b q hq t).comp measurable_id hstep
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_coinHistory a b t).aemeasurable
        (hstep.comp (measurable_pi_apply t)).aemeasurable).1 hind
      have h2 : (coinFlipMeasure q hq).map (step ∘ fun ω ↦ ω t) = ν := by
        rw [← Measure.map_map hstep (measurable_pi_apply t), hflip]
      rw [h2] at hprod
      have h3 : (coinFlipMeasure q hq).map (coinHistory a b (t + 1)) =
        ((coinFlipMeasure q hq).map (coinHistory a b t)).prod ν := hprod
      rw [h3]
      exact Measure.prod_apply hS

end CoinFlips

/-! ### Two models -/

section Examples

/-- The model with one factor map `Y` for all steps, up moves in `[2, 3]`, the down move `1 / 2`,
and probability `1 / 2`. -/
noncomputable def constantBoxModel {X : Type u} [MeasurableSpace X] (Y : X → ℝ) (hY : Measurable Y)
    (hr : range Y = Ioi 0) : RobustBinomialModel fun _ ↦ X where
  factor _ := Y
  measurable_factor _ := hY
  range_factor _ := hr
  uLo _ _ := 2
  uHi _ _ := 3
  dLo _ _ := 1 / 2
  dHi _ _ := 1 / 2
  pLo _ _ := 1 / 2
  pHi _ _ := 1 / 2
  measurable_uLo _ := measurable_const
  measurable_uHi _ := measurable_const
  measurable_dLo _ := measurable_const
  measurable_dHi _ := measurable_const
  measurable_pLo _ := measurable_const
  measurable_pHi _ := measurable_const
  uLo_le_uHi _ _ := by norm_num
  dLo_le_dHi _ _ := le_rfl
  pLo_le_pHi _ _ := le_rfl
  pLo_nonneg _ _ := by norm_num
  pHi_le_one _ _ := by norm_num
  pLo_lt_one _ _ := by norm_num
  pHi_pos _ _ := by norm_num
  dLo_pos _ _ := by norm_num
  dLo_lt_one _ _ := by norm_num
  one_lt_uHi _ _ := by norm_num

/-- The outcome of a step is the factor itself, a point of `(0, ∞)`. -/
noncomputable def halfLineModel : RobustBinomialModel fun _ ↦ Ioi (0 : ℝ) :=
  constantBoxModel Subtype.val measurable_subtype_coe Subtype.range_coe

/-- For every `T ≥ 1` the duality holds on the completion for the laws of `halfLineModel` and
fails on the Borel σ-algebra. -/
theorem duality_halfLineModel {T : ℕ} (hT : 0 < T) :
    HasLInftyDuality (completedFamily (halfLineModel.laws T)) ∧
      ¬ HasLInftyDuality (halfLineModel.laws T) :=
  have : StandardBorelSpace (Ioi (0 : ℝ)) := measurableSet_Ioi.standardBorel
  ⟨halfLineModel.hasLInftyDuality_completedFamily_of_injective (fun _ ↦ Subtype.val_injective) T,
    halfLineModel.not_hasLInftyDuality_of_lt hT (ω := PUnit.unit) trivial
      (.inl (by norm_num [halfLineModel, constantBoxModel])) (isExtension_refl _)
      le_universalCompletion⟩

/-- The outcome of a step is a real number `x`. The factor is `x` for `x > 0` and `2` for `x ≤ 0`.
-/
noncomputable def realLineModel : RobustBinomialModel fun _ ↦ ℝ :=
  constantBoxModel (fun x ↦ if x ≤ 0 then 2 else x)
    (measurable_const.ite measurableSet_Iic measurable_id) (by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x ≤ 0
        · simp [hx]
        · simp only [ite_eq_right hx]
          exact not_le.1 hx
      · intro hy
        exact ⟨y, by simp [not_le.2 (mem_Ioi.1 hy)]⟩)

/-- For every `T ≥ 1` the duality fails for `realLineModel` on every extension. -/
theorem not_duality_realLineModel {T : ℕ} (hT : 0 < T)
    {m' : MeasurableSpace (History (fun _ ↦ ℝ) T)} {𝒬' : Set (Measure[m'] (History (fun _ ↦ ℝ) T))}
    (hext : IsExtension (realLineModel.laws T) 𝒬') : ¬ HasLInftyDuality 𝒬' := by
  refine realLineModel.not_hasLInftyDuality_of_uncountable_level hT (ω := PUnit.unit) trivial
    (y := 2) (.inl ⟨le_rfl, by norm_num [realLineModel, constantBoxModel]⟩) (fun h ↦ ?_) hext
  have h1 : (Iic (0 : ℝ)).Countable := h.mono fun x hx ↦ by
    simp [realLineModel, constantBoxModel, mem_Iic.1 hx]
  exact Cardinal.Real.Ioo_countable_iff.not.2 (by norm_num : ¬ (0 : ℝ) ≤ -1)
    (h1.mono fun x hx ↦ hx.2.le)

end Examples

end MathFinLib
