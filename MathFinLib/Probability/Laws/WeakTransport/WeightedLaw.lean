/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.LawsStandardBorel
public import MathFinLib.Probability.Laws.WeakConvergenceBorel
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Laws with a finite weighted moment

For a Polish space `Y` and a continuous weight `w`, `WeightedLaw w` is the set of the probability
measures under which `w` is integrable, with weak convergence together with convergence of `∫ w`.
It is second countable, metrizable and standard Borel, and integrals of continuous functions bounded
by a multiple of `w` are continuous on it. A convex, lower semicontinuous function of weighted laws
is a supremum of affine ones; the proof separates, by Hahn-Banach, its epigraph from a box in
finitely many integrals.

## Main definitions

* `WeightedLaw`: the laws with a finite weighted moment.
* `WeightedLaw.mix`: finite mixtures of weighted laws.
* `WeightedLaw.IsConvex`: convexity of a function of laws along mixtures.

## Main results

* `WeightedLaw.continuous_integral`: continuity of integrals.
* `WeightedLaw.ext`, `WeightedLaw.ofReal_integral_weight`,
  `WeightedLaw.ofReal_integral_eq_lintegral`: equality of laws and lower integrals.
* `WeightedLaw.IsConvex.le_sum`: Jensen's inequality for finite mixtures.
* `WeightedLaw.IsConvex.exists_affine_le`: affine minorants of a convex, lower semicontinuous
  function of laws.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019]. The proofs here are different.

## Tags

weak convergence, probability measures, weak optimal transport, Hahn-Banach, MSC 49Q22, MSC 60B10
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The laws under which the weight `w` is integrable, with the topology of weak convergence
together with convergence of `∫ w`. -/
def WeightedLaw (w : C(Y, ℝ)) : Type _ := {p : ProbabilityMeasure Y // Integrable w (p : Measure Y)}

namespace WeightedLaw

variable {w : C(Y, ℝ)}

/-- The measure of a weighted law. -/
def toMeasure (p : WeightedLaw w) : Measure Y := (p.1 : Measure Y)

/-- A weighted law is a probability measure. -/
instance (p : WeightedLaw w) : IsProbabilityMeasure p.toMeasure := p.1.2

/-- The σ-algebra inherited from the laws. -/
instance : MeasurableSpace (WeightedLaw w) := inferInstanceAs (MeasurableSpace (Subtype _))

/-- Weak convergence together with convergence of `∫ w`. -/
noncomputable instance : TopologicalSpace (WeightedLaw w) :=
  .induced (fun p ↦ (p.1, ∫ y, w y ∂p.toMeasure)) inferInstance

/-- Weighted laws form a metrizable space. -/
instance : TopologicalSpace.MetrizableSpace (WeightedLaw w) := by
  have h : IsEmbedding fun p : WeightedLaw w ↦ (p.1, ∫ y, w y ∂p.toMeasure) :=
    ⟨⟨rfl⟩, fun _ _ h ↦ Subtype.ext (Prod.ext_iff.1 h).1⟩
  exact h.metrizableSpace

/-- Weighted laws form a second countable space. -/
instance : SecondCountableTopology (WeightedLaw w) := by
  have h : IsInducing fun p : WeightedLaw w ↦ (p.1, ∫ y, w y ∂p.toMeasure) := ⟨rfl⟩
  exact h.secondCountableTopology

/-- The σ-algebra on weighted laws is the Borel σ-algebra. -/
instance : BorelSpace (WeightedLaw w) := by
  refine ⟨?_⟩
  set g : WeightedLaw w → ProbabilityMeasure Y × ℝ := fun p ↦ (p.1, ∫ y, w y ∂p.toMeasure)
  have hI : Measurable fun q : ProbabilityMeasure Y ↦ ∫ y, w y ∂(q : Measure Y) := by
    have h : StronglyMeasurable fun q : Unit × Y ↦ w q.2 :=
      (w.continuous.comp continuous_snd).stronglyMeasurable
    exact (h.integral_probabilityMeasure.comp_measurable
      (measurable_prodMk_left (x := ()))).measurable
  have hg : borel (WeightedLaw w) = MeasurableSpace.comap g Prod.instMeasurableSpace := by
    rw [BorelSpace.measurable_eq (α := ProbabilityMeasure Y × ℝ)]
    exact borel_comap
  have hv : Measurable fun p : WeightedLaw w ↦ p.1 := measurable_subtype_coe
  rw [hg]
  refine le_antisymm ?_ (hv.prodMk (hI.comp hv)).comap_le
  exact (measurable_fst.comp (comap_measurable g)).comap_le

/-- Weighted laws form a standard Borel space. -/
instance : StandardBorelSpace (WeightedLaw w) := by
  have h : MeasurableSet {p : ProbabilityMeasure Y | Integrable w (p : Measure Y)} := by
    have : {p : ProbabilityMeasure Y | Integrable w (p : Measure Y)} =
        {p : ProbabilityMeasure Y | ∫⁻ y, ‖w y‖ₑ ∂(p : Measure Y) < ∞} := by
      ext p
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.continuous.aestronglyMeasurable, h⟩⟩
    rw [this]
    exact measurableSet_lt ((Measure.measurable_lintegral
      w.continuous.eNorm.measurable).comp measurable_subtype_coe) measurable_const
  exact h.standardBorel

omit [PolishSpace Y] in
/-- Convergence of weighted laws: weak convergence and convergence of `∫ w`. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → WeightedLaw w} {p : WeightedLaw w} :
    Tendsto u l (𝓝 p) ↔ Tendsto (fun i ↦ (u i).1) l (𝓝 p.1) ∧
      Tendsto (fun i ↦ ∫ y, w y ∂(u i).toMeasure) l (𝓝 (∫ y, w y ∂p.toMeasure)) := by
  have h : IsInducing fun p : WeightedLaw w ↦ (p.1, ∫ y, w y ∂p.toMeasure) := ⟨rfl⟩
  rw [h.tendsto_nhds_iff]
  exact Prod.tendsto_iff _ _

omit [PolishSpace Y] in
/-- A continuous function that grows at most like the weight is integrable under every weighted
law. -/
theorem integrable_of_abs_le {φ : C(Y, ℝ)} {a : ℝ} (hφ : ∀ y, |φ y| ≤ a * w y)
    (p : WeightedLaw w) : Integrable φ p.toMeasure :=
  (Integrable.const_mul p.2 a).mono' φ.continuous.aestronglyMeasurable (.of_forall hφ)

/-- A continuous function that grows at most like the weight has an integral that is continuous in
the law. -/
theorem continuous_integral {φ : C(Y, ℝ)} {a : ℝ} (hφ : ∀ y, |φ y| ≤ a * w y) :
    Continuous fun p : WeightedLaw w ↦ ∫ y, φ y ∂p.toMeasure := by
  refine continuous_iff_seqContinuous.2 fun u p hu ↦ ?_
  obtain ⟨hu1, hu2⟩ := tendsto_iff.1 hu
  have hint (q : WeightedLaw w) : Integrable w q.toMeasure := q.2
  have key (φ : C(Y, ℝ)) (hφ : ∀ y, |φ y| ≤ a * w y) (c : ℝ) (hc : c < ∫ y, φ y ∂p.toMeasure) :
      ∀ᶠ n in atTop, c < ∫ y, φ y ∂(u n).toMeasure := by
    have hφi := integrable_of_abs_le hφ
    set f : Y → ℝ := fun y ↦ a * w y + φ y
    have hf0 (y) : 0 ≤ f y := by
      have := (abs_le.1 (hφ y)).1
      simp only [f]; linarith
    have hfc : Continuous f := by fun_prop
    have hfi (q : WeightedLaw w) : ∫ y, f y ∂q.toMeasure =
        a * ∫ y, w y ∂q.toMeasure + ∫ y, φ y ∂q.toMeasure := by
      rw [integral_add ((hint q).const_mul a) (hφi q), integral_const_mul]
    have hfl (q : WeightedLaw w) : ∫⁻ y, ENNReal.ofReal (f y) ∂q.toMeasure =
        ENNReal.ofReal (∫ y, f y ∂q.toMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal (((hint q).const_mul a).add (hφi q))
        (.of_forall hf0)).symm
    have hle : ENNReal.ofReal (∫ y, f y ∂p.toMeasure) ≤
        liminf (fun n ↦ ENNReal.ofReal (∫ y, f y ∂(u n).toMeasure)) atTop := by
      simp only [← hfl]
      exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hfc hf0
        fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu1 hG
    set ε := (∫ y, φ y ∂p.toMeasure - c) / 2 with hε
    have hε0 : 0 < ε := by linarith
    have h1 : ∀ᶠ n in atTop, ∫ y, f y ∂p.toMeasure - ε < ∫ y, f y ∂(u n).toMeasure := by
      rcases lt_or_ge (∫ y, f y ∂p.toMeasure - ε) 0 with h | h
      · exact .of_forall fun n ↦ h.trans_le (integral_nonneg hf0)
      · have hlt : ENNReal.ofReal (∫ y, f y ∂p.toMeasure - ε) <
            ENNReal.ofReal (∫ y, f y ∂p.toMeasure) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hle)] with n hn
        exact (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1
    have h2 : ∀ᶠ n in atTop, a * ∫ y, w y ∂(u n).toMeasure <
        a * ∫ y, w y ∂p.toMeasure + ε :=
      (hu2.const_mul a).eventually_lt_const (by linarith)
    filter_upwards [h1, h2] with n hn hn'
    rw [hfi, hfi] at hn
    linarith
  refine tendsto_order.2 ⟨key φ hφ, fun c hc ↦ ?_⟩
  have h := key (-φ) (by simpa using hφ) (-c) (by simpa [integral_neg] using hc)
  simpa [integral_neg] using h

omit [PolishSpace Y] [BorelSpace Y] in
/-- Laws with the same measure are equal. -/
theorem ext {p q : WeightedLaw w} (h : p.toMeasure = q.toMeasure) : p = q :=
  Subtype.ext (Subtype.ext h)

/-- The finite mixture of weighted laws. -/
noncomputable def mix {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0) (ha : ∑ i ∈ s, a i = 1)
    (p : ι → WeightedLaw w) : WeightedLaw w :=
  ⟨⟨∑ i ∈ s, a i • (p i).toMeasure, ⟨by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one]
    exact_mod_cast ha⟩⟩,
    integrable_finsetSum_measure.2 fun i _ ↦ (p i).2.smul_measure_nnreal⟩

omit [PolishSpace Y] [BorelSpace Y] in
/-- The measure of a mixture. -/
theorem toMeasure_mix {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0) (ha : ∑ i ∈ s, a i = 1)
    (p : ι → WeightedLaw w) : (mix s a ha p).toMeasure = ∑ i ∈ s, a i • (p i).toMeasure := rfl

omit [PolishSpace Y] [BorelSpace Y] in
/-- Lower integrals against a mixture. -/
theorem lintegral_mix {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0) (ha : ∑ i ∈ s, a i = 1)
    (p : ι → WeightedLaw w) (f : Y → ℝ≥0∞) :
    ∫⁻ y, f y ∂(mix s a ha p).toMeasure = ∑ i ∈ s, a i * ∫⁻ y, f y ∂(p i).toMeasure := by
  rw [toMeasure_mix, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_smul_measure _ _

omit [PolishSpace Y] [BorelSpace Y] in
/-- Integrals against a mixture. -/
theorem integral_mix {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0) (ha : ∑ i ∈ s, a i = 1)
    (p : ι → WeightedLaw w) {f : Y → ℝ} (hf : ∀ i, Integrable f (p i).toMeasure) :
    ∫ y, f y ∂(mix s a ha p).toMeasure = ∑ i ∈ s, a i * ∫ y, f y ∂(p i).toMeasure := by
  rw [toMeasure_mix, integral_finsetSum_measure fun i _ ↦ (hf i).smul_measure_nnreal]
  simp [integral_smul_nnreal_measure, NNReal.smul_def]

omit [PolishSpace Y] [BorelSpace Y] in
/-- The measure of a weighted law depends measurably on the law. -/
theorem measurable_toMeasure : Measurable fun p : WeightedLaw w ↦ p.toMeasure :=
  measurable_subtype_coe.comp
    (measurable_subtype_coe (p := fun p : ProbabilityMeasure Y ↦ Integrable w (p : Measure Y)))

omit [PolishSpace Y] [BorelSpace Y] in
/-- A mixture of measurably chosen laws depends measurably on the point. -/
theorem measurable_mix {X ι : Type*} [MeasurableSpace X] (s : Finset ι) (a : ι → ℝ≥0)
    (ha : ∑ i ∈ s, a i = 1) {p : ι → X → WeightedLaw w} (hp : ∀ i, Measurable (p i)) :
    Measurable fun x ↦ mix s a ha fun i ↦ p i x := by
  refine Measurable.subtype_mk (Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_))
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    ((Measure.measurable_coe ht).comp (measurable_toMeasure.comp (hp i))).const_smul (a i)

omit [PolishSpace Y] in
/-- Forgetting the mean of the weight is continuous. -/
theorem continuous_val : Continuous fun p : WeightedLaw w ↦ p.1 :=
  continuous_iff_continuousAt.2 fun _ ↦ (tendsto_iff.1 tendsto_id).1

omit [PolishSpace Y] [BorelSpace Y] in
/-- The mean of the weight as a lower integral. -/
theorem ofReal_integral_weight (hw : ∀ y, 1 ≤ w y) (p : WeightedLaw w) :
    ENNReal.ofReal (∫ y, w y ∂p.toMeasure) = ∫⁻ y, ENNReal.ofReal (w y) ∂p.toMeasure :=
  ofReal_integral_eq_lintegral_ofReal p.2 (ae_of_all _ fun y ↦ zero_le_one.trans (hw y))

omit [PolishSpace Y] in
/-- For a nonnegative continuous function of the growth of the weight, the lower integral is the
integral. -/
theorem ofReal_integral_eq_lintegral {f : C(Y, ℝ)} {a : ℝ} (h0 : ∀ y, 0 ≤ f y)
    (ha : ∀ y, f y ≤ a * w y) (p : WeightedLaw w) :
    ENNReal.ofReal (∫ y, f y ∂p.toMeasure) = ∫⁻ y, ENNReal.ofReal (f y) ∂p.toMeasure :=
  ofReal_integral_eq_lintegral_ofReal
    (integrable_of_abs_le (a := a) (fun y ↦ by rw [abs_of_nonneg (h0 y)]; exact ha y) p)
    (ae_of_all _ h0)

/-- A function of laws is convex: its value at a mixture is at most the mixture of the values. -/
def IsConvex (G : WeightedLaw w → ℝ≥0∞) : Prop :=
  ∀ (p q r : WeightedLaw w) (a b : ℝ≥0), a + b = 1 →
    r.toMeasure = a • p.toMeasure + b • q.toMeasure → G r ≤ a * G p + b * G q

omit [PolishSpace Y] [BorelSpace Y] in
/-- Jensen's inequality for a finite mixture. -/
theorem IsConvex.le_sum {G : WeightedLaw w → ℝ≥0∞} (hG : IsConvex G) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ≥0) (p : ι → WeightedLaw w) (ha : ∑ i ∈ s, a i = 1) {r : WeightedLaw w}
    (hr : r.toMeasure = ∑ i ∈ s, a i • (p i).toMeasure) : G r ≤ ∑ i ∈ s, a i * G (p i) := by
  classical
  induction s using Finset.induction_on generalizing a r with
  | empty => simp at ha
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at ha hr ⊢
    by_cases hai : a i = 0
    · rw [hai, zero_add] at ha
      rw [hai, zero_smul, zero_add] at hr
      simpa [hai] using ih a ha hr
    set t := ∑ j ∈ s, a j with ht
    by_cases ht0 : t = 0
    · have h0 : ∀ j ∈ s, a j = 0 := Finset.sum_eq_zero_iff.1 ht0
      have h1 : a i = 1 := by rwa [ht0, add_zero] at ha
      have h2 : r = p i := WeightedLaw.ext <| by
        rw [hr, h1, one_smul, Finset.sum_eq_zero fun j hj ↦ by rw [h0 j hj, zero_smul], add_zero]
      simp [h1, h2]
    have hb : ∑ j ∈ s, a j / t = 1 := by rw [← Finset.sum_div, ← ht, div_self ht0]
    set q : WeightedLaw w := mix s (fun j ↦ a j / t) hb p
    have htq : t • q.toMeasure = ∑ j ∈ s, a j • (p j).toMeasure := by
      rw [toMeasure_mix, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ ht0]
    refine (hG (p i) q r (a i) t ha (by rw [htq, hr])).trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_right (ih (fun j ↦ a j / t) hb (toMeasure_mix _ _ _ _)) _).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ ht0]

end WeightedLaw

/-- **A convex, lower semicontinuous function of laws is a supremum of affine ones.** Below its
value at `ν` there is a continuous `φ` of the growth of the weight and a constant `c` such that
`c - ∫ φ dp` is at most `G p` for every law `p` and exceeds `r` at `ν`. -/
theorem WeightedLaw.IsConvex.exists_affine_le {w : C(Y, ℝ)} (hw : ∀ y, 1 ≤ w y)
    {G : WeightedLaw w → ℝ≥0∞} (hG : WeightedLaw.IsConvex G) (hG' : LowerSemicontinuous G)
    {ν : WeightedLaw w} {r : ℝ≥0} (hr : r < G ν) :
    ∃ (φ : C(Y, ℝ)) (a c : ℝ), (∀ y, |φ y| ≤ a * w y) ∧
      (∀ p, (c : EReal) ≤ (G p : EReal) + ((∫ y, φ y ∂p.toMeasure : ℝ) : EReal)) ∧
      (r : ℝ) < c - ∫ y, φ y ∂ν.toMeasure := by
  obtain ⟨ψ, hψ, hψt⟩ := exists_seq_forall_tendsto_integral_imp (Y := Y)
  obtain ⟨r', hrr', hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  replace hrr' : r < r' := mod_cast hrr'
  -- finitely many integrals control `G` near `ν`
  obtain ⟨n, ε, hε, hn⟩ : ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ p : WeightedLaw w,
      (∀ j < n, |∫ y, ψ j y ∂p.toMeasure - ∫ y, ψ j y ∂ν.toMeasure| < ε) →
      |∫ y, w y ∂p.toMeasure - ∫ y, w y ∂ν.toMeasure| < ε → (r' : ℝ≥0∞) < G p := by
    by_contra! h
    choose p hpψ hpw hpG using fun n : ℕ ↦ h n (1 / (n + 1)) Nat.one_div_pos_of_nat
    have hlim : ∀ (f : ℕ → ℝ) (x : ℝ), (∀ᶠ n : ℕ in atTop, |f n - x| < 1 / (n + 1)) →
        Tendsto f atTop (𝓝 x) := fun f x hf ↦
      tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
        (hf.mono fun _ h ↦ h.le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hp : Tendsto p atTop (𝓝 ν) := WeightedLaw.tendsto_iff.2
      ⟨hψt _ _ fun j ↦ hlim _ _ ((eventually_gt_atTop j).mono fun n hj ↦ hpψ n j hj),
        hlim _ _ (.of_forall hpw)⟩
    obtain ⟨m, hm⟩ := (hp.eventually (hG' ν _ hr')).exists
    exact (hpG m).not_gt hm
  -- separate the epigraph of `G`, seen through these integrals, from a box
  let Φ : Y → (Fin n → ℝ) × ℝ := fun y ↦ (fun j ↦ ψ j y, w y)
  let T : WeightedLaw w → (Fin n → ℝ) × ℝ := fun p ↦ ∫ y, Φ y ∂p.toMeasure
  have hψi (p : WeightedLaw w) : Integrable (fun y (j : Fin n) ↦ ψ j y) p.toMeasure :=
    .of_eval fun j ↦ (ψ j).integrable _
  have hΦ (p : WeightedLaw w) : Integrable Φ p.toMeasure := (hψi p).prodMk p.2
  have hT (p : WeightedLaw w) :
      T p = (fun j : Fin n ↦ ∫ y, ψ j y ∂p.toMeasure, ∫ y, w y ∂p.toMeasure) := by
    refine (integral_pair (hψi p) p.2).trans (Prod.ext (funext fun j ↦ ?_) rfl)
    exact eval_integral (fun i : Fin n ↦ (ψ i).integrable _) j
  let A : Set (((Fin n → ℝ) × ℝ) × ℝ) :=
    {x | ∃ p, T p = x.1 ∧ 0 ≤ x.2 ∧ G p ≤ ENNReal.ofReal x.2}
  have hA : Convex ℝ A := by
    rintro x ⟨p, hp, hx, hpG⟩ z ⟨q, hq, hz, hqG⟩ α β hα hβ hαβ
    have hab : α.toNNReal + β.toNNReal = 1 := by
      rw [← Real.toNNReal_add hα hβ, hαβ, Real.toNNReal_one]
    have hs : ∑ i, ![α.toNNReal, β.toNNReal] i = 1 := by simpa using hab
    let m := WeightedLaw.mix Finset.univ _ hs ![p, q]
    have hm : m.toMeasure = α.toNNReal • p.toMeasure + β.toNNReal • q.toMeasure := by
      simp [m, WeightedLaw.toMeasure_mix, Fin.sum_univ_two]
    refine ⟨m, ?_, add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hz), ?_⟩
    · change ∫ y, Φ y ∂m.toMeasure = α • x.1 + β • z.1
      rw [hm, integral_add_measure (hΦ p).smul_measure_nnreal (hΦ q).smul_measure_nnreal,
        integral_smul_nnreal_measure, integral_smul_nnreal_measure, ← hp, ← hq,
        NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hα, Real.coe_toNNReal _ hβ]
    · calc G m ≤ α.toNNReal * G p + β.toNNReal * G q := hG p q m _ _ hab hm
        _ ≤ ENNReal.ofReal α * ENNReal.ofReal x.2 + ENNReal.ofReal β * ENNReal.ofReal z.2 :=
          add_le_add (mul_le_mul_right hpG _) (mul_le_mul_right hqG _)
        _ = ENNReal.ofReal (α * x.2 + β * z.2) := by
          rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
            ← ENNReal.ofReal_add (mul_nonneg hα hx) (mul_nonneg hβ hz)]
  have hBA : Disjoint (Metric.ball (T ν) ε ×ˢ Iio (r' : ℝ)) A := by
    rw [Set.disjoint_left]
    rintro x ⟨hx, hxr⟩ ⟨p, hp, -, hpG⟩
    rw [Metric.mem_ball, ← hp, hT, hT, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε] at hx
    refine (hn p (fun j hj ↦ hx.1 ⟨j, hj⟩) hx.2).not_ge (hpG.trans ?_)
    exact (ENNReal.ofReal_le_ofReal (le_of_lt hxr)).trans_eq ENNReal.ofReal_coe_nnreal
  obtain ⟨f, u, hfB, hfA⟩ := geometric_hahn_banach_open
    ((convex_ball _ _).prod (convex_Iio _)) (Metric.isOpen_ball.prod isOpen_Iio) hA hBA
  let g := f.comp (.inl ℝ ((Fin n → ℝ) × ℝ) ℝ)
  let b := f (0, 1)
  have hf (x : (Fin n → ℝ) × ℝ) (s : ℝ) : f (x, s) = g x + s * b := by
    have : (x, s) = (x, (0 : ℝ)) + s • ((0 : (Fin n → ℝ) × ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul]
    rfl
  have hB (s : ℝ) (hs : s < r') : g (T ν) + s * b < u :=
    hf _ _ ▸ hfB _ ⟨Metric.mem_ball_self hε, hs⟩
  have hr'0 : (0 : ℝ) < r' := mod_cast zero_le.trans_lt hrr'
  have h0 : g (T ν) < u := by simpa using hB 0 hr'0
  have hb : 0 ≤ b := by
    by_contra! hb
    have := hB _ ((div_neg_of_pos_of_neg (sub_pos.2 h0) hb).trans hr'0)
    rw [div_mul_cancel₀ _ hb.ne] at this
    linarith
  have hA' (p : WeightedLaw w) (hp : G p ≠ ∞) : u ≤ g (T p) + (G p).toReal * b :=
    hf _ _ ▸ hfA _ ⟨p, rfl, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hp).ge⟩
  -- the affine function
  suffices ∃ l c : ℝ, (∀ p, G p ≠ ∞ → c ≤ (G p).toReal + l * g (T p)) ∧
      (r : ℝ) < c - l * g (T ν) by
    obtain ⟨l, c, h1, h2⟩ := this
    have hint (p : WeightedLaw w) : ∫ y, l * g (Φ y) ∂p.toMeasure = l * g (T p) := by
      rw [integral_const_mul, g.integral_comp_comm (hΦ p)]
    refine ⟨⟨fun y ↦ l * g (Φ y), by fun_prop⟩, |l| * ‖g‖, c, fun y ↦ ?_, fun p ↦ ?_, ?_⟩
    · have hΦw : ‖Φ y‖ ≤ w y := by
        have hw0 : 0 ≤ w y := zero_le_one.trans (hw y)
        refine max_le ((pi_norm_le_iff_of_nonneg hw0).2 fun j ↦ (hψ j y).trans (hw y)) ?_
        exact (Real.norm_of_nonneg hw0).le
      rw [ContinuousMap.coe_mk, abs_mul, mul_assoc, ← Real.norm_eq_abs (g _)]
      exact mul_le_mul_of_nonneg_left (g.le_opNorm_of_le hΦw) (abs_nonneg l)
    · simp only [ContinuousMap.coe_mk, hint]
      rcases eq_or_ne (G p) ∞ with hp | hp
      · rw [hp, EReal.coe_ennreal_top, EReal.top_add_coe]
        exact le_top
      · rw [← EReal.coe_ennreal_toReal hp]
        exact_mod_cast h1 p hp
    · simpa only [ContinuousMap.coe_mk, hint] using h2
  rcases hb.eq_or_lt with hb | hb
  · have hδ : 0 < u - g (T ν) := sub_pos.2 h0
    refine ⟨(r + 1) / (u - g (T ν)), (r + 1) / (u - g (T ν)) * u, fun p hp ↦ ?_, ?_⟩
    · have h := hA' p hp
      rw [← hb, mul_zero, add_zero] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
        (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    · rw [← mul_sub, div_mul_cancel₀ _ hδ.ne']
      exact lt_add_one _
  · refine ⟨b⁻¹, b⁻¹ * u, fun p hp ↦ ?_, ?_⟩
    · rw [inv_mul_le_iff₀ hb, mul_add, mul_inv_cancel_left₀ hb.ne', mul_comm b, add_comm]
      exact hA' p hp
    · have h : g (T ν) + r' * b ≤ u := by
        by_contra! h
        have := hB ((u - g (T ν)) / b) (by rw [div_lt_iff₀ hb]; linarith)
        rw [div_mul_cancel₀ _ hb.ne'] at this
        linarith
      rw [← mul_sub, lt_inv_mul_iff₀ hb, mul_comm]
      have : (r : ℝ) * b < r' * b := mul_lt_mul_of_pos_right (mod_cast hrr') hb
      linarith

end MathFinLib
