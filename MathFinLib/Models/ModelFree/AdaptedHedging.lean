/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.AdaptedWasserstein
public import MathFinLib.Probability.Martingales.MartingaleTransport
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Hedging errors are stable in the adapted Wasserstein distance

A claim `C` on a path of prices is hedged with capital `m` and a Borel trading strategy whose
holdings have norm at most `k`; the hedging error of a model is the least mean shortfall. For a
claim that is `L`-Lipschitz in the path the hedging error is `(L + 2 k)`-Lipschitz in the model,
for the adapted Wasserstein distance. A bicausal coupling turns a strategy of one model into a
strategy of the other: the conditional mean of its holding given the own past.

## Main definitions

* `MathFinLib.BoundedStrategy`: a Borel trading strategy with bounded holdings.
* `MathFinLib.hedgingError`: the least mean shortfall of a hedge.

## Main results

* `MathFinLib.abs_hedgingError_sub_le`: stability of the hedging error.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020], Theorem 1.5, for another
  adapted distance.
* [G. Pflug and A. Pichler, *A distance for multistage stochastic optimization
  models*][PflugPichler2012], for the distance used here.

## Tags

adapted Wasserstein distance, causal transport, hedging, model risk, MSC 91G20, MSC 49Q22,
MSC 60G42
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathFinLib

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Borel trading strategy with holdings of norm at most `k`: the holding from date `j` to date
`j + 1` depends on the prices up to date `j`. -/
structure BoundedStrategy (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (k : ℝ≥0) where
  /-- The holding at date `j`. -/
  holding (j : Fin n) : (Iic j.castSucc → E) → StrongDual ℝ E
  measurable (j : Fin n) : Measurable (holding j)
  norm_le (j : Fin n) (s : Iic j.castSucc → E) : ‖holding j s‖ ≤ k

/-- The gain of a strategy along the path `s`. -/
noncomputable abbrev BoundedStrategy.gain [MeasurableSpace E] {k : ℝ≥0}
    (H : BoundedStrategy n E k) (s : Fin (n + 1) → E) : ℝ :=
  MartingaleTransport.gain H.holding s

/-- The least mean shortfall `E_P (C - m - ∑ⱼ Hⱼ (sⱼ₊₁ - sⱼ))⁺` of a hedge of the claim `C` that
starts with capital `m`, over the strategies with holdings of norm at most `k`. This is the meaning
for a Borel claim whose shortfalls are integrable, such as a Lipschitz claim in a model with first
moments; an integral that does not exist counts as `0`. -/
noncomputable def hedgingError [MeasurableSpace E] (P : ProbabilityMeasure (Fin (n + 1) → E))
    (C : (Fin (n + 1) → E) → ℝ) (m : ℝ) (k : ℝ≥0) : ℝ :=
  ⨅ H : BoundedStrategy n E k, ∫ s, max (C s - m - H.gain s) 0 ∂(P : Measure (Fin (n + 1) → E))

namespace BoundedStrategy

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℝ≥0}

omit [BorelSpace E] in
/-- The holdings along one random path, applied to the increments of an integrable one, are
integrable. -/
private theorem integrable_holding_apply (H : BoundedStrategy n E k) {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y : Ω → Fin (n + 1) → E} (hX : Measurable X) (hY : Integrable Y μ)
    (j : Fin n) :
    Integrable (fun ω ↦ H.holding j (fun i ↦ X ω i) (Y ω j.succ - Y ω j.castSucc)) μ := by
  have h := H.measurable j
  refine Integrable.mono' (((hY.eval j.succ).sub (hY.eval j.castSucc)).norm.const_mul k) ?_
    (ae_of_all _ fun ω ↦ (H.holding j _).le_of_opNorm_le (H.norm_le j _) _)
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (AEStronglyMeasurable.prodMk (f := fun ω ↦ H.holding j fun i ↦ X ω i)
      (by fun_prop : Measurable _).aestronglyMeasurable
      ((hY.eval j.succ).sub (hY.eval j.castSucc)).aestronglyMeasurable)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The holdings along the path `y`, applied to the increments of `x` and of `y`, give gains that
differ by at most `2 k ∑ᵢ ‖xᵢ - yᵢ‖`. -/
private theorem sum_apply_sub_gain_le (H : BoundedStrategy n E k) (x y : Fin (n + 1) → E) :
    |∑ j : Fin n, H.holding j (fun i ↦ y i) (x j.succ - x j.castSucc) - H.gain y| ≤
      2 * k * ∑ i, ‖x i - y i‖ := by
  have h1 : ∑ j : Fin n, ‖x j.succ - y j.succ‖ ≤ ∑ i, ‖x i - y i‖ := by
    rw [Fin.sum_univ_succ (fun i ↦ ‖x i - y i‖)]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have h2 : ∑ j : Fin n, ‖x j.castSucc - y j.castSucc‖ ≤ ∑ i, ‖x i - y i‖ := by
    rw [Fin.sum_univ_castSucc (fun i ↦ ‖x i - y i‖)]
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [gain, MartingaleTransport.gain, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  calc ‖∑ j : Fin n, (H.holding j (fun i ↦ y i) (x j.succ - x j.castSucc) -
        H.holding j (fun i ↦ y i) (y j.succ - y j.castSucc))‖
      ≤ ∑ j : Fin n, k * (‖x j.succ - y j.succ‖ + ‖x j.castSucc - y j.castSucc‖) := by
        refine norm_sum_le_of_le _ fun j _ ↦ ?_
        rw [← map_sub, sub_sub_sub_comm]
        exact (H.holding j _).le_of_opNorm_le_of_le (H.norm_le j _) (norm_sub_le _ _)
    _ ≤ 2 * k * ∑ i, ‖x i - y i‖ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_comm 2, mul_assoc, two_mul]
        gcongr

end BoundedStrategy

section

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {C : (Fin (n + 1) → E) → ℝ} {L : ℝ≥0}

private theorem integrable_shortfall (hC : ∀ x y, |C x - C y| ≤ L * ∑ i, ‖x i - y i‖)
    {μ : Measure (Fin (n + 1) → E)} [IsFiniteMeasure μ] (hμ : Integrable id μ) (m : ℝ) {k : ℝ≥0}
    (H : BoundedStrategy n E k) : Integrable (fun s ↦ max (C s - m - H.gain s) 0) μ :=
  (((integrable_of_abs_sub_le_sum hC hμ).sub (integrable_const m)).sub
    (integrable_finsetSum _ fun j _ ↦ H.integrable_holding_apply measurable_id hμ j)).pos_part

variable {P Q : ProbabilityMeasure (Fin (n + 1) → E)}

/-- Along a bicausal coupling, a hedge in the second model gives one in the first, with mean
shortfall larger by at most `L + 2 k` times the cost of the coupling. -/
private theorem exists_shortfall_le
    (hP : Integrable id (P : Measure (Fin (n + 1) → E)))
    (hQ : Integrable id (Q : Measure (Fin (n + 1) → E)))
    (hC : ∀ x y, |C x - C y| ≤ L * ∑ i, ‖x i - y i‖) (m : ℝ) {k : ℝ≥0}
    {π : ProbabilityMeasure (PathPair (n + 1) E)} (hπ : IsBicausalCoupling P Q π)
    (hc : ∫⁻ z : PathPair (n + 1) E, ∑ i, edist (z.1 i) (z.2 i) ∂π.toMeasure ≠ ∞)
    (H : BoundedStrategy n E k) :
    ∃ G : BoundedStrategy n E k,
      ∫ s, max (C s - m - G.gain s) 0 ∂(P : Measure (Fin (n + 1) → E)) ≤
        ∫ s, max (C s - m - H.gain s) 0 ∂(Q : Measure (Fin (n + 1) → E)) +
          (L + 2 * k) *
            (∫⁻ z : PathPair (n + 1) E, ∑ i, edist (z.1 i) (z.2 i) ∂π.toMeasure).toReal := by
  set μ := π.toMeasure
  have hfst : MeasurePreserving Prod.fst μ P.toMeasure := ⟨measurable_fst, hπ.fst_eq⟩
  have hsnd : MeasurePreserving Prod.snd μ Q.toMeasure := ⟨measurable_snd, hπ.snd_eq⟩
  let past (j : Fin n) (z : PathPair (n + 1) E) (i : Iic j.castSucc) := z.1 i
  let fut (j : Fin n) (z : PathPair (n + 1) E) (i : Iic j.castSucc) := z.2 i
  have hpast (j : Fin n) : Measurable (past j) := by fun_prop
  have hfut (j : Fin n) : Measurable (fut j) := by fun_prop
  have hH (j : Fin n) : StronglyMeasurable (H.holding j) := (H.measurable j).stronglyMeasurable
  let G : BoundedStrategy n E k :=
    { holding := fun j u ↦ ∫ v, H.holding j v ∂condDistrib (fut j) (past j) μ u
      measurable := fun j ↦ (StronglyMeasurable.integral_condDistrib
        (f := fun p ↦ H.holding j p.2) ((hH j).comp_measurable measurable_snd)).measurable
      norm_le := fun j u ↦ (norm_integral_le_of_norm_le_const
        (ae_of_all _ (H.norm_le j))).trans (by simp) }
  refine ⟨G, ?_⟩
  have hm : sourcePath (n + 1) E ≤ (inferInstance : MeasurableSpace (PathPair (n + 1) E)) :=
    measurable_fst.comap_le
  have hHint (j : Fin n) : Integrable (fun z ↦ H.holding j (fut j z)) μ :=
    Integrable.of_bound ((hH j).comp_measurable (hfut j)).aestronglyMeasurable k
      (ae_of_all _ fun z ↦ H.norm_le j _)
  have hx : Integrable (fun z : PathPair (n + 1) E ↦ z.1) μ :=
    hfst.integrable_comp_of_integrable hP
  have hterm (j : Fin n) :
      Integrable (fun z ↦ H.holding j (fut j z) (z.1 j.succ - z.1 j.castSucc)) μ :=
    H.integrable_holding_apply measurable_snd hx j
  have hpull (j : Fin n) :
      μ[fun z ↦ H.holding j (fut j z) (z.1 j.succ - z.1 j.castSucc) | sourcePath (n + 1) E]
        =ᵐ[μ] fun z ↦ G.holding j (past j z) (z.1 j.succ - z.1 j.castSucc) := by
    have hfstm : Measurable[sourcePath (n + 1) E] (Prod.fst : PathPair (n + 1) E → _) :=
      comap_measurable _
    have hΔ : StronglyMeasurable[sourcePath (n + 1) E]
        (fun z : PathPair (n + 1) E ↦ z.1 j.succ - z.1 j.castSucc) :=
      ((show Measurable fun x : Fin (n + 1) → E ↦ x j.succ - x j.castSucc by
        fun_prop).comp hfstm).stronglyMeasurable
    have h1 := condExp_bilin_of_stronglyMeasurable_right (μ := μ) (m := sourcePath (n + 1) E)
      (ContinuousLinearMap.id ℝ (StrongDual ℝ E)) (f := fun z ↦ H.holding j (fut j z))
      hΔ (hterm j) (hHint j)
    have h2 := hπ.causal.condExp_eq j.castSucc (hH j) (hHint j)
    have h3 := condExp_ae_eq_integral_condDistrib (μ := μ) (hpast j) (hfut j).aemeasurable
      (hH j) (hHint j)
    filter_upwards [h1, h2, h3] with z h1 h2 h3
    exact h1.trans (DFunLike.congr_fun (h2.trans h3) _)
  set Z : PathPair (n + 1) E → ℝ := fun z ↦
    C z.1 - m - ∑ j : Fin n, H.holding j (fut j z) (z.1 j.succ - z.1 j.castSucc)
  have hA : Integrable (fun z : PathPair (n + 1) E ↦ C z.1 - m) μ :=
    (hfst.integrable_comp_of_integrable (integrable_of_abs_sub_le_sum hC hP)).sub
      (integrable_const m)
  have hS := integrable_finsetSum (μ := μ) Finset.univ fun j _ ↦ hterm j
  have hZ : Integrable Z μ := hA.sub hS
  have hcond : μ[Z | sourcePath (n + 1) E] =ᵐ[μ] fun z ↦ C z.1 - m - G.gain z.1 := by
    have hAm : StronglyMeasurable[sourcePath (n + 1) E]
        (fun z : PathPair (n + 1) E ↦ C z.1 - m) :=
      (((continuous_of_abs_sub_le_sum hC).measurable.sub_const m).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    have h1 := condExp_sub hA hS (sourcePath (n + 1) E)
    have h2 := condExp_finsetSum (μ := μ) (s := Finset.univ) (fun j _ ↦ hterm j)
      (sourcePath (n + 1) E)
    rw [condExp_of_stronglyMeasurable hm hAm hA] at h1
    filter_upwards [h1, h2, ae_all_iff.2 hpull] with z h1 h2 h3
    simp only [Finset.sum_fn, Pi.sub_apply, Finset.sum_apply] at h1 h2
    exact h1.trans (by rw [h2]; simp only [h3]; rfl)
  have hjensen : ∫ z, max (C z.1 - m - G.gain z.1) 0 ∂μ ≤ ∫ z, max (Z z) 0 ∂μ := by
    rw [← integral_condExp hm (f := fun z ↦ max (Z z) 0)]
    refine integral_mono_ae (hfst.integrable_comp_of_integrable
      (integrable_shortfall hC hP m G)) integrable_condExp ?_
    filter_upwards [hcond, condExp_mono (m := sourcePath (n + 1) E) hZ hZ.pos_part
      (ae_of_all _ fun z ↦ le_max_left _ _), condExp_nonneg (μ := μ) (m := sourcePath (n + 1) E)
      (f := fun z ↦ max (Z z) 0) (ae_of_all _ fun z ↦ le_max_right _ _)] with z h1 h2 h3
    exact max_le (h1 ▸ h2) h3
  have hmeas : Measurable fun z : PathPair (n + 1) E ↦ ∑ i, edist (z.1 i) (z.2 i) := by
    fun_prop
  have hdist (z : PathPair (n + 1) E) :
      (∑ i, edist (z.1 i) (z.2 i)).toReal = ∑ i, ‖z.1 i - z.2 i‖ := by
    rw [ENNReal.toReal_sum fun i _ ↦ edist_ne_top _ _]
    simp [← dist_edist, dist_eq_norm]
  have hint : Integrable (fun z : PathPair (n + 1) E ↦ ∑ i, ‖z.1 i - z.2 i‖) μ :=
    (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hc).congr (ae_of_all _ hdist)
  have hcost : ∫ z, ∑ i, ‖z.1 i - z.2 i‖ ∂μ =
      (∫⁻ z, ∑ i, edist (z.1 i) (z.2 i) ∂μ).toReal := by
    simp_rw [← hdist]
    exact integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hc)
  have hQs := hsnd.integrable_comp_of_integrable (integrable_shortfall hC hQ m H)
  have hpoint (z : PathPair (n + 1) E) : max (Z z) 0 ≤
      max (C z.2 - m - H.gain z.2) 0 + (L + 2 * k) * ∑ i, ‖z.1 i - z.2 i‖ := by
    have h1 := (le_abs_self _).trans (hC z.1 z.2)
    have h2 := (neg_le_abs _).trans (H.sum_apply_sub_gain_le z.1 z.2)
    have h3 := le_max_left (C z.2 - m - H.gain z.2) 0
    have h4 : 0 ≤ (L + 2 * k : ℝ) * ∑ i, ‖z.1 i - z.2 i‖ :=
      mul_nonneg (add_nonneg L.coe_nonneg (mul_nonneg zero_le_two k.coe_nonneg))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine max_le ?_ (add_nonneg (le_max_right _ _) h4)
    simp only [Z, fut]
    linarith
  calc ∫ s, max (C s - m - G.gain s) 0 ∂P.toMeasure
      = ∫ z, max (C z.1 - m - G.gain z.1) 0 ∂μ := by
        rw [← hfst.map_eq, integral_map measurable_fst.aemeasurable]
        rw [hfst.map_eq]
        exact (integrable_shortfall hC hP m G).aestronglyMeasurable
    _ ≤ ∫ z, max (Z z) 0 ∂μ := hjensen
    _ ≤ ∫ z, (max (C z.2 - m - H.gain z.2) 0 + (L + 2 * k) * ∑ i, ‖z.1 i - z.2 i‖) ∂μ :=
        integral_mono hZ.pos_part (hQs.add (hint.const_mul _)) hpoint
    _ = _ := by
        refine (integral_add hQs (hint.const_mul _)).trans ?_
        rw [integral_const_mul, hcost, ← hsnd.map_eq, integral_map measurable_snd.aemeasurable]
        · rfl
        rw [hsnd.map_eq]
        exact (integrable_shortfall hC hQ m H).aestronglyMeasurable

private theorem hedgingError_le_add
    (hP : Integrable id (P : Measure (Fin (n + 1) → E)))
    (hQ : Integrable id (Q : Measure (Fin (n + 1) → E)))
    (hC : ∀ x y, |C x - C y| ≤ L * ∑ i, ‖x i - y i‖) (m : ℝ) (k : ℝ≥0) :
    hedgingError P C m k ≤ hedgingError Q C m k + (L + 2 * k) * (adaptedDist P Q).toReal := by
  have hmoment {R : ProbabilityMeasure (Fin (n + 1) → E)}
      (hR : Integrable id (R : Measure (Fin (n + 1) → E))) (i : Fin (n + 1)) :
      ∫⁻ x : Fin (n + 1) → E, edist (x i) 0 ∂R.toMeasure ≠ ∞ := by
    simp_rw [edist_zero_right]
    exact (hR.eval i).2.ne
  have hfin : adaptedDist P Q ≠ ∞ := adaptedDist_ne_top (hmoment hP) (hmoment hQ)
  have : Nonempty (BoundedStrategy n E k) :=
    ⟨⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ by simp⟩⟩
  have hbdd : BddBelow (range fun H : BoundedStrategy n E k ↦
      ∫ s, max (C s - m - H.gain s) 0 ∂(P : Measure (Fin (n + 1) → E))) :=
    ⟨0, forall_mem_range.2 fun H ↦ integral_nonneg fun s ↦ le_max_right _ _⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set K : ℝ := L + 2 * k
  have hK : 0 ≤ K := add_nonneg L.coe_nonneg (mul_nonneg zero_le_two k.coe_nonneg)
  set δ := ε / (K + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hKδ : K * δ ≤ ε := by
    rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hlt : adaptedDist P Q < adaptedDist P Q + ENNReal.ofReal δ :=
    ENNReal.lt_add_right hfin (by simpa using hδ)
  conv_lhs at hlt => rw [adaptedDist]
  obtain ⟨π, hπ⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hπ, hc⟩ := iInf_lt_iff.1 hπ
  have htop : adaptedDist P Q + ENNReal.ofReal δ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
  have hcδ := ENNReal.toReal_mono htop hc.le
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at hcδ
  suffices h : hedgingError P C m k - (K * (adaptedDist P Q).toReal + ε) ≤
      hedgingError Q C m k by linarith
  refine le_ciInf fun H ↦ ?_
  obtain ⟨G, hG⟩ := exists_shortfall_le hP hQ hC m hπ (hc.trans_le le_top).ne H
  have h1 : hedgingError P C m k ≤
      ∫ s, max (C s - m - G.gain s) 0 ∂(P : Measure (Fin (n + 1) → E)) := ciInf_le hbdd G
  have h2 := mul_le_mul_of_nonneg_left hcδ hK
  rw [mul_add] at h2
  linarith

end

/-- **The hedging error is stable in the model.** If the claim is `L`-Lipschitz in the path, the
least shortfalls of a hedge in two models with first moments differ by at most `L + 2 k` times
their adapted Wasserstein distance. -/
theorem abs_hedgingError_sub_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q : ProbabilityMeasure (Fin (n + 1) → E)}
    (hP : Integrable id (P : Measure (Fin (n + 1) → E)))
    (hQ : Integrable id (Q : Measure (Fin (n + 1) → E))) {C : (Fin (n + 1) → E) → ℝ} {L : ℝ≥0}
    (hC : ∀ x y, |C x - C y| ≤ L * ∑ i, ‖x i - y i‖) (m : ℝ) (k : ℝ≥0) :
    |hedgingError P C m k - hedgingError Q C m k| ≤ (L + 2 * k) * (adaptedDist P Q).toReal := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨hedgingError_le_add hP hQ hC m k, ?_⟩
  rw [adaptedDist_comm]
  exact hedgingError_le_add hQ hP hC m k

end MathFinLib
