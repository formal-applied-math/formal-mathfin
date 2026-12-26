/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.Coupling
public import MathFinLib.Probability.Laws.WeakTransport.Semicontinuity
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Optimal plans of weak transport and monotonicity

A transport plan `q` from `μ` to `ν`, a measurable family of laws of the target, is monotone for a
cost `C` if outside a null set of sources no exchange of mass between finitely many sources lowers
the total cost. Optimal plans of finite cost are monotone for a cost that is convex and lower
semicontinuous in the law, and monotone plans are optimal if the cost is Lipschitz in the law for
the Wasserstein distance. For a cost that is convex in the law, an optimal plan of finite cost stays
optimal for every source dominated by a multiple of the original one.

## Main definitions

* `IsCostMonotone`: monotonicity of a plan for a cost.

## Main results

* `isCostMonotone_of_lintegral_eq`: an optimal plan of finite cost is monotone, for a cost convex
  and lower semicontinuous in the law.
* `tendsto_transportCost_edist`: convergence with first moments implies convergence in the
  Wasserstein distance.
* `lintegral_eq_of_isCostMonotone`: a monotone plan is optimal.
* `isCostMonotone_iff_lintegral_eq`: monotonicity and optimality are equivalent.
* `IsTransportPlan.exists_lintegral_eq_weakTransportCost_of_smul_le`: optimality passes to
  restrictions, for a cost convex in the law and a plan of finite cost.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019], Proposition 4.2, Definition 5.1 and
  Theorems 5.3 and 5.6. The proofs are different: monotonicity is read off from the duality, so no
  second selection, of the competing laws, is needed, and optimality follows from the law of large
  numbers.

## Tags

weak optimal transport, cyclical monotonicity, Wasserstein distance
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

/-- A transport cost for the distance that exceeds `δ` is witnessed by a bounded `1`-Lipschitz
function whose integrals differ by more than `δ`. -/
theorem exists_lipschitzWith_of_lt_transportCost {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (p q : Measure Y) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {δ : ℝ} (h : ENNReal.ofReal δ < transportCost edist p q) :
    ∃ φ : Y → ℝ, LipschitzWith 1 φ ∧ (∃ M, ∀ y, ‖φ y‖ ≤ M) ∧
      δ < ∫ y, φ y ∂p - ∫ y, φ y ∂q := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure p
  rcases lt_or_ge δ 0 with hneg | hδ
  · exact ⟨0, LipschitzWith.const' 0, ⟨0, by simp⟩, by simpa⟩
  have hlt : ((δ : ℝ) : EReal) < ⨆ (ψ : Y →ᵇ ℝ) (_ : ∀ y, 0 ≤ ψ y),
      ((∫⁻ x, ⨅ y, (edist x y + ENNReal.ofReal (ψ y)) ∂p : ℝ≥0∞) : EReal) -
        ((∫ y, ψ y ∂q : ℝ) : EReal) := by
    rw [← coe_transportCost_eq_iSup (c := fun x y : Y ↦ edist x y) measurable_edist
      (fun x ↦ (continuous_const.edist continuous_id).lowerSemicontinuous) q]
    have := EReal.coe_ennreal_lt_coe_ennreal_iff.2 h
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hδ] at this
  simp only [lt_iSup_iff] at hlt
  obtain ⟨ψ, hψ, hlt⟩ := hlt
  set φ : Y → ℝ := fun x ↦ ⨅ y, (dist x y + ψ y)
  have hbdd (x : Y) : BddBelow (range fun y ↦ dist x y + ψ y) :=
    ⟨0, forall_mem_range.2 fun y ↦ add_nonneg dist_nonneg (hψ y)⟩
  have h0 (x) : 0 ≤ φ x := le_ciInf fun y ↦ add_nonneg dist_nonneg (hψ y)
  have hle (x) : φ x ≤ ψ x := ciInf_le_of_le (hbdd x) x (by simp)
  have hlip : LipschitzWith 1 φ := LipschitzWith.of_le_add fun x x' ↦ by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ sub_le_iff_le_add.2 (ciInf_le_of_le (hbdd x) y ?_)
    linarith [dist_triangle x x' y]
  have hM (y) : ‖φ y‖ ≤ ‖ψ‖ := by
    rw [Real.norm_of_nonneg (h0 y)]
    exact (hle y).trans ((le_abs_self _).trans (ψ.norm_coe_le_norm y))
  have hi (r : Measure Y) [IsProbabilityMeasure r] : Integrable φ r :=
    .of_bound hlip.continuous.aestronglyMeasurable _ (ae_of_all _ hM)
  have hinf (x : Y) : ⨅ y, (edist x y + ENNReal.ofReal (ψ y)) = ENNReal.ofReal (φ x) := by
    rw [Monotone.map_ciInf_of_continuousAt ENNReal.continuous_ofReal.continuousAt
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) (hbdd x)]
    exact iInf_congr fun y ↦ by rw [ENNReal.ofReal_add dist_nonneg (hψ y), edist_dist]
  simp only [hinf] at hlt
  rw [← ofReal_integral_eq_lintegral_ofReal (hi p) (ae_of_all _ h0), EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg h0), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt
  refine ⟨φ, hlip, ⟨_, hM⟩, hlt.trans_le (sub_le_sub_left ?_ _)⟩
  exact integral_mono (hi q) (ψ.integrable q) hle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A plan is monotone for the cost `C` if, outside a null set of sources, no exchange of mass
between finitely many sources lowers the total cost. -/
def IsCostMonotone {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {w : C(Y, ℝ)}
    (μ : Measure X) (C : X → WeightedLaw w → ℝ≥0∞) (q : X → WeightedLaw w) : Prop :=
  ∃ Γ : Set X, MeasurableSet Γ ∧ μ Γᶜ = 0 ∧ ∀ (N : ℕ) (x : Fin N → X) (m : Fin N → WeightedLaw w),
    (∀ i, x i ∈ Γ) → ∑ i, (m i).toMeasure = ∑ i, (q (x i)).toMeasure →
      ∑ i, C (x i) (q (x i)) ≤ ∑ i, C (x i) (m i)

/-- **An optimal plan is monotone.** -/
theorem isCostMonotone_of_lintegral_eq {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {w : C(Y, ℝ)} (hw : ∀ y, 1 ≤ w y)
    {C : X → WeightedLaw w → ℝ≥0∞} (hCm : Measurable (Function.uncurry C))
    (hC : ∀ x, LowerSemicontinuous (C x)) (hCc : ∀ x, WeightedLaw.IsConvex (C x))
    {ν : WeightedLaw w} {q : X → WeightedLaw w} (hq : IsTransportPlan μ ν q)
    (hopt : ∫⁻ x, C x (q x) ∂μ = weakTransportCost μ C ν) (hfin : weakTransportCost μ C ν ≠ ∞) :
    IsCostMonotone μ C q := by
  have hT := weakTransportCost_eq_iSup (μ := μ) hw hCm hC hCc ν
  set V := weakTransportCost μ C ν with hV
  set c : X → ℝ≥0∞ := fun x ↦ C x (q x)
  have hc : Measurable c := hCm.comp (measurable_id.prodMk hq.measurable)
  set ε : ℕ → ℝ≥0∞ := fun k ↦ 2⁻¹ ^ k
  have hex (k : ℕ) : ∃ ψ : C(Y, ℝ), (∀ y, 0 ≤ ψ y) ∧
      V + ∫⁻ y, ENNReal.ofReal (ψ y) ∂ν.toMeasure ≤ ∫⁻ x, costTransform C ψ x ∂μ + ε k ∧
      ∫⁻ x, costTransform C ψ x ∂μ ≠ ∞ ∧ ∫⁻ y, ENNReal.ofReal (ψ y) ∂ν.toMeasure ≠ ∞ := by
    have hε : (0 : ℝ) < 2⁻¹ ^ k := by positivity
    have hlt : ((V.toReal - 2⁻¹ ^ k : ℝ) : EReal) < (V : EReal) := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    rw [hT] at hlt
    simp only [lt_iSup_iff] at hlt
    obtain ⟨ψ, ⟨h0, a, ha⟩, hlt⟩ := hlt
    have hψi : Integrable ψ ν.toMeasure := WeightedLaw.integrable_of_abs_le
      (a := a) (fun y ↦ by rw [abs_of_nonneg (h0 y)]; exact ha y) ν
    have hI := (ofReal_integral_eq_lintegral_ofReal hψi (ae_of_all _ h0)).symm
    have hIf : ∫⁻ y, ENNReal.ofReal (ψ y) ∂ν.toMeasure ≠ ∞ := hI ▸ ENNReal.ofReal_ne_top
    have hJf : ∫⁻ x, costTransform C ψ x ∂μ ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hIf⟩) lintegral_costTransform_le
    refine ⟨ψ, h0, ?_, hJf, hIf⟩
    rw [← ENNReal.ofReal_toReal hJf, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt
    have hεk : ε k = ENNReal.ofReal (2⁻¹ ^ k) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [hI, hεk]
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    conv_rhs => rw [← ENNReal.ofReal_toReal hJf]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (integral_nonneg h0),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  choose ψ h0 hle hJf hIf using hex
  set a : ℕ → X → ℝ≥0∞ := fun k x ↦ ∫⁻ y, ENNReal.ofReal (ψ k y) ∂(q x).toMeasure
  set T : ℕ → X → ℝ≥0∞ := fun k ↦ costTransform C (ψ k)
  have hψm (k) : Measurable fun y ↦ ENNReal.ofReal (ψ k y) := by fun_prop
  have ham (k) : Measurable (a k) := (Measure.measurable_lintegral (hψm k)).comp
    (WeightedLaw.measurable_toMeasure.comp hq.measurable)
  have hTm (k) : AEMeasurable (T k) μ := aemeasurable_costTransform hCm (ψ k)
  have haI (k) : ∫⁻ x, a k x ∂μ = ∫⁻ y, ENNReal.ofReal (ψ k y) ∂ν.toMeasure :=
    (hq.lintegral_eq (hψm k)).symm
  have hTle (k x) : T k x ≤ a k x + c x := iInf_le _ (q x)
  set f : ℕ → X → ℝ≥0∞ := fun k x ↦ a k x + c x - T k x
  have hfm (k) : AEMeasurable (f k) μ := ((ham k).add hc).aemeasurable.sub (hTm k)
  have hf (k) : ∫⁻ x, f k x ∂μ ≤ ε k := by
    rw [lintegral_sub' (hTm k) (hJf k) (ae_of_all _ (hTle k)), lintegral_add_left (ham k),
      haI, hopt, add_comm, tsub_le_iff_left]
    exact hle k
  have hfs : ∀ᵐ x ∂μ, ∑' k, f k x < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum hfm) (ne_top_of_le_ne_top (b := ∑' k, ε k) ?_ ?_)
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · rw [lintegral_tsum hfm]
      exact tsum_le_tsum hf
  have hcf : ∀ᵐ x ∂μ, c x < ∞ := ae_lt_top hc (hopt ▸ hfin)
  have haf : ∀ᵐ x ∂μ, ∀ k, a k x < ∞ :=
    ae_all_iff.2 fun k ↦ ae_lt_top (ham k) (haI k ▸ hIf k)
  obtain ⟨s, hs, hsm, hs0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (hfs.and (hcf.and haf)))
  refine ⟨sᶜ, hsm.compl, by rwa [compl_compl], fun N x m hx hm ↦ ?_⟩
  have hΓ (i) : (∑' k, f k (x i) < ∞) ∧ c (x i) < ∞ ∧ ∀ k, a k (x i) < ∞ :=
    by_contra fun h ↦ hx i (hs h)
  have key (k : ℕ) : ∑ i, c (x i) ≤ ∑ i, C (x i) (m i) + ∑ i, f k (x i) := by
    have hsum : ∑ i, ∫⁻ y, ENNReal.ofReal (ψ k y) ∂(m i).toMeasure = ∑ i, a k (x i) := by
      simp only [a, ← lintegral_finsetSum_measure, hm]
    refine (ENNReal.add_le_add_iff_left (a := ∑ i, a k (x i))
      (ENNReal.sum_ne_top.2 fun i _ ↦ ((hΓ i).2.2 k).ne)).1 ?_
    calc ∑ i, a k (x i) + ∑ i, c (x i) = ∑ i, T k (x i) + ∑ i, f k (x i) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (add_tsub_cancel_of_le (hTle k (x i))).symm
      _ ≤ ∑ i, (∫⁻ y, ENNReal.ofReal (ψ k y) ∂(m i).toMeasure + C (x i) (m i))
            + ∑ i, f k (x i) := by
          gcongr with i
          exact iInf_le _ (m i)
      _ = ∑ i, a k (x i) + (∑ i, C (x i) (m i) + ∑ i, f k (x i)) := by
          rw [Finset.sum_add_distrib, hsum, add_assoc]
  have hlim : Tendsto (fun k ↦ ∑ i, C (x i) (m i) + ∑ i, f k (x i)) atTop
      (𝓝 (∑ i, C (x i) (m i) + ∑ _i : Fin N, 0)) :=
    tendsto_const_nhds.add <| tendsto_finsetSum _ fun i _ ↦
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hΓ i).1.ne
  rw [Finset.sum_const_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

/-- Convergence of laws together with their first moments implies convergence in the Wasserstein
distance. -/
theorem tendsto_transportCost_edist {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {w : C(Y, ℝ)} {y₀ : Y} (hw : ∀ y, w y = 1 + dist y₀ y)
    {ps qs : ℕ → WeightedLaw w} {ν : WeightedLaw w} (hp : Tendsto ps atTop (𝓝 ν))
    (hq : Tendsto qs atTop (𝓝 ν)) :
    Tendsto (fun n ↦ transportCost edist (ps n).toMeasure (qs n).toMeasure) atTop (𝓝 0) := by
  have : Nonempty Y := ⟨y₀⟩
  have hw1 (y) : 1 ≤ w y := by rw [hw]; exact le_add_of_nonneg_right dist_nonneg
  have hw0 (y) : 0 ≤ w y := zero_le_one.trans (hw1 y)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ by_contra fun hcon ↦ ?_
  obtain ⟨δ, -, hδ0, hδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  rw [ENNReal.ofReal_pos] at hδ0
  obtain ⟨n, hn, hnT⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose φ hφ hφM hφδ using fun k ↦ exists_lipschitzWith_of_lt_transportCost
    (ps (n k)).toMeasure (qs (n k)).toMeasure (hδ.trans (not_le.1 (hnT k)))
  set g : ℕ → Y → ℝ := fun k y ↦ φ k y - φ k y₀
  have hg (k) : LipschitzWith 1 (g k) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [g, dist_sub_right] using (hφ k).dist_le_mul a b
  have hgb (k y) : |g k y| ≤ dist y y₀ := by
    simpa [Real.dist_eq, g] using (hφ k).dist_le_mul y y₀
  -- a subsequence converges at every point
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  obtain ⟨l, -, m, hm, hl⟩ := (isCompact_univ_pi fun j ↦
    isCompact_Icc (a := -dist (d j) y₀) (b := dist (d j) y₀)).tendsto_subseq
    (x := fun k j ↦ g k (d j)) fun k j _ ↦ abs_le.1 (hgb k (d j))
  have hnear (a b : Y) (k k' : ℕ) : |g k a - g k' a| ≤ |g k b - g k' b| + 2 * dist a b := by
    have h1 := (hg k).dist_le_mul a b
    have h2 := (hg k').dist_le_mul b a
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    rw [dist_comm b a] at h2
    have h3 := abs_add_three (g k a - g k b) (g k b - g k' b) (g k' b - g k' a)
    rw [show g k a - g k b + (g k b - g k' b) + (g k' b - g k' a) = g k a - g k' a by ring]
      at h3
    linarith
  have hcau (y : Y) : CauchySeq fun k ↦ g (m k) y := by
    refine Metric.cauchySeq_iff.2 fun η hη ↦ ?_
    obtain ⟨j, hj⟩ := hd.exists_dist_lt y (show 0 < η / 4 by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1
      ((tendsto_pi_nhds.1 hl j).cauchySeq) (η / 2) (half_pos hη)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    have h := hN a ha b hb
    simp only [Function.comp_apply, Real.dist_eq] at h ⊢
    linarith [hnear y (d j) (m a) (m b)]
  choose F hF using fun y ↦ cauchySeq_tendsto_of_complete (hcau y)
  have hFlip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun a b ↦
    le_of_tendsto' ((hF a).dist (hF b)) fun k ↦ (hg (m k)).dist_le_mul a b
  have hFb (y) : |F y| ≤ dist y y₀ := le_of_tendsto' (hF y).abs fun k ↦ hgb (m k) y
  have hdw (y) : dist y y₀ ≤ w y := by rw [hw, dist_comm]; exact le_add_of_nonneg_left zero_le_one
  have hFw (y) : |F y| ≤ 1 * w y := by rw [one_mul]; exact (hFb y).trans (hdw y)
  set f : C(Y, ℝ) := ⟨F, hFlip.continuous⟩
  -- uniformly on compact sets
  have hunif {K : Set Y} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
      ∀ᶠ k in atTop, ∀ y ∈ K, |g (m k) y - F y| ≤ η := by
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact hK (show 0 < η / 4 by positivity)
    have h : ∀ᶠ k in atTop, ∀ z ∈ t, |g (m k) z - F z| < η / 2 :=
      (eventually_all_finite ht).2 fun z _ ↦ by
        simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 (hF z) _ (half_pos hη)
    filter_upwards [h] with k hk y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
    rw [Metric.mem_ball] at hyz
    have h1 := (hg (m k)).dist_le_mul y z
    have h2 := hFlip.dist_le_mul z y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    rw [dist_comm z y] at h2
    have h3 := abs_add_three (g (m k) y - g (m k) z) (g (m k) z - F z) (F z - F y)
    rw [show g (m k) y - g (m k) z + (g (m k) z - F z) + (F z - F y) = g (m k) y - F y by ring]
      at h3
    linarith [hk z hz]
  have hsmall {rs : ℕ → WeightedLaw w} (hr : Tendsto rs atTop (𝓝 ν)) {η : ℝ} (hη : 0 < η) :
      ∀ᶠ k in atTop, ∫ y, |g (m k) y - F y| ∂(rs (n (m k))).toMeasure ≤ η := by
    obtain ⟨K, hK, hKr, -⟩ := WeightedLaw.exists_isCompact_setLIntegral_compl_le hw1 hr
      (show 0 < η / 4 by positivity)
    filter_upwards [hunif hK (half_pos hη)] with k hk
    set p := (rs (n (m k))).toMeasure
    have hwi : Integrable w p := (rs (n (m k))).2
    have htail : ∫ y in Kᶜ, w y ∂p ≤ η / 4 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hwi.restrict (ae_of_all _ hw0)]
      exact hKr _
    have hpt (y) : |g (m k) y - F y| ≤ η / 2 + Kᶜ.indicator (fun y ↦ 2 * w y) y := by
      by_cases hy : y ∈ K
      · rw [indicator_of_notMem (notMem_compl_iff.2 hy), add_zero]
        exact hk y hy
      · rw [indicator_of_mem (mem_compl hy)]
        have := abs_sub (g (m k) y) (F y)
        linarith [hgb (m k) y, hFb y, hdw y]
    have hind : Integrable (Kᶜ.indicator fun y ↦ 2 * w y) p :=
      (hwi.const_mul 2).indicator hK.measurableSet.compl
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      ((integrable_const (η / 2)).add hind) (ae_of_all _ hpt)).trans ?_
    rw [integral_add' (integrable_const _) hind, integral_indicator hK.measurableSet.compl,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith
  have hsub : Tendsto (fun k ↦ n (m k)) atTop atTop := (hn.comp hm).tendsto_atTop
  have hconv {rs : ℕ → WeightedLaw w} (hr : Tendsto rs atTop (𝓝 ν)) :
      Tendsto (fun k ↦ ∫ y, F y ∂(rs (n (m k))).toMeasure) atTop (𝓝 (∫ y, F y ∂ν.toMeasure)) :=
    ((WeightedLaw.continuous_integral (φ := f) hFw).tendsto ν).comp (hr.comp hsub)
  have hdiff := (hconv hp).sub (hconv hq)
  rw [sub_self] at hdiff
  have hfin : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hsmall hp (show 0 < δ / 4 by positivity),
      hsmall hq (show 0 < δ / 4 by positivity),
      hdiff.eventually_lt_const (show 0 < δ / 4 by positivity)] with k h1 h2 h3
    have hFi (r : WeightedLaw w) : Integrable F r.toMeasure :=
      WeightedLaw.integrable_of_abs_le (φ := f) hFw r
    have hbound (r : WeightedLaw w) (h : ∫ y, |g (m k) y - F y| ∂r.toMeasure ≤ δ / 4) :
        |∫ y, φ (m k) y ∂r.toMeasure - φ (m k) y₀ - ∫ y, F y ∂r.toMeasure| ≤ δ / 4 := by
      obtain ⟨M, hM⟩ := hφM (m k)
      have hφi : Integrable (φ (m k)) r.toMeasure :=
        .of_bound (hφ (m k)).continuous.aestronglyMeasurable M (ae_of_all _ hM)
      have heq : ∫ y, (g (m k) y - F y) ∂r.toMeasure =
          ∫ y, φ (m k) y ∂r.toMeasure - φ (m k) y₀ - ∫ y, F y ∂r.toMeasure := by
        simp only [g]
        rw [integral_sub (f := fun y ↦ φ (m k) y - φ (m k) y₀) (hφi.sub (integrable_const _))
          (hFi r), integral_sub hφi (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [← heq]
      exact abs_integral_le_integral_abs.trans h
    have hP := (abs_le.1 (hbound _ h1)).2
    have hQ := (abs_le.1 (hbound _ h2)).1
    linarith [hφδ (m k)]
  exact hfin.exists.elim fun _ h ↦ h

/-- **A monotone plan is optimal** if the cost is Lipschitz in the law for the Wasserstein
distance. -/
theorem lintegral_eq_of_isCostMonotone {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {w : C(Y, ℝ)} {y₀ : Y} (hw : ∀ y, w y = 1 + dist y₀ y)
    {C : X → WeightedLaw w → ℝ≥0∞} (hCm : Measurable (Function.uncurry C)) {L : ℝ≥0}
    (hL : ∀ x p q, C x p ≤ C x q + L * transportCost edist p.toMeasure q.toMeasure)
    {ν : WeightedLaw w} {q : X → WeightedLaw w} (hq : IsTransportPlan μ ν q)
    (hmono : IsCostMonotone μ C q) : ∫⁻ x, C x (q x) ∂μ = weakTransportCost μ C ν := by
  refine le_antisymm (le_iInf₂ fun r hr ↦ ?_) (weakTransportCost_le hq)
  rcases eq_or_ne (∫⁻ x, C x (r x) ∂μ) ∞ with hrfin | hrfin
  · exact le_top.trans_eq hrfin.symm
  obtain ⟨Γ, hΓm, hΓ0, hΓ⟩ := hmono
  have hw1 (y) : 1 ≤ w y := by rw [hw]; exact le_add_of_nonneg_right dist_nonneg
  have hw0 (y) : 0 ≤ w y := zero_le_one.trans (hw1 y)
  set c : X → ℝ≥0∞ := fun x ↦ C x (q x)
  set c' : X → ℝ≥0∞ := fun x ↦ C x (r x)
  have hc : Measurable c := hCm.comp (measurable_id.prodMk hq.measurable)
  have hc' : Measurable c' := hCm.comp (measurable_id.prodMk hr.measurable)
  have hc'f : ∀ᵐ x ∂μ, c' x < ∞ := ae_lt_top hc' hrfin
  -- both costs are integrable
  have hem : Measurable fun y ↦ edist y₀ y := (continuous_const.edist continuous_id).measurable
  have he (p : WeightedLaw w) : ∫⁻ y, edist y₀ y ∂p.toMeasure ≠ ∞ := by
    refine ne_top_of_le_ne_top (Integrable.lintegral_lt_top (μ := p.toMeasure) p.2).ne
      (lintegral_mono fun y ↦ ?_)
    rw [edist_dist, hw]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  set e : (X → WeightedLaw w) → X → ℝ≥0∞ := fun s x ↦ ∫⁻ y, edist y₀ y ∂(s x).toMeasure
  have hem' {s : X → WeightedLaw w} (hs : IsTransportPlan μ ν s) : Measurable (e s) :=
    (Measure.measurable_lintegral hem).comp
      (WeightedLaw.measurable_toMeasure.comp hs.measurable)
  have hcfin : ∫⁻ x, c x ∂μ ≠ ∞ := by
    have hle : ∀ x, c x ≤ c' x + L * (e q x + e r x) := fun x ↦
      (hL x (q x) (r x)).trans (by gcongr; exact transportCost_edist_le_add _ _ y₀)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_add_left hc', lintegral_const_mul (f := fun x ↦ e q x + e r x) _
      ((hem' hq).add (hem' hr)), lintegral_add_left (hem' hq), ← hq.lintegral_eq hem,
      ← hr.lintegral_eq hem]
    exact ENNReal.add_ne_top.2 ⟨hrfin, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨he ν, he ν⟩)⟩
  have hcf : ∀ᵐ x ∂μ, c x < ∞ := ae_lt_top hc hcfin
  -- independent points and the law of large numbers
  set P : Measure (ℕ → X) := Measure.infinitePi fun _ ↦ μ
  have hmp (i : ℕ) : MeasurePreserving (fun ω : ℕ → X ↦ ω i) P μ :=
    measurePreserving_eval_infinitePi (fun _ ↦ μ) i
  have slln (f : X → ℝ) (hf : Measurable f) (hfi : Integrable f μ) : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i : Fin (n + 1), f (ω i)) / ((n + 1 : ℕ) : ℝ)) atTop
        (𝓝 (∫ x, f x ∂μ)) := by
    have h := strong_law_ae_real (μ := P) (fun i ω ↦ f (ω i))
      ((hmp 0).integrable_comp_of_integrable hfi)
      (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ f)
        fun _ ↦ hf).indepFun hij)
      (fun i ↦ ⟨(hf.comp (measurable_pi_apply i)).aemeasurable,
        (hf.comp (measurable_pi_apply 0)).aemeasurable, by
          change P.map (f ∘ fun ω ↦ ω i) = P.map (f ∘ fun ω ↦ ω 0)
          rw [← Measure.map_map hf (hmp i).measurable, ← Measure.map_map hf (hmp 0).measurable,
            (hmp i).map_eq, (hmp 0).map_eq]⟩)
    have h0 : ∫ ω, f (ω 0) ∂P = ∫ x, f x ∂μ := by
      rw [← (hmp 0).map_eq, integral_map (hmp 0).measurable.aemeasurable]
      exact hf.aestronglyMeasurable
    rw [h0] at h
    filter_upwards [h] with ω hω
    refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    rw [Function.comp_apply, Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i))]
  -- the mixtures of the chosen laws converge to the target
  have ha (n : ℕ) : ∑ _i : Fin (n + 1), ((n + 1 : ℕ) : ℝ≥0)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
  set bar : (X → WeightedLaw w) → (ℕ → X) → ℕ → WeightedLaw w := fun s ω n ↦
    WeightedLaw.mix Finset.univ (fun _ : Fin (n + 1) ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) (ha n)
      fun i ↦ s (ω i)
  have hmean {s : X → WeightedLaw w} (hs : IsTransportPlan μ ν s) (g : C(Y, ℝ)) {b : ℝ}
      (hg : ∀ y, |g y| ≤ b * w y) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∫ y, g y ∂(bar s ω n).toMeasure) atTop (𝓝 (∫ y, g y ∂ν.toMeasure)) := by
    obtain ⟨-, hsnd⟩ := hs.compProd_kernel
    have hgν : Integrable g (μ ⊗ₘ hs.kernel).snd := by
      rw [hsnd]
      exact WeightedLaw.integrable_of_abs_le hg ν
    have hgi : Integrable (fun z : X × Y ↦ g z.2) (μ ⊗ₘ hs.kernel) :=
      hgν.comp_measurable measurable_snd
    set G : X → ℝ := fun x ↦ ∫ y, g y ∂(s x).toMeasure
    have hGm : Measurable G :=
      (g.continuous.stronglyMeasurable.integral_kernel (κ := hs.kernel)).measurable
    have hG : ∫ x, G x ∂μ = ∫ y, g y ∂ν.toMeasure := by
      rw [← hsnd, Measure.snd, integral_map measurable_snd.aemeasurable
        g.continuous.aestronglyMeasurable, Measure.integral_compProd hgi]
      rfl
    filter_upwards [slln G hGm (MeasureTheory.Integrable.integral_compProd hgi)] with ω hω
    rw [hG] at hω
    refine hω.congr fun n ↦ ?_
    rw [WeightedLaw.integral_mix _ _ _ _ fun i ↦ WeightedLaw.integrable_of_abs_le hg _,
      ← Finset.mul_sum, NNReal.coe_inv, NNReal.coe_natCast, div_eq_inv_mul]
  obtain ⟨ψ, hψ1, hψ⟩ := exists_seq_forall_tendsto_integral_imp (Y := Y)
  have hbar {s : X → WeightedLaw w} (hs : IsTransportPlan μ ν s) :
      ∀ᵐ ω ∂P, Tendsto (bar s ω) atTop (𝓝 ν) := by
    have h1 := ae_all_iff.2 fun j ↦ hmean hs (ψ j).toContinuousMap (b := 1) fun y ↦ by
      rw [one_mul]; exact (hψ1 j y).trans (hw1 y)
    filter_upwards [h1, hmean hs w (b := 1) fun y ↦ by rw [one_mul, abs_of_nonneg (hw0 y)]]
      with ω h1 h2
    exact WeightedLaw.tendsto_iff.2 ⟨hψ _ _ h1, h2⟩
  have hreal {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂μ ≠ ∞) : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i : Fin (n + 1), (f (ω i)).toReal) / ((n + 1 : ℕ) : ℝ)) atTop
        (𝓝 (∫ x, (f x).toReal ∂μ)) :=
    slln _ hf.ennreal_toReal (integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin)
  have hgood : ∀ᵐ x ∂μ, x ∈ Γ ∧ c x < ∞ ∧ c' x < ∞ :=
    Filter.Eventually.and (measure_eq_zero_iff_ae_notMem.1 hΓ0 |>.mono fun x hx ↦
      notMem_compl_iff.1 hx) (hcf.and hc'f)
  have hpts : ∀ᵐ ω ∂P, ∀ i : ℕ, ω i ∈ Γ ∧ c (ω i) < ∞ ∧ c' (ω i) < ∞ :=
    ae_all_iff.2 fun i ↦ (hmp i).quasiMeasurePreserving.ae hgood
  obtain ⟨ω, hω, hbq, hbr, hsc, hsc'⟩ := (hpts.and ((hbar hq).and ((hbar hr).and
    ((hreal hc hcfin).and (hreal hc' hrfin))))).exists
  set τ : ℕ → ℝ≥0∞ := fun n ↦
    transportCost edist (bar r ω n).toMeasure (bar q ω n).toMeasure
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_transportCost_edist hw hbr hbq
  have hτf (n) : τ n ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (transportCost_edist_le_add _ _ y₀)
    exact ENNReal.add_ne_top.2 ⟨he _, he _⟩
  have key (n : ℕ) : (∑ i : Fin (n + 1), (c (ω i)).toReal) / ((n + 1 : ℕ) : ℝ) ≤
      (∑ i : Fin (n + 1), (c' (ω i)).toReal) / ((n + 1 : ℕ) : ℝ) +
        L * ((τ n).toReal + 1 / ((n : ℝ) + 1)) := by
    have : Nonempty Y := ⟨y₀⟩
    set N : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
    have hN : N ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    set δ : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹
    have hδ : δ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top
    obtain ⟨χ, h⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right (hτf n) hδ)
    obtain ⟨⟨h₁, h₂⟩, hχ⟩ := iInf_lt_iff.1 h
    have : IsProbabilityMeasure χ := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
    set κ := χ.condKernel
    have hsum (s : X → WeightedLaw w) :
        ∑ i : Fin (n + 1), (s (ω i)).toMeasure = N • (bar s ω n).toMeasure := by
      simp only [bar, WeightedLaw.toMeasure_mix, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_inv_cancel₀ hN, one_smul]
    have hbind : (bar r ω n).toMeasure.bind κ = (bar q ω n).toMeasure := by
      rw [← h₂, ← h₁]
      conv_rhs => rw [← χ.disintegrate κ]
      exact (Measure.snd_compProd _ _).symm
    have hms : ∑ i : Fin (n + 1), (r (ω i)).toMeasure.bind κ =
        ∑ i : Fin (n + 1), (q (ω i)).toMeasure := by
      have hlin (s : Finset (Fin (n + 1))) : ∑ i ∈ s, (r (ω i)).toMeasure.bind κ =
          (∑ i ∈ s, (r (ω i)).toMeasure).bind κ := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
          refine Measure.ext fun t ht ↦ ?_
          rw [add_apply, Measure.bind_apply ht κ.measurable.aemeasurable,
            Measure.bind_apply ht κ.measurable.aemeasurable,
            Measure.bind_apply ht κ.measurable.aemeasurable, lintegral_add_measure]
      rw [hlin, hsum, hsum, ← hbind]
      refine Measure.ext fun t ht ↦ ?_
      rw [smul_apply, Measure.bind_apply ht κ.measurable.aemeasurable,
        Measure.bind_apply ht κ.measurable.aemeasurable, lintegral_smul_measure]
    have hmp' (i : Fin (n + 1)) : IsProbabilityMeasure ((r (ω i)).toMeasure.bind κ) :=
      isProbabilityMeasure_bind κ.measurable.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
    have hmi (i : Fin (n + 1)) : Integrable w ((r (ω i)).toMeasure.bind κ) := by
      have h : Integrable w (∑ j : Fin (n + 1), (q (ω j)).toMeasure) :=
        integrable_finsetSum_measure.2 fun j _ ↦ (q (ω j)).2
      rw [← hms] at h
      exact integrable_finsetSum_measure.1 h i (Finset.mem_univ _)
    set m : Fin (n + 1) → WeightedLaw w := fun i ↦
      ⟨⟨(r (ω i)).toMeasure.bind κ, hmp' i⟩, hmi i⟩
    have hmon := hΓ (n + 1) (fun i : Fin (n + 1) ↦ ω (i : ℕ)) m (fun i ↦ (hω i).1) hms
    have hT (i : Fin (n + 1)) : transportCost edist (m i).toMeasure (r (ω i)).toMeasure ≤
        ∫⁻ y, ∫⁻ z, edist y z ∂κ y ∂(r (ω i)).toMeasure := by
      rw [transportCost_comm]
      simp only [edist_comm]
      refine (transportCost_le (π := (r (ω i)).toMeasure ⊗ₘ κ) (Measure.fst_compProd _ _)
        (Measure.snd_compProd _ _)).trans_eq ?_
      exact Measure.lintegral_compProd measurable_edist
    have hTs : ∑ i, transportCost edist (m i).toMeasure (r (ω i)).toMeasure ≤
        N * (τ n + δ) := by
      refine (Finset.sum_le_sum fun i _ ↦ hT i).trans ?_
      rw [← lintegral_finsetSum_measure, hsum, ENNReal.smul_def, lintegral_smul_measure,
        smul_eq_mul]
      refine mul_le_mul_right (le_of_lt ?_) _
      rw [← h₁]
      refine lt_of_eq_of_lt ?_ hχ
      conv_rhs => rw [← χ.disintegrate κ]
      exact (Measure.lintegral_compProd measurable_edist).symm
    have hmain : ∑ i : Fin (n + 1), c (ω (i : ℕ)) ≤
        ∑ i : Fin (n + 1), c' (ω (i : ℕ)) + L * (N * (τ n + δ)) := by
      refine hmon.trans ((Finset.sum_le_sum fun (i : Fin (n + 1)) _ ↦
        hL (ω (i : ℕ)) (m i) (r (ω (i : ℕ)))).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      gcongr
    have hδf : δ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hN)
    have hbf : (L : ℝ≥0∞) * (N * (τ n + δ)) ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hτf n, hδf⟩))
    have hs : ∑ i : Fin (n + 1), c' (ω (i : ℕ)) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun i _ ↦ (hω i).2.2.ne
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs, hbf⟩) hmain
    rw [ENNReal.toReal_add hs hbf, ENNReal.toReal_sum
      fun (i : Fin (n + 1)) _ ↦ (hω (i : ℕ)).2.1.ne,
      ENNReal.toReal_sum
      fun (i : Fin (n + 1)) _ ↦ (hω (i : ℕ)).2.2.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (hτf n) hδf] at h
    have hNr : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
    have hNr' : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    have hδr : δ.toReal = 1 / ((n : ℝ) + 1) := by
      rw [ENNReal.toReal_inv, ENNReal.coe_toReal, hNr, one_div]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [ENNReal.coe_toReal, hNr, hδr] at h
    rw [hNr', div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    exact h.trans_eq (by ring)
  have hlim : ∫ x, (c x).toReal ∂μ ≤ ∫ x, (c' x).toReal ∂μ + L * (0 + 0) :=
    le_of_tendsto_of_tendsto' hsc (hsc'.add (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      hτ).add tendsto_one_div_add_atTop_nhds_zero_nat |>.const_mul _)) key
  rw [add_zero, mul_zero, add_zero, integral_toReal hc.aemeasurable hcf,
    integral_toReal hc'.aemeasurable hc'f] at hlim
  exact (ENNReal.toReal_le_toReal hcfin hrfin).1 hlim

/-- **Optimality and monotonicity are equivalent** if the plan has a finite value to compete with,
and the cost is jointly measurable, convex in the law and Lipschitz in it for the Wasserstein
distance. -/
theorem isCostMonotone_iff_lintegral_eq {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {w : C(Y, ℝ)} {y₀ : Y} (hw : ∀ y, w y = 1 + dist y₀ y)
    {C : X → WeightedLaw w → ℝ≥0∞} (hCm : Measurable (Function.uncurry C))
    (hCc : ∀ x, WeightedLaw.IsConvex (C x)) {L : ℝ≥0}
    (hL : ∀ x p q, C x p ≤ C x q + L * transportCost edist p.toMeasure q.toMeasure)
    {ν : WeightedLaw w} {q : X → WeightedLaw w} (hq : IsTransportPlan μ ν q)
    (hfin : weakTransportCost μ C ν ≠ ∞) :
    IsCostMonotone μ C q ↔ ∫⁻ x, C x (q x) ∂μ = weakTransportCost μ C ν := by
  refine ⟨lintegral_eq_of_isCostMonotone hw hCm hL hq, fun hopt ↦ ?_⟩
  refine isCostMonotone_of_lintegral_eq (fun y ↦ ?_) hCm (fun x ↦ ?_) hCc hq hopt hfin
  · rw [hw]
    exact le_add_of_nonneg_right dist_nonneg
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦
    IsSeqClosed.isClosed fun ps p hps hp ↦ ?_
  have h := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞))
    (tendsto_transportCost_edist hw (tendsto_const_nhds (x := p)) hp) (.inr ENNReal.coe_ne_top)
  have h' := h.const_add a
  rw [mul_zero, add_zero] at h'
  exact ge_of_tendsto' h' fun n ↦ (hL x p (ps n)).trans (add_le_add_left (hps n) _)

/-- **Optimality passes to restrictions.** Let the cost be jointly measurable and convex in the
conditional law, and `q` an optimal plan from `μ` to `ν` of finite cost. If `c • μ' ≤ μ` with
`c > 0`, then `q` is an optimal plan from the probability measure `μ'` to the mixture of its laws
under `μ'`. -/
theorem IsTransportPlan.exists_lintegral_eq_weakTransportCost_of_smul_le
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {w : C(Y, ℝ)} {C : X → WeightedLaw w → ℝ≥0∞} (hCm : Measurable (Function.uncurry C))
    (hCc : ∀ x, WeightedLaw.IsConvex (C x))
    {ν : WeightedLaw w} {q : X → WeightedLaw w} (hq : IsTransportPlan μ ν q)
    (hopt : ∫⁻ x, C x (q x) ∂μ = weakTransportCost μ C ν) (hfin : weakTransportCost μ C ν ≠ ∞)
    {μ' : Measure X} [IsProbabilityMeasure μ'] {c : ℝ≥0} (hc : 0 < c) (hle : c • μ' ≤ μ) :
    ∃ ν' : WeightedLaw w, IsTransportPlan μ' ν' q ∧
      ∫⁻ x, C x (q x) ∂μ' = weakTransportCost μ' C ν' := by
  have hmeas {s : X → WeightedLaw w} (hs : Measurable s) {t : Set Y} (ht : MeasurableSet t) :
      Measurable fun x ↦ (s x).toMeasure t :=
    (Measure.measurable_coe ht).comp (WeightedLaw.measurable_toMeasure.comp hs)
  have hbind {s : X → WeightedLaw w} (hs : Measurable s) (ρ : Measure X) {t : Set Y}
      (ht : MeasurableSet t) :
      ρ.bind (fun x ↦ (s x).toMeasure) t = ∫⁻ x, (s x).toMeasure t ∂ρ :=
    Measure.bind_apply ht (WeightedLaw.measurable_toMeasure.comp hs).aemeasurable
  set κ : Measure Y := μ'.bind fun x ↦ (q x).toMeasure with hκ
  have : IsProbabilityMeasure κ := isProbabilityMeasure_bind
    (WeightedLaw.measurable_toMeasure.comp hq.measurable).aemeasurable
    (ae_of_all _ fun x ↦ inferInstance)
  have hκν : (c : ℝ≥0∞) • κ ≤ ν.toMeasure := Measure.le_iff.2 fun t ht ↦ by
    rw [← hq.bind_eq, hbind hq.measurable μ ht, hκ, smul_apply, hbind hq.measurable μ' ht,
      smul_eq_mul]
    refine le_trans ?_ (lintegral_mono' hle le_rfl)
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  have hi : Integrable w κ :=
    (integrable_smul_measure (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top).1
      (Integrable.mono_measure ν.2 hκν)
  set ν' : WeightedLaw w := ⟨⟨κ, this⟩, hi⟩
  have hq' : IsTransportPlan μ' ν' q := ⟨hq.measurable, rfl⟩
  refine ⟨ν', hq', le_antisymm (le_iInf₂ fun r hr ↦ ?_) (weakTransportCost_le hq')⟩
  -- the density of `c • μ'`, used as the proportion of the mass that follows `r`
  set t : X → ℝ≥0 := fun x ↦ (min ((c • μ').rnDeriv μ x) 1).toNNReal
  have ht1 (x) : t x ≤ 1 := by
    simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top (min_le_right _ _)
  have htm : Measurable t :=
    ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toNNReal
  have hden : μ.withDensity (fun x ↦ (t x : ℝ≥0∞)) = c • μ' := by
    have : IsFiniteMeasure (c • μ') := isFiniteMeasure_of_le μ hle
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq (c • μ') μ
      (Measure.absolutelyContinuous_of_le hle)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with x hx
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)),
      min_eq_left (show (c • μ').rnDeriv μ x ≤ 1 from hx)]
  have key (f : X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, t x * f x ∂μ = c * ∫⁻ x, f x ∂μ' := by
    have h := lintegral_withDensity_eq_lintegral_mul μ htm.coe_nnreal_ennreal hf
    rw [hden, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] at h
    exact h.symm
  have hsum (x) : ∑ i, ![1 - t x, t x] i = 1 := by
    simp [Fin.sum_univ_two, tsub_add_cancel_of_le (ht1 x)]
  set m : X → WeightedLaw w := fun x ↦ WeightedLaw.mix Finset.univ _ (hsum x) ![q x, r x]
  have hm (x) : (m x).toMeasure = (1 - t x) • (q x).toMeasure + t x • (r x).toMeasure := by
    simp [m, WeightedLaw.toMeasure_mix, Fin.sum_univ_two]
  have hmm : Measurable m := by
    refine Measurable.subtype_mk (Measurable.subtype_mk
      (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_))
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ((measurable_const.sub htm).coe_nnreal_ennreal.mul (hmeas hq.measurable hs)).add
      (htm.coe_nnreal_ennreal.mul (hmeas hr.measurable hs))
  have hsplit (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
      ∫⁻ x, (1 - t x : ℝ≥0) * f x + t x * g x ∂μ =
        (∫⁻ x, (1 - t x : ℝ≥0) * f x ∂μ) + c * ∫⁻ x, g x ∂μ' := by
    have h1 : Measurable fun x ↦ ((1 - t x : ℝ≥0) : ℝ≥0∞) * f x :=
      (measurable_const.sub htm).coe_nnreal_ennreal.mul hf
    rw [lintegral_add_left h1, key g hg]
  have hplan : IsTransportPlan μ ν m := by
    refine ⟨hmm, Measure.ext fun s hs ↦ ?_⟩
    have hqs := hmeas hq.measurable hs
    have hrs := hmeas hr.measurable hs
    have heq : ∫⁻ x, (r x).toMeasure s ∂μ' = ∫⁻ x, (q x).toMeasure s ∂μ' := by
      rw [← hbind hr.measurable μ' hs, hr.bind_eq]
      exact hbind hq.measurable μ' hs
    rw [hbind hmm μ hs, ← hq.bind_eq, hbind hq.measurable μ hs]
    simp only [hm, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [hsplit _ _ hqs hrs, heq, ← hsplit _ _ hqs hqs]
    refine lintegral_congr fun x ↦ ?_
    rw [← add_mul, ← ENNReal.coe_add, tsub_add_cancel_of_le (ht1 x), ENNReal.coe_one, one_mul]
  have hcost {s : X → WeightedLaw w} (hs : Measurable s) : Measurable fun x ↦ C x (s x) :=
    hCm.comp (measurable_id.prodMk hs)
  have hV : ∫⁻ x, C x (q x) ∂μ =
      (∫⁻ x, (1 - t x : ℝ≥0) * C x (q x) ∂μ) + c * ∫⁻ x, C x (q x) ∂μ' := by
    rw [← hsplit _ _ (hcost hq.measurable) (hcost hq.measurable)]
    refine lintegral_congr fun x ↦ ?_
    rw [← add_mul, ← ENNReal.coe_add, tsub_add_cancel_of_le (ht1 x), ENNReal.coe_one, one_mul]
  have hfin' : ∫⁻ x, (1 - t x : ℝ≥0) * C x (q x) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (hopt ▸ hfin) (hV ▸ le_self_add)
  have h : ∫⁻ x, C x (q x) ∂μ ≤
      (∫⁻ x, (1 - t x : ℝ≥0) * C x (q x) ∂μ) + c * ∫⁻ x, C x (r x) ∂μ' := by
    rw [← hsplit _ _ (hcost hq.measurable) (hcost hr.measurable), hopt]
    exact (weakTransportCost_le hplan).trans (lintegral_mono fun x ↦
      hCc x _ _ _ _ _ (tsub_add_cancel_of_le (ht1 x)) (hm x))
  rw [hV, ENNReal.add_le_add_iff_left hfin'] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top).1 h

end MathFinLib
