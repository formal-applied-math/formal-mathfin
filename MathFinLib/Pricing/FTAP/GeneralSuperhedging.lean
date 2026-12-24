/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.GeneralAttainability
public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule

import MathFinLib.Probability.Analysis.BoundedDensity
import MathFinLib.Probability.Analysis.ConvexCombinationLimit
import MathFinLib.Probability.Analysis.L1Dual
import MathFinLib.Probability.Discrete.DoobLpMaximalInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Superhedging duality on a general state space

In an arbitrage-free market with finitely many assets and dates, on any probability space, capital
`c` and predictable trading superhedge a measurable claim exactly when no equivalent martingale
measure that integrates the claim prices it above `c`. The boundary capital is included, so the
supremum of the prices, when finite, is attained by a hedge. For a nonnegative claim the infimum of
the superhedging capitals and the supremum of the prices agree in `[0, ∞]`, and both are infinite
exactly when no constant capital superhedges the claim.

**Capital.** The initial σ-algebra `𝓕 0` is arbitrary. The capital may be a number, or a random
variable known at time zero. A random capital has to dominate the conditional price given `𝓕 0`
under each measure. A constant one has to dominate the unconditional prices. The two readings agree
when `𝓕 0` is trivial. Otherwise the measures may also reweight the initial information, and the
least constant capital covers the worst initial state. A claim that no constant superhedges may
still be superhedged from a random capital. If it is, there is a least random capital, the
essential supremum of the conditional prices.

**Positions.** The positions are predictable and need not be bounded, as in
`PredictablyReplicates`. No integrability and no lower bound on the wealth are imposed. The claim
is measurable for the ambient σ-algebra, not necessarily known at the horizon. Assets may be
redundant.

**Closedness.** The proof separates a claim from the claims superhedged at zero cost, which needs
them to be closed. The Dalang–Morton–Willinger theorem of this library is proved with fibrewise
potentials and supplies no closedness. It is deduced here from Tehranchi's attainability criterion
instead. If terminal gains converge almost surely, an equivalent martingale measure integrating
their supremum and all its small affine changes price the limit at zero, so the limit is again a
terminal gain. No bound on the positions and no choice of a nonredundant set of assets enters. The
slack of the hedges is handled by almost surely convergent convex combinations.

## Main definitions

* `PredictablySuperhedges`: capital and the gains of predictable positions dominate a claim almost
  surely.

## Main results

* `predictablyReplicates_zero_of_tendsto`, `predictablySuperhedges_zero_of_tendsto`: the terminal
  gains, and the claims superhedged from zero capital, are closed under almost sure limits.
* `IsEMM.exists_nonneg_separating_density`: a claim that is not superhedged is separated from the
  superhedged ones by a bounded nonnegative density direction.
* `IsEMM.predictablySuperhedges_zero_of_forall_density`: testing the measures whose density with
  respect to one of them is bounded above and away from zero suffices.
* `predictablySuperhedges_iff_forall_condExp_le`: duality for capital known at time zero.
* `exists_least_superhedgingCapital`: the least capital known at time zero.
* `predictablySuperhedges_const_iff_forall_integral_le`: duality for constant capital.
* `iInf_superhedgingCapital_eq_iSup_lintegral`, `isLeast_superhedgingCapital_iSup_lintegral`: the
  duality in `[0, ∞]` for nonnegative claims, and attainment when the supremum is finite.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.3
* [M. R. Tehranchi, *Characterizing attainable claims: a new proof*][Tehranchi2010], Theorem 1.1,
  the criterion from which closedness is deduced

## Tags

superhedging, duality, incomplete market, equivalent martingale measure, closedness of gains,
optional decomposition, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MathFinLib

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : ℕ → Ω → F} {T : ℕ} {X c : Ω → ℝ}

/-- Capital `c`, possibly random, and the gains of finitely many predictable positions dominate
the discounted claim `X` almost surely at the horizon. The positions need not be bounded. -/
def PredictablySuperhedges (𝓕 : Filtration ℕ mΩ) (P : Measure Ω) (S : ℕ → Ω → F) (T : ℕ)
    (X c : Ω → ℝ) : Prop :=
  ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
    X ≤ᵐ[P] fun ω ↦ c ω + martingaleTransform φ S T ω

private lemma martingaleTransform_smul_add_smul (a b : ℝ) (φ ψ : ℕ → Ω → F) (ω : Ω) :
    martingaleTransform (a • φ + b • ψ) S T ω =
      a * martingaleTransform φ S T ω + b * martingaleTransform ψ S T ω := by
  simp [martingaleTransform, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- Superhedges combine with nonnegative weights. -/
theorem PredictablySuperhedges.smul_add_smul {Y d : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : PredictablySuperhedges 𝓕 P S T X c) (hY : PredictablySuperhedges 𝓕 P S T Y d) :
    PredictablySuperhedges 𝓕 P S T (a • X + b • Y) (a • c + b • d) := by
  obtain ⟨φ, hφ, h⟩ := hX
  obtain ⟨ψ, hψ, h'⟩ := hY
  refine ⟨a • φ + b • ψ, fun t ht ↦ ((hφ t ht).const_smul a).add ((hψ t ht).const_smul b), ?_⟩
  filter_upwards [h, h'] with ω h₁ h₂
  change X ω ≤ _ at h₁
  change Y ω ≤ _ at h₂
  rw [martingaleTransform_smul_add_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Capital can be moved between the two sides of a superhedge. -/
theorem predictablySuperhedges_sub_iff :
    PredictablySuperhedges 𝓕 P S T (X - c) 0 ↔ PredictablySuperhedges 𝓕 P S T X c := by
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦ eventually_congr (.of_forall fun ω ↦ ?_)
  change X ω - c ω ≤ 0 + _ ↔ X ω ≤ c ω + _
  rw [zero_add, sub_le_iff_le_add']

section Closedness

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P]

/-- **The terminal gains of predictable strategies are closed under almost sure limits** in an
arbitrage-free market. The strategies themselves need not converge, for example when assets are
redundant. An equivalent martingale measure integrating the supremum of the approximating gains
prices the limit at zero, and so do its small affine changes, so the limit is replicated from
zero capital. -/
theorem predictablyReplicates_zero_of_tendsto (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNA : NoArbitrage 𝓕 P S T) {φ : ℕ → ℕ → Ω → F}
    (hφ : ∀ n, ∀ t < T, StronglyMeasurable[𝓕 t] (φ n (t + 1))) {W : Ω → ℝ}
    (hW : ∀ᵐ ω ∂P, Tendsto (fun n ↦ martingaleTransform (φ n) S T ω) atTop (𝓝 (W ω))) :
    PredictablyReplicates 𝓕 P S T W 0 := by
  have hGm (n : ℕ) : Measurable (martingaleTransform (φ n) S T) :=
    ((stronglyMeasurable_martingaleTransform hS (hφ n) T le_rfl).mono (𝓕.le T)).measurable
  have hWm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hGm n).aemeasurable) hW
  let B : Ω → ℝ := LpDominator.dominator (fun n ↦ martingaleTransform (φ n) S T)
  have hBm : Measurable B := LpDominator.measurable_dominator hGm
  have hB : ∀ᵐ ω ∂P, ∀ n, ‖martingaleTransform (φ n) S T ω‖ ≤ B ω :=
    hW.mono fun ω hω ↦ LpDominator.norm_le_dominator_of_bddAbove hω.nnNorm.bddAbove_range
  obtain ⟨R, hR, hBR⟩ := exists_isEMM_integrable_claim hS hNA hBm
  -- every equivalent martingale measure integrating the bound prices the limit at zero
  have hzero {R' : Measure Ω} (hR' : IsEMM 𝓕 P S T R') (hBR' : Integrable B R') :
      ∫ ω, hWm.mk W ω ∂R' = 0 := by
    have hbound : ∀ᵐ ω ∂R', ∀ n, ‖martingaleTransform (φ n) S T ω‖ ≤ B ω := hR'.ac.ae_le hB
    have hlim := tendsto_integral_of_dominated_convergence (μ := R') (f := hWm.mk W) B
      (fun n ↦ (hGm n).aestronglyMeasurable) hBR' (ae_all_iff.1 hbound) (by
        filter_upwards [hR'.ac.ae_le hW, hR'.ac.ae_le hWm.ae_eq_mk] with ω h₁ h₂
        exact h₂ ▸ h₁)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ ?_)
    exact (hR'.integral_eq_of_predictable_replication (hφ n)
      (hBR'.mono' (hGm n).aestronglyMeasurable (ae_all_iff.1 hbound n))
      (c := 0) (by simp)).symm
  have hWR : Integrable (hWm.mk W) R := hBR.mono' hWm.measurable_mk.aestronglyMeasurable (by
    filter_upwards [hR.ac.ae_le hB, hR.ac.ae_le hW, hR.ac.ae_le hWm.ae_eq_mk] with ω h₁ h₂ h₃
    exact h₃ ▸ le_of_tendsto h₂.norm (.of_forall h₁))
  obtain ⟨θ, hθ, h⟩ := hR.predictablyReplicates_of_affine_prices hWm.measurable_mk hWR
    fun z ε hz hε ↦ by
      have hb := ae_le_lpNorm_exponent_top hz.bounded
      rw [hzero hR hBR, hzero (hR.affineTilt hz.measurable hb hε hz.centered
        hz.condExp_smul_increment) (integrable_and_integral_affineTilt hz.measurable hb hε B hBR).1]
  exact ⟨θ, hθ, hWm.ae_eq_mk.trans (by simpa only [hzero hR hBR] using h)⟩

/-- **The claims superhedged from zero capital are closed under almost sure limits** in an
arbitrage-free market. The excesses of the approximating hedges have bounded prices under an
equivalent martingale measure integrating the supremum of the claims. Convex combinations of them
converge almost surely, and the corresponding gains converge to the terminal gain of one
strategy. -/
theorem predictablySuperhedges_zero_of_tendsto (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNA : NoArbitrage 𝓕 P S T) {y : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hym : ∀ n, AEMeasurable (y n) P)
    (hy : ∀ n, PredictablySuperhedges 𝓕 P S T (y n) 0)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ y n ω) atTop (𝓝 (Y ω))) :
    PredictablySuperhedges 𝓕 P S T Y 0 := by
  let y' (n : ℕ) : Ω → ℝ := (hym n).mk (y n)
  have hy'm (n : ℕ) : Measurable (y' n) := (hym n).measurable_mk
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ y' n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hlim, ae_all_iff.2 fun n ↦ (hym n).ae_eq_mk] with ω h₁ h₂
    exact h₁.congr h₂
  choose φ hφ hdom using hy
  have hdom' (n : ℕ) : y' n ≤ᵐ[P] martingaleTransform (φ n) S T := by
    filter_upwards [hdom n, (hym n).ae_eq_mk] with ω h₁ h₂
    change y n ω ≤ 0 + _ at h₁
    rwa [zero_add, h₂] at h₁
  let B : Ω → ℝ := LpDominator.dominator y'
  have hBm : Measurable B := LpDominator.measurable_dominator hy'm
  have hB : ∀ᵐ ω ∂P, ∀ n, ‖y' n ω‖ ≤ B ω :=
    hlim'.mono fun ω hω ↦ LpDominator.norm_le_dominator_of_bddAbove hω.nnNorm.bddAbove_range
  obtain ⟨R, hR, hBR⟩ := exists_isEMM_integrable_claim hS hNA hBm
  have := hR.isProb
  have hBy : ∀ᵐ ω ∂R, ∀ n, ‖y' n ω‖ ≤ B ω := hR.ac.ae_le hB
  have hyG (n : ℕ) : y' n ≤ᵐ[R] martingaleTransform (φ n) S T := hR.ac.ae_le (hdom' n)
  have hy'R (n : ℕ) : Integrable (y' n) R :=
    hBR.mono' (hy'm n).aestronglyMeasurable (ae_all_iff.1 hBy n)
  have hGR (n : ℕ) : Integrable (martingaleTransform (φ n) S T) R :=
    hR.integrable_martingaleTransform_of_le (hφ n) (hy'R n) (hdom' n) le_rfl
  -- the excess of each hedge is nonnegative, with a price bounded by that of `B`
  obtain ⟨g, W, hg, -, hW0, hgW⟩ := exists_convexHull_tendsto_ae_of_integral_le (μ := R)
    (f := fun n ω ↦ martingaleTransform (φ n) S T ω - y' n ω) (C := ∫ ω, B ω ∂R)
    (fun n ↦ (hyG n).mono fun ω hω ↦ sub_nonneg.2 hω)
    (fun n ↦ (hGR n).sub (hy'R n)) (fun n ↦ by
      rw [integral_sub (hGR n) (hy'R n),
        hR.integral_eq_of_predictable_replication (hφ n) (hGR n) (c := 0) (by simp), zero_sub,
        ← integral_neg]
      exact integral_mono_ae (hy'R n).neg hBR
        (hBy.mono fun ω hω ↦ (neg_le_abs _).trans (hω n)))
  -- a combination of the excesses is a gain minus the same combination of the claims
  let D (n : ℕ) : Set (Ω → ℝ) := {h | ∃ ψ : ℕ → Ω → F,
    (∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))) ∧ ∃ v : Ω → ℝ,
      (∀ ω, v ω ∈ convexHull ℝ (Set.range fun m ↦ y' (n + m) ω)) ∧
        h = fun ω ↦ martingaleTransform ψ S T ω - v ω}
  have hD (n : ℕ) : Convex ℝ (D n) := by
    rintro _ ⟨ψ, hψ, v, hv, rfl⟩ _ ⟨ψ', hψ', v', hv', rfl⟩ a b ha hb hab
    refine ⟨a • ψ + b • ψ', fun t ht ↦ ((hψ t ht).const_smul a).add ((hψ' t ht).const_smul b),
      a • v + b • v', fun ω ↦ convex_convexHull ℝ _ (hv ω) (hv' ω) ha hb hab, funext fun ω ↦ ?_⟩
    rw [martingaleTransform_smul_add_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgD (n : ℕ) : g n ∈ D n := convexHull_min (t := D n) (Set.range_subset_iff.2 fun m ↦
    ⟨φ (n + m), hφ _, y' (n + m), fun ω ↦ subset_convexHull ℝ _ ⟨m, rfl⟩, rfl⟩) (hD n) (hg n)
  choose ψ hψ v hv hgv using hgD
  have hvY {ω : Ω} (hω : Tendsto (fun n ↦ y' n ω) atTop (𝓝 (Y ω))) :
      Tendsto (fun n ↦ v n ω) atTop (𝓝 (Y ω)) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hω ε hε
    exact ⟨N, fun n hn ↦ convexHull_min (Set.range_subset_iff.2 fun m ↦
      hN (n + m) (hn.trans (Nat.le_add_right n m))) (convex_ball (Y ω) ε) (hv n ω)⟩
  obtain ⟨θ, hθ, h⟩ := predictablyReplicates_zero_of_tendsto hS hNA hψ (W := W + Y) (by
    filter_upwards [hR.ac'.ae_le hgW, hlim'] with ω h₁ h₂
    refine (h₁.add (hvY h₂)).congr fun n ↦ ?_
    rw [hgv n]
    ring)
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h, hR.ac'.ae_le hW0] with ω h₁ h₂
  change W ω + Y ω = _ at h₁
  change 0 ≤ W ω at h₂
  change Y ω ≤ 0 + _
  linarith

end Closedness

section EquivalentMeasures

variable [CompleteSpace F]

/-- **A bounded measurable positive density of integral one that prices every traded gain at zero
gives an equivalent martingale measure.** -/
theorem IsEMM.withDensity_ofReal (hQ : IsEMM 𝓕 P S T Q) {W : Ω → ℝ} {K : ℝ}
    (hWm : Measurable W) (hW0 : ∀ ω, 0 < W ω) (hWK : ∀ ω, W ω ≤ K) (hW1 : ∫ ω, W ω ∂Q = 1)
    (hfair : ∀ g ∈ tradedGains 𝓕 S T, ∫ ω, W ω * g ω ∂Q = 0) :
    IsEMM 𝓕 P S T (Q.withDensity fun ω ↦ ENNReal.ofReal (W ω)) := by
  have := hQ.isProb
  have hWi : Integrable W Q := Integrable.of_bound hWm.aestronglyMeasurable K
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hW0 ω).le]; exact hWK ω)
  have hE := isEquivProbMeasure_withDensity Q hW0 hWi hW1
  have := hE.isProb
  refine ⟨hE.comp hQ.toIsEquivProbMeasure,
    martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable
      (fun t ht ↦ hQ.adapted ht) (fun t ht ↦ (integrable_and_integral_withDensity_of_le hWm
        (ae_of_all _ fun ω ↦ (hW0 ω).le) (ae_of_all _ hWK) (hQ.integrable ht)).1) fun g hg ↦ ?_⟩
  rw [(integrable_and_integral_withDensity_of_le hWm (ae_of_all _ fun ω ↦ (hW0 ω).le)
    (ae_of_all _ hWK) (hQ.integrable_and_integral_gains hg).1).2]
  exact hfair g hg

/-- A bounded linear image of the prices is a martingale under the same measures. -/
theorem IsEMM.continuousLinearMap_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hQ : IsEMM 𝓕 P S T Q) (L : F →L[ℝ] G) :
    IsEMM 𝓕 P (fun t ω ↦ L (S t ω)) T Q :=
  ⟨hQ.toIsEquivProbMeasure, fun t ↦ L.continuous.comp_stronglyMeasurable (hQ.martingale.1 t),
    fun s t hst ↦ (L.comp_condExp_comm (hQ.martingale.integrable t)).symm.trans
      ((hQ.martingale.2 s t hst).fun_comp L)⟩

/-- **A claim bounded below and superhedged is integrable** under every equivalent martingale
measure integrating the bound and the capital. -/
theorem IsEMM.integrable_of_predictablySuperhedges (hQ : IsEMM 𝓕 P S T Q) (hXm : Measurable X)
    {Y : Ω → ℝ} (hY : Integrable Y Q) (hYX : Y ≤ᵐ[P] X) (hc : Integrable c Q)
    (h : PredictablySuperhedges 𝓕 P S T X c) : Integrable X Q := by
  obtain ⟨φ, hφ, hle⟩ := h
  have hG := hQ.integrable_martingaleTransform_of_le hφ (hY.sub hc) (by
    filter_upwards [hle, hYX] with ω h₁ h₂
    change X ω ≤ c ω + _ at h₁
    exact sub_le_iff_le_add'.2 (h₂.trans h₁)) le_rfl
  refine integrable_of_le_of_le hXm.aestronglyMeasurable (hQ.ac.ae_le hYX) (hQ.ac.ae_le hle) hY
    (hc.add hG)

end EquivalentMeasures

section Separation

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Separation of a claim from the superhedged claims.** If an integrable claim is not
superhedged from zero capital, some bounded nonnegative density direction prices every traded gain
at zero and the claim positively. The claims superhedged from zero capital form a closed convex cone
in `L¹`, and it contains the negative of every indicator and both signs of every traded gain. -/
theorem IsEMM.exists_nonneg_separating_density (hQ : IsEMM 𝓕 P S T Q) (hX : Integrable X Q)
    (h : ¬ PredictablySuperhedges 𝓕 P S T X 0) :
    ∃ (Z : Ω → ℝ) (K : ℝ), Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ (∀ ω, Z ω ≤ K) ∧
      (∀ g ∈ tradedGains 𝓕 S T, ∫ ω, Z ω * g ω ∂Q = 0) ∧ 0 < ∫ ω, Z ω * X ω ∂Q := by
  have := hQ.isProb
  have hQQ : IsEMM 𝓕 Q S T Q := ⟨⟨hQ.isProb, .rfl, .rfl⟩, hQ.martingale⟩
  let C : Set (Lp ℝ 1 Q) := {y | PredictablySuperhedges 𝓕 Q S T y 0}
  have hcone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {y z : Lp ℝ 1 Q} (hy : y ∈ C) (hz : z ∈ C) :
      a • y + b • z ∈ C := by
    obtain ⟨φ, hφ, hle⟩ := PredictablySuperhedges.smul_add_smul ha hb hy hz
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [hle, Lp.coeFn_add (a • y) (b • z), Lp.coeFn_smul a y, Lp.coeFn_smul b z]
      with ω h₁ h₂ h₃ h₄
    simp only [Pi.add_apply, Pi.smul_apply] at h₁ h₂ h₃ h₄
    rw [h₂, h₃, h₄]
    simpa using h₁
  have hzero : (0 : Lp ℝ 1 Q) ∈ C := ⟨0, fun _ _ ↦ stronglyMeasurable_zero,
    ae_of_all _ fun ω ↦ by simp [martingaleTransform]⟩
  have hclosed : IsClosed C := by
    refine IsSeqClosed.isClosed fun y Y hy hlim ↦ ?_
    obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    exact predictablySuperhedges_zero_of_tendsto (fun t ht ↦ hQ.adapted ht) hQQ.noArbitrage
      (fun n ↦ (Lp.aestronglyMeasurable _).aemeasurable) (fun n ↦ hy (ns n)) hns
  have hXC : hX.toL1 X ∉ C := fun hC ↦ h <| by
    obtain ⟨φ, hφ, hle⟩ := hC
    exact ⟨φ, hφ, hQ.ac'.ae_le (hX.coeFn_toL1.symm.le.trans hle)⟩
  obtain ⟨f, u, hfC, hfX⟩ := geometric_hahn_banach_closed_point
    (fun y hy z hz a b ha hb _ ↦ hcone ha hb hy hz) hclosed hXC
  have hu : 0 < u := by simpa using hfC 0 hzero
  have hfC' {y : Lp ℝ 1 Q} (hy : y ∈ C) : f y ≤ 0 := by
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (u / f y)
    have := hfC _ (hcone n.cast_nonneg le_rfl hy hzero)
    rw [smul_zero, add_zero, map_smul, smul_eq_mul] at this
    exact lt_asymm this ((div_lt_iff₀ hpos).1 hn)
  obtain ⟨z, hzK, hz⟩ := Lp.exists_bounded_dual f
  have hzi : Integrable z Q := (Lp.memLp z).integrable le_top
  -- the functional on an integrable claim and its sign on a superhedged one
  have hval {k : Ω → ℝ} (hk : Integrable k Q) : f (hk.toL1 k) = ∫ ω, z ω * k ω ∂Q := by
    rw [hz]
    exact integral_congr_ae (hk.coeFn_toL1.mono fun ω hω ↦ by simp only [hω])
  have hle {k : Ω → ℝ} (hk : Integrable k Q) {φ : ℕ → Ω → F}
      (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1)))
      (hkφ : k ≤ᵐ[Q] martingaleTransform φ S T) : ∫ ω, z ω * k ω ∂Q ≤ 0 := by
    rw [← hval hk]
    exact hfC' ⟨φ, hφ, by
      filter_upwards [hk.coeFn_toL1, hkφ] with ω h₁ h₂
      change hk.toL1 k ω ≤ 0 + _
      rwa [h₁, zero_add]⟩
  have hz0 : 0 ≤ᵐ[Q] z := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hzi fun A hA _ ↦ ?_
    have := hle (k := A.indicator fun _ ↦ -1) ((integrable_const _).indicator hA) (φ := 0)
      (fun _ _ ↦ stronglyMeasurable_zero) (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ A <;> simp [hω, martingaleTransform])
    rw [show (fun ω ↦ z ω * A.indicator (fun _ ↦ (-1 : ℝ)) ω) = A.indicator fun ω ↦ -z ω by
      funext ω
      by_cases hω : ω ∈ A <;> simp [hω], integral_indicator hA, integral_neg] at this
    linarith
  have hzm := (Lp.aestronglyMeasurable z).aemeasurable
  have hZ : (fun ω ↦ max (min (hzm.mk z ω) ‖f‖) 0) =ᵐ[Q] z := by
    filter_upwards [hzm.ae_eq_mk, hzK, hz0] with ω h₁ h₂ h₃
    change 0 ≤ z ω at h₃
    rw [← h₁, min_eq_left ((le_abs_self _).trans h₂), max_eq_left h₃]
  have hint (k : Ω → ℝ) : ∫ ω, max (min (hzm.mk z ω) ‖f‖) 0 * k ω ∂Q = ∫ ω, z ω * k ω ∂Q :=
    integral_congr_ae (hZ.mono fun ω hω ↦ by simp only [hω])
  refine ⟨_, ‖f‖, (hzm.measurable_mk.min measurable_const).max measurable_const,
    fun ω ↦ le_max_right _ _, fun ω ↦ max_le (min_le_right _ _) (norm_nonneg f),
    fun g hg ↦ (hint g).trans ?_, ?_⟩
  · have hgi := (hQ.integrable_and_integral_gains hg).1
    have hneg := (tradedGainsSubmodule 𝓕 S T).neg_mem hg
    obtain ⟨φ, hφ, -, he⟩ := hg
    obtain ⟨ψ, hψ, -, he'⟩ := hneg
    refine le_antisymm (hle hgi hφ he.le.eventuallyLE) ?_
    have := hle hgi.neg hψ he'.le.eventuallyLE
    simp only [Pi.neg_apply, mul_neg, integral_neg] at this
    linarith
  · rw [hint X, ← hval hX]
    exact hu.trans hfX

/-- **It suffices to test equivalent martingale measures whose density is bounded above and away
from zero** with respect to one of them that integrates the claim: if none of them gives the claim
a positive price, the claim is superhedged from zero capital. -/
theorem IsEMM.predictablySuperhedges_zero_of_forall_density (hQ : IsEMM 𝓕 P S T Q)
    (hX : Integrable X Q)
    (h : ∀ (W : Ω → ℝ) (κ K : ℝ), Measurable W → 0 < κ → (∀ ω, W ω ∈ Set.Icc κ K) →
      IsEMM 𝓕 P S T (Q.withDensity fun ω ↦ ENNReal.ofReal (W ω)) → ∫ ω, W ω * X ω ∂Q ≤ 0) :
    PredictablySuperhedges 𝓕 P S T X 0 := by
  by_contra hnot
  have := hQ.isProb
  obtain ⟨Z, K, hZm, hZ0, hZK, hZg, hZX⟩ := hQ.exists_nonneg_separating_density hX hnot
  have hZb : ∀ᵐ ω ∂Q, ‖Z ω‖ ≤ K := ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (hZ0 ω)]
    exact hZK ω
  have hZi : Integrable Z Q := Integrable.of_bound hZm.aestronglyMeasurable K hZb
  -- raise the direction by a small constant and normalise it
  have htest {δ : ℝ} (hδ : 0 < δ) : (∫ ω, Z ω * X ω ∂Q) + δ * ∫ ω, X ω ∂Q ≤ 0 := by
    let m := (∫ ω, Z ω ∂Q) + δ
    have hm : 0 < m := add_pos_of_nonneg_of_pos (integral_nonneg hZ0) hδ
    let W (ω : Ω) : ℝ := m⁻¹ * (Z ω + δ)
    have hκ : 0 < m⁻¹ * δ := mul_pos (inv_pos.2 hm) hδ
    have hWκ (ω : Ω) : m⁻¹ * δ ≤ W ω :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hZ0 ω)) (inv_pos.2 hm).le
    have hWK (ω : Ω) : W ω ≤ m⁻¹ * (K + δ) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (hZK ω) δ) (inv_pos.2 hm).le
    have hWm : Measurable W := measurable_const.mul (hZm.add measurable_const)
    have hmul {k : Ω → ℝ} (hk : Integrable k Q) :
        ∫ ω, W ω * k ω ∂Q = m⁻¹ * ((∫ ω, Z ω * k ω ∂Q) + δ * ∫ ω, k ω ∂Q) := by
      rw [← integral_const_mul δ, ← integral_add (hk.bdd_mul hZm.aestronglyMeasurable hZb)
        (hk.const_mul δ), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [W]; ring)
    have hR := hQ.withDensity_ofReal hWm (fun ω ↦ hκ.trans_le (hWκ ω)) hWK (by
      simpa [m, hm.ne'] using hmul (integrable_const 1)) fun g hg ↦ by
        rw [hmul (hQ.integrable_and_integral_gains hg).1, hZg g hg,
          (hQ.integrable_and_integral_gains hg).2, mul_zero, add_zero, mul_zero]
    have hprice := h W _ _ hWm hκ (fun ω ↦ ⟨hWκ ω, hWK ω⟩) hR
    rw [hmul hX] at hprice
    exact nonpos_of_mul_nonpos_right hprice (inv_pos.2 hm)
  have hlim : Tendsto (fun δ : ℝ ↦ (∫ ω, Z ω * X ω ∂Q) + δ * ∫ ω, X ω ∂Q) (𝓝[>] 0)
      (𝓝 ((∫ ω, Z ω * X ω ∂Q) + 0 * ∫ ω, X ω ∂Q)) :=
    ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine hZX.not_ge ?_
  simpa using le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ ↦ htest hδ)

end Separation

section Duality

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P]

/-- **Superhedging duality with capital known at time zero.** In an arbitrage-free market with
finitely many assets and dates, `𝓕 0`-measurable capital `c` superhedges a measurable claim if
and only if it dominates the claim's conditional price at time zero under every equivalent
martingale measure integrating the claim. The initial σ-algebra is arbitrary, and neither the
claim nor the capital has to be bounded below. -/
theorem predictablySuperhedges_iff_forall_condExp_le
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hXm : Measurable X) (hc : StronglyMeasurable[𝓕 0] c) :
    PredictablySuperhedges 𝓕 P S T X c ↔
      ∀ Q, IsEMM 𝓕 P S T Q → Integrable X Q → Q[X | 𝓕 0] ≤ᵐ[P] c := by
  constructor
  · rintro ⟨φ, hφ, h⟩ Q hQ hX
    have hle : Q[X | 𝓕 0] ≤ᵐ[Q] c := by
      simpa using hQ.condExp_le_of_predictable_superhedge hφ hc hX h T.zero_le
    exact hQ.ac'.ae_le hle
  · intro h
    have hcm : Measurable c := (hc.mono (𝓕.le 0)).measurable
    obtain ⟨Q, hQ, hi⟩ := exists_isEMM_integrable_claim hS hNA (hXm.norm.add hcm.norm)
    have hX : Integrable X Q := hi.mono' hXm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ le_add_of_nonneg_right (norm_nonneg _))
    have hcQ : Integrable c Q := hi.mono' hcm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ le_add_of_nonneg_left (norm_nonneg _))
    refine predictablySuperhedges_sub_iff.1
      (hQ.predictablySuperhedges_zero_of_forall_density (hX.sub hcQ) fun W κ K hWm hκ hW hR ↦ ?_)
    have hdens {f : Ω → ℝ} (hf : Integrable f Q) := integrable_and_integral_withDensity_of_le hWm
      (ae_of_all _ fun ω ↦ hκ.le.trans (hW ω).1) (ae_of_all _ fun ω ↦ (hW ω).2) hf
    have := hR.isProb
    have hXR := (hdens hX).1
    have hcR := (hdens hcQ).1
    refine (hdens (hX.sub hcQ)).2.symm.trans_le ?_
    rw [integral_sub' hXR hcR, sub_nonpos, ← integral_condExp (𝓕.le 0)]
    exact integral_mono_ae integrable_condExp hcR (hR.ac.ae_le (h _ hR hXR))

/-- **The least superhedging capital known at time zero.** If some `𝓕 0`-measurable capital
superhedges a measurable claim, there is a least one: the capitals that superhedge are those that
dominate it almost surely. By `predictablySuperhedges_iff_forall_condExp_le` it is the essential
supremum of the conditional prices at time zero. -/
theorem exists_least_superhedgingCapital
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hXm : Measurable X)
    (h : ∃ c, StronglyMeasurable[𝓕 0] c ∧ PredictablySuperhedges 𝓕 P S T X c) :
    ∃ c₀, StronglyMeasurable[𝓕 0] c₀ ∧ ∀ c, StronglyMeasurable[𝓕 0] c →
      (PredictablySuperhedges 𝓕 P S T X c ↔ c₀ ≤ᵐ[P] c) := by
  let 𝒞 : Set (Ω → ℝ) := {c | StronglyMeasurable[𝓕 0] c ∧ PredictablySuperhedges 𝓕 P S T X c}
  have hdual {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 0] c) :=
    predictablySuperhedges_iff_forall_condExp_le hS hNA hXm hc
  -- the bounded increasing functional whose minimum over the capitals is attained
  let I (c : Ω → ℝ) : ℝ := ∫ ω, Real.arctan (c ω) ∂P
  have hI {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 0] c) :
      Integrable (fun ω ↦ Real.arctan (c ω)) P :=
    .of_bound (Real.continuous_arctan.comp_stronglyMeasurable
      (hc.mono (𝓕.le 0))).aestronglyMeasurable (Real.pi / 2)
      (ae_of_all _ fun ω ↦
        abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hbdd : BddBelow (I '' 𝒞) := ⟨-(Real.pi / 2), by
    rintro _ ⟨c, hc, rfl⟩
    simpa using integral_mono (integrable_const _) (hI hc.1)
      fun ω ↦ (Real.neg_pi_div_two_lt_arctan (c ω)).le⟩
  obtain ⟨u, -, hu, huC⟩ := exists_seq_tendsto_sInf ((show 𝒞.Nonempty from h).image I) hbdd
  choose c hc hcu using huC
  obtain ⟨Q, hQ, hX⟩ := exists_isEMM_integrable_claim hS hNA hXm
  have hbelow : ∀ᵐ ω ∂P, BddBelow (Set.range fun n ↦ c n ω) := by
    filter_upwards [ae_all_iff.2 fun n ↦ (hdual (hc n).1).1 (hc n).2 Q hQ hX] with ω hω
    exact ⟨_, Set.forall_mem_range.2 hω⟩
  have hc₀ : StronglyMeasurable[𝓕 0] fun ω ↦ ⨅ n, c n ω :=
    (Measurable.iInf fun n ↦ (hc n).1.measurable).stronglyMeasurable
  have hc₀C : PredictablySuperhedges 𝓕 P S T X fun ω ↦ ⨅ n, c n ω :=
    (hdual hc₀).2 fun R hR hXR ↦ by
      filter_upwards [ae_all_iff.2 fun n ↦ (hdual (hc n).1).1 (hc n).2 R hR hXR] with ω hω
      exact le_ciInf hω
  refine ⟨_, hc₀, fun d hd ↦ ⟨fun hdC ↦ ?_, fun hle ↦
    (hdual hd).2 fun R hR hXR ↦ ((hdual hc₀).1 hc₀C R hR hXR).trans hle⟩⟩
  -- the smaller of two capitals superhedges, so it cannot lower the functional
  have hmin : StronglyMeasurable[𝓕 0] fun ω ↦ min (⨅ n, c n ω) (d ω) :=
    (hc₀.measurable.min hd.measurable).stronglyMeasurable
  have hminC : PredictablySuperhedges 𝓕 P S T X fun ω ↦ min (⨅ n, c n ω) (d ω) :=
    (hdual hmin).2 fun R hR hXR ↦ by
      filter_upwards [(hdual hc₀).1 hc₀C R hR hXR, (hdual hd).1 hdC R hR hXR] with ω h₁ h₂
      exact le_min h₁ h₂
  have hI₀ : I (fun ω ↦ ⨅ n, c n ω) ≤ I fun ω ↦ min (⨅ n, c n ω) (d ω) :=
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hu fun n ↦ (hcu n) ▸
      integral_mono_ae (hI hc₀) (hI (hc n).1) (hbelow.mono fun ω hω ↦
        Real.arctan_strictMono.monotone (ciInf_le hω n))).trans
      (csInf_le hbdd ⟨_, ⟨hmin, hminC⟩, rfl⟩)
  have hle (ω : Ω) : Real.arctan (min (⨅ n, c n ω) (d ω)) ≤ Real.arctan (⨅ n, c n ω) :=
    Real.arctan_strictMono.monotone (min_le_left _ _)
  have heq := (integral_eq_iff_of_ae_le (hI hmin) (hI hc₀) (ae_of_all _ hle)).1
    ((integral_mono (hI hmin) (hI hc₀) hle).antisymm hI₀)
  filter_upwards [heq] with ω hω
  exact min_eq_left_iff.1 (Real.arctan_injective hω)

/-- **Superhedging duality with constant capital.** In an arbitrage-free market with finitely many
assets and dates, the number `x` superhedges a measurable claim if and only if every equivalent
martingale measure integrating the claim prices it at most at `x`. This includes the boundary
capital, so a finite supremum of the prices is attained by a hedge. -/
theorem predictablySuperhedges_const_iff_forall_integral_le
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hXm : Measurable X) {x : ℝ} :
    PredictablySuperhedges 𝓕 P S T X (fun _ ↦ x) ↔
      ∀ Q, IsEMM 𝓕 P S T Q → Integrable X Q → ∫ ω, X ω ∂Q ≤ x := by
  constructor
  · rintro ⟨φ, hφ, h⟩ Q hQ hX
    exact hQ.integral_le_of_predictable_superhedge hφ hX h
  · intro h
    obtain ⟨Q, hQ, hX⟩ := exists_isEMM_integrable_claim hS hNA hXm
    have := hQ.isProb
    refine predictablySuperhedges_sub_iff.1 (hQ.predictablySuperhedges_zero_of_forall_density
      (hX.sub (integrable_const x)) fun W κ K hWm hκ hW hR ↦ ?_)
    have hdens {f : Ω → ℝ} (hf : Integrable f Q) := integrable_and_integral_withDensity_of_le hWm
      (ae_of_all _ fun ω ↦ hκ.le.trans (hW ω).1) (ae_of_all _ fun ω ↦ (hW ω).2) hf
    have := hR.isProb
    refine (hdens (hX.sub (integrable_const x))).2.symm.trans_le ?_
    rw [integral_sub' (hdens hX).1 (integrable_const x)]
    simpa using h _ hR (hdens hX).1

/-- **Superhedging duality for nonnegative claims.** A nonnegative number superhedges a
nonnegative claim if and only if it is at least the supremum, in `[0, ∞]`, of the claim's prices
under the equivalent martingale measures. No integrability is asked: a claim with an infinite
price is superhedged from no constant capital. -/
theorem predictablySuperhedges_const_iff_iSup_lintegral_le
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hXm : Measurable X) (hX0 : 0 ≤ᵐ[P] X) {x : ℝ} (hx : 0 ≤ x) :
    PredictablySuperhedges 𝓕 P S T X (fun _ ↦ x) ↔
      ⨆ Q, ⨆ _ : IsEMM 𝓕 P S T Q, ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q ≤ ENNReal.ofReal x := by
  have hprice {Q : Measure Ω} (hQ : IsEMM 𝓕 P S T Q) (hX : Integrable X Q) :
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q ≤ ENNReal.ofReal x ↔ ∫ ω, X ω ∂Q ≤ x := by
    rw [← ofReal_integral_eq_lintegral_ofReal hX (hQ.ac.ae_le hX0), ENNReal.ofReal_le_ofReal_iff hx]
  rw [iSup₂_le_iff]
  constructor
  · intro h Q hQ
    have := hQ.isProb
    have hX := hQ.integrable_of_predictablySuperhedges hXm (integrable_zero Ω ℝ Q) hX0
      (integrable_const x) h
    exact (hprice hQ hX).2
      ((predictablySuperhedges_const_iff_forall_integral_le hS hNA hXm).1 h Q hQ hX)
  · exact fun h ↦ (predictablySuperhedges_const_iff_forall_integral_le hS hNA hXm).2
      fun Q hQ hX ↦ (hprice hQ hX).1 (h Q hQ)

/-- A nonnegative claim is superhedged from no negative capital: an equivalent martingale measure
gives it a nonnegative price. -/
private theorem nonneg_of_predictablySuperhedges_const
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hXm : Measurable X) (hX0 : 0 ≤ᵐ[P] X) {x : ℝ}
    (h : PredictablySuperhedges 𝓕 P S T X fun _ ↦ x) : 0 ≤ x := by
  obtain ⟨Q, hQ, hX⟩ := exists_isEMM_integrable_claim hS hNA hXm
  exact (integral_nonneg_of_ae (hQ.ac.ae_le hX0)).trans
    ((predictablySuperhedges_const_iff_forall_integral_le hS hNA hXm).1 h Q hQ hX)

/-- **The superhedging price of a nonnegative claim is attained when it is finite.** If the
supremum of the claim's prices under the equivalent martingale measures is finite, it is itself a
superhedging capital, and the least one. -/
theorem isLeast_superhedgingCapital_iSup_lintegral
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hXm : Measurable X) (hX0 : 0 ≤ᵐ[P] X)
    (hfin : ⨆ Q, ⨆ _ : IsEMM 𝓕 P S T Q, ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q ≠ ∞) :
    IsLeast {x : ℝ | PredictablySuperhedges 𝓕 P S T X fun _ ↦ x}
      (⨆ Q, ⨆ _ : IsEMM 𝓕 P S T Q, ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q).toReal := by
  refine ⟨(predictablySuperhedges_const_iff_iSup_lintegral_le hS hNA hXm hX0
    ENNReal.toReal_nonneg).2 (ENNReal.ofReal_toReal hfin).ge, fun x hx ↦ ?_⟩
  have hx0 := nonneg_of_predictablySuperhedges_const hS hNA hXm hX0 hx
  exact ENNReal.toReal_le_of_le_ofReal hx0
    ((predictablySuperhedges_const_iff_iSup_lintegral_le hS hNA hXm hX0 hx0).1 hx)

/-- **Superhedging duality in `[0, ∞]`.** In an arbitrage-free market with finitely many assets
and dates, the infimum of the superhedging capitals of a nonnegative claim is the supremum of its
prices under the equivalent martingale measures. Both sides are infinite when no constant capital
superhedges the claim. -/
theorem iInf_superhedgingCapital_eq_iSup_lintegral
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hXm : Measurable X) (hX0 : 0 ≤ᵐ[P] X) :
    ⨅ x : ℝ, ⨅ _ : PredictablySuperhedges 𝓕 P S T X (fun _ ↦ x), ENNReal.ofReal x =
      ⨆ Q, ⨆ _ : IsEMM 𝓕 P S T Q, ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q := by
  refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ ?_)
  · by_cases hfin : ⨆ Q, ⨆ _ : IsEMM 𝓕 P S T Q, ∫⁻ ω, ENNReal.ofReal (X ω) ∂Q = ∞
    · exact hfin ▸ le_top
    · exact (iInf₂_le _ (isLeast_superhedgingCapital_iSup_lintegral hS hNA hXm hX0 hfin).1).trans
        (ENNReal.ofReal_toReal hfin).le
  · exact (predictablySuperhedges_const_iff_iSup_lintegral_le hS hNA hXm hX0
      (nonneg_of_predictablySuperhedges_const hS hNA hXm hX0 hx)).1 hx

end Duality

end MathFinLib
