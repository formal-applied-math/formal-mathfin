/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.JumpSuperhedging
public import MathFinLib.Pricing.FTAP.OnePeriodDrift
public import MathFinLib.Probability.Martingales.Semimartingale.JumpWeight
public import MathFinLib.Probability.Martingales.Semimartingale.RightContinuousFiltration

/-!
# The first fundamental theorem of asset pricing for prices with unbounded jumps

The theorem of Delbaen and Schachermayer (1998). The prices `S i` of finitely many assets are
semimartingales, and nothing is assumed on the size of their jumps. There is no free lunch with
vanishing risk for the gains of admissible strategies on `[0, T]` if and only if there is an
equivalent law under which every price is a σ-martingale up to `T`. The filtration is complete. It
need not be right-continuous.

**Why this is more than the theorem for locally bounded prices.** Without free lunches there is a
separating law: every admissible gain has a mean, and it is not positive
(`separatingLaws_nonempty_iff_noFreeLunchVanishingRisk`). For locally bounded prices it is a local
martingale law. For unbounded jumps it need not be a σ-martingale law. If the price moves only once,
at a fixed time, by a normally distributed amount which is independent of what is known before, then
the gains of admissible strategies are `0`, whatever the mean of the move, and every equivalent law
is separating. The law has to be changed at the big jumps, by a density which depends on the jump
and on what is known before it.

**The density theorem.** Next to every separating law `Q`, at a distance `ε` of the densities in
`L¹(Q)`, there is an equivalent σ-martingale law (`exists_mem_sigmaMartingaleLaws_near`). So the
σ-martingale laws are dense in the separating laws.

**The proof** differs from the one of Delbaen and Schachermayer, which works with the compensator of
the jump measure, selects a new law for the jump at each time, and treats the big jumps one after
the other. Here all of them are treated at once.

1. A predictable scale makes the big jumps rare (`exists_bigJumps`). Between them the scaled price
   is a local martingale plus a predictable drift.
2. The pairs of a time and a scenario form a one-period market. Today is the predictable σ-algebra,
   tomorrow the progressive one, the increments are the big jumps, and the drift is the one just
   found. Its positions are the predictable strategies. Since `Q` is separating, it has no
   arbitrage, and the one-period theorem gives weights for the big jumps (`exists_drift_weight`).
3. With the big jumps weighted the scaled price is a local martingale. The weight is a change of law
   near the old one (`exists_martingale_jumpWeight`), and under the new law the scaled price itself
   is a local martingale.

Jumps at predictable and at totally inaccessible times need no separate treatment.

**The filtration.** The three steps use a right-continuous filtration. They are done for `𝓕₊`,
which has the same admissible gains (`admissibleGains_rightCont`) and the same σ-martingale laws
(`sigmaMartingaleLaws_rightCont`) as `𝓕`. Only the density in the density theorem depends on the
filtration: if `𝓕` is not right-continuous, it is known in `𝓕₊ T`
(`exists_mem_sigmaMartingaleLaws_near_rightCont`).

**Convexity.** The σ-martingale laws are a convex set (`convex_sigmaMartingaleLaws`). Two laws may
need two different scalings of a price; the smaller scaling works for both.

**Superhedging.** For a claim which is bounded below the capital `a` is enough for a superhedge if
and only if the mean of the claim is at most `a` under every equivalent σ-martingale law. The
locally bounded case is `exists_le_add_admissibleGain_iff`.

## Main definitions

* `sigmaMartingaleLaws`: the equivalent laws which make all prices σ-martingales.

## Main results

* `exists_mem_sigmaMartingaleLaws_near`: a σ-martingale law near every separating law.
* `admissibleGains_rightCont`, `sigmaMartingaleLaws_rightCont`: the filtration may be replaced by
  the right-continuous one.
* `sigmaMartingaleLaws_subset_separatingLaws`: σ-martingale laws are separating.
* `convex_sigmaMartingaleLaws`: they are a convex set.
* `sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk`: the fundamental theorem.
* `Market.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk`: the theorem for a market.
* `exists_le_add_admissibleGain_iff_sigmaMartingaleLaws`: superhedging with σ-martingale laws.

## References

* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], Theorem 1.1, Proposition 4.7, Theorem 4.8,
  and Theorem 5.12 (stated there for claims which are not negative)
* [Yu. M. Kabanov, *On the FTAP of Kreps–Delbaen–Schachermayer*][Kabanov1997]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer],
  Chapter 14

## Tags

fundamental theorem of asset pricing, no free lunch with vanishing risk, σ-martingale, equivalent
σ-martingale measure, separating measure, unbounded jumps, superhedging, JEL G13, MSC 60G44,
MSC 60H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P Q : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### The scaled price -/

/-- **A scaled price, split at its big jumps.** The predictable scale is `Φ`, the big jumps are at
the times of the counting process `n`, whose compensator `C` is at most `ε`. The integral of `K`
against `∫ Φ dXⁱ` is the sum of the integrals of `K` against the local martingale `M i`, whose jumps
are bounded, against the drift `G i - G' i`, a difference of two increasing processes below `1`, and
against the big jumps. -/
private structure Splitting (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ε : ℝ) where
  Φ : ℝ≥0 × Ω → ℝ
  n : ℝ≥0 → Ω → ℝ
  C : ℝ≥0 → Ω → ℝ
  M : ι → ℝ≥0 → Ω → ℝ
  J : ι → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ
  G : ι → ℝ≥0 → Ω → ℝ
  G' : ι → ℝ≥0 → Ω → ℝ
  hΦ : StronglyMeasurable[𝓕.predictable] Φ
  Φ_pos : ∀ z, 0 < Φ z
  Φ_le : ∀ z, Φ z ≤ 1
  hn : IsCadlagIncreasing 𝓕 n
  jump_n : ∀ᵐ ω ∂P, ∀ t, n t ω - leftProcess n (t, ω) = 1 ∨ n t ω - leftProcess n (t, ω) = 0
  const : ∀ᵐ ω ∂P, ∀ t, T ≤ t → n t ω = n T ω
  countable : ∀ᵐ ω ∂P, ∃ C : Set ℝ≥0, C.Countable ∧ ∀ t, ∀ᵐ s ∂hn.pathMeasure t ω, s ∈ C
  hC : IsCadlagIncreasing 𝓕 C
  isCompensator : IsCompensator 𝓕 P n C
  C_le : ∀ t ω, C t ω ≤ ε
  hM : ∀ i, IsLocalMartingale (M i) 𝓕 P
  hJ : ∀ i, IsIntegralOperator 𝓕 P (M i) (J i)
  jump_M : ∀ i, ∀ᵐ ω ∂P, ∀ t, |M i t ω - leftProcess (M i) (t, ω)| ≤ 2
  hG : ∀ i, IsCadlagIncreasing 𝓕 (G i)
  hG' : ∀ i, IsCadlagIncreasing 𝓕 (G' i)
  G_le : ∀ i t ω, G i t ω ≤ 1
  G'_le : ∀ i t ω, G' i t ω ≤ 1
  integrable : ∀ i, ∀ᵐ ω ∂P, ∀ t, Integrable
    (fun s ↦ Φ (s, ω) * (X i s ω - leftProcess (X i) (s, ω))) (hn.pathMeasure t ω)
  integral_eq : ∀ i (K : ℝ≥0 × Ω → ℝ), StronglyMeasurable[𝓕.predictable] K →
    (∃ c, ∀ z, |K z| ≤ c) → ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P (X i) (K * Φ) t ω
      = J i K t ω + ((hG i).pathIntegral K t ω - (hG' i).pathIntegral K t ω
        + ∫ s, K (s, ω) * (Φ (s, ω) * (X i s ω - leftProcess (X i) (s, ω))) ∂hn.pathMeasure t ω)

omit [Fintype ι] in
private theorem nonempty_splitting [Finite ι] [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, IsIntegrator 𝓕 P (X i))
    (hXT : ∀ i t ω, X i t ω = X i (min t T) ω) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Splitting 𝓕 P X T ε) := by
  obtain ⟨φ, n, C, hn, hφ, hφ1, hC, hnC, hCε, hj, hnT, hnc⟩ := exists_bigJumps hX hXT hε
  choose M B hB hBp hM hMa hMc hMj hi hK using fun i ↦ exists_decomposition_bigJumps (hX i) hn hφ
    hφ1 (hj.mono fun ω h t ↦ (h t).imp_right fun h' ↦ ⟨h'.1, h'.2 i⟩)
  obtain ⟨g, hg, hg1, hgi⟩ := exists_common_predictable_weight
    (fun i ↦ (hB i).variation.add (hB i).variationSub) fun i ↦
      ((hB i).isStronglyPredictable_variationProcess (hBp i)).add
        (((hB i).isStronglyPredictable_variationProcess (hBp i)).sub (hBp i))
  have hgc (z : ℝ≥0 × Ω) : |g z| ≤ 1 := by
    rw [abs_of_pos (hg1 z).1]
    exact (hg1 z).2
  have hg0 (z : ℝ≥0 × Ω) : 0 ≤ g z := (hg1 z).1.le
  have hgb (ω : Ω) : IsPathBounded g ω := fun _ ↦ ⟨1, fun _ _ ↦ hgc _⟩
  have hgl : IsLocallyBounded 𝓕 P g := isLocallyBounded_of_bounded hgc
  have hMi i := (isIntegrator_of_isLocalMartingale (hM i) (hMa i)
    (hMc i)).isIntegralOperator_stochInt
  have hle {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) (i : ι)
      (h : ∀ t ω, hA.pathMeasure t ω ≤ ((hB i).variation.add (hB i).variationSub).pathMeasure t ω)
      (t : ℝ≥0) (ω : Ω) : hA.pathIntegral g t ω ≤ 1 := by
    have h1 := (lintegral_mono' (h t ω) le_rfl).trans (hgi i t ω)
    rw [← ofReal_integral_eq_lintegral_ofReal (hA.integrable_pathMeasure hg (hgb ω) t)
      (.of_forall fun s ↦ hg0 (s, ω))] at h1
    exact ENNReal.ofReal_le_one.1 h1
  exact ⟨{
    Φ := g * φ
    n := n
    C := C
    M i := stochInt 𝓕 P (M i) g
    J i K := stochInt 𝓕 P (M i) (K * g)
    G i := (hB i).variation.pathIntegral g
    G' i := (hB i).variationSub.pathIntegral g
    hΦ := hg.mul hφ
    Φ_pos z := mul_pos (hg1 z).1 (hφ1 z).1
    Φ_le z := (mul_le_of_le_one_right (hg0 z) (hφ1 z).2).trans (hg1 z).2
    hn := hn
    jump_n := hj.mono fun ω h t ↦ (h t).imp_right And.left
    const := hnT
    countable := hnc
    hC := hC
    isCompensator := hnC
    C_le := hCε
    hM i := (hMi i).isLocalMartingale (hM i) hg hgl
    hJ i := (hMi i).assoc hg hgl
    jump_M i := by
      filter_upwards [(hMi i).jump_ae_eq hg hgl, hMj i] with ω h1 h2 t
      refine (congrArg abs (h1 t)).trans_le ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hgc _)).trans (h2 t)
    hG i := (hB i).variation.isCadlagIncreasing_pathIntegral hg hg0 hgb
    hG' i := (hB i).variationSub.isCadlagIncreasing_pathIntegral hg hg0 hgb
    G_le i := hle _ i fun t ω ↦ by
      rw [(hB i).variation.pathMeasure_add (hB i).variationSub]
      exact Measure.le_add_right le_rfl
    G'_le i := hle _ i fun t ω ↦ by
      rw [(hB i).variation.pathMeasure_add (hB i).variationSub]
      exact Measure.le_add_left le_rfl
    integrable i := (hi i).mono fun ω h t ↦ by
      simp only [Pi.mul_apply, mul_assoc]
      exact (h t).bdd_mul (c := 1) ((hg.mono 𝓕.predictable_le_prod).comp_measurable
        measurable_prodMk_right).aestronglyMeasurable (.of_forall fun s ↦ hgc (s, ω))
    integral_eq i K hKm := fun ⟨c, hc⟩ ↦ by
      filter_upwards [hK i (K * g) (hKm.mul hg) ⟨c, fun z ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hgc z)).trans (hc z)⟩] with ω h t
      rw [← mul_assoc, h t, IsCadlagFiniteVariation.integral,
        (hB i).variation.pathIntegral_pathIntegral _ hg hg0 (hgb ω),
        (hB i).variationSub.pathIntegral_pathIntegral _ hg hg0 (hgb ω)]
      simp only [Pi.mul_apply, mul_assoc] }⟩

/-! ### The drift of the positions with bounded losses -/

section Splitting

variable {X : ι → ℝ≥0 → Ω → ℝ} {ε : ℝ}

/-- The jumps of the scaled price. -/
private noncomputable def Splitting.x (D : Splitting 𝓕 P X T ε) (i : ι) (z : ℝ≥0 × Ω) : ℝ :=
  D.Φ z * (X i z.1 z.2 - leftProcess (X i) z)

/-- The drift `∫ K d(G i - G' i)`. -/
private noncomputable def Splitting.drift (D : Splitting 𝓕 P X T ε) (i : ι) (K : ℝ≥0 × Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (D.hG i).pathIntegral K t ω - (D.hG' i).pathIntegral K t ω

variable {K : ℝ≥0 × Ω → ℝ}

omit [Fintype ι] in
private lemma Splitting.measurable_x (D : Splitting 𝓕 P X T ε)
    (hX : ∀ i, IsIntegrator 𝓕 P (X i)) (i : ι) : Measurable[progressiveSigmaAlgebra 𝓕] (D.x i) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
  exact (D.hΦ.measurable.mono (predictable_le_progressiveSigmaAlgebra 𝓕) le_rfl).mul
    (measurable_progressiveSigmaAlgebra_jump (hX i).adapted (hX i).cadlag)

omit [Fintype ι] in
private lemma Splitting.abs_drift_le (D : Splitting 𝓕 P X T ε) (i : ι)
    (hK1 : ∀ z, |K z| ≤ 1) (t : ℝ≥0) (ω : Ω) : |D.drift i K t ω| ≤ 2 := by
  have h {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) (h1 : A t ω ≤ 1) :
      |hA.pathIntegral K t ω| ≤ 1 :=
    (hA.abs_pathIntegral_le (fun s ↦ hK1 (s, ω)) t).trans ((one_mul _).trans_le h1)
  exact (abs_sub _ _).trans ((add_le_add (h (D.hG i) (D.G_le i t ω))
    (h (D.hG' i) (D.G'_le i t ω))).trans_eq one_add_one_eq_two)

omit [Fintype ι] in
private lemma Splitting.stronglyAdapted_drift (D : Splitting 𝓕 P X T ε) (i : ι)
    (hK : StronglyMeasurable[𝓕.predictable] K) : StronglyAdapted 𝓕 (D.drift i K) := fun t ↦
  ((D.hG i).stronglyAdapted_pathIntegral hK t).sub ((D.hG' i).stronglyAdapted_pathIntegral hK t)

omit [Fintype ι] in
private lemma Splitting.isCadlag_drift (D : Splitting 𝓕 P X T ε) (i : ι)
    (hK : StronglyMeasurable[𝓕.predictable] K) (hK1 : ∀ z, |K z| ≤ 1) (ω : Ω) :
    IsCadlag (D.drift i K · ω) :=
  ((D.hG i).isCadlag_pathIntegral hK fun _ ↦ ⟨1, fun _ _ ↦ hK1 _⟩).sub
    ((D.hG' i).isCadlag_pathIntegral hK fun _ ↦ ⟨1, fun _ _ ↦ hK1 _⟩)

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

omit [Fintype ι] in
private lemma Splitting.integrable_n (D : Splitting 𝓕 P X T ε) (t : ℝ≥0) :
    Integrable (D.n t) P := by
  refine ⟨(D.hn.measurable t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (D.hn.nonneg t)), D.isCompensator.lintegral_eq D.hn]
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (D.C_le t ω)).trans_lt ?_
  rw [lintegral_const]
  finiteness

/-- **Positions with bounded losses have no positive drift**, if every admissible gain has a mean,
and the mean is not positive: let the positions `θ i` be predictable with values in `[-1, 1]` and
let `∑ i, θ i * x i ≥ -1` at the big jumps. Then the mean of the drift and of the big jumps is at
most `0`. -/
private theorem Splitting.drift_le_of_separating (D : Splitting 𝓕 P X T ε)
    (hX : ∀ i, IsIntegrator 𝓕 P (X i))
    (hP : ∀ g ∈ admissibleGains 𝓕 P X T, Integrable g P ∧ ∫ ω, g ω ∂P ≤ 0)
    {θ : ι → ℝ≥0 × Ω → ℝ} (hθ : ∀ i, StronglyMeasurable[𝓕.predictable] (θ i))
    (hθ1 : ∀ i z, |θ i z| ≤ 1)
    (h : ∀ᵐ z ∂D.hn.doleansProd T P, -1 ≤ ∑ i, θ i z * D.x i z) :
    Integrable (fun z ↦ ∑ i, θ i z * D.x i z) (D.hn.doleansProd T P) ∧
      ∫ z, ∑ i, θ i z * D.x i z ∂D.hn.doleansProd T P + ∫ ω, ∑ i, D.drift i (θ i) T ω ∂P ≤ 0 := by
  have hθb (i : ι) : IsLocallyBounded 𝓕 P (θ i) := isLocallyBounded_of_bounded (hθ1 i)
  have hΦb : IsLocallyBounded 𝓕 P D.Φ := isLocallyBounded_of_bounded (c := 1) fun z ↦ by
    rw [abs_of_pos (D.Φ_pos z)]
    exact D.Φ_le z
  -- the gain and its parts
  have hN := isVectorIntegral_sumInt hX (fun i ↦ (hθ i).mul D.hΦ) fun i ↦ (hθb i).mul hΦb
  set N := sumInt 𝓕 P X fun i ↦ θ i * D.Φ
  set L : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, D.J i (θ i) t ω
  have hLa : StronglyAdapted 𝓕 L := fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (D.hJ i).adapted _ (hθ i) (hθb i) t
  have hLc (ω : Ω) : IsCadlag (L · ω) := isCadlag_finsetSum _ fun i _ ↦
    (D.hJ i).cadlag _ (hθ i) (hθb i) ω
  have hL : IsLocalMartingale L 𝓕 P := isLocalMartingale_sum _ fun i _ ↦
    (D.hJ i).isLocalMartingale (D.hM i) (hθ i) (hθb i)
  have hJ0 : ∀ᵐ ω ∂P, ∀ i, D.J i (θ i) 0 ω = 0 := ae_all_iff.2 fun i ↦
    (D.hJ i).zero_ae_eq (hθ i) (hθb i)
  set F : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, D.drift i (θ i) t ω
  set cF : ℝ := ∑ _i : ι, 2
  have hF1 (t : ℝ≥0) (ω : Ω) : |F t ω| ≤ cF := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ D.abs_drift_le i (hθ1 i) t ω)
  set H : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s, ∑ i, θ i (s, ω) * D.x i (s, ω) ∂D.hn.pathMeasure t ω
  have hxi : ∀ᵐ ω ∂P, ∀ i t, Integrable (fun s ↦ θ i (s, ω) * D.x i (s, ω))
      (D.hn.pathMeasure t ω) := by
    filter_upwards [ae_all_iff.2 D.integrable] with ω h i t
    exact (h i t).bdd_mul (c := 1) (((hθ i).mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable (.of_forall fun s ↦ hθ1 i (s, ω))
  have hNe : ∀ᵐ ω ∂P, ∀ t, N t ω = L t ω + F t ω + H t ω := by
    filter_upwards [ae_all_iff.2 fun i ↦ D.integral_eq i (θ i) (hθ i) ⟨1, hθ1 i⟩, hxi]
      with ω h1 h2 t
    simp only [N, L, F, H, sumInt, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ h2 i t, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (h1 i t).trans (add_assoc _ _ _).symm
  have hHn : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ H t ω + D.n t ω := by
    filter_upwards [D.hn.ae_ae_of_ae_doleansProd h, hxi] with ω h1 h2 t ht
    have h3 := integral_mono_ae (μ := D.hn.pathMeasure t ω) (integrable_const (-1 : ℝ))
      (integrable_finsetSum _ fun i _ ↦ h2 i t)
      ((Measure.absolutelyContinuous_of_le (D.hn.pathMeasure_mono ht ω)).ae_le h1)
    rw [integral_const, measureReal_def, D.hn.pathMeasure_univ,
      ENNReal.toReal_ofReal (D.hn.nonneg t ω), smul_eq_mul, mul_neg_one] at h3
    simp only [H]
    linarith
  -- a common localizing sequence
  have hJb (i : ι) : IsLocallyBounded 𝓕 P (uncurry (D.J i (θ i))) := by
    refine isLocallyBounded_of_ae_jump_le (c := 2) ((D.hJ i).adapted _ (hθ i) (hθb i))
      ((D.hJ i).cadlag _ (hθ i) (hθb i)) ?_
    filter_upwards [(D.hJ i).jump_ae_eq (hθ i) (hθb i), D.jump_M i] with ω h1 h2 t
    refine (congrArg abs (h1 t)).trans_le ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hθ1 i _)).trans (h2 t)
  have hnb : IsLocallyBounded 𝓕 P (uncurry D.n) := by
    refine isLocallyBounded_of_ae_jump_le (c := 1) D.hn.adapted D.hn.cadlag
      (D.jump_n.mono fun ω h t ↦ ?_)
    rcases h t with h | h <;> rw [h] <;> simp
  have hΞ : IsLocallyBounded 𝓕 P fun z ↦ |L z.1 z.2| + D.n z.1 z.2 := by
    have h1 : IsLocallyBounded 𝓕 P fun z ↦ L z.1 z.2 := by
      have h2 := Finset.sum_induction (s := Finset.univ) (fun i ↦ uncurry (D.J i (θ i)))
        (IsLocallyBounded 𝓕 P) (fun _ _ ↦ .add) (isLocallyBounded_of_bounded (c := 0) (by simp))
        fun i _ ↦ hJb i
      convert h2 using 1
      ext z
      simp [L, uncurry]
    exact IsLocallyBounded.add (h1.of_abs_le (H := fun z ↦ |L z.1 z.2|) fun z ↦ by rw [abs_abs]) hnb
  obtain ⟨σ, c, hσ, hc⟩ := hΞ
  set u : ℕ → ℝ≥0 → Ω → ℝ≥0 := fun k t ω ↦ (min (t : WithTop ℝ≥0) (σ k ω)).untopA
  have hut (k : ℕ) (t : ℝ≥0) (ω : Ω) : u k t ω ≤ t ∧ ((u k t ω : ℝ≥0) : WithTop ℝ≥0) ≤ σ k ω := by
    have h1 := coe_untopA_min t (σ k ω)
    exact ⟨WithTop.coe_le_coe.1 (h1.trans_le (min_le_left _ _)), h1.trans_le (min_le_right _ _)⟩
  have hLu : ∀ᵐ ω ∂P, ∀ k t, |L (u k t ω) ω| + D.n (u k t ω) ω ≤ |c k| := by
    filter_upwards [hJ0] with ω h0 k t
    rcases eq_zero_or_pos (u k t ω) with h1 | h1
    · rw [h1, D.hn.zero, show L 0 ω = 0 from Finset.sum_eq_zero fun i _ ↦ h0 i, abs_zero, add_zero]
      exact abs_nonneg _
    · exact ((le_abs_self _).trans (hc k ω _ h1 (hut k t ω).2)).trans (le_abs_self _)
  -- the stopped parts
  have hL1 (k : ℕ) : Integrable (stoppedProcess L (σ k) T) P ∧
      ∫ ω, stoppedProcess L (σ k) T ω ∂P = 0 := by
    have h1 : Martingale (stoppedProcess L (σ k)) 𝓕 P := by
      obtain ⟨τ, hτ, h2⟩ := isLocalMartingale_stoppedProcess hL (hLa 0) (hσ.isStoppingTime k)
      refine Locally.martingale_of_dominated ⟨τ, hτ, fun n ↦ (h2 n).1⟩
        (stronglyAdapted_stoppedProcess hLa (fun ω ↦ (hLc ω).isRightContinuous)
          (hσ.isStoppingTime k)) fun t ↦ ⟨fun _ ↦ |c k|, integrable_const _, ?_⟩
      filter_upwards [hLu] with ω h1 s _
      exact (le_add_of_nonneg_right (D.hn.nonneg _ ω)).trans (h1 k s)
    have h2 := h1.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h2
    refine ⟨h1.integrable T, h2.symm.trans (integral_eq_zero_of_ae ?_)⟩
    filter_upwards [hJ0] with ω h0
    have h3 : u k 0 ω = 0 := nonpos_iff_eq_zero.1 (hut k 0 ω).1
    change L (u k 0 ω) ω = 0
    rw [h3]
    exact Finset.sum_eq_zero fun i _ ↦ h0 i
  have hN1 (k : ℕ) := hP _ (IsAdmissibleIntegral.mem_admissibleGains (a := |c k| + cF)
    ⟨⟨_, hN.stoppedProcess (hσ.isStoppingTime k)⟩, by
      filter_upwards [hNe, hHn, hLu] with ω h1 h2 h3 t ht
      change _ ≤ N (u k t ω) ω
      rw [h1]
      linarith [h2 _ ((hut k t ω).1.trans ht), h3 k t, neg_abs_le (L (u k t ω) ω),
        neg_abs_le (F (u k t ω) ω), hF1 (u k t ω) ω]⟩)
  set E : ℝ≥0 → Ω → ℝ := fun t ω ↦ D.n t ω - F t ω
  have hEa : StronglyAdapted 𝓕 E := fun t ↦ (D.hn.adapted t).sub
    (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ D.stronglyAdapted_drift i (hθ i) t)
  have hEc (ω : Ω) : IsCadlag (E · ω) :=
    (D.hn.cadlag ω).sub (isCadlag_finsetSum _ fun i _ ↦ D.isCadlag_drift i (hθ i) (hθ1 i) ω)
  have hEm (k : ℕ) : AEStronglyMeasurable (stoppedProcess E (σ k) T) P :=
    ((stronglyAdapted_stoppedProcess hEa (fun ω ↦ (hEc ω).isRightContinuous)
      (hσ.isStoppingTime k) T).mono (𝓕.le T)).aestronglyMeasurable
  have hEb (k : ℕ) (ω : Ω) : ‖stoppedProcess E (σ k) T ω‖ ≤ D.n T ω + cF := by
    change |D.n (u k T ω) ω - F (u k T ω) ω| ≤ _
    refine (abs_sub _ _).trans (add_le_add ?_ (hF1 _ ω))
    rw [abs_of_nonneg (D.hn.nonneg _ ω)]
    exact D.hn.mono ω (hut k T ω).1
  have hBi : Integrable (fun ω ↦ D.n T ω + cF) P := (D.integrable_n T).add (integrable_const _)
  have huT : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, u k T ω = T := by
    filter_upwards [hσ.tendsto_top] with ω h1
    filter_upwards [h1.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))] with k hk
    simp only [u, min_eq_left hk.le, WithTop.untopA_coe]
  -- the limit
  obtain ⟨hf, hf'⟩ := integrable_and_integral_le_of_tendsto (μ := P)
    (u := fun k ω ↦ stoppedProcess N (σ k) T ω - stoppedProcess L (σ k) T ω
      + stoppedProcess E (σ k) T ω) (f := fun ω ↦ H T ω + D.n T ω)
    (b := fun k ↦ ∫ ω, stoppedProcess E (σ k) T ω ∂P) (c := ∫ ω, E T ω ∂P)
    (fun k ↦ ((hN1 k).1.sub (hL1 k).1).add (hBi.mono' (hEm k) (.of_forall (hEb k))))
    (integrable_zero _ _ _)
    (fun k ↦ by
      filter_upwards [hNe, hHn] with ω h1 h2
      change 0 ≤ N (u k T ω) ω - L (u k T ω) ω + (D.n (u k T ω) ω - F (u k T ω) ω)
      rw [h1]
      linarith [h2 _ (hut k T ω).1])
    (.of_forall fun k ↦ by
      have h1 := integral_add ((hN1 k).1.sub (hL1 k).1)
        (hBi.mono' (hEm k) (.of_forall (hEb k)))
      have h2 := integral_sub (hN1 k).1 (hL1 k).1
      simp only [Pi.sub_apply] at h1
      rw [h1, h2, (hL1 k).2]
      linarith [(hN1 k).2])
    (tendsto_integral_of_dominated_convergence _ hEm hBi (fun k ↦ .of_forall (hEb k)) (by
      filter_upwards [huT] with ω h2
      exact tendsto_const_nhds.congr' (h2.mono fun k hk ↦
        show E T ω = E (u k T ω) ω by rw [hk])))
    (by
      filter_upwards [hNe, huT] with ω h1 h2
      refine tendsto_const_nhds.congr' (h2.mono fun k hk ↦ ?_)
      change _ = N (u k T ω) ω - L (u k T ω) ω + (D.n (u k T ω) ω - F (u k T ω) ω)
      rw [hk, h1]
      ring)
  have hFi : Integrable (F T) P := .of_bound ((Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (D.stronglyAdapted_drift i (hθ i) T).mono (𝓕.le T))).aestronglyMeasurable cF
      (.of_forall (hF1 T))
  have hHi : Integrable (H T) P := (hf.sub (D.integrable_n T)).congr
    (.of_forall fun ω ↦ add_sub_cancel_right (H T ω) (D.n T ω))
  rw [integral_add hHi (D.integrable_n T), integral_sub (D.integrable_n T) hFi] at hf'
  -- back to the Doléans measure
  have hfin := D.hn.isFiniteMeasure_doleansProd (D.integrable_n T)
  have hxm : Measurable fun z ↦ ∑ i, θ i z * D.x i z := Finset.measurable_fun_sum _ fun i _ ↦
    ((hθ i).mono 𝓕.predictable_le_prod).measurable.mul
      ((D.measurable_x hX i).mono (progressiveSigmaAlgebra_le 𝓕) le_rfl)
  have hx1 : Integrable (fun z ↦ ∑ i, θ i z * D.x i z + 1) (D.hn.doleansProd T P) := by
    refine ⟨(hxm.add_const 1).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (h.mono fun z hz ↦ by
      simp only [Pi.zero_apply]
      linarith), D.hn.lintegral_doleansProd (hxm.add_const 1).ennreal_ofReal]
    refine (lintegral_congr_ae ?_).trans_lt hf.lintegral_lt_top
    filter_upwards [D.hn.ae_ae_of_ae_doleansProd h, hxi] with ω h1 h2
    have h3 := integrable_finsetSum Finset.univ fun i _ ↦ h2 i T
    have h4 := integral_add h3 (integrable_const (1 : ℝ))
    rw [integral_const, measureReal_def, D.hn.pathMeasure_univ,
      ENNReal.toReal_ofReal (D.hn.nonneg T ω), smul_eq_mul, mul_one] at h4
    exact (ofReal_integral_eq_lintegral_ofReal (h3.add (integrable_const 1)) (h1.mono fun s hs ↦ by
      simp only [Pi.zero_apply, Pi.add_apply]
      linarith)).symm.trans (congrArg _ h4)
  have hx2 : Integrable (fun z ↦ ∑ i, θ i z * D.x i z) (D.hn.doleansProd T P) :=
    (hx1.sub (integrable_const 1)).congr (.of_forall fun z ↦ add_sub_cancel_right _ (1 : ℝ))
  refine ⟨hx2, ?_⟩
  rw [D.hn.integral_doleansProd hx2]
  linarith

/-! ### Fair weights for the big jumps -/

omit [Fintype ι] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- The mean of the drift is an integral against the Doléans measures of its two parts. -/
private lemma Splitting.integral_drift (D : Splitting 𝓕 P X T ε) (i : ι)
    (hK : StronglyMeasurable[𝓕.predictable] K) {a : ℝ} (ha : ∀ z, |K z| ≤ a) :
    ∫ ω, D.drift i K T ω ∂P = @integral _ _ _ _ 𝓕.predictable ((D.hG i).doleans T P) K
      - @integral _ _ _ _ 𝓕.predictable ((D.hG' i).doleans T P) K := by
  have h {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) (h1 : ∀ t ω, A t ω ≤ 1) :
      Integrable (hA.pathIntegral K T) P ∧ ∫ ω, hA.pathIntegral K T ω ∂P
        = @integral _ _ _ _ 𝓕.predictable (hA.doleans T P) K := by
    have hAi : Integrable (A T) P := hA.integrable_of_le (.of_forall (h1 T))
    have hfin := hA.isFiniteMeasure_doleans T hAi
    have h2 : Integrable K (hA.doleans T P) :=
      @Integrable.of_bound _ _ 𝓕.predictable _ _ hfin _ hK.aestronglyMeasurable a (.of_forall ha)
    exact ⟨(hAi.const_mul a).mono' ((hA.stronglyAdapted_pathIntegral hK T).mono
      (𝓕.le T)).aestronglyMeasurable (.of_forall fun ω ↦
        hA.abs_pathIntegral_le (fun s ↦ ha (s, ω)) T), (hA.integral_doleans T hK h2).symm⟩
  rw [← (h (D.hG i) (D.G_le i)).2, ← (h (D.hG' i) (D.G'_le i)).2]
  exact integral_sub (h (D.hG i) (D.G_le i)).1 (h (D.hG' i) (D.G'_le i)).1

/-- **Fair weights for the big jumps.** Let every admissible gain have a mean which is not positive.
Then there are a weight `Y > 0` for the big jumps and a predictable scale `z` such that no position
has a drift after scaling and weighting, and `Y` at most doubles the mean number of big jumps on a
predictable set. -/
private theorem Splitting.exists_weight (D : Splitting 𝓕 P X T ε)
    (hX : ∀ i, IsIntegrator 𝓕 P (X i))
    (hP : ∀ g ∈ admissibleGains 𝓕 P X T, Integrable g P ∧ ∫ ω, g ω ∂P ≤ 0) :
    ∃ Y z : ℝ≥0 × Ω → ℝ, Measurable[progressiveSigmaAlgebra 𝓕] Y ∧
      StronglyMeasurable[𝓕.predictable] z ∧ (∀ e, 0 < Y e) ∧ (∀ e, 0 < z e ∧ z e ≤ 1) ∧
      (∀ i e, |z e * Y e * D.x i e| ≤ 1) ∧
      (∀ i (K : ℝ≥0 × Ω → ℝ), StronglyMeasurable[𝓕.predictable] K → (∃ a, ∀ e, |K e| ≤ a) →
        ∫ e, K e * (z e * Y e * D.x i e) ∂D.hn.doleansProd T P
          + ∫ ω, D.drift i (K * z) T ω ∂P = 0) ∧
      ∀ K : ℝ≥0 × Ω → ℝ≥0∞, Measurable[𝓕.predictable] K →
        ∫⁻ e, K e * ENNReal.ofReal (Y e) ∂D.hn.doleansProd T P
          ≤ 2 * ∫⁻ e, K e ∂D.hn.doleansProd T P := by
  have hle := progressiveSigmaAlgebra_le 𝓕
  have hfin := D.hn.isFiniteMeasure_doleansProd (D.integrable_n T)
  have hfin' {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) (h1 : ∀ t ω, A t ω ≤ 1) :=
    hA.isFiniteMeasure_doleans (P := P) T (hA.integrable_of_le (.of_forall (h1 T)))
  obtain ⟨ν, b, f, hν, hb, hb1, hf, hf1, hfν, hbK⟩ := @exists_common_density ι _ _ 𝓕.predictable
    (fun i ↦ (D.hG i).doleans T P) (fun i ↦ (D.hG' i).doleans T P) (D.hn.doleans T P)
    (fun i ↦ hfin' (D.hG i) (D.G_le i)) (fun i ↦ hfin' (D.hG' i) (D.G'_le i))
    (D.hn.isFiniteMeasure_doleans T (D.integrable_n T))
  set μ := (D.hn.doleansProd T P).trim hle
  have hμ : @IsFiniteMeasure _ (progressiveSigmaAlgebra 𝓕) μ := isFiniteMeasure_trim hle
  have hid : Measurable[progressiveSigmaAlgebra 𝓕, 𝓕.predictable] (id : ℝ≥0 × Ω → ℝ≥0 × Ω) :=
    measurable_id'' (predictable_le_progressiveSigmaAlgebra 𝓕)
  have hmap : @Measure.map _ _ (progressiveSigmaAlgebra 𝓕) 𝓕.predictable id μ
      = D.hn.doleans T P := by
    refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
    rw [@Measure.map_apply _ _ (progressiveSigmaAlgebra 𝓕) 𝓕.predictable _ _ hid _ hS, preimage_id,
      trim_measurableSet_eq _ (predictable_le_progressiveSigmaAlgebra 𝓕 S hS),
      ← D.hn.trim_doleansProd, trim_measurableSet_eq _ hS]
  have hpr {g : ℝ≥0 × Ω → ℝ} (hg : Measurable[𝓕.predictable] g) :
      Measurable[progressiveSigmaAlgebra 𝓕] g :=
    hg.mono (predictable_le_progressiveSigmaAlgebra 𝓕) le_rfl
  have hsm {g : ℝ≥0 × Ω → ℝ} (hg : Measurable[𝓕.predictable] g) :
      StronglyMeasurable[𝓕.predictable] g := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact hg.stronglyMeasurable
  have hsm' {g : ℝ≥0 × Ω → ℝ} (hg : Measurable[progressiveSigmaAlgebra 𝓕] g) :
      StronglyMeasurable[progressiveSigmaAlgebra 𝓕] g := by
    let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
    exact hg.stronglyMeasurable
  have hmul {g h : ℝ≥0 × Ω → ℝ} (hg : Measurable[progressiveSigmaAlgebra 𝓕] g)
      (hh : Measurable[progressiveSigmaAlgebra 𝓕] h) :
      Measurable[progressiveSigmaAlgebra 𝓕] fun e ↦ g e * h e := by
    let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
    exact hg.mul hh
  have hKi {κ : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hκ : IsFiniteMeasure κ) {g : ℝ≥0 × Ω → ℝ}
      (hg : Measurable[𝓕.predictable] g) {a : ℝ} (ha : ∀ e, |g e| ≤ a) : Integrable g κ :=
    @Integrable.of_bound _ _ 𝓕.predictable _ _ hκ _ (hsm hg).aestronglyMeasurable a (.of_forall ha)
  obtain ⟨Y, z, hY, hz, hY0, hz1, hzx, hK, hK'⟩ := @exists_drift_weight ι _ _ _ 𝓕.predictable
    (progressiveSigmaAlgebra 𝓕) id μ hμ ν hν f D.x b hid hf (fun e ↦ (hf1 e).1) (hmap.trans hfν)
    (D.measurable_x hX) hb 1 hb1 (fun θ hθ hθ1 h ↦ by
      have h1 : Measurable[progressiveSigmaAlgebra 𝓕] fun e ↦ ∑ i, θ i e * D.x i e := by
        have h2 i := hmul (hpr (hθ i)) (D.measurable_x hX i)
        let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
        exact Finset.measurable_fun_sum _ fun i _ ↦ h2 i
      obtain ⟨h2, h3⟩ := D.drift_le_of_separating hX hP (fun i ↦ hsm (hθ i)) hθ1
        (ae_of_ae_trim hle h)
      refine ⟨h2.trim hle (hsm' h1), (le_of_eq ?_).trans h3⟩
      have h4 (i : ι) : Integrable (fun e ↦ θ i e * b i e) ν := by
        let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
        refine .of_bound ((hθ i).mul (hb i)).aestronglyMeasurable 1 (.of_forall fun e ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hθ1 i e)).trans (hb1 i e)
      have h5 (i : ι) : Integrable (D.drift i (θ i) T) P :=
        .of_bound ((D.stronglyAdapted_drift i (hsm (hθ i)) T).mono (𝓕.le T)).aestronglyMeasurable 2
          (.of_forall (D.abs_drift_le i (hθ1 i) T))
      rw [integral_finsetSum (μ := ν) _ fun i _ ↦ h4 i,
        integral_finsetSum _ fun i _ ↦ h5 i]
      exact congrArg₂ (· + ·) (integral_trim hle (hsm' h1)).symm (Finset.sum_congr rfl fun i _ ↦
        (hbK i _ (hKi (hfin' (D.hG i) (D.G_le i)) (hθ i) (hθ1 i))
          (hKi (hfin' (D.hG' i) (D.G'_le i)) (hθ i) (hθ1 i))).trans
            (D.integral_drift i (hsm (hθ i)) (hθ1 i)).symm))
  refine ⟨Y, z, hY, hsm hz, hY0, hz1, hzx, fun i K hKm ⟨a, ha⟩ ↦ ?_, fun K hKm ↦ ?_⟩
  · have hKz : Measurable[𝓕.predictable] (K * z) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
      exact hKm.measurable.mul hz
    have ha' (e : ℝ≥0 × Ω) : |(K * z) e| ≤ a := by
      rw [Pi.mul_apply, abs_mul, abs_of_pos (hz1 e).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hz1 e).2).trans (ha e)
    rw [integral_trim hle (hsm' (hmul (hpr hKm.measurable) (hmul (hmul (hpr hz) hY)
      (D.measurable_x hX i)))), D.integral_drift i (hsm hKz) ha',
      ← hbK i _ (hKi (hfin' (D.hG i) (D.G_le i)) hKz ha')
        (hKi (hfin' (D.hG' i) (D.G'_le i)) hKz ha')]
    refine Eq.trans ?_ (hK i K hKm.measurable ⟨a, ha⟩)
    simp only [id, Pi.mul_apply, mul_assoc]
    rfl
  · have h1 := hK' K hKm
    have h2 := ENNReal.measurable_ofReal.comp hY
    have h3 := hKm.mono (predictable_le_progressiveSigmaAlgebra 𝓕) le_rfl
    simp only [id] at h1
    rw [lintegral_trim hle h3, lintegral_trim hle (by
      let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
      exact h3.mul h2)] at h1
    exact h1

omit [Fintype ι] in
/-- **The scaled price with weighted big jumps is a local martingale.** -/
private theorem Splitting.exists_isLocalMartingale (D : Splitting 𝓕 P X T ε)
    (hX : ∀ i, IsIntegrator 𝓕 P (X i)) (hXT : ∀ i t ω, X i t ω = X i (min t T) ω)
    {Y z : ℝ≥0 × Ω → ℝ} (hY : Measurable[progressiveSigmaAlgebra 𝓕] Y)
    (hz : StronglyMeasurable[𝓕.predictable] z) (hz1 : ∀ e, 0 < z e ∧ z e ≤ 1) (i : ι)
    (hzx : ∀ e, |z e * Y e * D.x i e| ≤ 1)
    (hK : ∀ K : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] K → (∃ a, ∀ e, |K e| ≤ a) →
      ∫ e, K e * (z e * Y e * D.x i e) ∂D.hn.doleansProd T P
        + ∫ ω, D.drift i (K * z) T ω ∂P = 0) :
    ∃ X', IsLocalMartingale X' 𝓕 P ∧ StronglyAdapted 𝓕 X' ∧ (∀ ω, IsCadlag (X' · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦ (Y (s, ω) - 1) *
        (D.n s ω - leftProcess D.n (s, ω)) * (stochInt 𝓕 P (X i) (z * D.Φ) s ω
          - leftProcess (stochInt 𝓕 P (X i) (z * D.Φ)) (s, ω)))
        (X' t ω - stochInt 𝓕 P (X i) (z * D.Φ) t ω) := by
  have hz' (e : ℝ≥0 × Ω) : |z e| ≤ 1 := by
    rw [abs_of_pos (hz1 e).1]
    exact (hz1 e).2
  have hzb : IsLocallyBounded 𝓕 P z := isLocallyBounded_of_bounded hz'
  have hT := isStoppingTime_const 𝓕 T
  set ψ : ℝ≥0 × Ω → ℝ := fun e ↦ z e * Y e * D.x i e
  have hψ : Measurable[progressiveSigmaAlgebra 𝓕] ψ := by
    have h1 := D.measurable_x hX i
    let : MeasurableSpace (ℝ≥0 × Ω) := progressiveSigmaAlgebra 𝓕
    exact ((hz.measurable.mono (predictable_le_progressiveSigmaAlgebra 𝓕) le_rfl).mul hY).mul h1
  have hψ' : Measurable ψ := hψ.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl
  have hψi (t : ℝ≥0) (ω : Ω) : Integrable (fun s ↦ ψ (s, ω)) (D.hn.pathMeasure t ω) :=
    .of_bound (hψ'.comp measurable_prodMk_right).aestronglyMeasurable 1
      (.of_forall fun s ↦ hzx (s, ω))
  obtain ⟨Ξ, hΞ, -, hΞe, -⟩ := D.hn.exists_isCadlagFiniteVariation_density (P := P) hψ
    (.of_forall fun ω t ↦ hψi t ω)
  -- the drift together with the weighted big jumps is a martingale
  set W : ℝ≥0 → Ω → ℝ := fun t ω ↦ D.drift i z t ω + Ξ t ω
  have hWa : StronglyAdapted 𝓕 W := fun t ↦ (D.stronglyAdapted_drift i hz t).add (hΞ.adapted t)
  have hWc (ω : Ω) : IsCadlag (W · ω) := (D.isCadlag_drift i hz hz' ω).add (hΞ.cadlag ω)
  have hΞi (t : ℝ≥0) : Integrable (Ξ t) P := by
    refine (D.integrable_n t).mono' ((hΞ.adapted t).mono (𝓕.le t)).aestronglyMeasurable
      (hΞe.mono fun ω h ↦ ?_)
    have h1 := D.hn.abs_pathIntegral_le (K := ψ) (fun s ↦ hzx (s, ω)) t
    rwa [IsCadlagIncreasing.pathIntegral, ← h t, one_mul] at h1
  have hWi (t : ℝ≥0) : Integrable (W t) P := .add (.of_bound
    ((D.stronglyAdapted_drift i hz t).mono (𝓕.le t)).aestronglyMeasurable 2
      (.of_forall (D.abs_drift_le i hz' t))) (hΞi t)
  have hWm : Martingale (fun t ↦ W (min t T)) 𝓕 P := by
    refine martingale_iff_setIntegral_eq.2 ⟨fun t ↦ (hWa _).mono (𝓕.mono (min_le_left t T)),
      fun t ↦ hWi _, fun s t hst Γ hΓ ↦ ?_⟩
    have hS : MeasurableSet[𝓕.predictable] (Ioc s t ×ˢ Γ) :=
      measurableSet_predictable_Ioc_prod s t hΓ
    set K : ℝ≥0 × Ω → ℝ := (Ioc s t ×ˢ Γ).indicator 1
    have hKm : StronglyMeasurable[𝓕.predictable] K := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
      exact stronglyMeasurable_one.indicator hS
    have hK1 (e : ℝ≥0 × Ω) : |K e| ≤ 1 := by
      by_cases he : e ∈ Ioc s t ×ˢ Γ <;> simp [K, he]
    have h1 := hK K hKm ⟨1, hK1⟩
    have hfin := D.hn.isFiniteMeasure_doleansProd (D.integrable_n T)
    have hKψ : Integrable (fun e ↦ K e * ψ e) (D.hn.doleansProd T P) :=
      .of_bound ((hKm.mono 𝓕.predictable_le_prod).measurable.mul hψ').aestronglyMeasurable 1
        (.of_forall fun e ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hK1 e)).trans (hzx e))
    have hKz (e : ℝ≥0 × Ω) : |(K * z) e| ≤ 1 := by
      rw [Pi.mul_apply, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hK1 e)).trans (hz' e)
    have hdi : Integrable (D.drift i (K * z) T) P := .of_bound
      ((D.stronglyAdapted_drift i (hKm.mul hz) T).mono (𝓕.le T)).aestronglyMeasurable 2
      (.of_forall (D.abs_drift_le i hKz T))
    have hKi : Integrable (fun ω ↦ ∫ r, K (r, ω) * ψ (r, ω) ∂D.hn.pathMeasure T ω) P := by
      refine (((hΞi (min t T)).sub (hΞi (min s T))).indicator (𝓕.le s Γ hΓ)).congr
        (hΞe.mono fun ω h2 ↦ ?_)
      simp only [K]
      rw [D.hn.integral_indicator_mul_pathMeasure (hψi T ω) hst]
      by_cases hω : ω ∈ Γ
      · simp only [indicator_of_mem hω, Pi.sub_apply, h2, IsCadlagIncreasing.pathIntegral]
      · simp only [indicator_of_notMem hω]
    rw [D.hn.integral_doleansProd hKψ, ← integral_add hKi hdi] at h1
    have hΓ' := 𝓕.le s Γ hΓ
    refine (sub_eq_zero.1 ?_).symm
    rw [← integral_sub (hWi _).integrableOn (hWi _).integrableOn, ← integral_indicator hΓ', ← h1]
    refine integral_congr_ae (hΞe.mono fun ω h2 ↦ ?_)
    have hzi {A : ℝ≥0 → Ω → ℝ} (hA : IsCadlagIncreasing 𝓕 A) :=
      hA.integrable_pathMeasure hz (ω := ω) (fun _ ↦ ⟨1, fun _ _ ↦ hz' _⟩) T
    have h3 : D.drift i (K * z) T ω
        = Γ.indicator (fun ω ↦ D.drift i z (min t T) ω - D.drift i z (min s T) ω) ω := by
      simp only [Splitting.drift]
      rw [IsCadlagIncreasing.pathIntegral, IsCadlagIncreasing.pathIntegral]
      simp only [Pi.mul_apply, K]
      rw [(D.hG i).integral_indicator_mul_pathMeasure (hzi (D.hG i)) hst,
        (D.hG' i).integral_indicator_mul_pathMeasure (hzi (D.hG' i)) hst]
      by_cases hω : ω ∈ Γ
      · simp only [indicator_of_mem hω]
        ring
      · simp only [indicator_of_notMem hω, sub_zero]
    simp only [h3, K]
    rw [D.hn.integral_indicator_mul_pathMeasure (hψi T ω) hst]
    by_cases hω : ω ∈ Γ
    · simp only [indicator_of_mem hω, W, h2, IsCadlagIncreasing.pathIntegral]
      ring
    · simp only [indicator_of_notMem hω, add_zero]
  -- the local martingale
  have hJa := (D.hJ i).adapted z hz hzb
  have hJc := (D.hJ i).cadlag z hz hzb
  have hS := isLocalMartingale_add (isLocalMartingale_stoppedProcess
    ((D.hJ i).isLocalMartingale (D.hM i) hz hzb) (hJa 0) hT)
    (Martingale.IsLocalMartingale hWm fun ω ↦ by
      simpa only [stoppedProcess_coe] using (hWc ω).stoppedProcess fun _ ↦ (T : WithTop ℝ≥0))
  refine ⟨_, hS, fun t ↦ (stronglyAdapted_stoppedProcess hJa (fun ω ↦ (hJc ω).isRightContinuous)
    hT t).add ((hWa _).mono (𝓕.mono (min_le_left t T))), fun ω ↦ ((hJc ω).stoppedProcess _).add
      (by simpa only [stoppedProcess_coe] using
        (hWc ω).stoppedProcess fun _ ↦ (T : WithTop ℝ≥0)), ?_⟩
  -- its increments over the scaled price
  have hΦb : IsLocallyBounded 𝓕 P (z * D.Φ) := isLocallyBounded_of_bounded (c := 1) fun e ↦ by
    rw [Pi.mul_apply, abs_mul, abs_of_pos (D.Φ_pos e)]
    exact (mul_le_of_le_one_left (D.Φ_pos e).le (hz' e)).trans (D.Φ_le e)
  have hI := (hX i).isIntegralOperator_stochInt
  have hIT := hI.stopped hT
  rw [stoppedProcess_coe_const, show (fun t ↦ X i (min t T)) = X i from
    funext₂ fun t ω ↦ (hXT i t ω).symm] at hIT
  filter_upwards [D.integral_eq i z hz ⟨1, hz'⟩, hΞe, D.countable, D.const, D.integrable i,
    hI.jump_ae_eq (hz.mul D.hΦ) hΦb, hIT.ae_eq hI (hz.mul D.hΦ) hΦb]
    with ω h1 h2 ⟨C, hC, hCn⟩ h3 h4 h5 h6 t
  have h7 : D.hn.pathMeasure (min t T) ω = D.hn.pathMeasure t ω := by
    rcases le_total t T with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, D.hn.pathMeasure_eq_of_const h3 h]
  have hzx' : Integrable (fun s ↦ z (s, ω) * D.x i (s, ω)) (D.hn.pathMeasure t ω) :=
    (h4 t).bdd_mul (c := 1) ((hz.mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable (.of_forall fun s ↦ hz' (s, ω))
  have h8 := hasSum_integral_of_ae_mem_countable (D.hn.ae_mem_Ioc_pathMeasure t ω) hC (hCn t)
    ((hψi t ω).sub hzx')
  have h9 : stoppedProcess (D.J i z) (fun _ ↦ (T : WithTop ℝ≥0)) t ω + W (min t T) ω
      - stochInt 𝓕 P (X i) (z * D.Φ) t ω
        = ∫ s, ((fun s ↦ ψ (s, ω)) - fun s ↦ z (s, ω) * D.x i (s, ω)) s
          ∂D.hn.pathMeasure t ω := by
    have h10 := h6 t
    rw [stoppedProcess_coe] at h10
    rw [integral_sub' (hψi t ω) hzx', stoppedProcess_coe, ← h10, h1, ← h7]
    simp only [W, h2, Splitting.drift, Splitting.x]
    ring
  rw [h9]
  refine h8.congr_fun fun s ↦ ?_
  have h10 : stochInt 𝓕 P (X i) (z * D.Φ) s ω
      - leftProcess (stochInt 𝓕 P (X i) (z * D.Φ)) (s, ω) = z (s, ω) * D.x i (s, ω) :=
    (h5 s).trans (mul_assoc _ _ _)
  rw [h10, measureReal_def, D.hn.pathMeasure_singleton s.2.2,
    ENNReal.toReal_ofReal (sub_nonneg.2 (D.hn.leftProcess_le _ ω))]
  simp only [Pi.sub_apply, ψ]
  ring

end Splitting

/-! ### The change of law -/

/-- **A σ-martingale law near a separating law**, for prices which are constant after `T` and a
probability `P` which is itself separating. -/
private theorem exists_density_of_separating {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i, IsIntegrator 𝓕 P (X i)) (hXT : ∀ i t ω, X i t ω = X i (min t T) ω)
    (hP : ∀ g ∈ admissibleGains 𝓕 P X T, Integrable g P ∧ ∫ ω, g ω ∂P ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, StronglyMeasurable[𝓕 T] ζ ∧ (∀ ω, 0 < ζ ω) ∧ ∫ ω, |ζ ω - 1| ∂P ≤ ε ∧
      IsEquivProbMeasure P (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)) ∧
      ∀ i, IsSigmaMartingale 𝓕 (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)) (X i) := by
  obtain ⟨D⟩ := nonempty_splitting hX hXT (lt_min (div_pos hε (by norm_num : (0 : ℝ) < 8))
    (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨Y, z, hY, hz, hY0, hz1, hzx, hK, hYn⟩ := D.exists_weight hX hP
  obtain ⟨Z, hZ, hZc, hZ0, hZ1, hZX⟩ := exists_martingale_jumpWeight D.hn
    (D.jump_n.mono fun ω h t ↦ by rcases h t with h | h <;> rw [h]; exact zero_le_one) D.hC
    D.isCompensator (min_le_right _ _) (.of_forall fun ω t ↦ D.C_le t ω) hY hY0 fun t K hKm ↦ by
      have hS : MeasurableSet[𝓕.predictable] (Ioc 0 t ×ˢ (univ : Set Ω)) :=
        measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ
      have hK' : Measurable K := hKm.mono 𝓕.predictable_le_prod le_rfl
      have hY' : Measurable Y := hY.mono (progressiveSigmaAlgebra_le 𝓕) le_rfl
      rw [D.hn.lintegral_doleansProd_of_const D.const t
          (f := fun e ↦ K e * ENNReal.ofReal (Y e)) (hK'.mul hY'.ennreal_ofReal),
        D.hn.lintegral_doleansProd_of_const D.const t hK']
      refine (le_of_eq (lintegral_congr fun e ↦ ?_)).trans (hYn _ (hKm.indicator hS))
      by_cases he : e ∈ Ioc 0 t ×ˢ (univ : Set Ω)
      · simp only [indicator_of_mem he]
      · simp only [indicator_of_notMem he, zero_mul]
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω)
  have hQ : IsEquivProbMeasure P Q :=
    isEquivProbMeasure_withDensity P (hZ0 T) (hZ.integrable T) (hZ1 T).1
  have := hQ.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  refine ⟨Z T, hZ.stronglyAdapted T, hZ0 T, (hZ1 T).2.trans ?_, hQ, fun i ↦ ?_⟩
  · linarith [min_le_left (ε / 8) (1 / 4)]
  obtain ⟨X', hX', hXa', hXc', hXX⟩ := D.exists_isLocalMartingale hX hXT hY hz hz1 i (hzx i) (hK i)
  have hH := hz.mul D.hΦ
  have hH1 (e : ℝ≥0 × Ω) : |(z * D.Φ) e| ≤ 1 := by
    rw [Pi.mul_apply, abs_mul, abs_of_pos (hz1 e).1, abs_of_pos (D.Φ_pos e)]
    exact (mul_le_of_le_one_left (D.Φ_pos e).le (hz1 e).2).trans (D.Φ_le e)
  have hHb : IsLocallyBounded 𝓕 P (z * D.Φ) := isLocallyBounded_of_bounded hH1
  have hHb' : IsLocallyBounded 𝓕 Q (z * D.Φ) := isLocallyBounded_of_bounded hH1
  have hI := (hX i).isIntegralOperator_stochInt
  set V := stochInt 𝓕 P (X i) (z * D.Φ)
  have hVi : IsIntegrator 𝓕 P V := hI.isIntegrator (hX i) hH hHb
  -- the scaled price is constant after `T`
  have hT := isStoppingTime_const 𝓕 T
  have hIT := hI.stopped hT
  rw [stoppedProcess_coe_const, show (fun t ↦ X i (min t T)) = X i from
    funext₂ fun t ω ↦ (hXT i t ω).symm] at hIT
  have hV : IsLocalMartingale V 𝓕 Q := by
    refine (isDensityProcess_min hZ hZc (fun t ω ↦ (hZ0 t ω).le) T).isLocalMartingale_of_mul hQ.ac
      hVi.adapted hVi.cadlag (isLocalMartingale_congr_ae (isLocalMartingale_stoppedProcess
        (hZX V X' hVi hX' hXa' hXc' hXX) ((hVi.adapted 0).mul (hZ.stronglyAdapted 0)) hT)
        (fun t ↦ (hVi.adapted t).mul ((hZ.stronglyAdapted _).mono (𝓕.mono (min_le_left t T))))
        (fun ω ↦ (hVi.cadlag ω).mul (by
          simpa only [stoppedProcess_coe] using
            (hZc ω).stoppedProcess fun _ ↦ (T : WithTop ℝ≥0))) ?_)
    filter_upwards [hIT.ae_eq hI hH hHb] with ω h t
    have h1 := h t
    rw [stoppedProcess_coe] at h1 ⊢
    exact congrArg (· * Z (min t T) ω) h1
  have hXQ := (hX i).of_absolutelyContinuous hQ.ac
  have hIQ := hXQ.isIntegralOperator_stochInt
  exact isSigmaMartingale_of_ne_zero hXQ hH (fun e ↦ (mul_pos (hz1 e).1 (D.Φ_pos e)).ne') hHb'
    (isLocalMartingale_congr_ae hV (hIQ.adapted _ hH hHb') (hIQ.cadlag _ hH hHb')
      ((hI.ae_eq_of_le_of_absolutelyContinuous hIQ le_rfl hQ.ac hH hHb hHb').mono
        fun ω h t ↦ (h t).symm))

/-! ### The theorem -/

/-- The **equivalent σ-martingale laws** of the processes `S i`: the probabilities equivalent to `P`
under which every `S i` is a σ-martingale on `[0, ∞)`. For a horizon `T` take the stopped prices
`fun i t ↦ S i (min t T)`. The scaling which makes `S i` a local martingale may depend on `i`; the
smallest of finitely many scalings then works for all of them. -/
def sigmaMartingaleLaws (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) :
    Set (Measure Ω) :=
  {Q | IsEquivProbMeasure P Q ∧ ∀ i, IsSigmaMartingale 𝓕 Q (S i)}

omit [Fintype ι] in
/-- **The equivalent σ-martingale laws are a convex set** (Delbaen and Schachermayer, Theorem 4.8),
if the filtration is complete. Nothing is assumed on the processes `S i`, and there may be
infinitely many of them. -/
theorem convex_sigmaMartingaleLaws [𝓕.IsComplete P] (S : ι → ℝ≥0 → Ω → ℝ) :
    Convex ℝ≥0∞ (sigmaMartingaleLaws 𝓕 P S) := by
  rintro Q ⟨hQ, hS⟩ R ⟨hR, hS'⟩ a b _ _ hab
  have := hQ.isProb
  have := hR.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have hQR := hQ.ac.trans hR.ac'
  have hRQ := hR.ac.trans hQ.ac'
  refine ⟨⟨⟨by simp [hab]⟩, .add_left (hQ.ac.smul_left a) (hR.ac.smul_left b), ?_⟩, fun i ↦
    (hS i).smul_add_measure hQR hRQ (hS' i) ha hb (hab ▸ one_ne_zero)⟩
  rcases eq_or_ne a 0 with rfl | h
  · rw [zero_add] at hab
    rw [hab, zero_smul, zero_add, one_smul]
    exact hR.ac'
  · exact (hQ.ac'.smul_right h).add_right _

/-- **σ-martingale laws near every separating law** (Delbaen and Schachermayer, Proposition 4.7).
Let `P` be finite, let the filtration be complete and right-continuous, and let the finitely many
prices `S i` be integrators, with jumps of any size. Let `Q` be a separating law: a probability
equivalent to `P` under which every admissible gain on `[0, T]` has a mean, and the mean is not
positive. Then for each `ε > 0` there is a density `ζ > 0`, known at `T`, with `E_Q |ζ - 1| ≤ ε`,
such that `ζ Q` is a probability, so that `E_Q ζ = 1`, is equivalent to `P`, and makes all prices
stopped at `T` σ-martingales. If the filtration is only complete, there is such a density which is
known in `𝓕₊ T`, see `exists_mem_sigmaMartingaleLaws_near_rightCont`. -/
theorem exists_mem_sigmaMartingaleLaws_near [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, StronglyMeasurable[𝓕 T] ζ ∧ (∀ ω, 0 < ζ ω) ∧ ∫ ω, |ζ ω - 1| ∂Q ≤ ε ∧
      Q.withDensity (fun ω ↦ ENNReal.ofReal (ζ ω))
        ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T) := by
  obtain ⟨hQ, hsep⟩ := hQ
  have := hQ.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  have hSQ i := (hS i).of_absolutelyContinuous hQ.ac
  have hX (i : ι) : IsIntegrator 𝓕 Q fun t ↦ S i (min t T) := by
    have h := (hSQ i).stoppedProcess (isStoppingTime_const 𝓕 T)
    rwa [stoppedProcess_coe_const] at h
  obtain ⟨ζ, hζ, hζ0, hζ1, hQ', hσ⟩ := exists_density_of_separating (P := Q)
    (X := fun i t ↦ S i (min t T)) hX (fun i t ω ↦ by rw [min_assoc, min_self]) (by
      have h := admissibleGains_stoppedProcess hSQ T
      simp only [stoppedProcess_coe_const] at h
      rwa [h,
        admissibleGains_eq_of_isEquivProbMeasure hQ]) hε
  exact ⟨ζ, hζ, hζ0, hζ1, hQ'.comp hQ, hσ⟩

/-- **The right-continuous filtration allows the same admissible gains**, if the prices are adapted
to the filtration, the measure is finite and the filtration is complete. -/
theorem admissibleGains_rightCont [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) (T : ℝ≥0) :
    admissibleGains 𝓕₊ P S T = admissibleGains 𝓕 P S T := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, Y, hY, rfl⟩
    exact ⟨a, Y, ⟨(exists_isVectorIntegral_rightCont_iff hSa).1 hY.exists_integrand, hY.le⟩, rfl⟩
  · rintro _ ⟨a, Y, hY, rfl⟩
    exact ⟨a, Y, ⟨(exists_isVectorIntegral_rightCont_iff hSa).2 hY.exists_integrand, hY.le⟩, rfl⟩

omit [Fintype ι] in
/-- **The right-continuous filtration allows the same σ-martingale laws**, if the prices are adapted
to the filtration and the filtration is complete. -/
theorem sigmaMartingaleLaws_rightCont [𝓕.IsComplete P] (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) :
    sigmaMartingaleLaws 𝓕₊ P S = sigmaMartingaleLaws 𝓕 P S := by
  ext Q
  refine and_congr_right fun hQ ↦ forall_congr' fun i ↦ ?_
  have := hQ.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  exact isSigmaMartingale_rightCont_iff (hSa i)

/-- `exists_mem_sigmaMartingaleLaws_near` for a filtration which is complete, but need not be
right-continuous. The density is known in `𝓕₊ T`, that is, at each time after `T`. -/
theorem exists_mem_sigmaMartingaleLaws_near_rightCont [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, StronglyMeasurable[𝓕₊ T] ζ ∧ (∀ ω, 0 < ζ ω) ∧ ∫ ω, |ζ ω - 1| ∂Q ≤ ε ∧
      Q.withDensity (fun ω ↦ ENNReal.ofReal (ζ ω))
        ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T) := by
  have : 𝓕₊.IsComplete P := isComplete_rightCont
  rw [← admissibleGains_rightCont fun i ↦ (hS i).adapted] at hQ
  rw [← sigmaMartingaleLaws_rightCont fun i t ↦
    ((hS i).adapted _).mono (𝓕.mono (min_le_left t T))]
  exact exists_mem_sigmaMartingaleLaws_near (fun i ↦ (hS i).rightCont) hQ hε

/-- **σ-martingale laws are separating**: under an equivalent law which makes the prices stopped at
`T` σ-martingales, each admissible gain on `[0, T]` has a mean, and the mean is not positive. The
filtration need not be right-continuous. -/
theorem sigmaMartingaleLaws_subset_separatingLaws [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T))
      ⊆ Payoff.separatingLaws P (admissibleGains 𝓕 P S T) := fun Q ⟨hQ, hσ⟩ ↦
  ⟨hQ, fun g hg ↦ integral_admissibleGains_nonpos hQ (T := T) hσ (by
    have h := admissibleGains_stoppedProcess hS T
    simp only [stoppedProcess_coe_const] at h
    rwa [h])⟩

/-- **The first fundamental theorem of asset pricing for unbounded prices** (Delbaen and
Schachermayer, Theorem 1.1, on `[0, T]`). Let `P` be a probability, let the filtration be complete,
and let the finitely many prices `S i` be integrators, with jumps of any size. There is a
probability equivalent to `P` under which all prices stopped at `T` are σ-martingales if and only if
there is no free lunch with vanishing risk for the admissible gains on `[0, T]`. The filtration need
not be right-continuous. For locally bounded prices the σ-martingales are local martingales, see
`localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk`. -/
theorem sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk {P : Measure Ω}
    [IsProbabilityMeasure P] [𝓕.IsComplete P] (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty ↔
      Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) := by
  rw [← separatingLaws_nonempty_iff_noFreeLunchVanishingRisk hS]
  refine ⟨.mono (sigmaMartingaleLaws_subset_separatingLaws hS), fun ⟨Q, hQ⟩ ↦ ?_⟩
  obtain ⟨ζ, -, -, -, hζ⟩ := exists_mem_sigmaMartingaleLaws_near_rightCont hS hQ one_pos
  exact ⟨_, hζ⟩

/-- **The first fundamental theorem for a market whose prices have unbounded jumps.** Let the
filtration be complete for the law of the market, a probability, and let the gain of each of the
finitely many assets on `[0, T]`, in units of the numéraire, be an integrator.
There is an equivalent law under which all these gains are σ-martingales if and only if there is no
free lunch with vanishing risk for the admissible gains of general predictable strategies. -/
theorem Market.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk {M : Market ι Ω}
    [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]
    (hS : ∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i)) :
    (sigmaMartingaleLaws M.𝓕 M.P (M.priceGain T)).Nonempty ↔
      Payoff.NoFreeLunchVanishingRisk M.P (M.admissibleGains T) := by
  rw [Market.admissibleGains,
    ← MathFinLib.sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk hS]
  have e : (fun i t ↦ M.priceGain T i (min t T)) = M.priceGain T := by
    funext i t ω
    simp [Market.priceGain]
  rw [e]

/-! ### Superhedging -/

/-- **Superhedging duality for unbounded prices.** Let `P` be a probability, let the filtration be
complete, let the prices `S i` be integrators, and let there be an equivalent σ-martingale law. The
filtration need not be right-continuous. A claim `f ≥ b` can be superhedged from the capital `a` by
an admissible strategy if and only if under every equivalent σ-martingale law `f` has a mean, and
the mean is at most `a`. With separating laws instead this is
`exists_le_add_admissibleGain_iff_separatingLaws`. -/
theorem exists_le_add_admissibleGain_iff_sigmaMartingaleLaws {P : Measure Ω}
    [IsProbabilityMeasure P] [𝓕.IsComplete P] (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty) {f : Ω → ℝ} {b : ℝ}
    (hf : AEStronglyMeasurable f P) (hfb : ∀ᵐ ω ∂P, b ≤ f ω) (a : ℝ) :
    (∃ g ∈ admissibleGains 𝓕 P S T, f ≤ᵐ[P] fun ω ↦ a + g ω) ↔
      ∀ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T),
        Integrable f Q ∧ ∫ ω, f ω ∂Q ≤ a := by
  have hsub := sigmaMartingaleLaws_subset_separatingLaws (T := T) hS
  rw [exists_le_add_admissibleGain_iff_separatingLaws hS (hne.mono hsub) hf hfb a]
  refine ⟨fun h Q hQ ↦ h Q (hsub hQ), fun h Q hQ ↦ ?_⟩
  have := hQ.1.isProb
  -- σ-martingale laws whose densities converge to `1`
  choose ζ hζm hζ0 hζ1 hζ using fun k : ℕ ↦
    exists_mem_sigmaMartingaleLaws_near_rightCont hS hQ
      (show (0 : ℝ) < (1 / 2) ^ (k + 1) by positivity)
  have hζm' (k : ℕ) : Measurable (ζ k) := ((hζm k).mono (𝓕₊.le T)).measurable
  have hζi (k : ℕ) : Integrable (ζ k) Q := by
    have := (hζ k).1.isProb
    refine ⟨(hζm' k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (hζ0 k ω).le), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ]
    exact measure_lt_top _ _
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ ζ k ω) atTop (𝓝 1) := by
    have h1 : ∫⁻ ω, ∑' k, ENNReal.ofReal |ζ k ω - 1| ∂Q ≠ ∞ := by
      rw [lintegral_tsum fun k ↦ ((hζm' k).sub_const 1).abs.ennreal_ofReal.aemeasurable]
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal ((1 / 2) ^ (k + 1))) ?_
        (tsum_le_tsum fun k ↦ ?_)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          ((summable_nat_add_iff 1).2 summable_geometric_two)]
        exact ENNReal.ofReal_ne_top
      · exact (ofReal_integral_eq_lintegral_ofReal ((hζi k).sub (integrable_const 1)).abs
          (.of_forall fun ω ↦ abs_nonneg _)).symm.trans_le (ENNReal.ofReal_le_ofReal (hζ1 k))
    filter_upwards [ae_lt_top (.tsum fun k ↦ ((hζm' k).sub_const 1).abs.ennreal_ofReal) h1]
      with ω hω
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (h2.congr fun k ↦ ?_)
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  -- Fatou's lemma
  have hk (k : ℕ) : Integrable (fun ω ↦ ζ k ω * (f ω - b)) Q ∧
      ∫ ω, ζ k ω * (f ω - b) ∂Q ≤ a - b := by
    have := (hζ k).1.isProb
    obtain ⟨h1, h2⟩ := h _ (hζ k)
    have h3 := h1.sub (integrable_const b)
    have hlt : ∀ᵐ ω ∂Q, ENNReal.ofReal (ζ k ω) < ∞ := .of_forall fun ω ↦ ENNReal.ofReal_lt_top
    have h4 := integral_withDensity_eq_integral_toReal_smul (μ := Q) (hζm' k).ennreal_ofReal hlt
      fun ω ↦ f ω - b
    rw [integrable_withDensity_iff_integrable_smul' (hζm' k).ennreal_ofReal hlt] at h3
    simp only [ENNReal.toReal_ofReal (hζ0 k _).le, smul_eq_mul, Pi.sub_apply] at h3 h4
    refine ⟨h3, h4.symm.trans_le ?_⟩
    rw [integral_sub h1 (integrable_const b), integral_const, probReal_univ, one_smul]
    exact sub_le_sub_right h2 b
  obtain ⟨h1, h2⟩ := integrable_and_integral_le_of_tendsto (f := fun ω ↦ f ω - b)
    (fun k ↦ (hk k).1) (integrable_zero _ _ _) (fun k ↦ by
      filter_upwards [hQ.1.ac.ae_le hfb] with ω h using mul_nonneg (hζ0 k ω).le (sub_nonneg.2 h))
    (.of_forall fun k ↦ (hk k).2) tendsto_const_nhds
    (hlim.mono fun ω h ↦ by simpa only [one_mul] using h.mul_const (f ω - b))
  have h3 : Integrable f Q := (h1.add (integrable_const b)).congr
    (.of_forall fun ω ↦ sub_add_cancel (f ω) b)
  refine ⟨h3, ?_⟩
  rw [integral_sub h3 (integrable_const b), integral_const, probReal_univ, one_smul] at h2
  linarith

end MathFinLib
