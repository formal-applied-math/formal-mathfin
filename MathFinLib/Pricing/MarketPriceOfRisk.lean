/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.DelbaenSchachermayer
public import MathFinLib.Probability.Martingales.Semimartingale.GirsanovMeyer
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableDensity

/-!
# The market price of risk for prices with jumps

Why does a risky asset earn more than the money account? In a model with a pricing measure the
answer is a covariance. Let `S = S₀ + M + A` be a discounted price with a local martingale `M` and a
predictable drift `A`, let `Q` be equivalent to `P` and let `Z = Z₀ ℰ(L)` be its density process.
Then **`S` is a local martingale for `Q` exactly if its drift is minus the predictable covariation
of `M` and `L`**, `A = -⟨M, L⟩` (`IsDensityProcess.isLocalMartingale_iff_ae_eq_neg`). An asset which
falls when the density rises earns a positive excess return. The prices and the density may jump,
and only `⟨M, L⟩`, the compensator of `[M, L]`, has to exist.

* **The bracket.** In other words, `S` is a local martingale for `Q` exactly if `-A` is the
  predictable bracket `⟨M, L⟩`
  (`IsDensityProcess.isLocalMartingale_iff_isPredictableBracket_neg`). In this form the existence of
  the bracket is part of the equivalence and not a hypothesis.
* **Returns.** For a price `S = S₀ ℰ(R)` without zeros the same condition holds for the drift and
  the martingale part of the returns `R` (`IsDensityProcess.isLocalMartingale_iff_of_returns`).
* **The price of risk.** If `L = L₀ - ∫ H dM`, then the drift is `A = ∫ H d⟨M, M⟩`: the excess
  return is the variance rate times the market price of risk `H`
  (`IsDensityProcess.isLocalMartingale_iff_ae_eq_integral`).
* **A bound on the premium.** `∫ f g |dA| ≤ (∫ f² d⟨M, M⟩)^{1/2} (∫ g² d⟨L, L⟩)^{1/2}`: the drift is
  bounded by the variance of the price and the variance of the density
  (`IsDensityProcess.ae_lintegral_mul_variation_le`).
* **The structure condition.** If a continuous price has an equivalent local martingale measure,
  then it has a market price of risk: a predictable `H` with `A = ∫ H d[M, M]` and
  `∫₀ᵀ H² d[M, M] < ∞` for all `T` (`exists_eq_integral_of_isLocalMartingale_of_continuous`). A
  price whose drift moves while its quadratic variation stands still has no such measure.

For a market the statements are `Market.mem_localPricingLaws_iff_isPredictableBracket` and
`Market.exists_eq_integral_of_localPricingLaws_nonempty`. For a jump-diffusion the condition
splits into a premium for the diffusion and one for the jumps
(`JumpDiffusionDrivers.isPricingMeasure_market_iff`). A change of numéraire is a change of measure
of this kind: the density process of the numéraire measure is the ratio of the numéraires
(`Market.isDensityProcess_numeraireMeasure`).

## What is not proved

The structure condition is for one asset at a time and for continuous paths. It is necessary for an
equivalent local martingale measure, not sufficient: `ℰ(-∫ H dM)` need not be a martingale.

## Main results

* `IsDensityProcess.isLocalMartingale_iff_isPredictableBracket_neg`,
  `IsDensityProcess.isLocalMartingale_iff_ae_eq_neg`: the drift is `-⟨M, L⟩`.
* `IsDensityProcess.isLocalMartingale_iff_of_returns`: the condition for the returns.
* `IsDensityProcess.isLocalMartingale_iff_ae_eq_integral`: the drift is `∫ H d⟨M, M⟩`.
* `IsDensityProcess.ae_lintegral_mul_variation_le`: the bound on the drift.
* `ae_absolutelyContinuous_of_isLocalMartingale_of_continuous`,
  `exists_eq_integral_of_isLocalMartingale_of_continuous`: the structure condition.
* `Market.mem_localPricingLaws_iff_isPredictableBracket`,
  `Market.exists_eq_integral_of_localPricingLaws_nonempty`: the forms for a market.
* `Market.isDensityProcess_numeraireMeasure`: the density process of the numéraire measure.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [Jacod and Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003], section III.3
* [Delbaen and Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]

## Tags

market price of risk, risk premium, change of measure, Girsanov theorem, structure condition,
equivalent local martingale measure, predictable covariation, MSC 60G44, MSC 60G48, MSC 91G15,
JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B C D L M N R S Z : ℝ≥0 → Ω → ℝ} {G I K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}

/-- A path and its negative have the same total variation. -/
private lemma pathMeasure_variation_neg (hA' : IsCadlagFiniteVariation 𝓕 (-A))
    (hA : IsCadlagFiniteVariation 𝓕 A) (T : ℝ≥0) (ω : Ω) :
    hA'.variation.pathMeasure T ω = hA.variation.pathMeasure T ω := by
  have e : variationProcess (-A) 0 = variationProcess A 0 := by
    funext t ω
    simp [variationProcess, variationOnFromTo, eVariationOn, edist_neg_neg]
  have e' {V W : ℝ≥0 → Ω → ℝ} (hV : IsCadlagIncreasing 𝓕 V) (hW : IsCadlagIncreasing 𝓕 W)
      (hVW : V = W) : hV.pathMeasure T ω = hW.pathMeasure T ω := by
    subst hVW
    rfl
  exact e' _ _ e

namespace IsDensityProcess

variable [IsFiniteMeasure P] [IsFiniteMeasure Q] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- **The excess return is minus a covariance, with jumps.** Let `P` and `Q` be equivalent with the
density process `Z = Z₀ ℰ(L)`, and let `S = S₀ + M + A` be the canonical decomposition of `S` for
`P`. Then `S` is a local martingale for `Q` if and only if `-A` is the predictable bracket
`⟨M, L⟩`. -/
theorem isLocalMartingale_iff_isPredictableBracket_neg (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hS : IsCanonicalDecomposition 𝓕 P S M A) (hS0 : StronglyMeasurable[𝓕 0] (S 0))
    (hK : IsIntegralOperator 𝓕 P L K) (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsLocalMartingale S 𝓕 Q ↔ IsPredictableBracket 𝓕 P M L (-A) := by
  have hI := (isIntegrator_of_isLocalMartingale hS.isLocalMartingale hS.adapted
    hS.cadlag).isIntegralOperator_stochInt
  rw [hZ.isLocalMartingale_iff_isCompensator_neg hPQ hS hS0 hI hK hL hLc h,
    isPredictableBracket_iff_covariation hS.isLocalMartingale hS.adapted hS.cadlag
      (hZ.isLocalMartingale_log hPQ hK hL hLc h) hL hLc hI hK]

/-- **The drift is `-⟨M, L⟩`.** Let `P` and `Q` be equivalent with the density process
`Z = Z₀ ℰ(L)`, let `S = S₀ + M + A` be the canonical decomposition of `S` for `P`, and let the
predictable bracket `C = ⟨M, L⟩` exist. Then `S` is a local martingale for `Q` if and only if
`A = -C` almost surely. -/
theorem isLocalMartingale_iff_ae_eq_neg (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hS : IsCanonicalDecomposition 𝓕 P S M A) (hS0 : StronglyMeasurable[𝓕 0] (S 0))
    (hK : IsIntegralOperator 𝓕 P L K) (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω)
    (hC : IsPredictableBracket 𝓕 P M L C) :
    IsLocalMartingale S 𝓕 Q ↔ ∀ᵐ ω ∂P, ∀ t, A t ω = -C t ω := by
  rw [hZ.isLocalMartingale_iff_isPredictableBracket_neg hPQ hS hS0 hK hL hLc h]
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ⟨hS.finiteVariation.neg, hS.predictable.neg, ?_⟩⟩
  · filter_upwards [h1.ae_eq hC] with ω h2 t
    rw [← h2 t, Pi.neg_apply, Pi.neg_apply, neg_neg]
  · have ha := (hS.adapted.mul hL).sub (fun t ↦ ((hS.adapted 0).mul (hL 0)).mono (𝓕.mono zero_le))
    refine isLocalMartingale_congr_ae hC.isLocalMartingale (ha.sub hS.finiteVariation.neg.adapted)
      (fun ω ↦ (((hS.cadlag ω).mul (hLc ω)).sub .const).sub (hS.finiteVariation.neg.cadlag ω)) ?_
    filter_upwards [h1] with ω h2 t
    simp only [Pi.sub_apply, Pi.neg_apply, h2 t, neg_neg]

/-- **The condition for the returns.** Let `P` and `Q` be equivalent with the density process
`Z = Z₀ ℰ(L)`, and let `S = S₀ ℰ(R)` be a price such that `S` and its left limits never vanish. Let
`R = R₀ + N + D` be the canonical decomposition of the returns for `P`. Then `S` is a local
martingale for `Q` if and only if `-D` is the predictable bracket `⟨N, L⟩`. The returns are free of
the scale of the price. -/
theorem isLocalMartingale_iff_of_returns (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hS : StronglyAdapted 𝓕 S) (hSc : ∀ ω, IsCadlag (S · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t, S t ω ≠ 0 ∧ leftProcess S (t, ω) ≠ 0)
    (hR : IsCanonicalDecomposition 𝓕 P R N D) (hR0 : StronglyMeasurable[𝓕 0] (R 0))
    (hG : IsIntegralOperator 𝓕 P R G) (hSR : ∀ᵐ ω ∂P, ∀ t, S t ω = S 0 ω * stochasticExp G R t ω)
    (hK : IsIntegralOperator 𝓕 P L K) (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsLocalMartingale S 𝓕 Q ↔ IsPredictableBracket 𝓕 P N L (-D) := by
  have hQP := hZ.absolutelyContinuous
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hPQ
  have hRa : StronglyAdapted 𝓕 R := fun t ↦ by
    rw [show R t = R 0 + N t + D t from funext (hR.eq_add t)]
    exact ((hR0.mono (𝓕.mono zero_le)).add (hR.adapted t)).add (hR.finiteVariation.adapted t)
  have hRc (ω : Ω) : IsCadlag (R · ω) := by
    rw [show (R · ω) = fun t ↦ R 0 ω + N t ω + D t ω from funext fun t ↦ hR.eq_add t ω]
    exact (IsCadlag.const.add (hR.cadlag ω)).add (hR.finiteVariation.cadlag ω)
  rw [isLocalMartingale_iff_of_eq_mul_stochasticExp hS hSc (hQP.ae_le h0)
    (hG.of_absolutelyContinuous hQP hPQ) hRa hRc (hQP.ae_le hSR),
    hZ.isLocalMartingale_iff_isPredictableBracket_neg hPQ hR hR0 hK hL hLc h]

/-- **A bound on the premium.** Let `P` and `Q` be equivalent with the density process
`Z = Z₀ ℰ(L)`, let `S = S₀ + M + A` be the canonical decomposition of `S` for `P`, and let `S` be a
local martingale for `Q`. If `M` and `L` have the predictable brackets `B = ⟨M, M⟩` and
`C = ⟨L, L⟩`, then `∫ f g |dA| ≤ (∫ f² dB)^{1/2} (∫ g² dC)^{1/2}` on `(0, T]`, for all measurable
`f, g ≥ 0` and all `T`, almost surely. This is the inequality of Kunita and Watanabe for
`A = -⟨M, L⟩`. -/
theorem ae_lintegral_mul_variation_le (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hS : IsCanonicalDecomposition 𝓕 P S M A) (hS0 : StronglyMeasurable[𝓕 0] (S 0))
    (hK : IsIntegralOperator 𝓕 P L K) (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) (hSQ : IsLocalMartingale S 𝓕 Q)
    (hB : IsPredictableBracket 𝓕 P M M B) (hBi : IsCadlagIncreasing 𝓕 B)
    (hC : IsPredictableBracket 𝓕 P L L C) (hCi : IsCadlagIncreasing 𝓕 C) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (f g : ℝ≥0 → ℝ≥0∞), Measurable f → Measurable g →
      ∫⁻ s, f s * g s ∂hS.finiteVariation.variation.pathMeasure T ω
        ≤ (∫⁻ s, f s ^ 2 ∂hBi.pathMeasure T ω) ^ (1 / 2 : ℝ)
          * (∫⁻ s, g s ^ 2 ∂hCi.pathMeasure T ω) ^ (1 / 2 : ℝ) := by
  have h1 := (hZ.isLocalMartingale_iff_isPredictableBracket_neg hPQ hS hS0 hK hL hLc h).1 hSQ
  have h2 := h1.ae_lintegral_mul_variation_le hB hC hBi hCi hS.isLocalMartingale hS.adapted
    hS.cadlag (hZ.isLocalMartingale_log hPQ hK hL hLc h) hL hLc
  filter_upwards [h2] with ω h2 T f g hf hg
  rw [← pathMeasure_variation_neg h1.finiteVariation hS.finiteVariation]
  exact h2 T f g hf hg

/-- **The premium is the variance rate times the price of risk.** Let `P` and `Q` be equivalent with
the density process `Z = Z₀ ℰ(L)`, where `L = L₀ - ∫ H dM` for a predictable locally bounded `H`.
Let `S = S₀ + M + A` be the canonical decomposition of `S` for `P`, and let `B = ⟨M, M⟩` exist. Then
`S` is a local martingale for `Q` if and only if `A = ∫ H dB` almost surely. -/
theorem isLocalMartingale_iff_ae_eq_integral (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hS : IsCanonicalDecomposition 𝓕 P S M A) (hS0 : StronglyMeasurable[𝓕 0] (S 0))
    (hI : IsIntegralOperator 𝓕 P M I) (hK : IsIntegralOperator 𝓕 P L K) (hL : StronglyAdapted 𝓕 L)
    (hLc : ∀ ω, IsCadlag (L · ω)) (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω)
    (hB : IsPredictableBracket 𝓕 P M M B) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) (hLH : ∀ᵐ ω ∂P, ∀ t, L t ω = L 0 ω - I H t ω) :
    IsLocalMartingale S 𝓕 Q ↔
      ∀ᵐ ω ∂P, ∀ t, A t ω = hB.finiteVariation.stieltjesOperator H t ω := by
  have hM := hS.isLocalMartingale
  obtain ⟨V, hV, hVe⟩ := exists_isCadlagFiniteVariation_covariation hI hI hS.adapted hS.cadlag
    hS.adapted hS.cadlag
  have hVB : IsCompensator 𝓕 P V B := by
    refine ⟨hB.finiteVariation, hB.predictable, isLocalMartingale_congr_ae
      ((isPredictableBracket_iff_covariation hM hS.adapted hS.cadlag hM hS.adapted hS.cadlag hI
        hI).1 hB).isLocalMartingale (hV.adapted.sub hB.finiteVariation.adapted)
        (fun ω ↦ (hV.cadlag ω).sub (hB.finiteVariation.cadlag ω)) ?_⟩
    filter_upwards [hVe] with ω h1 t
    simp only [Pi.sub_apply, h1 t]
  have hVo := hV.isIntegralOperator (P := P)
  have h1 := covariation_ae_eq_neg_integral hI hI hK
    (hVo.iff_of_sub_zero.2 (hVe.mono fun ω h1 t ↦ by rw [h1, h1])) hS.adapted hS.cadlag hS.adapted
    hS.cadlag hL hLc hH hb hLH
  have hC := hVB.integral hV (hH.const_smul (-1)) (hb.const_mul (-1))
  have hC' : IsPredictableBracket 𝓕 P M L
      (hB.finiteVariation.stieltjesOperator ((-1 : ℝ) • H)) := by
    refine (isPredictableBracket_iff_covariation hM hS.adapted hS.cadlag
      (hZ.isLocalMartingale_log hPQ hK hL hLc h) hL hLc hI hK).2
      ⟨hC.finiteVariation, hC.predictable, isLocalMartingale_congr_ae hC.isLocalMartingale
        ((stronglyAdapted_covariation hI hK hS.adapted hS.cadlag hL hLc).sub
          hC.finiteVariation.adapted) (fun ω ↦
            (isCadlag_covariation hI hK hS.adapted hS.cadlag hL hLc ω).sub
              (hC.finiteVariation.cadlag ω)) ?_⟩
    filter_upwards [h1, hVo.neg_ae_eq hH hb] with ω h1 h2 t
    simp only [Pi.sub_apply, covariation_comm I K, h1 t]
    rw [← h2 t]
  rw [hZ.isLocalMartingale_iff_ae_eq_neg hPQ hS hS0 hK hL hLc h hC']
  have h3 := (hB.finiteVariation.isIntegralOperator (P := P)).neg_ae_eq hH hb
  constructor <;>
  · intro h4
    filter_upwards [h3, h4] with ω h3 h4 t
    rw [h4 t, h3 t, neg_neg]

end IsDensityProcess

/-! ### The structure condition for continuous prices -/

section Continuous

variable [IsFiniteMeasure P] [IsFiniteMeasure Q] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] in
/-- An increasing process whose paths are continuous almost surely has a predictable version. -/
private lemma exists_isStronglyPredictable_of_ae_continuous (hB : IsCadlagIncreasing 𝓕 B)
    (h : ∀ᵐ ω ∂P, Continuous (B · ω)) : ∃ B', IsCadlagIncreasing 𝓕 B' ∧
      IsStronglyPredictable 𝓕 B' ∧ ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω := by
  classical
  set G : Set Ω := {ω | Continuous (B · ω)}
  have hG (t : ℝ≥0) : MeasurableSet[𝓕 t] G :=
    (Filtration.IsComplete.measurableSet_of_null (μ := P) (s := Gᶜ) h t).of_compl
  have e (ω : Ω) : (fun t ↦ G.indicator (B t) ω) = if ω ∈ G then (B · ω) else fun _ ↦ 0 := by
    split_ifs with hω <;> ext t <;> simp [hω]
  have hc (ω : Ω) : Continuous fun t ↦ G.indicator (B t) ω := by
    rw [e]
    split_ifs with hω
    exacts [hω, continuous_const]
  have hB' : IsCadlagIncreasing 𝓕 fun t ↦ G.indicator (B t) :=
    ⟨fun t ↦ (hB.adapted t).indicator (hG t), fun ω t ↦ (hc ω).continuousWithinAt, fun ω ↦ by
      by_cases hω : ω ∈ G <;> simp [hω, hB.zero], fun ω ↦ by
        rw [e]
        split_ifs
        exacts [hB.mono ω, monotone_const]⟩
  exact ⟨_, hB', StronglyAdapted.isStronglyPredictable_of_leftContinuous hB'.adapted
    fun ω t ↦ (hc ω).continuousWithinAt, h.mono fun ω hω t ↦ indicator_of_mem hω _⟩

/-- The bound of the drift of a continuous price by the bracket `B = [M, M]` and by the bracket `C`
of the logarithm of the density. -/
private lemma exists_lintegral_mul_variation_le (hQP : Q ≪ P) (hPQ : P ≪ Q)
    (hS : IsCanonicalDecomposition 𝓕 P S M A)
    (hS0 : StronglyMeasurable[𝓕 0] (S 0)) (hSc : ∀ᵐ ω ∂P, Continuous (S · ω))
    (hSQ : IsLocalMartingale S 𝓕 Q) (hI : IsIntegralOperator 𝓕 P M I)
    (hB : IsCadlagIncreasing 𝓕 B) (hBe : ∀ᵐ ω ∂P, ∀ t, covariation I I M M t ω = B t ω) :
    ∃ C, ∃ hC : IsCadlagIncreasing 𝓕 C, ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (f g : ℝ≥0 → ℝ≥0∞), Measurable f →
      Measurable g → ∫⁻ s, f s * g s ∂hS.finiteVariation.variation.pathMeasure T ω
        ≤ (∫⁻ s, f s ^ 2 ∂hB.pathMeasure T ω) ^ (1 / 2 : ℝ)
          * (∫⁻ s, g s ^ 2 ∂hC.pathMeasure T ω) ^ (1 / 2 : ℝ) := by
  obtain ⟨Z, hZ⟩ := exists_isDensityProcess (𝓕 := 𝓕) hQP
  obtain ⟨L, K, hK, hL, hLc, hLm, h⟩ := hZ.exists_eq_mul_stochasticExp hPQ
  obtain ⟨C, hC, hCe⟩ := exists_isCadlagIncreasing_covariation_self hK hL hLc
  have h1 := (hZ.isLocalMartingale_iff_isPredictableBracket_neg hPQ hS hS0 hK hL hLc h).1 hSQ
  have h2 := h1.covariation_ae_eq hS.isLocalMartingale hS.adapted hS.cadlag hLm hL hLc hI hK
    ((hS.ae_continuous hSc).mono fun _ ↦ And.left)
  refine ⟨C, hC, ?_⟩
  filter_upwards [ae_lintegral_mul_variation_covariation_le hI hK hS.adapted hS.cadlag hL hLc hB hC
    h1.finiteVariation hBe hCe h2] with ω h3 T
  rw [← pathMeasure_variation_neg h1.finiteVariation hS.finiteVariation]
  exact h3 T

/-- **The structure condition, path by path.** Let `P` and `Q` be equivalent, let `S = S₀ + M + A`
be the canonical decomposition of `S` for `P`, and let the paths of `S` be continuous almost surely.
If `S` is a local martingale for `Q`, then on almost every path the variation of the drift `A` is
absolutely continuous with respect to `B = [M, M]`. -/
theorem ae_absolutelyContinuous_of_isLocalMartingale_of_continuous (hQP : Q ≪ P) (hPQ : P ≪ Q)
    (hS : IsCanonicalDecomposition 𝓕 P S M A)
    (hS0 : StronglyMeasurable[𝓕 0] (S 0)) (hSc : ∀ᵐ ω ∂P, Continuous (S · ω))
    (hSQ : IsLocalMartingale S 𝓕 Q) (hI : IsIntegralOperator 𝓕 P M I)
    (hB : IsCadlagIncreasing 𝓕 B) (hBe : ∀ᵐ ω ∂P, ∀ t, covariation I I M M t ω = B t ω) :
    ∀ᵐ ω ∂P, ∀ T, hS.finiteVariation.variation.pathMeasure T ω ≪ hB.pathMeasure T ω := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_mul_variation_le hQP hPQ hS hS0 hSc hSQ hI hB hBe
  filter_upwards [h] with ω h3 T
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have h4 := h3 T (s.indicator 1) 1 (measurable_one.indicator hs) measurable_one
  have h5 : ∫⁻ x, s.indicator (1 : ℝ≥0 → ℝ≥0∞) x ^ 2 ∂hB.pathMeasure T ω = 0 := by
    rw [← h0, ← lintegral_indicator_one hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h5, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h4
  simpa [lintegral_indicator_one hs] using h4

/-- **The structure condition: a continuous price has a market price of risk.** Let `P` and `Q` be
equivalent, let `S = S₀ + M + A` be the canonical decomposition of `S` for `P`, let the paths of `S`
be continuous almost surely, and let `B = [M, M]`. If `S` is a local martingale for `Q`, then there
is a predictable process `H` with `A_T = ∫₀ᵀ H d[M, M]` and `∫₀ᵀ H² d[M, M] < ∞` for all `T`, almost
surely. -/
theorem exists_eq_integral_of_isLocalMartingale_of_continuous (hQP : Q ≪ P) (hPQ : P ≪ Q)
    (hS : IsCanonicalDecomposition 𝓕 P S M A)
    (hS0 : StronglyMeasurable[𝓕 0] (S 0)) (hSc : ∀ᵐ ω ∂P, Continuous (S · ω))
    (hSQ : IsLocalMartingale S 𝓕 Q) (hI : IsIntegralOperator 𝓕 P M I)
    (hB : IsCadlagIncreasing 𝓕 B) (hBe : ∀ᵐ ω ∂P, ∀ t, covariation I I M M t ω = B t ω) :
    ∃ H : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] H ∧ ∀ᵐ ω ∂P, ∀ T,
      ∫⁻ s, ‖H (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure T ω < ∞ ∧
        A T ω = ∫ s, H (s, ω) ∂hB.pathMeasure T ω := by
  have hMc := (hS.ae_continuous hSc).mono fun _ ↦ And.left
  have hBc : ∀ᵐ ω ∂P, Continuous (B · ω) := by
    filter_upwards [hBe, hMc, hI.ae_continuous hMc
      (stronglyMeasurable_leftProcess hS.adapted hS.cadlag)
      (isLocallyBounded_leftProcess hS.adapted hS.cadlag)] with ω h1 h2 h3
    refine (continuous_congr h1).1 ?_
    simp only [covariation]
    fun_prop
  obtain ⟨B', hB', hBp, hBB⟩ := exists_isStronglyPredictable_of_ae_continuous hB hBc
  have hBm : ∀ᵐ ω ∂P, ∀ T, hB'.pathMeasure T ω = hB.pathMeasure T ω :=
    hBB.mono fun ω h T ↦ hB'.pathMeasure_congr T hB fun s _ ↦ h s
  obtain ⟨H, hH, h1⟩ := (hS.finiteVariation.absolutelyContinuous_iff_exists_density hS.predictable
    hB' hBp).1 (by
      filter_upwards [hBm, ae_absolutelyContinuous_of_isLocalMartingale_of_continuous hQP hPQ hS hS0
        hSc hSQ hI hB hBe] with ω h2 h3 T
      rw [h2]
      exact h3 T)
  obtain ⟨C, hC, h2⟩ := exists_lintegral_mul_variation_le hQP hPQ hS hS0 hSc hSQ hI hB hBe
  refine ⟨H, hH, ?_⟩
  filter_upwards [h1, h2, hBm] with ω h1 h2 h3 T
  obtain ⟨h4, h5⟩ := h1 T
  rw [h3] at h4 h5
  refine ⟨?_, h5⟩
  have hHm : Measurable fun s ↦ ‖H (s, ω)‖ₑ :=
    ((hH.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right).eNorm
  have hf (n : ℕ) : Measurable fun s ↦ min ‖H (s, ω)‖ₑ (n : ℝ≥0∞) := hHm.min measurable_const
  -- the inequality of Kunita and Watanabe for `|H| ∧ n` bounds `∫ (|H| ∧ n)² d[M, M]`
  have h6 (n : ℕ) : ∫⁻ s, min ‖H (s, ω)‖ₑ n ^ 2 ∂hB.pathMeasure T ω ≤ hC.pathMeasure T ω univ := by
    have h7 := h2 T _ 1 (hf n) measurable_one
    simp only [Pi.one_apply, mul_one, one_pow, lintegral_one] at h7
    rw [h4, lintegral_withDensity_eq_lintegral_mul _ hHm (hf n)] at h7
    set a := ∫⁻ s, min ‖H (s, ω)‖ₑ n ^ 2 ∂hB.pathMeasure T ω
    replace h7 : a ≤ _ := (lintegral_mono fun s ↦ (sq _).trans_le
      (mul_le_mul_left (min_le_left _ _) _)).trans h7
    have ha : a ≠ ∞ := ((lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le (min_le_right _ _)
      2).trans_lt (by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _))).ne
    rcases eq_or_ne a 0 with h8 | h8
    · exact h8.trans_le zero_le
    have h9 : a = a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add _ _ h8 ha]
      norm_num
    nth_rw 1 [h9] at h7
    exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 ((ENNReal.mul_le_mul_iff_right
      (by simp [h8, ha]) (by simp [h8, ha])).1 h7)
  refine (le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ ((hf n).pow_const 2).aemeasurable) (.of_forall fun s m n hmn ↦ ?_)
      (.of_forall fun s ↦ ?_)) h6).trans_lt (measure_lt_top _ _)
  · exact pow_le_pow_left₀ zero_le (min_le_min le_rfl (Nat.cast_le.2 hmn)) 2
  · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (r := ‖H (s, ω)‖ₑ) eNorm_ne_top
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn ↦ ?_)
    exact (congrArg (· ^ 2) (min_eq_left (hm.le.trans (Nat.cast_le.2 hn)))).symm

end Continuous

namespace Market

variable {ι : Type*} {M : Market ι Ω} {T : ℝ≥0} [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
  [M.𝓕.IsRightContinuous]

/-- **The pricing laws of a market, by the drift of its prices.** Let `Q` be a probability measure
equivalent to the physical one with the density process `Z = Z₀ ℰ(L)`, and let the deflated prices,
frozen at `T`, be càdlàg. Let the gain of each asset up to `T` have the canonical decomposition
`N i + A i` for the physical measure. Then `Q` makes all deflated prices local martingales up to `T`
if and only if `-A i` is the predictable bracket `⟨N i, L⟩` for every asset. -/
theorem mem_localPricingLaws_iff_isPredictableBracket (hQ : IsEquivProbMeasure M.P Q)
    (hZ : IsDensityProcess M.𝓕 M.P Q Z) (hK : IsIntegralOperator M.𝓕 M.P L K)
    (hL : StronglyAdapted M.𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂M.P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω)
    (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) {N A : ι → ℝ≥0 → Ω → ℝ}
    (hS : ∀ i, IsCanonicalDecomposition M.𝓕 M.P (M.priceGain T i) (N i) (A i)) :
    Q ∈ M.localPricingLaws T ↔ ∀ i, IsPredictableBracket M.𝓕 M.P (N i) L (-A i) := by
  have := hQ.isProb
  rw [mem_localPricingLaws_iff hc, and_iff_right hQ]
  exact forall_congr' fun i ↦ hZ.isLocalMartingale_iff_isPredictableBracket_neg hQ.ac' (hS i)
    (M.stronglyAdapted_priceGain T i 0) hK hL hLc h

/-- **The structure condition for a market.** Let the market have an equivalent local martingale
measure up to `T`, let the deflated price of the asset `i`, frozen at `T`, have continuous paths,
let `N + A` be the canonical decomposition of its gain for the physical measure, and let
`B = [N, N]`. Then there is a predictable process `H`, the market price of risk per unit of
variance, with `A_t = ∫₀ᵗ H d[N, N]` and `∫₀ᵗ H² d[N, N] < ∞` for all `t`, almost surely. -/
theorem exists_eq_integral_of_localPricingLaws_nonempty (hQ : (M.localPricingLaws T).Nonempty)
    {i : ι} (hc : ∀ ω, Continuous fun t ↦ M.deflated i (min t T) ω)
    (hS : IsCanonicalDecomposition M.𝓕 M.P (M.priceGain T i) N A)
    (hI : IsIntegralOperator M.𝓕 M.P N I) (hB : IsCadlagIncreasing M.𝓕 B)
    (hBe : ∀ᵐ ω ∂M.P, ∀ t, covariation I I N N t ω = B t ω) :
    ∃ H : ℝ≥0 × Ω → ℝ, StronglyMeasurable[M.𝓕.predictable] H ∧ ∀ᵐ ω ∂M.P, ∀ t,
      ∫⁻ s, ‖H (s, ω)‖ₑ ^ 2 ∂hB.pathMeasure t ω < ∞ ∧
        A t ω = ∫ s, H (s, ω) ∂hB.pathMeasure t ω := by
  obtain ⟨Q, hQ⟩ := hQ
  have := hQ.1.isProb
  exact exists_eq_integral_of_isLocalMartingale_of_continuous hQ.1.ac hQ.1.ac' hS
    (M.stronglyAdapted_priceGain T i 0) (.of_forall fun ω ↦ continuous_priceGain (hc ω))
    (isLocalMartingale_gain_of_mem_localPricingLaws hQ i fun ω ↦ (hc ω).isCadlag) hI hB hBe

omit [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P] [M.𝓕.IsRightContinuous] in
/-- **The density process of the numéraire measure.** Let `N` be a positive price whose ratio to the
numéraire `B` of the market, frozen at `T`, is a càdlàg martingale for `Q`, and let the initial
values `b₀` of `B` and `n₀` of `N` be constants. Then the density process of the numéraire measure
of `N` at the date `T` with respect to `Q` is `(N t · b₀) / (n₀ · B t)`, frozen at `T`. -/
theorem isDensityProcess_numeraireMeasure [IsFiniteMeasure Q] {N : ℝ≥0 → Ω → ℝ} {b₀ n₀ : ℝ}
    (hN : ∀ t ω, 0 < N t ω) (hB₀ : ∀ ω, M.numeraire 0 ω = b₀) (hN₀ : ∀ ω, N 0 ω = n₀)
    (hmart : Martingale (fun t ω ↦ N (min t T) ω / M.numeraire (min t T) ω) M.𝓕 Q)
    (hc : ∀ ω, IsCadlag fun t ↦ N (min t T) ω / M.numeraire (min t T) ω) :
    IsDensityProcess M.𝓕 Q (numeraireMeasure Q (M.numeraire T) (N T) b₀ n₀)
      fun t ω ↦ N (min t T) ω * b₀ / (n₀ * M.numeraire (min t T) ω) := by
  have h := isDensityProcess_min (martingale_numeraireDensity hmart b₀ n₀) (fun ω ↦ by
      convert (hc ω).const_smul (b₀ / n₀) using 2
      rw [Pi.smul_apply, smul_eq_mul]
      ring) (fun t ω ↦ div_nonneg (mul_nonneg (hN _ ω).le (hB₀ ω ▸ M.numeraire_pos 0 ω).le)
        (mul_nonneg (hN₀ ω ▸ hN 0 ω).le (M.numeraire_pos _ ω).le)) T
  simp only [min_self, min_assoc] at h
  exact h

end Market

end MathFinLib
