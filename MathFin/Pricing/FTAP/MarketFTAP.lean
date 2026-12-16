/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Pricing.ContinuousMarket
public import MathFin.Pricing.DiscreteMarket
public import MathFin.Probability.Martingales.Coordinates
public import MathFin.Pricing.Market

/-!
# The fundamental theorem of asset pricing for a market

A market with finitely many assets can be traded at the dates of a fixed finite grid.
The deflated asset vector along the grid is the traded process, and gains are the
martingale transform of that vector by the predictable vector of holdings.

The sampled market keeps the original asset index and quotes its prices in numéraire
units. Under joint no arbitrage, Dalang–Morton–Willinger supplies an equivalent
martingale measure for the vector of sampled prices. Coordinate projections turn it into a common pricing measure of
the sampled market. In the reverse direction the pricing measure has an equivalent
extension from the terminal information, under which the vector is a martingale.

## Main definitions

* `Market.deflatedVector`: the finite vector of prices in numéraire units.
* `Market.NoArbitrage`: absence of joint arbitrage at the dates of a monotone grid.
* `Market.onGrid`: the market traded at the dates of a grid, in numéraire units.

## Main results

* `Market.IsPricingMeasure.noArbitrage`: a pricing measure rules out arbitrage on every
  grid within its horizon.
* `Market.noArbitrage_iff_exists_isPricingMeasure`: joint grid no arbitrage is equivalent
  to a pricing measure of the sampled market on a probability space.
* `Market.noArbitrage_iff_exists_isPricingMeasure_of_finite`: the finite full-support
  reference-measure case.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2
* [R. C. Dalang, A. Morton, W. Willinger, *Equivalent martingale measures and no-arbitrage in
  stochastic securities market models*][DalangMortonWillinger1990], Theorems 2.9 and 3.3
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]

## Tags

fundamental theorem of asset pricing, no arbitrage, pricing measure, market, Harrison–Pliska,
Dalang–Morton–Willinger, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFin.Market

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The vector of the assets' prices in units of the numéraire. -/
noncomputable def deflatedVector [Fintype ι] (M : Market ι Ω) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ M.deflated i t ω

/-- The sampled market uses the deflated asset prices. The price at step `n` is the
price at the original date `t n` for `n ≤ N`, and prices are frozen at the last step. -/
noncomputable def onGrid (M : Market ι Ω) {t : ℕ → ℝ≥0} (ht : Monotone t) (N : ℕ) :
    Market ι Ω :=
  Contracts.DiscreteMarket.toMarket M.P (ContinuousMarket.sampledFiltration M.𝓕 ht)
    (fun i n ↦ M.deflated i (t n)) N fun i n _ ↦ M.stronglyAdapted_deflated i (t n)

/-- Sampling keeps the original prices in numéraire units at the integer grid steps. -/
@[simp] theorem onGrid_asset_natCast (M : Market ι Ω) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (N : ℕ) (i : ι) (n : ℕ) (ω : Ω) :
    (M.onGrid ht N).asset i n ω = M.deflated i (t (min n N)) ω := by
  simp [onGrid, Contracts.DiscreteMarket.toMarket, Contracts.DiscreteMarket.ofTimeChange]

/-- The sampled market is quoted in numéraire units. -/
@[simp] theorem onGrid_numeraire (M : Market ι Ω) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (N : ℕ) (s : ℝ≥0) (ω : Ω) : (M.onGrid ht N).numeraire s ω = 1 := rfl

variable [Fintype ι]

/-- A market has no arbitrage on the grid if every bounded predictable portfolio whose
discounted gain is nonnegative almost surely has zero gain almost surely. -/
def NoArbitrage (M : Market ι Ω) {t : ℕ → ℝ≥0} (ht : Monotone t) (N : ℕ) : Prop :=
  _root_.MathFin.NoArbitrage (ContinuousMarket.sampledFiltration M.𝓕 ht) M.P
    (fun n ↦ M.deflatedVector (t n)) N

variable {M : Market ι Ω} {t : ℕ → ℝ≥0} (ht : Monotone t) {N : ℕ}

/-- An equivalent probability prices the sampled market exactly when the vector of
sampled prices is a martingale under it. -/
theorem isPricingMeasure_onGrid_iff_of_isEquivProbMeasure {Q : Measure Ω}
    (hQP : IsEquivProbMeasure M.P Q) :
    (M.onGrid ht N).IsPricingMeasure N Q ↔ IsEMM (ContinuousMarket.sampledFiltration M.𝓕 ht)
      M.P (fun n ↦ M.deflatedVector (t n)) N Q := by
  refine (Contracts.DiscreteMarket.isPricingMeasure_toMarket_iff_of_isEquivProbMeasure
    (X := fun i n ↦ M.deflated i (t n)) (T := N)
    (hX := fun i n _ ↦ M.stronglyAdapted_deflated i (t n)) hQP).trans ?_
  exact ⟨fun h ↦ ⟨hQP, martingale_euclidean_iff.2 h⟩, fun h ↦
    martingale_euclidean_iff.1 h.martingale⟩

/-- A pricing measure of the sampled market rules out arbitrage on its grid. -/
theorem IsPricingMeasure.noArbitrage_onGrid [IsFiniteMeasure M.P] {Q : Measure Ω}
    (hQ : (M.onGrid ht N).IsPricingMeasure N Q) : M.NoArbitrage ht N := by
  have : IsFiniteMeasure (M.onGrid ht N).P := inferInstanceAs (IsFiniteMeasure M.P)
  obtain ⟨Q', hQ'P, hQ', -⟩ := hQ.exists_isEquivProbMeasure
  exact ((isPricingMeasure_onGrid_iff_of_isEquivProbMeasure (M := M) ht hQ'P).1 hQ').noArbitrage

/-- A pricing measure rules out arbitrage on every grid inside its horizon. -/
theorem IsPricingMeasure.noArbitrage [IsFiniteMeasure M.P] {T : ℝ≥0} {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q) (hT : t N ≤ T) : M.NoArbitrage ht N := by
  obtain ⟨Q', hQ'P, hQ', -⟩ := hQ.exists_isEquivProbMeasure
  have hEMM : IsEMM M.𝓕 M.P M.deflatedVector T Q' :=
    ⟨hQ'P, martingale_euclidean_iff.2 hQ'.martingale⟩
  exact (hEMM.sampled ht N hT).noArbitrage

private theorem exists_isPricingMeasure_onGrid_of_noArbitrage {P₀ : Measure Ω}
    (hP₀ : IsEquivProbMeasure M.P P₀) (hNA : M.NoArbitrage ht N) :
    ∃ Q, (M.onGrid ht N).IsPricingMeasure N Q := by
  have := hP₀.isProb
  have hNA₀ : _root_.MathFin.NoArbitrage (ContinuousMarket.sampledFiltration M.𝓕 ht)
      P₀ (fun n ↦ M.deflatedVector (t n)) N := fun φ hφ hb hg ↦
    hP₀.ac.ae_le (hNA φ hφ hb (hP₀.ac'.ae_le hg))
  obtain ⟨Q, hQ⟩ := (_root_.MathFin.noArbitrage_iff_exists_isEMM
    (fun n _ ↦ stronglyMeasurable_toLp_pi fun i ↦ M.stronglyAdapted_deflated i (t n))).1 hNA₀
  have hQP : IsEquivProbMeasure M.P Q :=
    ⟨hQ.isProb, hQ.ac.trans hP₀.ac, hP₀.ac'.trans hQ.ac'⟩
  exact ⟨Q, (isPricingMeasure_onGrid_iff_of_isEquivProbMeasure ht hQP).2
    ⟨hQP, hQ.martingale⟩⟩

/-- On a probability space a market with finitely many assets has no joint arbitrage on
a fixed grid exactly when the sampled market has a pricing measure. -/
theorem noArbitrage_iff_exists_isPricingMeasure [IsProbabilityMeasure M.P] :
    M.NoArbitrage ht N ↔ ∃ Q, (M.onGrid ht N).IsPricingMeasure N Q :=
  ⟨exists_isPricingMeasure_onGrid_of_noArbitrage ht
      (show IsEquivProbMeasure M.P M.P from ⟨inferInstance, .rfl, .rfl⟩),
    fun ⟨_, hQ⟩ ↦ hQ.noArbitrage_onGrid ht⟩

/-- A finite full-support reference measure can be normalized to apply the grid theorem. -/
theorem noArbitrage_iff_exists_isPricingMeasure_of_finite [Nonempty Ω] [IsFiniteMeasure M.P]
    (hP : ∀ ω, 0 < M.P {ω}) :
    M.NoArbitrage ht N ↔ ∃ Q, (M.onGrid ht N).IsPricingMeasure N Q := by
  refine ⟨fun hNA ↦ ?_, fun ⟨_, hQ⟩ ↦ hQ.noArbitrage_onGrid ht⟩
  have hmass : M.P Set.univ ≠ 0 :=
    ((hP (Classical.choice ‹Nonempty Ω›)).trans_le (measure_mono (Set.subset_univ _))).ne'
  let P₀ : Measure Ω := (M.P Set.univ)⁻¹ • M.P
  have hprob : IsProbabilityMeasure P₀ :=
    ⟨by simpa [P₀, smul_apply, smul_eq_mul] using ENNReal.inv_mul_cancel hmass (measure_ne_top _ _)⟩
  exact exists_isPricingMeasure_onGrid_of_noArbitrage ht
    ⟨hprob, Measure.smul_absolutelyContinuous,
      Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))⟩ hNA

end MathFin.Market
