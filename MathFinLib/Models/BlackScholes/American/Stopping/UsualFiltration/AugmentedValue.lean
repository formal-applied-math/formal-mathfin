/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.Brownian.FiltrationExtension
public import
  MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.ClassicalSupermartingale

/-! # American values under right-continuous ambient-null augmentation

This extension stays inside the given ambient measurable space. It must not
be confused with completing that space by all subsets of null sets.

## Main definitions

* `StoppingRule.enlargeFiltration`: a stopping rule of `𝓕` read in a larger filtration `𝓖 ≥ 𝓕`, with
  the same exercise time and the same bound `T`.
* `brownianRightAugFiltration`: the right-continuous regularization of the raw Brownian filtration
  after adjoining the `gaussianLimit`-null ambient sets.
* `brownianRightAugAmericanPut`: the finite-horizon American put value of the constructed Brownian
  model, taken over the rules of `brownianRightAugFiltration`.

## Main results

* `americanPutValue_mono_filtration`: for a probability measure, `𝓕 ≤ 𝓖`, measurable `W` and
  `0 ≤ K`, `0 ≤ r`, `0 ≤ S`, the American put value over `𝓕`-rules is at most that over
  `𝓖`-rules.
* `brownianFiltration_le_rightAug`, `brownianRightAugFiltration_contains_null`: the raw Brownian
  filtration is contained in `brownianRightAugFiltration`, which contains every measurable
  `gaussianLimit`-null set at every time.
* `brownianClassicalCandidate_rightAug_supermartingale`: given a `DividendPutSolution` at the
  normalized rates, `0 ≤ K`, `0 ≤ r` and `0 < σ`, the classical candidate is a supermartingale
  for `brownianRightAugFiltration` under `gaussianLimit`.
* `brownianRightAugAmericanPut_eq_raw`: given such a `DividendPutSolution`, `0 < K`, `0 ≤ r`,
  `0 < σ` and `0 < S`, the right-augmented value equals `brownianAmericanPut`.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]
* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006],
  Ch. I

## Tags

filtration augmentation, right-continuous filtration, null sets, usual conditions, American value,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Stopping

open Set Filter MeasureTheory ProbabilityTheory Boundary
open scoped NNReal Topology
open MathFinLib.ItoLocalMartingale (nullAugmentation supermartingale_nullAugmentation)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The rule `θ` reread in a larger filtration `𝓖 ≥ 𝓕`: the same exercise time, still a
stopping time and still bounded by `T`. -/
def _root_.MathFinLib.StoppingRule.enlargeFiltration {𝓕 𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {T : ℝ≥0} (θ : StoppingRule 𝓕 T) (hFG : 𝓕 ≤ 𝓖) : StoppingRule 𝓖 T where
  time := θ.time
  stopping := fun t => hFG t _ (θ.stopping t)
  le_horizon := θ.le_horizon

theorem americanPutValue_mono_filtration {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ}
    {K r q σ S : ℝ} {T : ℝ≥0} (hFG : 𝓕 ≤ 𝓖)
    (hW : Measurable W.uncurry) (hK : 0 ≤ K) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    americanPutValue P 𝓕 W K r q σ S T ≤ americanPutValue P 𝓖 W K r q σ S T := by
  refine stoppingValue_le univ_nonempty fun θ _ ↦ ?_
  exact expectedReward_le_value hW hK hr hS (θ.enlargeFiltration hFG)

/-- The right-continuous regularization of the raw Brownian filtration after adjoining the
`gaussianLimit`-null ambient sets. -/
noncomputable def brownianRightAugFiltration :=
  (nullAugmentation brownianFiltration gaussianLimit).rightCont

theorem brownianFiltration_le_rightAug : brownianFiltration ≤ brownianRightAugFiltration :=
  le_trans le_sup_left (nullAugmentation brownianFiltration gaussianLimit).le_rightCont

instance brownianRightAugFiltration_isRightContinuous :
    brownianRightAugFiltration.IsRightContinuous :=
  inferInstanceAs
      ((nullAugmentation brownianFiltration gaussianLimit).rightCont.IsRightContinuous)

theorem brownianRightAugFiltration_contains_null {s : Set (ℝ≥0 → ℝ)}
    (hs : MeasurableSet s) (hnull : gaussianLimit s = 0) (t : ℝ≥0) :
    MeasurableSet[brownianRightAugFiltration t] s := by
  apply (nullAugmentation brownianFiltration gaussianLimit).le_rightCont t
  apply (show MathFinLib.ItoLocalMartingale.nullsAlg _ gaussianLimit ≤
    nullAugmentation brownianFiltration gaussianLimit t from le_sup_right)
  exact MeasurableSpace.measurableSet_generateFrom ⟨hs,hnull⟩

/-- The finite-horizon American put value of the constructed Brownian model, taken over the
rules of `brownianRightAugFiltration`. -/
noncomputable def brownianRightAugAmericanPut (K r q σ S : ℝ) (T : ℝ≥0) : ℝ :=
  americanPutValue gaussianLimit brownianRightAugFiltration brownian K r q σ S T

theorem brownianClassicalCandidate_rightAug_supermartingale {K r q σ S : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hσ : 0 < σ) (T : ℝ≥0) :
    Supermartingale (classicalCandidate brownian K r q σ S p T) brownianRightAugFiltration
        gaussianLimit := by
  apply bounded_continuous_supermartingale_rightCont
    (supermartingale_nullAugmentation
        (brownianClassicalCandidate_supermartingale hp.toPutEnvelope hp.putWaiting hK hr hσ T))
    (classicalCandidate_continuous hp.toPutEnvelope continuous_brownian T) (C := K)
  exact classicalCandidate_norm_le hp.toPutEnvelope brownian hK hr T

theorem brownianRightAugAmericanPut_eq_raw {K r q σ S : ℝ}
    {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hp : DividendPutSolution (normalizedRate r σ) (normalizedRate q σ) p b)
    (hK : 0 < K) (hr : 0 ≤ r) (hσ : 0 < σ) (hS : 0 < S) (T : ℝ≥0) :
    brownianRightAugAmericanPut K r q σ S T = brownianAmericanPut K r q σ S T := by
  apply le_antisymm
  · have hu := value_le_supermartingale_candidate measurable_brownian_uncurry hK.le hr hS.le
      (brownianClassicalCandidate_rightAug_supermartingale hp hK.le hr hσ T)
      (classicalCandidate_continuous hp.toPutEnvelope continuous_brownian T) (C := K)
      (classicalCandidate_norm_le hp.toPutEnvelope brownian hK.le hr T)
      (fun _ ht ω => classicalCandidate_dominates hp.toPutEnvelope brownian hK hS ht ω)
    rw [integral_congr_ae (classicalCandidate_initial isBrownianReal_brownian.eval_zero_ae_eq_zero
      K r q σ S p T)] at hu
    simp only [integral_const,probReal_univ,one_smul] at hu
    rw [brownian_price_identification hp hK hr hS hσ]
    convert! hu using 1
  · exact americanPutValue_mono_filtration brownianFiltration_le_rightAug
      measurable_brownian_uncurry hK.le hr hS.le

end MathFinLib.BlackScholes.AmericanPut.Stopping
