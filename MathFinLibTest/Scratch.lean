import MathFinLib.Probability.Brownian.SDE.HJBViscosity
import MathFinLib.Models.BlackScholes.PerpetualPowerStream

namespace S1

open MathFinLib MathFinLib.StochasticControl MathFinLib.StochasticControl.ControlProblem
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MeasureTheory Set Bornology
open scoped NNReal

variable {ι J A : Type*} [MeasurableSpace A] [Fintype ι] [Fintype J] [DecidableEq ι] [Nonempty A]
  {P : ControlProblem ι J A} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {x : ι → ℝ} {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}
  {δ C : ℝ} {K : ℝ≥0} {v : (ι → ℝ) → ℝ}

theorem hjb_value_unique_viscosity_solution
    (hv : P.IsStationarySupersolution δ v)
    (hsol : ∀ x, δ * v x ≤
      ⨆ a, P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) 0 x a)
    (hdom : P.domain = univ) (hC : ∀ x, |v x| ≤ C) (hδ : 0 < δ)
    (hb : ∀ a, LipschitzWith K (P.driftField 0 a))
    (hb₀ : BddAbove (range fun a ↦ ‖P.driftField 0 a 0‖))
    (hσ : ∀ a, LipschitzWith K (P.noiseField 0 a))
    (hσ₀ : BddAbove (range fun a ↦ ‖P.noiseField 0 a 0‖))
    (hf : UniformEquicontinuous (P.rewardField 0))
    (hf' : ∀ y, BddAbove (range fun a ↦ P.rewardField 0 a y))
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h : P.IsPerpetualControl hB 0 x u X)
    (hu : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2)
    (hJ : (P.discount δ).expectedReward μ 0 u X ≠ ⊥) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : IsViscositySolution
      (hjbOperator (P.driftField 0) (P.noiseField 0) (fun _ _ ↦ δ) (P.rewardField 0)) univ w)
    (hwb : IsBounded (range w)) :
    w = (fun y ↦ v y.ofLp) ∧
      IsGreatest {r | ∃ a Y, P.IsPerpetualControl hB 0 x a Y ∧
        r = (P.discount δ).expectedReward μ 0 a Y} (w (WithLp.toLp 2 x) : EReal) :=
  ⟨hv.eq_of_isViscositySolution hsol hdom hC hδ hb hb₀ hσ hσ₀ hf hf' hw hwb,
    hv.isGreatest_of_isViscositySolution hsol hdom hC hδ hb hb₀ hσ hσ₀ hf hf' hBc h hu hJ hw hwb⟩

end S1

namespace S2

open MathFinLib MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {m σ p x δ : ℝ}

theorem perpetual_power_of_geometric_brownian (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x)
    (hκ : p * m + p * (p - 1) * σ ^ 2 / 2 < δ) :
    Integrable (fun q : ℝ≥0 × Ω ↦ Real.exp (-(δ * q.1))
        * (x * Real.exp ((m - σ ^ 2 / 2) * q.1 + σ * (B q.1 q.2 - B 0 q.2))) ^ p)
        ((timeMeasure.restrict (Ioi 0)).prod μ) ∧
      ∫ ω, (∫ t in Ioi 0, Real.exp (-(δ * t))
          * (x * Real.exp ((m - σ ^ 2 / 2) * t + σ * (B t ω - B 0 ω))) ^ p ∂timeMeasure) ∂μ
        = x ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2)) :=
  integral_discounted_rpow_geometricBrownian hB hBc hx hκ

end S2
