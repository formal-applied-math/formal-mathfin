import MathFinLib.Models.BlackScholes.PerpetualPowerStream

namespace S

open MathFinLib MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.Contracts.BlackScholes
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {m σ p x δ : ℝ}

theorem perpetual_power_of_geometric_brownian (hB : IsPreBrownianReal B μ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x)
    (hκ : p * m + p * (p - 1) * σ ^ 2 / 2 < δ) :
    Integrable (fun q : ℝ≥0 × Ω ↦ Real.exp (-(δ * q.1)) * gbmValue x m σ q.1 (B q.1 q.2) ^ p)
        ((timeMeasure.restrict (Ioi 0)).prod μ) ∧
      ∫ ω, (∫ t in Ioi 0, Real.exp (-(δ * t)) * gbmValue x m σ t (B t ω) ^ p ∂timeMeasure) ∂μ
        = x ^ p / (δ - (p * m + p * (p - 1) * σ ^ 2 / 2)) :=
  integral_discounted_rpow_geometricBrownian hB hBm hBc hx hκ

end S
