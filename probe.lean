import MathFin.Models.BlackScholes.PayoffFlow
import MathFin.Probability.Gaussian.StandardNormal

open MeasureTheory ProbabilityTheory Set Real

namespace MathFin

-- (1) AffineMap construction for the terminal flow
example (c : ℝ) : ℝ →ᵃ[ℝ] ℝ := (c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap

example (c S : ℝ) : ((c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap) S = c * S := by
  simp [LinearMap.toAffineMap]

-- (2) dominated-loc lemma shape (hypotheses only, conclusion trivialized)
example (F : ℝ → ℝ → ℝ) (F' : ℝ → ℝ →L[ℝ] ℝ) (bound : ℝ → ℝ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ x ∈ Metric.ball x₀ δ, AEStronglyMeasurable (F x) (gaussianReal 0 1))
    (hFint : Integrable (F x₀) (gaussianReal 0 1))
    (hF' : AEStronglyMeasurable F' (gaussianReal 0 1))
    (hlip : ∀ᵐ a ∂(gaussianReal 0 1), ∀ x ∈ Metric.ball x₀ δ,
      |F x a - F x₀ a| ≤ bound a * |x - x₀|)
    (hb : Integrable bound (gaussianReal 0 1))
    (hd : ∀ᵐ a ∂(gaussianReal 0 1), HasFDerivAt (fun x ↦ F x a) (F' a) x₀) : True := by
  have := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (s := Metric.ball x₀ δ) (μ := gaussianReal 0 1) (F := F) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds x₀ hδ) hF hFint hF' hlip hb hd
  have h3 : HasDerivAt (fun x ↦ ∫ a, F x a ∂(gaussianReal 0 1))
      ((∫ a, F' a ∂(gaussianReal 0 1)) 1) x₀ := this.2.hasDerivAt
  have h4 : (∫ a, F' a ∂(gaussianReal 0 1)) 1
      = ∫ a, F' a 1 ∂(gaussianReal 0 1) :=
    ContinuousLinearMap.integral_apply this.1 1
  trivial

-- (3) gaussianReal singleton is null
example (z₀ : ℝ) : (gaussianReal (0 : ℝ) 1) {z₀} = 0 := by
  have hac := ProbabilityTheory.gaussianReal_absolutelyContinuous (μ := 0) (v := 1) (by simp)
  have hvs : (volume ({z₀} : Set ℝ)) = 0 := Real.volume_singleton
  exact hac hvs

-- (4) integral of an indicator against gaussianReal (real-valued)
example (a : ℝ) :
    ∫ z, (Set.Ioi a).indicator (fun _ ↦ (1:ℝ)) z ∂(gaussianReal 0 1)
      = (gaussianReal (0 : ℝ) 1).real (Set.Ioi a) := by
  exact MeasureTheory.integral_indicator_one measurableSet_Ioi

-- (5) per-z pathwise derivative of the discounted payoff, off the kink
example {S r σ τ K z : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    (hne : bsTerminal S r σ τ z ≠ K) :
    HasDerivAt
      (fun r' ↦ Real.exp (-(r' * τ)) * max (bsTerminal S r' σ τ z - K) 0)
      (Real.exp (-(r * τ)) * τ * K *
        (Set.Ioi (-bsd2 S K r σ τ)).indicator (fun _ ↦ (1:ℝ)) z) r := by
  sorry

-- (5a) the terminal price is a differentiable function of the rate
example {S r σ τ z : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun r' ↦ bsTerminal S r' σ τ z) (τ * bsTerminal S r σ τ z) r := by
  sorry

-- (5b) exercise region identification at equality
example {S K r σ τ z : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ)
    (h : bsTerminal S r σ τ z = K) : z = -bsd2 S K r σ τ := by
  sorry

-- (5c) the |e^s - 1| bound
example (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  sorry

end MathFin
