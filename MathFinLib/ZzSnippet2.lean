import MathFinLib.Models.LocalVol.DupireDiscounted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib
open Dupire GyongyMimicry
open FilteredIto.CommonNoise (IsBrownianFamily)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Dupire's formula in the rates form, on the discounted call surface
`C̃(s, K) = e^{-rs} 𝔼[(X_s − K)⁺]`, for a process whose Gyöngy drift is `r·x` above the window:
`σloc(K)² = (∂_T C̃ + r K ∂_K C̃) / (½ K² ∂²_K C̃)` at every strike of the window with
`C_KK > 0`. -/
theorem dupire_local_vol_discounted
    {J : Type*} [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {X β : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ}
    (h : IsBoundedItoProcess hB T X β δ)
    {afn : ℝ → ℝ → ℝ}
    (hafn : ∀ s, Measurable (afn s) ∧ ∀ ω, driftCoeff μ (reindexed X) (reindexed β) s ω
      = afn s (X (Real.toNNReal s) ω))
    (t : ℝ) (ht : 0 < t) (htT : Real.toNNReal t < T)
    {a b ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) {CK CKK : ℝ → ℝ} {Ct : ℝ → ℝ → ℝ}
    (hCK : ∀ K ∈ Ioo a b, HasDerivAt (callSurface μ X t) (CK K) K)
    (hCKK : ∀ K ∈ Ioo a b, HasDerivAt CK (CKK K) K)
    (hCKKc : ContinuousOn CKK (Ioo a b))
    (hCt : ∀ s ∈ Ioo (t - ε) (t + ε), ∀ K ∈ Ioo a b,
      HasDerivAt (fun s' => callSurface μ X s' K) (Ct s K) s)
    (hCtc : ContinuousOn (Function.uncurry Ct) (Ioo (t - ε) (t + ε) ×ˢ Ioo a b))
    {r : ℝ} (hlin : ∀ x, a < x → afn t x = r * x)
    {σloc : ℝ → ℝ} (hσc : ContinuousOn σloc (Ioo a b))
    (hσrep : ∀ᵐ ω ∂μ, X (Real.toNNReal t) ω ∈ Ioo a b →
      diffCoeffSq μ (reindexed X) (fun j ↦ reindexed (δ j)) t ω
        = σloc (X (Real.toNNReal t) ω) ^ 2 * X (Real.toNNReal t) ω ^ 2) :
    ∀ K ∈ Ioo a b, 0 < CKK K →
      σloc K ^ 2 =
        (deriv (fun s ↦ Real.exp (-(r * s)) * callSurface μ X s K) t
          + r * K * deriv (fun K' ↦ Real.exp (-(r * t)) * callSurface μ X t K') K)
        / (1 / 2 * K ^ 2 * deriv (fun K' ↦
            deriv (fun K'' ↦ Real.exp (-(r * t)) * callSurface μ X t K'') K') K) :=
  MathFinLib.Dupire.dupire_pointwise_discounted h hafn t ht htT ha hε hCK hCKK hCKKc hCt hCtc
    hlin hσc hσrep

end MathFinLib
