import MathFinLib.Models.LocalVol.Dupire

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib
open Dupire GyongyMimicry
open FilteredIto.CommonNoise (IsBrownianFamily)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Dupire's local-volatility formula (Bagaria ch. 9 Thm 9.5, zero rates): on a strike
window where the call surface is `C²` in strike and `C¹` in calendar time and `C_KK > 0`,
a lognormal-convention local volatility satisfies
`σloc(K)² = 2·∂_T C(t, K) / (K²·∂²_K C(t, K))` at every strike of the window with
`C_KK > 0`. -/
theorem dupire_local_vol_ratio
    {J : Type*} [Fintype J] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {δ : J → ℝ≥0 → Ω → ℝ}
    (h : IsBoundedItoProcess hB T X (fun _ _ ↦ 0) δ)
    (t : ℝ) (ht : 0 < t) (htT : Real.toNNReal t < T)
    {a b ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) {CK CKK : ℝ → ℝ} {Ct : ℝ → ℝ → ℝ}
    (hCK : ∀ K ∈ Ioo a b, HasDerivAt (callSurface μ X t) (CK K) K)
    (hCKK : ∀ K ∈ Ioo a b, HasDerivAt CK (CKK K) K)
    (hCKKc : ContinuousOn CKK (Ioo a b))
    (hCt : ∀ s ∈ Ioo (t - ε) (t + ε), ∀ K ∈ Ioo a b,
      HasDerivAt (fun s' => callSurface μ X s' K) (Ct s K) s)
    (hCtc : ContinuousOn (Function.uncurry Ct) (Ioo (t - ε) (t + ε) ×ˢ Ioo a b))
    {σloc : ℝ → ℝ} (hσc : ContinuousOn σloc (Ioo a b))
    (hσrep : ∀ᵐ ω ∂μ, X (Real.toNNReal t) ω ∈ Ioo a b →
      diffCoeffSq μ (reindexed X) (fun j ↦ reindexed (δ j)) t ω
        = σloc (X (Real.toNNReal t) ω) ^ 2 * X (Real.toNNReal t) ω ^ 2) :
    ∀ K ∈ Ioo a b, 0 < CKK K → σloc K ^ 2 = 2 * Ct t K / (K ^ 2 * CKK K) :=
  MathFinLib.Dupire.dupire_pointwise h t ht htT ha hε hCK hCKK hCKKc hCt hCtc hσc hσrep

end MathFinLib
