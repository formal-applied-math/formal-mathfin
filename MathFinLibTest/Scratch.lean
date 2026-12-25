import MathFinLib.Probability.Brownian.SDE.VolterraGaussian
import MathFinLib.Probability.Brownian.SDE.VolterraPath
import MathFinLib.Probability.Brownian.SDE.VolterraExistence

namespace Scratch0

open MeasureTheory ProbabilityTheory MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

theorem volterra_fractional_constant_volatility {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι]
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {H : ℝ} (hH : 0 < H)
    (hH2 : H ≤ 1 / 2) {g : ℝ≥0 → ι → ℝ} (hg : Continuous g) (σ : ι → ℝ) :
    ∃ X : ℝ≥0 → Ω → ι → ℝ,
      (∀ T, IsVolterraSolution hB (convCoeff (fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2)) fun _ _ ↦ 0)
        (convCoeff (fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2)) fun _ _ i _ ↦ σ i) T
        (fun t _ ↦ g t) X) ∧
      ∀ t i, HasLaw (fun ω ↦ X t ω i)
        (gaussianReal (g t i) (σ i ^ 2 * ((t : ℝ) ^ (2 * H) / (2 * H))).toNNReal) μ :=
  exists_isVolterraSolution_rpow_const hB hBc h0 hH hH2 hg σ

end Scratch0

namespace Scratch1

open MeasureTheory Set MathFinLib.Volterra
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

theorem volterra_pathwise_lipschitz {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {p : ℝ≥0 → Ω → ℝ} {k : ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ → ℝ}
    (hk : Measurable k) (hki : ∀ T, IntegrableOn k (Ioc 0 T) timeMeasure)
    (hp : StronglyAdapted ℱ p) (hpc : ∀ ω, Continuous (p · ω))
    (hg : Continuous (Function.uncurry g))
    (hL : ∀ R : ℝ≥0, ∃ K, 0 ≤ K ∧ ∀ s ≤ R, ∀ a b, |g s a - g s b| ≤ K * |a - b|) :
    ∃ x : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ x ∧ (∀ ω, Continuous (x · ω)) ∧
      (∀ t ω, x t ω = p t ω + ∫ s in Ioc 0 t, k (t - s) * g s (x s ω) ∂timeMeasure) ∧
      ∀ ω, ∀ y : ℝ≥0 → ℝ, Continuous y →
        (∀ t, y t = p t ω + ∫ s in Ioc 0 t, k (t - s) * g s (y s) ∂timeMeasure) →
        ∀ t, y t = x t ω := by
  obtain ⟨x, hxa, hxc, hx⟩ := exists_stronglyAdapted_volterra hk hki hp hpc hg hL
  refine ⟨x, hxa, hxc, hx, fun ω y hy h t ↦ ?_⟩
  obtain ⟨K, hK, hKL⟩ := hL t
  exact eq_of_volterra hk hki hg hK hKL hy (hxc ω) (fun s _ ↦ h s) (fun s _ ↦ hx s ω) t le_rfl

end Scratch1

namespace Scratch2

open MeasureTheory ProbabilityTheory MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

theorem volterra_lipschitz_existence {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {K : ℝ≥0 → ℝ} {γ : ℝ}
    (hK : IsVolterraKernel K γ) {b : ℝ≥0 → (ι → ℝ) → ι → ℝ}
    {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} (hL : IsLipschitzCoeff b σ) {g : ℝ≥0 → ι → ℝ}
    (hg : Continuous g) :
    ∃ X : ℝ≥0 → Ω → ι → ℝ,
      (∀ T, IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T (fun t _ ↦ g t) X) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ q ∂μ ≤ M :=
  exists_isVolterraSolution_of_isLipschitzCoeff hB hBc h0 hK hL hg

end Scratch2

namespace Scratch3

open MeasureTheory ProbabilityTheory MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

theorem volterra_lipschitz_uniqueness {Ω ι J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {K : ℝ≥0 → ℝ}
    {b : ℝ≥0 → (ι → ℝ) → ι → ℝ} {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ}
    {g X Y : ℝ≥0 → Ω → ι → ℝ} (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hKm : Measurable K)
    (hK : ∫⁻ r in Set.Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞)
    (hL : ∃ L : ℝ≥0, ∀ t ≤ T, LipschitzWith L (b t) ∧ LipschitzWith L (σ t))
    (hX : IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T g X)
    (hY : IsVolterraSolution hB (convCoeff K b) (convCoeff K σ) T g Y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω :=
  hX.ae_forall_eq_of_lipschitzWith hBc hKm hK hL hY

end Scratch3
