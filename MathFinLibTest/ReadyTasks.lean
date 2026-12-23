module

import MathFinLib

/-! Statements of the contributor tasks, elaborated once before they are posted. Not for main. -/

open MathFinLib MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology MeasureTheory

set_option autoImplicit false

theorem isGreatest_expectedShortfall_sum {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, Integrable id (μ i)) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IsGreatest {r | ∃ π : Measure (ι → ℝ), IsProbabilityMeasure π ∧
        (∀ i, π.map (fun x ↦ x i) = μ i) ∧ expectedShortfall (fun x ↦ ∑ i, x i) π α = r}
      (∑ i, expectedShortfall id (μ i) α) := by sorry

section Seller
variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : Submodule ℝ (Ω → ℝ)} {q : Ω → ℝ} {γ : ℝ}

theorem monotone_exponentialSellerPrice (hP : ∀ ω, 0 < P {ω}) (hq : q ∈ pricingProbVectorsForGains G)
    (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) : Monotone fun H ↦ exponentialSellerPrice P G H γ := by
  sorry

theorem convexOn_exponentialSellerPrice (hP : ∀ ω, 0 < P {ω})
    (hq : q ∈ pricingProbVectorsForGains G) (hpos : ∀ ω, 0 < q ω) (hγ : 0 < γ) :
    ConvexOn ℝ univ fun H ↦ exponentialSellerPrice P G H γ := by sorry
end Seller

theorem integral_cost_almgrenChrissPath_le {X₀ κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {X X' : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (X' t) t) (hX' : Continuous X') (h0 : X 0 = X₀) (h1 : X T = 0) :
    ∫ t in (0)..T, (deriv (almgrenChrissPath X₀ κ T) t ^ 2 + κ ^ 2 * almgrenChrissPath X₀ κ T t ^ 2)
      ≤ ∫ t in (0)..T, (X' t ^ 2 + κ ^ 2 * X t ^ 2) := by sorry

theorem cdf_le_cdf_iff_integral_monotone_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    (∀ x, cdf ν x ≤ cdf μ x) ↔
      ∀ u : ℝ → ℝ, Monotone u → (∃ C, ∀ x, |u x| ≤ C) → ∫ x, u x ∂μ ≤ ∫ x, u x ∂ν := by sorry

theorem convexOrder_of_callTransform_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) (h : ∀ K, callTransform μ K ≤ callTransform ν K) :
    ConvexOrder μ ν := by sorry

theorem IsWeakForwardFlow.eq_conv_gaussianReal {b v T : ℝ} (hv : 0 ≤ v) {ρ : ℝ → Measure ℝ}
    (hρ : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ) :
    ∀ s ∈ Set.Ioc (0 : ℝ) T, ρ s = ρ 0 ∗ gaussianReal (b * s) (v * s).toNNReal := by sorry

theorem distortionRisk_min_div_eq_expectedShortfall {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ℝ) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    distortionRisk (fun u ↦ min (u / (1 - α)) 1) P X = expectedShortfall X P α := by sorry

theorem hasNoSharpRises_rpow {γ : ℝ} (hγ : 0 < γ) : HasNoSharpRises fun x : ℝ ↦ x ^ γ := by sorry

theorem hasDerivWithinAt_callTransform_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) :
    HasDerivWithinAt (callTransform ρ) (-(1 - ρ.real {0})) (Set.Ioi 0) 0 := by sorry

theorem eqOn_levelTheta_of_expectedSpot_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) {L q : ℝ → ℝ}
    (hL : ContDiff ℝ 1 L) (hq : Continuous q) (a s : ℝ) (ha : 0 < a)
    (h : ∀ 𝕋 : ℝ≥0, ∫ ω, Real.exp (HullWhite.shortRate hB q a s (L 0) ha 𝕋 ω) ∂μ
      = Real.exp (L 𝕋)) :
    Set.EqOn q (levelTheta L a s) (Set.Ici 0) := by sorry

theorem iteratedDeriv_jumpDiffusionExponent_zero {b σ : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h : (0 : ℝ) ∈ interior (integrableExpSet id ν)) {n : ℕ} (hn : 3 ≤ n) :
    iteratedDeriv n (jumpDiffusionExponent b σ Λ ν) 0 = Λ * ∫ x, x ^ n ∂ν := by sorry

theorem JumpDiffusionProcess.hasPDF_mul_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h : MathFinLib.JumpDiffusionProcess P 𝓕 X b σ Λ ν) (hσ : σ ≠ 0)
    {t : ℝ≥0} (ht : 0 < t) {S : ℝ} (hS : 0 < S) :
    HasPDF (fun ω ↦ S * Real.exp (X t ω)) P volume := by sorry

theorem hasDerivAt_discounted_integral_bsTerminal_r {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {S σ τ r : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hτ : 0 < τ) :
    HasDerivAt (fun r ↦ Real.exp (-r * τ) * ∫ z, f (bsTerminal S r σ τ z) ∂gaussianReal 0 1)
      (Real.exp (-r * τ) * τ * ∫ z, (deriv f (bsTerminal S r σ τ z) * bsTerminal S r σ τ z
        - f (bsTerminal S r σ τ z)) ∂gaussianReal 0 1) r := by sorry

theorem hasDerivAt_integral_comp_add_gaussianReal_of_le_exp {p : ℝ → ℝ} (hp : Measurable p)
    {A B : ℝ} (hg : ∀ᵐ y, |p y| ≤ A * Real.exp (B * |y|)) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ u, p (x + u) ∂gaussianReal 0 1)
      (∫ u, u * p (x₀ + u) ∂gaussianReal 0 1) x₀ := by sorry

theorem condExp_latent_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}
    (hs : s ≠ 0) (hΘm : Measurable Θ) (hεm : ∀ i, Measurable (ε i))
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    P[Θ | MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ m + (n * a / (n * a + s) : ℝ) * ((∑ i, (Θ ω + ε i ω)) / n - m) := by sorry
