/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Calibration to three marginals and a conditional mean

A joint law `Q` of `(X, V, Y)` is *calibrated* if `X`, `V`, `Y` have the given laws `μ`, `θ`, `ν`
and

  `E_Q[T(Y) | X, V] = s₁(X) + s₂(V)`,

where `T`, `s₁` and `s₂` take values in a finite-dimensional space. This is the form of the joint
calibration to the smiles of an index and of its volatility index: `X` and `Y` are the index at two
dates, `V` is the volatility index at the first one, and `T(Y)` consists of the index and its
logarithm (`Models/ModelFree/SpxVix`). With `V` constant and `T(Y) = Y`, `s₁(X) = X`, the calibrated
laws are the martingale couplings of two laws. The marginals are laws, so a problem is posed without
a reference probability; `Pricing/FTAP/Semistatic.lean` treats measures that are equivalent to a
given one.

A *semistatic portfolio* pays `f(X) + g(V) + h(Y)` and the gain `p(X, V) (T(Y) - S(X, V))` of a
dynamic position, `S = s₁ + s₂`. The portfolio is a system of *Schrödinger potentials* of `Q`
relative to a reference law `R` if `dQ/dR` is the exponential of its payoff.

An outcome is `ω = ((x, v), y)`: today's information first, then tomorrow's level.

## Main definitions

* `IsCoupling μ θ ν Q`: the three marginals of `Q`.
* `IsEquivProd R`: `R` has the null sets of some product measure.
* `CalibrationProblem`: marginals `μ`, `θ`, `ν` and maps `s₁`, `s₂`, `T` with a first moment.
* `CalibrationProblem.laws`: the calibrated laws.
* `CalibrationProblem.Nondegenerate`: the law of `T(Y)` is not carried by a hyperplane.
* `CalibrationProblem.gain`, `CalibrationProblem.payoff`: a dynamic position and a semistatic
  portfolio. `CalibrationProblem.boundedPayoffs` are those with bounded measurable parts.
* `CalibrationProblem.IsPotential`: Schrödinger potentials.
* `CalibrationProblem.dualValues`: the values of the dual problem.
* `CalibrationProblem.body`: the interior of the convex hull of the support of the law of `T(Y)`.
  `CalibrationProblem.IsInteriorX` and `CalibrationProblem.IsInteriorV` say that `S(X, V)` stays
  away from its boundary, for enough values of the other variable.
* `CalibrationProblem.IsTiltedReference`: a reference law with all exponential moments that differs
  from `R` by a factor `exp (-(w₁(X) + w₂(V) + w₃(Y)))`.
* `CalibrationProblem.IsApproximation`: sequences of potentials that converge almost everywhere.

## Main results

* `IsCoupling.integrable_X`, `IsCoupling.integral_X` and the same for `V` and `Y`: a function
  of one variable has the same integral under every coupling.
* `isCoupling_prod`: the product law is a coupling.
* `CalibrationProblem.integrable_payoff`: payoffs with integrable static part and bounded position
  are integrable under every coupling.

## References

* [M. Nutz and J. Wiesel, *On the martingale Schrödinger bridge between two
  distributions*][NutzWiesel2024]
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger bridges and optimal semistatic
  portfolios*][NutzWieselZhao2023]
* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024]

## Tags

calibration, prescribed marginals, conditional mean, Schrödinger potentials, semistatic portfolio,
MSC 60E05, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MathFinLib

/-! ### Couplings and product-like reference laws -/

variable {𝒳 𝒱 𝒴 E : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] [MeasurableSpace 𝒴]

/-- `Q` is a joint law of `(X, V, Y)` with the marginals `μ`, `θ`, `ν`. -/
structure IsCoupling (μ : Measure 𝒳) (θ : Measure 𝒱) (ν : Measure 𝒴)
    (Q : Measure ((𝒳 × 𝒱) × 𝒴)) : Prop where
  map_X : Q.map (fun ω ↦ ω.1.1) = μ
  map_V : Q.map (fun ω ↦ ω.1.2) = θ
  map_Y : Q.map (fun ω ↦ ω.2) = ν

/-- The reference law `R` has the same null sets as a product measure, for instance because it has
a positive density with respect to Lebesgue measure. The factors need not be the marginals of the
calibration problem. Nutz, Wiesel and Zhao make this assumption on the reference law in their second
main result. -/
def IsEquivProd (R : Measure ((𝒳 × 𝒱) × 𝒴)) : Prop :=
  ∃ (ρ₁ : Measure 𝒳) (ρ₂ : Measure 𝒱) (ρ₃ : Measure 𝒴), SigmaFinite ρ₁ ∧ SigmaFinite ρ₂ ∧
    SigmaFinite ρ₃ ∧ R ≪ (ρ₁.prod ρ₂).prod ρ₃ ∧ (ρ₁.prod ρ₂).prod ρ₃ ≪ R

namespace IsCoupling

variable {μ : Measure 𝒳} {θ : Measure 𝒱} {ν : Measure 𝒴} {Q : Measure ((𝒳 × 𝒱) × 𝒴)}
  {F : Type*} [NormedAddCommGroup F]

theorem measurePreserving_X (h : IsCoupling μ θ ν Q) :
    MeasurePreserving (fun ω : (𝒳 × 𝒱) × 𝒴 ↦ ω.1.1) Q μ := ⟨by fun_prop, h.map_X⟩

theorem measurePreserving_V (h : IsCoupling μ θ ν Q) :
    MeasurePreserving (fun ω : (𝒳 × 𝒱) × 𝒴 ↦ ω.1.2) Q θ := ⟨by fun_prop, h.map_V⟩

theorem measurePreserving_Y (h : IsCoupling μ θ ν Q) :
    MeasurePreserving (fun ω : (𝒳 × 𝒱) × 𝒴 ↦ ω.2) Q ν := ⟨by fun_prop, h.map_Y⟩

theorem isProbabilityMeasure [IsProbabilityMeasure ν] (h : IsCoupling μ θ ν Q) :
    IsProbabilityMeasure Q := by
  have : IsProbabilityMeasure (Q.map fun ω ↦ ω.2) := h.map_Y ▸ inferInstance
  exact Measure.isProbabilityMeasure_of_map (f := fun ω : (𝒳 × 𝒱) × 𝒴 ↦ ω.2) (by fun_prop)

theorem integrable_X (h : IsCoupling μ θ ν Q) {f : 𝒳 → F} (hf : Integrable f μ) :
    Integrable (fun ω ↦ f ω.1.1) Q := h.measurePreserving_X.integrable_comp_of_integrable hf

theorem integrable_V (h : IsCoupling μ θ ν Q) {g : 𝒱 → F} (hg : Integrable g θ) :
    Integrable (fun ω ↦ g ω.1.2) Q := h.measurePreserving_V.integrable_comp_of_integrable hg

theorem integrable_Y (h : IsCoupling μ θ ν Q) {k : 𝒴 → F} (hk : Integrable k ν) :
    Integrable (fun ω ↦ k ω.2) Q := h.measurePreserving_Y.integrable_comp_of_integrable hk

variable [NormedSpace ℝ F]

theorem integral_X (h : IsCoupling μ θ ν Q) {f : 𝒳 → F} (hf : AEStronglyMeasurable f μ) :
    ∫ ω, f ω.1.1 ∂Q = ∫ x, f x ∂μ := by
  rw [← h.map_X] at hf ⊢
  exact (integral_map (by fun_prop) hf).symm

theorem integral_V (h : IsCoupling μ θ ν Q) {g : 𝒱 → F} (hg : AEStronglyMeasurable g θ) :
    ∫ ω, g ω.1.2 ∂Q = ∫ v, g v ∂θ := by
  rw [← h.map_V] at hg ⊢
  exact (integral_map (by fun_prop) hg).symm

theorem integral_Y (h : IsCoupling μ θ ν Q) {k : 𝒴 → F} (hk : AEStronglyMeasurable k ν) :
    ∫ ω, k ω.2 ∂Q = ∫ y, k y ∂ν := by
  rw [← h.map_Y] at hk ⊢
  exact (integral_map (by fun_prop) hk).symm

end IsCoupling

/-- The product of the marginals is a coupling. -/
theorem isCoupling_prod (μ : Measure 𝒳) (θ : Measure 𝒱) (ν : Measure 𝒴) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure θ] [IsProbabilityMeasure ν] : IsCoupling μ θ ν ((μ.prod θ).prod ν) where
  map_X := (measurePreserving_fst.comp measurePreserving_fst).map_eq
  map_V := (measurePreserving_snd.comp measurePreserving_fst).map_eq
  map_Y := measurePreserving_snd.map_eq

/-- A product law has the null sets of a product law. -/
theorem isEquivProd_prod (μ : Measure 𝒳) (θ : Measure 𝒱) (ν : Measure 𝒴) [SigmaFinite μ]
    [SigmaFinite θ] [SigmaFinite ν] : IsEquivProd ((μ.prod θ).prod ν) :=
  ⟨μ, θ, ν, inferInstance, inferInstance, inferInstance, .rfl, .rfl⟩
/-! ### Calibration to three marginals and a conditional mean -/

section Problem

variable [NormedAddCommGroup E] [MeasurableSpace E]

/-- The data of a calibration problem: the laws `μ`, `θ`, `ν` of `X`, `V`, `Y`, and measurable maps
with a first moment. The condition is that `T(Y)` has conditional mean `s₁(X) + s₂(V)` given
`(X, V)`. -/
structure CalibrationProblem (𝒳 𝒱 𝒴 E : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒱]
    [MeasurableSpace 𝒴] [NormedAddCommGroup E] [MeasurableSpace E] where
  /-- The law of `X`. -/
  μ : Measure 𝒳
  /-- The law of `V`. -/
  θ : Measure 𝒱
  /-- The law of `Y`. -/
  ν : Measure 𝒴
  /-- The part of the conditional mean that depends on `X`. -/
  s₁ : 𝒳 → E
  /-- The part of the conditional mean that depends on `V`. -/
  s₂ : 𝒱 → E
  /-- The quantity whose conditional mean is prescribed. -/
  T : 𝒴 → E
  [isProbabilityMeasure_μ : IsProbabilityMeasure μ]
  [isProbabilityMeasure_θ : IsProbabilityMeasure θ]
  [isProbabilityMeasure_ν : IsProbabilityMeasure ν]
  measurable_s₁ : Measurable s₁
  measurable_s₂ : Measurable s₂
  measurable_T : Measurable T
  integrable_s₁ : Integrable s₁ μ
  integrable_s₂ : Integrable s₂ θ
  integrable_T : Integrable T ν

namespace CalibrationProblem

attribute [instance] isProbabilityMeasure_μ isProbabilityMeasure_θ isProbabilityMeasure_ν

variable (C : CalibrationProblem 𝒳 𝒱 𝒴 E)

/-- The prescribed conditional mean `S(x, v) = s₁(x) + s₂(v)`. -/
def S (z : 𝒳 × 𝒱) : E := C.s₁ z.1 + C.s₂ z.2

/-- The law under which `X`, `V` and `Y` are independent, with the given marginals. -/
noncomputable def prior : Measure ((𝒳 × 𝒱) × 𝒴) := (C.μ.prod C.θ).prod C.ν

variable [NormedSpace ℝ E]

/-- The calibrated laws: they have the given marginals, and on every event that is known from
`(X, V)` the mean of `T(Y)` is the mean of `S(X, V)`. -/
def laws : Set (Measure ((𝒳 × 𝒱) × 𝒴)) :=
  {Q | IsCoupling C.μ C.θ C.ν Q ∧ ∀ A : Set (𝒳 × 𝒱), MeasurableSet A →
    ∫ ω in Prod.fst ⁻¹' A, (C.T ω.2 - C.S ω.1) ∂Q = 0}

/-- No non-zero affine function vanishes along `T`, up to a null set of the law of `Y`. In the plane
this says that `T(Y)` is not carried by a line. -/
def Nondegenerate : Prop := ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂C.ν, A (C.T y) = 0) → A = 0

/-- The gain of the dynamic position `p(X, V)` in `T(Y) - S(X, V)`. -/
def gain (p : 𝒳 × 𝒱 → E →L[ℝ] ℝ) (ω : (𝒳 × 𝒱) × 𝒴) : ℝ := p ω.1 (C.T ω.2 - C.S ω.1)

/-- The static payoffs `f(X)`, `g(V)`, `h(Y)` plus the dynamic gain. -/
def payoff (f : 𝒳 → ℝ) (g : 𝒱 → ℝ) (h : 𝒴 → ℝ) (p : 𝒳 × 𝒱 → E →L[ℝ] ℝ)
    (ω : (𝒳 × 𝒱) × 𝒴) : ℝ :=
  f ω.1.1 + g ω.1.2 + h ω.2 + C.gain p ω

/-- `(f, g, h, p)` are *Schrödinger potentials* of `Q` relative to `R`: they are measurable, and
`dQ/dR = exp (f(X) + g(V) + h(Y) + p(X, V) (T(Y) - S(X, V)))`.

The equality holds almost surely for `μ ⊗ θ ⊗ ν`. If `R` is equivalent to this product, that is
`R`-almost surely. If `R` charges more, a calibrated law that is absolutely continuous with respect
to `R` does not charge the rest, so nothing is lost. The equality is one between densities and not
between logarithms: the potentials are finite, so the density must be positive. -/
structure IsPotential (R Q : Measure ((𝒳 × 𝒱) × 𝒴)) (f : 𝒳 → ℝ) (g : 𝒱 → ℝ) (h : 𝒴 → ℝ)
    (p : 𝒳 × 𝒱 → E →L[ℝ] ℝ) : Prop where
  measurable_f : Measurable f
  measurable_g : Measurable g
  measurable_h : Measurable h
  measurable_p : Measurable p
  rnDeriv_eq : Q.rnDeriv R =ᵐ[C.prior] fun ω ↦ ENNReal.ofReal (Real.exp (C.payoff f g h p ω))

/-- The values of the dual problem: `∫ f dμ + ∫ g dθ + ∫ h dν - log ∫ exp (payoff) dR` for
integrable static payoffs and a dynamic position whose gain is integrable under `Q`. Strategies for
which the exponential is not `R`-integrable have the value `-∞` and are left out. The set is larger
than that of Nutz and Wiesel, who ask for an integrable gain under every calibrated law of finite
entropy, so its largest value is a stronger statement. -/
noncomputable def dualValues (R Q : Measure ((𝒳 × 𝒱) × 𝒴)) : Set ℝ :=
  {c | ∃ (f : 𝒳 → ℝ) (g : 𝒱 → ℝ) (h : 𝒴 → ℝ) (p : 𝒳 × 𝒱 → E →L[ℝ] ℝ), Measurable p ∧
    Integrable f C.μ ∧ Integrable g C.θ ∧ Integrable h C.ν ∧ Integrable (C.gain p) Q ∧
    Integrable (fun ω ↦ Real.exp (C.payoff f g h p ω)) R ∧
    c = ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν
      - Real.log (∫ ω, Real.exp (C.payoff f g h p ω) ∂R)}

/-- The interior of the convex hull of the support of the law of `T(Y)`. If some calibrated law is
equivalent to `μ ⊗ θ ⊗ ν`, then `S(X, V)` lies in it almost surely. -/
noncomputable def body : Set E := interior (convexHull ℝ (C.ν.map C.T).support)

/-- For a set of values `v` of positive probability, `S(X, v)` stays in a compact subset of
`C.body`. This is what makes the potential `f` integrable. -/
def IsInteriorX : Prop :=
  ∃ B, MeasurableSet B ∧ 0 < C.θ B ∧ ∃ N, IsCompact N ∧ N ⊆ C.body ∧
    ∀ᵐ x ∂C.μ, ∀ v ∈ B, C.S (x, v) ∈ N

/-- For a set of values `x` of positive probability, `S(x, V)` stays in a compact subset of
`C.body`. This is what makes the potential `g` integrable. -/
def IsInteriorV : Prop :=
  ∃ A, MeasurableSet A ∧ 0 < C.μ A ∧ ∃ N, IsCompact N ∧ N ⊆ C.body ∧
    ∀ x ∈ A, ∀ᵐ v ∂C.θ, C.S (x, v) ∈ N

end CalibrationProblem

end Problem

/-! ### Integrability and measurability -/

namespace CalibrationProblem

variable [NormedAddCommGroup E] [MeasurableSpace E] (C : CalibrationProblem 𝒳 𝒱 𝒴 E)

instance : IsProbabilityMeasure C.prior := by unfold prior; infer_instance

theorem isCoupling_prior : IsCoupling C.μ C.θ C.ν C.prior := isCoupling_prod _ _ _

theorem measurable_S [BorelSpace E] [SecondCountableTopology E] : Measurable C.S :=
  (C.measurable_s₁.comp measurable_fst).add (C.measurable_s₂.comp measurable_snd)

/-- The size of an outcome. It bounds every test function up to a constant factor. -/
def size (ω : (𝒳 × 𝒱) × 𝒴) : ℝ := ‖C.s₁ ω.1.1‖ + ‖C.s₂ ω.1.2‖ + ‖C.T ω.2‖

theorem size_nonneg (ω : (𝒳 × 𝒱) × 𝒴) : 0 ≤ C.size ω := by unfold size; positivity

theorem measurable_size [OpensMeasurableSpace E] : Measurable C.size :=
  ((C.measurable_s₁.norm.comp (by fun_prop)).add (C.measurable_s₂.norm.comp (by fun_prop))).add
    (C.measurable_T.norm.comp measurable_snd)

theorem integrable_size {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : IsCoupling C.μ C.θ C.ν Q) :
    Integrable C.size Q :=
  ((hQ.integrable_X C.integrable_s₁.norm).add (hQ.integrable_V C.integrable_s₂.norm)).add
    (hQ.integrable_Y C.integrable_T.norm)

theorem norm_T_sub_S_le (ω : (𝒳 × 𝒱) × 𝒴) : ‖C.T ω.2 - C.S ω.1‖ ≤ C.size ω := by
  have h1 := norm_sub_le (C.T ω.2) (C.S ω.1)
  have h2 := norm_add_le (C.s₁ ω.1.1) (C.s₂ ω.1.2)
  unfold size
  unfold S at h1 ⊢
  linarith

variable [NormedSpace ℝ E]

theorem isProbabilityMeasure_of_mem_laws {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : Q ∈ C.laws) :
    IsProbabilityMeasure Q := hQ.1.isProbabilityMeasure

theorem abs_gain_le (p : 𝒳 × 𝒱 → E →L[ℝ] ℝ) (ω : (𝒳 × 𝒱) × 𝒴) :
    |C.gain p ω| ≤ ‖p ω.1‖ * C.size ω :=
  ((p ω.1).le_opNorm _).trans (mul_le_mul_of_nonneg_left (C.norm_T_sub_S_le ω) (norm_nonneg _))

section Measurability

variable [BorelSpace E] [FiniteDimensional ℝ E]

theorem measurable_gain {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (hp : Measurable p) : Measurable (C.gain p) := by
  have := FiniteDimensional.proper_real E
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.measurable.comp
    ((hp.comp measurable_fst).prodMk
      ((C.measurable_T.comp measurable_snd).sub (C.measurable_S.comp measurable_fst)))

theorem measurable_payoff {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {h : 𝒴 → ℝ} {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hp : Measurable p) :
    Measurable (C.payoff f g h p) := by
  have := C.measurable_gain hp
  unfold payoff
  fun_prop

/-- The gain of a bounded position is integrable under every coupling. -/
theorem integrable_gain {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : IsCoupling C.μ C.θ C.ν Q)
    {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (hp : Measurable p) (hb : ∃ K, ∀ z, ‖p z‖ ≤ K) :
    Integrable (C.gain p) Q := by
  obtain ⟨K, hK⟩ := hb
  refine ((C.integrable_size hQ).const_mul K).mono' (C.measurable_gain hp).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (C.abs_gain_le p ω).trans ?_)
  exact mul_le_mul_of_nonneg_right (hK _) (C.size_nonneg ω)

/-- A payoff with integrable static part and a bounded position is integrable under every
coupling. -/
theorem integrable_payoff {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : IsCoupling C.μ C.θ C.ν Q)
    {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {h : 𝒴 → ℝ} {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (hf : Integrable f C.μ)
    (hg : Integrable g C.θ) (hh : Integrable h C.ν) (hp : Measurable p)
    (hb : ∃ K, ∀ z, ‖p z‖ ≤ K) : Integrable (C.payoff f g h p) Q :=
  (((hQ.integrable_X hf).add (hQ.integrable_V hg)).add (hQ.integrable_Y hh)).add
    (C.integrable_gain hQ hp hb)

end Measurability

/-! ### Bounded payoffs -/

/-- `f`, `g`, `h`, `p` are measurable and bounded. -/
structure IsBoundedStrategy (f : 𝒳 → ℝ) (g : 𝒱 → ℝ) (h : 𝒴 → ℝ)
    (p : 𝒳 × 𝒱 → E →L[ℝ] ℝ) : Prop where
  measurable_f : Measurable f
  measurable_g : Measurable g
  measurable_h : Measurable h
  measurable_p : Measurable p
  bounded_f : ∃ K, ∀ x, |f x| ≤ K
  bounded_g : ∃ K, ∀ v, |g v| ≤ K
  bounded_h : ∃ K, ∀ y, |h y| ≤ K
  bounded_p : ∃ K, ∀ z, ‖p z‖ ≤ K

/-- The payoffs of bounded strategies. All test functions are of this kind. -/
def boundedPayoffs [FiniteDimensional ℝ E] : Submodule ℝ ((𝒳 × 𝒱) × 𝒴 → ℝ) where
  carrier := {φ | ∃ f g h p, IsBoundedStrategy f g h p ∧ φ = C.payoff f g h p}
  zero_mem' := ⟨0, 0, 0, 0, ⟨measurable_const, measurable_const, measurable_const,
    measurable_const, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩, by
      ext ω; simp [payoff, gain]⟩
  add_mem' := by
    rintro _ _ ⟨f, g, h, p, H, rfl⟩ ⟨f', g', h', p', H', rfl⟩
    obtain ⟨a, ha⟩ := H.bounded_f
    obtain ⟨b, hb⟩ := H.bounded_g
    obtain ⟨c, hc⟩ := H.bounded_h
    obtain ⟨d, hd⟩ := H.bounded_p
    obtain ⟨a', ha'⟩ := H'.bounded_f
    obtain ⟨b', hb'⟩ := H'.bounded_g
    obtain ⟨c', hc'⟩ := H'.bounded_h
    obtain ⟨d', hd'⟩ := H'.bounded_p
    refine ⟨f + f', g + g', h + h', p + p', ⟨H.measurable_f.add H'.measurable_f,
      H.measurable_g.add H'.measurable_g, H.measurable_h.add H'.measurable_h,
      H.measurable_p.add H'.measurable_p,
      ⟨a + a', fun x ↦ (abs_add_le _ _).trans (add_le_add (ha x) (ha' x))⟩,
      ⟨b + b', fun x ↦ (abs_add_le _ _).trans (add_le_add (hb x) (hb' x))⟩,
      ⟨c + c', fun x ↦ (abs_add_le _ _).trans (add_le_add (hc x) (hc' x))⟩,
      ⟨d + d', fun x ↦ (norm_add_le _ _).trans (add_le_add (hd x) (hd' x))⟩⟩, ?_⟩
    ext ω
    simp only [payoff, gain, Pi.add_apply, add_apply]
    ring
  smul_mem' := by
    rintro r _ ⟨f, g, h, p, H, rfl⟩
    obtain ⟨a, ha⟩ := H.bounded_f
    obtain ⟨b, hb⟩ := H.bounded_g
    obtain ⟨c, hc⟩ := H.bounded_h
    obtain ⟨d, hd⟩ := H.bounded_p
    refine ⟨r • f, r • g, r • h, r • p, ⟨H.measurable_f.const_smul r, H.measurable_g.const_smul r,
      H.measurable_h.const_smul r, H.measurable_p.const_smul r,
      ⟨|r| * a, fun x ↦ ?_⟩, ⟨|r| * b, fun x ↦ ?_⟩, ⟨|r| * c, fun x ↦ ?_⟩,
      ⟨|r| * d, fun x ↦ ?_⟩⟩, ?_⟩
    · simpa [abs_mul] using mul_le_mul_of_nonneg_left (ha x) (abs_nonneg r)
    · simpa [abs_mul] using mul_le_mul_of_nonneg_left (hb x) (abs_nonneg r)
    · simpa [abs_mul] using mul_le_mul_of_nonneg_left (hc x) (abs_nonneg r)
    · simpa [norm_smul] using mul_le_mul_of_nonneg_left (hd x) (abs_nonneg r)
    · ext ω
      simp only [payoff, gain, Pi.smul_apply, smul_apply, smul_eq_mul]
      ring

section BoundedPayoffs

variable [BorelSpace E] [FiniteDimensional ℝ E] {φ : (𝒳 × 𝒱) × 𝒴 → ℝ}

omit [BorelSpace E] in
theorem const_mem_boundedPayoffs (c : ℝ) : (fun _ ↦ c) ∈ C.boundedPayoffs :=
  ⟨fun _ ↦ c, 0, 0, 0, ⟨measurable_const, measurable_const, measurable_const, measurable_const,
    ⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩, by
      ext ω; simp [payoff, gain]⟩

theorem measurable_of_mem_boundedPayoffs (hφ : φ ∈ C.boundedPayoffs) : Measurable φ := by
  obtain ⟨f, g, h, p, H, rfl⟩ := hφ
  exact C.measurable_payoff H.measurable_f H.measurable_g H.measurable_h H.measurable_p

omit [BorelSpace E] in
/-- A bounded payoff grows at most like `1 + size`. -/
theorem abs_le_of_mem_boundedPayoffs (hφ : φ ∈ C.boundedPayoffs) :
    ∃ K, ∀ ω, |φ ω| ≤ K * (1 + C.size ω) := by
  obtain ⟨f, g, h, p, H, rfl⟩ := hφ
  obtain ⟨a, ha⟩ := H.bounded_f
  obtain ⟨b, hb⟩ := H.bounded_g
  obtain ⟨c, hc⟩ := H.bounded_h
  obtain ⟨d, hd⟩ := H.bounded_p
  refine ⟨max (a + b + c) d, fun ω ↦ ?_⟩
  have h0 := C.size_nonneg ω
  have h1 := (C.abs_gain_le p ω).trans (mul_le_mul_of_nonneg_right (hd _) h0)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (a + b + c) d) h0
  have h3 := le_max_left (a + b + c) d
  have h4 := abs_add_le (f ω.1.1 + g ω.1.2 + h ω.2) (C.gain p ω)
  have h5 := abs_add_three (f ω.1.1) (g ω.1.2) (h ω.2)
  rw [payoff]
  linarith [ha ω.1.1, hb ω.1.2, hc ω.2]

end BoundedPayoffs

/-! ### Tilted reference laws and approximating potentials -/

/-- `R'` is a reference law with all exponential moments of `size`. It has the null sets of the
product law `μ ⊗ θ ⊗ ν`, and there its density with respect to `R` is
`exp (-(w₁(X) + w₂(V) + w₃(Y)))` with integrable `w₁`, `w₂`, `w₃`. -/
structure IsTiltedReference (R R' : Measure ((𝒳 × 𝒱) × 𝒴)) (w₁ : 𝒳 → ℝ) (w₂ : 𝒱 → ℝ)
    (w₃ : 𝒴 → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure R'
  ac_prior : R' ≪ C.prior
  prior_ac : C.prior ≪ R'
  measurable_w₁ : Measurable w₁
  measurable_w₂ : Measurable w₂
  measurable_w₃ : Measurable w₃
  integrable_w₁ : Integrable w₁ C.μ
  integrable_w₂ : Integrable w₂ C.θ
  integrable_w₃ : Integrable w₃ C.ν
  rnDeriv_eq : R'.rnDeriv R =ᵐ[C.prior] fun ω ↦
    ENNReal.ofReal (Real.exp (-(w₁ ω.1.1 + w₂ ω.1.2 + w₃ ω.2)))
  integrable_exp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * C.size ω)) R'

/-- Sequences of potentials that converge almost everywhere to finite limits `f'`, `g'`, `h'`, `p'`.
The static parts are integrable and the positions bounded for each `n`, not uniformly. Uniform in
`n` are only two bounds on the whole payoff: the sum of the three prices is not negative, and the
positive part of the payoff has bounded mean under the product law. -/
structure IsApproximation (f : ℕ → 𝒳 → ℝ) (g : ℕ → 𝒱 → ℝ) (h : ℕ → 𝒴 → ℝ)
    (p : ℕ → 𝒳 × 𝒱 → E →L[ℝ] ℝ) (f' : 𝒳 → ℝ) (g' : 𝒱 → ℝ) (h' : 𝒴 → ℝ)
    (p' : 𝒳 × 𝒱 → E →L[ℝ] ℝ) : Prop where
  measurable_f (n : ℕ) : Measurable (f n)
  measurable_g (n : ℕ) : Measurable (g n)
  measurable_h (n : ℕ) : Measurable (h n)
  measurable_p (n : ℕ) : Measurable (p n)
  integrable_f (n : ℕ) : Integrable (f n) C.μ
  integrable_g (n : ℕ) : Integrable (g n) C.θ
  integrable_h (n : ℕ) : Integrable (h n) C.ν
  bounded_p (n : ℕ) : ∃ K, ∀ z, ‖p n z‖ ≤ K
  tendsto_f : ∀ᵐ x ∂C.μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f' x))
  tendsto_g : ∀ᵐ v ∂C.θ, Tendsto (fun n ↦ g n v) atTop (𝓝 (g' v))
  tendsto_h : ∀ᵐ y ∂C.ν, Tendsto (fun n ↦ h n y) atTop (𝓝 (h' y))
  tendsto_p : ∀ᵐ z ∂C.μ.prod C.θ, Tendsto (fun n ↦ p n z) atTop (𝓝 (p' z))
  price_nonneg (n : ℕ) : 0 ≤ ∫ x, f n x ∂C.μ + ∫ v, g n v ∂C.θ + ∫ y, h n y ∂C.ν
  bounded_posPart : ∃ K, ∀ n, ∫ ω, max (C.payoff (f n) (g n) (h n) (p n) ω) 0 ∂C.prior ≤ K

end CalibrationProblem

end MathFinLib
