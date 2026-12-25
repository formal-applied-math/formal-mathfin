/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Esscher transform of a law on `ℝ`

The Esscher transform with parameter `θ` reweights a law `μ` on `ℝ` by `e^{θx}` and renormalizes
it: Mathlib's exponentially tilted measure `μ.tilted (θ * ·)`. Gerber and Shiu use it to choose a
pricing measure; here it acts on one law on `ℝ`. For a Gaussian law it is the static Girsanov change
of measure.

* `integral_exp_mul_tilted_const_mul`, `mgf_id_tilted_const_mul`: the exponential moments of the
  tilted law are ratios of those of `μ`, `∫ e^{ux} dμ_θ = ∫ e^{(u + θ)x} dμ / ∫ e^{θx} dμ`
  (Mathlib's `integral_exp_tilted` at linear exponents).
* `complexMGF_id_tilted_const_mul`: the same for the complex moments, so for the characteristic
  function of `μ_θ`.
* `integrable_exp_mul_tilted_const_mul`: `μ_θ` has the exponential moment of order `u` when `μ` has
  those of orders `θ` and `u + θ`.
* `measure_eq_of_mgf_id_eventuallyEq`: a finite measure whose moment-generating function is finite
  near `0` is determined by that function near `0` (the identity theorem for Mathlib's complex
  moment-generating function); `measure_eq_of_mgf_id_eq` is the case of every exponential moment.
* `ofReal_integral_exp_smul_tilted`: before it is normalized the transform is a density,
  `(∫ e^f dμ)·μ.tilted f = e^f·μ` when `e^f` is integrable, for a measure on any space. On a Lévy
  measure this is how the transform acts on the jumps (`smul_tilted_eq_withDensity`).
* `map_tilted_comp`: the image under a map `D` of a measure tilted by `f ∘ D` is the image measure
  tilted by `f`, on any space. It is the case of a normalized density of `map_withDensity_comp`.
* `gaussianReal_tilted_const_mul`: the transform shifts the mean of a Gaussian law, `N(m, v)`
  tilted by `e^{θx}` is `N(m + θv, v)`.

The tilted moments give the Laplace exponent of a tilted jump-diffusion
(`jumpDiffusionExponent_tilted`). The law of a sum of squares of independent unit normals is
identified by its moment-generating function near `0`
(`hasLaw_sum_sq_noncentralChiSquaredMeasure`), and the Gaussian increments of
`isBrownianOn_of_expMartingale` by all its values:
`measure_eq_of_mgf_id_eq`. The Gaussian tilt gives the static Girsanov change of measure
(`gaussianReal_withDensity_exp`, its case `v = 1`), the change of drift of a jump-diffusion
law (`jumpDiffusionIncrementLaw_absolutelyContinuous`), the no-jump tilt
(`jumpDiffusionIncrementLaw_zero_tilted`) and Merton's tilted jumps (`mertonJump_tilted`).

## Main results

* `mgf_id_tilted_const_mul`: for the Esscher-tilted law `μ_θ = μ.tilted (θ * ·)`,
  `mgf id μ_θ u = mgf id μ (u + θ) / mgf id μ θ`.
* `integral_exp_mul_tilted_const_mul`, `integrable_exp_mul_tilted_const_mul`: the same identity on
  `∫ e^{ux}`, and integrability of `e^{ux}` under `μ_θ` when `e^{θx}` and `e^{(u+θ)x}` are
  `μ`-integrable.
* `complexMGF_id_tilted_const_mul`: `complexMGF id μ_θ z = complexMGF id μ (z + θ) / mgf id μ θ`.
* `measure_eq_of_mgf_id_eventuallyEq`, `measure_eq_of_mgf_id_eq`: a finite measure on `ℝ` is
  determined by its moment-generating function near `0` (when `0` is interior to the set of
  integrable exponents), and by that function when every exponential moment exists.
* `ofReal_integral_exp_smul_tilted`: when `e^f` is `μ`-integrable, `(∫ e^f dμ)·μ.tilted f` is
  the measure with density `e^f` against `μ`.
* `map_withDensity_comp`, `map_tilted_comp`: for measurable `D` the image of `P.withDensity (g ∘ D)`
  is `(P.map D).withDensity g`, and the image of `P.tilted (f ∘ D)` is `(P.map D).tilted f`.
* `gaussianReal_tilted_const_mul`: tilting `N(m, v)` by `e^{θx}` gives `N(m + θ v, v)`.
* `gaussianReal_withDensity_exp`: the same tilt with its normalizing constant written into the
  density, `N(0, v)` weighted by `e^{θy − θ²v/2}` is `N(θv, v)`.
* `tilted_add_inter_preimage`, `indep_tilted_add`, `map_tilted_add`, `trim_tilted_add`: for a
  measure on any space, tilting by a sum of two independent terms.

## References

* [Esscher, *On the probability function in the collective theory of risk*][Esscher1932]
* [Gerber and Shiu, *Option pricing by Esscher transforms*][GerberShiu1994]

## Tags

Esscher transform, exponential tilting, Gerber–Shiu, pricing measure, Gaussian tilt,
moment generating function, MSC 60E10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology

/-- **A measure is determined by its moment-generating function near `0`**: if the
moment-generating function of a finite measure `μ` on `ℝ` is finite on a neighbourhood of `0`,
every finite measure `μ'` with the same moment-generating function on a neighbourhood of `0` is
`μ`. On an interval `(-ε, ε)` of exponential moments of both, the complex moment-generating
functions are analytic in the vertical strip `|Re z| < ε` (Mathlib's `analyticOnNhd_complexMGF`)
and agree at its real points, hence on the whole strip (the identity theorem). On the imaginary
axis they are the characteristic functions (`complexMGF_id_mul_I`), which determine the measure
(`Measure.ext_of_charFun`). -/
lemma measure_eq_of_mgf_id_eventuallyEq {μ μ' : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] (h0 : 0 ∈ interior (integrableExpSet id μ))
    (h : mgf id μ =ᶠ[𝓝 0] mgf id μ') : μ = μ' := by
  -- the zero measure: `μ'` has total mass `mgf id μ' 0 = 0`
  rcases eq_or_ne μ 0 with rfl | hμ0
  · have h00 : μ'.real Set.univ = 0 := by
      rw [← mgf_zero' (X := id), ← h.eq_of_nhds, mgf_zero_measure, Pi.zero_apply]
    rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h00
    exact h00.symm
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem_set.2 (mem_interior_iff_mem_nhds.1 h0)).and h)
  -- both measures have the exponential moments of the orders in `(-ε, ε)`
  have hμ : Metric.ball (0 : ℝ) ε ⊆ interior (integrableExpSet id μ) :=
    interior_maximal (fun t ht ↦ (hball t ht).1) Metric.isOpen_ball
  have hμ' : Metric.ball (0 : ℝ) ε ⊆ interior (integrableExpSet id μ') := by
    refine interior_maximal (fun t ht ↦ ?_) Metric.isOpen_ball
    have hpos : mgf id μ' t ≠ 0 := (hball t ht).2 ▸ (mgf_pos' (X := id) hμ0 (hball t ht).1).ne'
    by_contra hint
    exact hpos (mgf_undef (X := id) hint)
  -- so their complex moment-generating functions agree on the strip `|Re z| < ε`
  have hS : IsPreconnected {z : ℂ | z.re ∈ Metric.ball (0 : ℝ) ε} :=
    ((convex_ball (0 : ℝ) ε).linear_preimage Complex.reLm).isPreconnected
  have hEq : Set.EqOn (complexMGF id μ) (complexMGF id μ')
      {z : ℂ | z.re ∈ Metric.ball (0 : ℝ) ε} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono fun z hz ↦ hμ hz)
      (analyticOnNhd_complexMGF.mono fun z hz ↦ hμ' hz) hS (z₀ := ((0 : ℝ) : ℂ))
      (by simpa using hε) ?_
    have h_real : ∃ᶠ x : ℝ in 𝓝[≠] 0, complexMGF id μ x = complexMGF id μ' x :=
      (Eventually.frequently (h.filter_mono nhdsWithin_le_nhds)).mono fun y hy ↦ by
        rw [complexMGF_ofReal, complexMGF_ofReal, hy]
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n ↦ xs n, ?_, hx_eq⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    exact ⟨tendsto_ofReal_iff.2 hx_tendsto.1, by simpa using hx_tendsto.2⟩
  -- on the imaginary axis they are the characteristic functions
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact hEq (by simpa using hε)

/-- **A measure with exponential moments of every order is determined by its moment-generating
function**: a finite measure `μ` on `ℝ` with every exponential moment equals each finite measure
`μ'` with the same moment-generating function (`measure_eq_of_mgf_id_eventuallyEq`). -/
lemma measure_eq_of_mgf_id_eq {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hμ : ∀ u, Integrable (fun x ↦ rexp (u * x)) μ) (h : mgf id μ = mgf id μ') : μ = μ' := by
  have hset : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall hμ
  exact measure_eq_of_mgf_id_eventuallyEq (by simp [hset]) (Eventually.of_forall (congr_fun h))

/-- **The exponential moments of an Esscher-tilted law** are ratios of those of the law:
`∫ e^{ux} dμ_θ = ∫ e^{(u + θ)x} dμ / ∫ e^{θx} dμ`, for `μ_θ = μ.tilted (θ * ·)`. This is Mathlib's
`integral_exp_tilted` at linear exponents. -/
lemma integral_exp_mul_tilted_const_mul (μ : Measure ℝ) (θ u : ℝ) :
    ∫ x, rexp (u * x) ∂(μ.tilted (θ * ·))
      = (∫ x, rexp ((u + θ) * x) ∂μ) / ∫ x, rexp (θ * x) ∂μ := by
  simp only [integral_exp_tilted, Pi.add_apply, ← add_mul, add_comm θ u]

/-- `integral_exp_mul_tilted_const_mul` in Mathlib's terms:
`mgf id μ_θ u = mgf id μ (u + θ) / mgf id μ θ`. -/
lemma mgf_id_tilted_const_mul (μ : Measure ℝ) (θ u : ℝ) :
    mgf id (μ.tilted (θ * ·)) u = mgf id μ (u + θ) / mgf id μ θ :=
  integral_exp_mul_tilted_const_mul μ θ u

/-- **The complex moments of an Esscher-tilted law** are ratios of those of the law:
`complexMGF id μ_θ z = complexMGF id μ (z + θ) / mgf id μ θ`. On the imaginary axis this is the
characteristic function of `μ_θ`. -/
lemma complexMGF_id_tilted_const_mul (μ : Measure ℝ) (θ : ℝ) (z : ℂ) :
    complexMGF id (μ.tilted (θ * ·)) z = complexMGF id μ (z + θ) / mgf id μ θ := by
  simp only [complexMGF, mgf, id_eq, integral_tilted, ← integral_div]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [add_mul, Complex.exp_add, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_mul]
  ring

/-- **Pushforward commutes with a density that factors through the map**:
for measurable `W : Ω → β` and `g : β → ℝ≥0∞`, the law of `W` under
`P.withDensity (g ∘ W)` is `(law of W under P).withDensity g`. This is the
plumbing that lets a change of measure defined on `Ω` (via a density in the
driver `W`) be read entirely at the level of `W`'s law. -/
theorem map_withDensity_comp {Ω β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β}
    (P : Measure Ω) {W : Ω → β} (hW : Measurable W) {g : β → ℝ≥0∞}
    (hg : Measurable g) :
    (P.withDensity (g ∘ W)).map W = (P.map W).withDensity g := by
  ext s hs
  rw [Measure.map_apply hW hs, withDensity_apply _ (hW hs),
      withDensity_apply _ hs, setLIntegral_map hs hg hW]
  rfl

/-- **The image of a tilted measure is the tilted image**: for measurable `D` and `f` the image
under `D` of the measure tilted by `f ∘ D` is the image measure tilted by `f`. -/
theorem map_tilted_comp {Ω β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β}
    (P : Measure Ω) {D : Ω → β} (hD : Measurable D) {f : β → ℝ} (hf : Measurable f) :
    (P.tilted fun ω ↦ f (D ω)).map D = (P.map D).tilted f := by
  rw [Measure.tilted, Measure.tilted, integral_map hD.aemeasurable (by fun_prop)]
  exact map_withDensity_comp P hD
    (g := fun x ↦ ENNReal.ofReal (rexp (f x) / ∫ ω, rexp (f (D ω)) ∂P)) (by fun_prop)

/-- **The Esscher transform before normalization**: when `e^f` is `μ`-integrable, `μ` tilted by `f`
and scaled back by its normalizing constant `∫ e^f dμ` is `μ` with density `e^f`. On a Lévy measure
this is how the transform acts on the jumps (`smul_tilted_eq_withDensity`). -/
lemma ofReal_integral_exp_smul_tilted {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : Integrable (fun x ↦ rexp (f x)) μ) :
    ENNReal.ofReal (∫ x, rexp (f x) ∂μ) • μ.tilted f
      = μ.withDensity fun x ↦ ENNReal.ofReal (rexp (f x)) := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < ∫ x, rexp (f x) ∂μ := integral_exp_pos hf
  rw [Measure.tilted, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg μ.withDensity (funext fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hm.le, mul_div_cancel₀ _ hm.ne']

/-- An Esscher-tilted law has the exponential moment of order `u` when the law has those of orders
`θ` and `u + θ`. -/
lemma integrable_exp_mul_tilted_const_mul {μ : Measure ℝ} {θ u : ℝ}
    (hθ : Integrable (fun x ↦ rexp (θ * x)) μ) (hu : Integrable (fun x ↦ rexp ((u + θ) * x)) μ) :
    Integrable (fun x ↦ rexp (u * x)) (μ.tilted (θ * ·)) := by
  rw [integrable_tilted_iff hθ]
  simpa only [smul_eq_mul, ← Real.exp_add, ← add_mul, add_comm θ u] using hu

/-- **The Esscher transform of a Gaussian law shifts its mean**: `N(m, v)` tilted by `e^{θx}` is
`N(m + θv, v)`. The Gaussian `N(m + θv, v)` has every exponential moment, and the two
moment-generating functions agree: `𝔼[e^{(u + θ)X}] / 𝔼[e^{θX}] = e^{(m + θv)u + vu²/2}` for
`X ~ N(m, v)` (Mathlib's `mgf_id_gaussianReal`). -/
lemma gaussianReal_tilted_const_mul (m : ℝ) (v : ℝ≥0) (θ : ℝ) :
    (gaussianReal m v).tilted (θ * ·) = gaussianReal (m + θ * v) v := by
  refine Eq.symm (measure_eq_of_mgf_id_eq integrable_exp_mul_gaussianReal (funext fun u ↦ ?_))
  simp only [mgf_id_tilted_const_mul, mgf_id_gaussianReal, ← Real.exp_sub]
  congr 1
  ring

/-- **The exponential tilt of a centred Gaussian.** `e^{θy − θ²v/2}` is the density of `N(θv, v)`
with respect to `N(0, v)` (Mathlib's `Measure.tilted` with the exponential moment divided out,
`gaussianReal_tilted_const_mul`); at `v = 1` it is the static Girsanov change of measure of the
standard normal. -/
lemma gaussianReal_withDensity_exp (v : ℝ≥0) (θ : ℝ) :
    (gaussianReal 0 v).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (θ * y - θ ^ 2 * v / 2)))
      = gaussianReal (θ * v) v := by
  have hint : ∫ x, Real.exp (θ * x) ∂(gaussianReal 0 v) = Real.exp (v * θ ^ 2 / 2) := by
    rw [integral_exp_mul_gaussianReal, zero_mul, zero_add]
  calc (gaussianReal 0 v).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (θ * y - θ ^ 2 * v / 2)))
      = (gaussianReal 0 v).tilted (θ * ·) := by
        rw [Measure.tilted]
        refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        beta_reduce
        rw [hint, ← Real.exp_sub]
        congr 2
        ring
    _ = gaussianReal (0 + θ * v) v := gaussianReal_tilted_const_mul 0 v θ
    _ = gaussianReal (θ * v) v := by rw [zero_add]

/-! ### Two independent sources -/

section Sum

variable {Ω E : Type*} {𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω} {u : Ω → ℝ}
  {D : Ω → E} {f : E → ℝ}

/-- **The tilted measure of a sum factorises.** Let `u` be measurable for `𝒢` and `D` independent of
`𝒢`. For `A ∈ 𝒢` and a measurable `B` the measure tilted by `u + f D` gives `A ∩ {D ∈ B}` the
product of the mass of `A` for the measure tilted by `u` and the mass of `{D ∈ B}` for the measure
tilted by `f D`. -/
theorem tilted_add_inter_preimage (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ) {A : Set Ω}
    (hA : MeasurableSet[𝒢] A) {B : Set E} (hB : MeasurableSet B) :
    μ.tilted (fun ω ↦ u ω + f (D ω)) (A ∩ D ⁻¹' B)
      = μ.tilted u A * μ.tilted (fun ω ↦ f (D ω)) (D ⁻¹' B) := by
  have hDB := hD hB
  have hfD : Measurable[MeasurableSpace.comap D inferInstance] fun ω ↦ Real.exp (f (D ω)) :=
    (Real.measurable_exp.comp hf).comp (comap_measurable D)
  have hu' : Measurable[𝒢] fun ω ↦ Real.exp (u ω) := Real.measurable_exp.comp hu
  have hint : ∫ ω, Real.exp (u ω + f (D ω)) ∂μ
      = (∫ ω, Real.exp (u ω) ∂μ) * ∫ ω, Real.exp (f (D ω)) ∂μ := by
    simp only [Real.exp_add]
    exact IndepFun.integral_fun_mul_eq_mul_integral
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind.symm hfD.comap_le) hu'.comap_le)
      (hu'.mono h𝒢 le_rfl).aestronglyMeasurable (hfD.mono hD.comap_le le_rfl).aestronglyMeasurable
  have hmul : (fun ω ↦
        ENNReal.ofReal (Real.exp (u ω + f (D ω)) / ∫ ω, Real.exp (u ω + f (D ω)) ∂μ))
      = fun ω ↦ ENNReal.ofReal (Real.exp (u ω) / ∫ ω, Real.exp (u ω) ∂μ)
        * ENNReal.ofReal (Real.exp (f (D ω)) / ∫ ω, Real.exp (f (D ω)) ∂μ) := by
    ext ω
    rw [hint, Real.exp_add, ← ENNReal.ofReal_mul (by positivity), div_mul_div_comm]
  rw [tilted_apply' _ _ ((h𝒢 _ hA).inter hDB), tilted_apply' _ _ (h𝒢 _ hA), tilted_apply' _ _ hDB,
    ← lintegral_indicator ((h𝒢 _ hA).inter hDB), ← lintegral_indicator (h𝒢 _ hA),
    ← lintegral_indicator hDB, hmul]
  refine (lintegral_congr fun ω ↦ Set.inter_indicator_mul _ _ ω).trans ?_
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h𝒢 hD.comap_le
    hind.symm ((hu'.div_const _).ennreal_ofReal.indicator hA)
    ((hfD.div_const _).ennreal_ofReal.indicator ⟨B, hB, rfl⟩)

variable [IsProbabilityMeasure μ]

/-- Let `u` be measurable for `𝒢` and `D` independent of `𝒢`. If `exp (u + f D)` has a finite mean,
then the measures tilted by `u` and by `f D` are probability measures. -/
theorem isProbabilityMeasure_tilted_of_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    IsProbabilityMeasure (μ.tilted u) ∧ IsProbabilityMeasure (μ.tilted fun ω ↦ f (D ω)) := by
  have := isProbabilityMeasure_tilted hint
  have h1 := tilted_add_inter_preimage h𝒢 hu hD hf hind .univ (B := Set.univ) .univ
  rw [Set.preimage_univ, Set.univ_inter, measure_univ] at h1
  constructor
  · by_cases h : Integrable (fun ω ↦ Real.exp (u ω)) μ
    · exact isProbabilityMeasure_tilted h
    · simp [tilted_of_not_integrable h] at h1
  · by_cases h : Integrable (fun ω ↦ Real.exp (f (D ω))) μ
    · exact isProbabilityMeasure_tilted h
    · simp [tilted_of_not_integrable h] at h1

/-- **On the known events only the known factor of the density counts.** Let `u` be measurable for
`𝒢` and `D` independent of `𝒢`, and let `exp (u + f D)` have a finite mean. On `𝒢` the measure
tilted by `u + f D` is the measure tilted by `u`. -/
theorem trim_tilted_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    (μ.tilted fun ω ↦ u ω + f (D ω)).trim h𝒢 = (μ.tilted u).trim h𝒢 := by
  refine @Measure.ext _ 𝒢 _ _ fun A hA ↦ ?_
  have h1 := tilted_add_inter_preimage h𝒢 hu hD hf hind hA (B := Set.univ) .univ
  have := (isProbabilityMeasure_tilted_of_add h𝒢 hu hD hf hind hint).2
  rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h1
  rw [trim_measurableSet_eq h𝒢 hA, trim_measurableSet_eq h𝒢 hA, h1]

/-- **The law of the new term is tilted by its own factor.** Let `u` be measurable for `𝒢` and `D`
independent of `𝒢`, and let `exp (u + f D)` have a finite mean. Under the measure tilted by
`u + f D` the law of `D` is the old law tilted by `f`. -/
theorem map_tilted_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    (μ.tilted fun ω ↦ u ω + f (D ω)).map D = (μ.map D).tilted f := by
  rw [← map_tilted_comp μ hD hf]
  ext B hB
  have h1 := tilted_add_inter_preimage h𝒢 hu hD hf hind (A := Set.univ) .univ hB
  have := (isProbabilityMeasure_tilted_of_add h𝒢 hu hD hf hind hint).1
  rwa [Set.univ_inter, measure_univ, one_mul, ← Measure.map_apply hD hB,
    ← Measure.map_apply hD hB] at h1

/-- **A new term stays independent of the past.** Let `u` be measurable for `𝒢` and `D`
independent of `𝒢`, and let `exp (u + f D)` have a finite mean. Then `D` is independent of `𝒢` also
under the measure tilted by `u + f D`. -/
theorem indep_tilted_add (h𝒢 : 𝒢 ≤ mΩ) (hu : Measurable[𝒢] u) (hD : Measurable D)
    (hf : Measurable f) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 μ)
    (hint : Integrable (fun ω ↦ Real.exp (u ω + f (D ω))) μ) :
    Indep (MeasurableSpace.comap D inferInstance) 𝒢 (μ.tilted fun ω ↦ u ω + f (D ω)) := by
  refine Indep.symm ((Indep_iff _ _ _).2 ?_)
  rintro A - hA ⟨B, hB, rfl⟩
  obtain ⟨h1, h2⟩ := isProbabilityMeasure_tilted_of_add h𝒢 hu hD hf hind hint
  have h3 := tilted_add_inter_preimage h𝒢 hu hD hf hind hA (B := Set.univ) .univ
  have h4 := tilted_add_inter_preimage h𝒢 hu hD hf hind (A := Set.univ) .univ hB
  rw [Set.preimage_univ, Set.inter_univ, h2.measure_univ, mul_one] at h3
  rw [Set.univ_inter, h1.measure_univ, one_mul] at h4
  rw [tilted_add_inter_preimage h𝒢 hu hD hf hind hA hB, h3, h4]

end Sum

end MathFinLib
