/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia, axknxla
-/
module

public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.HasLaw

/-!
# Shifting a standard normal, and smoothing by one

For `U ~ N(0, 1)` the law of `x + U` has the density `y ↦ ϕ(y − x)` and the null sets of Lebesgue
measure, for every `x`. So an almost-everywhere property of the line passes to `x + U` and back,
and the smoothed function `x ↦ E[p(x + U)]` moves its dependence on `x` into the smooth kernel.

The smoothing of a Borel function `p` with `|p y| ≤ A|y| + C` almost everywhere is therefore
differentiable, with derivative `E[U p(x + U)]`. `FeynmanKacHeatEquation.hasDerivAt_feynmanU_x`
is the heat-flow version for a continuous function dominated by `exp`; here `p` need not be
continuous, and the bound may fail on a null set.

## Main results

* `lintegral_comp_add_gaussianReal`, `integral_comp_add_gaussianReal`: the integral of `G(x + U)`
  against the shifted density.
* `ae_comp_add_gaussianReal`, `ae_of_ae_comp_add_gaussianReal`: Lebesgue-almost-everywhere
  properties and almost sure properties of `x + U` are the same.
* `ae_add_mem_iff_of_indepFun`: for a nondegenerate normal `U` independent of `Z`, the pairs
  `(Z, x(Z) + U)` and `(Z, U)` have the same null sets.
* `ae_pi_gaussianReal_iff`: finitely many independent nondegenerate normal variables have, jointly,
  the null sets of Lebesgue measure.
* `integrable_comp_add_gaussianReal`: `p(x + U)` is integrable when `|p y| ≤ A|y| + C` a.e.
* `hasDerivAt_integral_comp_add_gaussianReal`: then `x ↦ E[p(x + U)]` has derivative
  `E[U p(x + U)]`.

## References

* [P. K. Monteiro and R. Tourky, *The One-Period Gaussian Kyle Model Has Exactly One
  Equilibrium*][MonteiroTourky2026], Lemma 2.3, for the regression function of a Kyle model

## Tags

Gaussian smoothing, heat kernel, shifted normal law, differentiation under the integral, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

local notation "γ" => gaussianReal 0 1
local notation "ρ" => gaussianPDFReal 0 1

/-- The Lebesgue integral of `G(x + U)` for `U ~ N(0, 1)`, against the shifted density. -/
lemma lintegral_comp_add_gaussianReal (x : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, G (x + u) ∂γ = ∫⁻ y, G y * ENNReal.ofReal (ρ (y - x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← lintegral_add_left_eq_self (fun y ↦ G y * ENNReal.ofReal (ρ (y - x))) x]
  simp [gaussianPDF, mul_comm]

/-- The Bochner integral of `G(x + U)` for `U ~ N(0, 1)`, against the shifted density. -/
lemma integral_comp_add_gaussianReal (x : ℝ) (G : ℝ → ℝ) :
    ∫ u, G (x + u) ∂γ = ∫ y, ρ (y - x) * G y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_left_eq_self (fun y ↦ ρ (y - x) * G y) x]
  simp

/-- A property that holds Lebesgue-almost everywhere holds almost surely at `x + U`, for a
nondegenerate normal `U`. -/
lemma ae_comp_add_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ → Prop} (h : ∀ᵐ y, q y)
    (x : ℝ) : ∀ᵐ u ∂(gaussianReal m v), q (x + u) :=
  (gaussianReal_absolutelyContinuous m hv).ae_le
    ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae h)

/-- A property that holds almost surely at `x + U`, for one `x` and a nondegenerate normal `U`,
holds Lebesgue-almost everywhere. -/
lemma ae_of_ae_comp_add_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ → Prop} {x : ℝ}
    (h : ∀ᵐ u ∂(gaussianReal m v), q (x + u)) : ∀ᵐ y, q y := by
  have h1 := (gaussianReal_absolutelyContinuous' m hv).ae_le h
  have := (measurePreserving_add_left (volume : Measure ℝ) (-x)).quasiMeasurePreserving.ae h1
  simpa using this

/-- **Independent normal noise hides a predictable shift.** Let `U` be a nondegenerate normal
variable independent of `Z`. Then `x(Z) + U` and `U` have the same null sets jointly with `Z`, for
every Borel function `x`. -/
lemma ae_add_mem_iff_of_indepFun {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → E} {U : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hZ : AEMeasurable Z μ) (hU : HasLaw U (gaussianReal m v) μ) (hZU : IndepFun Z U μ)
    {x : E → ℝ} (hx : Measurable x) {B : Set (E × ℝ)} (hB : MeasurableSet B) :
    (∀ᵐ ω ∂μ, (Z ω, x (Z ω) + U ω) ∈ B) ↔ ∀ᵐ ω ∂μ, (Z ω, U ω) ∈ B := by
  have key {x : E → ℝ} (hx : Measurable x) :
      (∀ᵐ ω ∂μ, (Z ω, x (Z ω) + U ω) ∈ B) ↔ ∀ᵐ z ∂μ.map Z, ∀ᵐ y, (z, y) ∈ B := by
    have hB' : MeasurableSet {w : E × ℝ | (w.1, x w.1 + w.2) ∈ B} :=
      hB.preimage (by fun_prop : Measurable fun w : E × ℝ ↦ (w.1, x w.1 + w.2))
    have h1 : (∀ᵐ ω ∂μ, (Z ω, x (Z ω) + U ω) ∈ B) ↔
        ∀ᵐ w ∂μ.map fun ω ↦ (Z ω, U ω), (w.1, x w.1 + w.2) ∈ B :=
      (ae_map_iff (hZ.prodMk hU.aemeasurable) hB').symm
    rw [h1, hZU.map_prod_eq_prod_map_map hZ hU.aemeasurable, hU.map_eq,
      Measure.ae_prod_iff_ae_ae hB']
    exact eventually_congr (.of_forall fun z ↦
      ⟨fun h ↦ ae_of_ae_comp_add_gaussianReal (m := m) (x := x z) (q := fun y ↦ (z, y) ∈ B) hv h,
        fun h ↦ ae_comp_add_gaussianReal (q := fun y ↦ (z, y) ∈ B) hv h (x z)⟩)
  rw [key hx, ← key measurable_const (x := fun _ ↦ 0)]
  simp only [zero_add]

/-- Finitely many independent nondegenerate normal variables have, jointly, the null sets of
Lebesgue measure. -/
lemma ae_pi_gaussianReal_iff {ι : Type*} [Fintype ι] {m : ι → ℝ} {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {q : (ι → ℝ) → Prop} :
    (∀ᵐ y ∂(Measure.pi fun i ↦ gaussianReal (m i) (v i)), q y) ↔ ∀ᵐ y, q y := by
  have hfin {n : ℕ} {μ ν : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
      (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
    induction n with
    | zero => rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
        ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]
      exact ((h 0).prod (ih fun i ↦ h _)).map (MeasurableEquiv.measurable _)
  have hpi {μ ν : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
      (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
    let e := (Fintype.equivFin ι).symm
    rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft ν e).map_eq]
    exact (hfin fun i ↦ h (e i)).map (MeasurableEquiv.measurable _)
  exact ⟨fun h ↦ (hpi fun i ↦ gaussianReal_absolutelyContinuous' (m i) (hv i)).ae_le h,
    fun h ↦ (hpi fun i ↦ gaussianReal_absolutelyContinuous (m i) (hv i)).ae_le h⟩

variable {p : ℝ → ℝ}

/-- A product of two affine functions of `|z|` is integrable against `exp(−z²/4)`. -/
lemma integrable_abs_add_mul_abs_add_mul_exp_neg_sq (c d : ℝ) :
    Integrable fun z : ℝ ↦ (|z| + c) * (|z| + d) * Real.exp (-z ^ 2 / 4) := by
  have h0 : Integrable fun z : ℝ ↦ Real.exp (-z ^ 2 / 4) := by
    have := integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
    refine this.congr (ae_of_all _ fun z ↦ ?_); simp only; congr 1; ring
  have h1 : Integrable fun z : ℝ ↦ |z| * Real.exp (-z ^ 2 / 4) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).abs
    refine this.congr (ae_of_all _ fun z ↦ ?_)
    simp only [abs_mul, Real.abs_exp]; congr 2; ring
  have h2 : Integrable fun z : ℝ ↦ z ^ 2 * Real.exp (-z ^ 2 / 4) := by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := 2) (by norm_num)
    refine this.congr (ae_of_all _ fun z ↦ ?_)
    simp only [Real.rpow_two]; congr 2; ring
  refine ((h2.add (h1.const_mul (c + d))).add (h0.const_mul (c * d))).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply]; rw [← sq_abs z]; ring

/-- **The Gaussian smoothing of a function of linear growth is differentiable**: if
`|p y| ≤ A|y| + C` almost everywhere, `x ↦ E[p(x + U)]` has derivative `E[U p(x + U)]` at every
point. -/
lemma hasDerivAt_integral_comp_add_gaussianReal (hp : Measurable p) {A C : ℝ}
    (hg : ∀ᵐ y, |p y| ≤ A * |y| + C) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ u, p (x + u) ∂γ) (∫ u, u * p (x₀ + u) ∂γ) x₀ := by
  have hρ : Measurable ρ := measurable_gaussianPDFReal _ _
  have hρ0 : ∀ x, 0 ≤ ρ x := gaussianPDFReal_nonneg _ _
  have e1 : (fun x ↦ ∫ u, p (x + u) ∂γ) = fun x ↦ ∫ y, ρ (y - x) * p y :=
    funext fun x ↦ integral_comp_add_gaussianReal x p
  have e2 : ∫ u, u * p (x₀ + u) ∂γ = ∫ y, (y - x₀) * ρ (y - x₀) * p y := by
    have := integral_comp_add_gaussianReal x₀ fun y ↦ (y - x₀) * p y
    simp only [add_sub_cancel_left] at this
    rw [this]; congr 1 with y; ring
  rw [e1, e2]
  set K := (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set B := |A| + |A| * |x₀| + |C| with hB
  have hB0 : 0 ≤ B := by positivity
  let bd : ℝ → ℝ := fun y ↦
    K * B * ((|y - x₀| + 1) * (|y - x₀| + 1) * Real.exp (-(y - x₀) ^ 2 / 4))
  have hbd : Integrable bd :=
    ((integrable_abs_add_mul_abs_add_mul_exp_neg_sq 1 1).comp_sub_right x₀).const_mul (K * B)
  have hρb : ∀ y x, |x - x₀| ≤ 1 → ρ (y - x) ≤ K * Real.exp (-(y - x₀) ^ 2 / 4) := by
    intro y x hx
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, hK]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (x - x₀) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x - x₀)]
    nlinarith [sq_nonneg ((y - x) - (x - x₀))]
  have hgrow : ∀ y, |p y| ≤ A * |y| + C → |p y| ≤ B * (|y - x₀| + 1) := fun y h ↦ by
    have h1 : |y| ≤ |y - x₀| + |x₀| := by simpa using abs_add_le (y - x₀) x₀
    calc |p y| ≤ |A| * |y| + |C| := h.trans (by gcongr <;> exact le_abs_self _)
      _ ≤ |A| * (|y - x₀| + |x₀|) + |C| := by gcongr
      _ ≤ B * (|y - x₀| + 1) := by
          have : 0 ≤ (|A| * |x₀| + |C|) * |y - x₀| + |A| := by positivity
          rw [hB]; linarith
  have hb : ∀ᵐ y, ∀ x ∈ Metric.ball x₀ 1, ‖(y - x) * ρ (y - x) * p y‖ ≤ bd y := by
    filter_upwards [hg] with y hy x hx
    have hx : |x - x₀| ≤ 1 := by rw [← Real.dist_eq]; exact (Metric.mem_ball.1 hx).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρ0 _)]
    have h1 : |y - x| ≤ |y - x₀| + 1 := by
      have := abs_sub_le y x₀ x; rw [abs_sub_comm x₀ x] at this; linarith
    calc |y - x| * ρ (y - x) * |p y|
        ≤ (|y - x₀| + 1) * (K * Real.exp (-(y - x₀) ^ 2 / 4)) * (B * (|y - x₀| + 1)) := by
          gcongr
          · exact hρ0 _
          · exact hρb y x hx
          · exact hgrow y hy
      _ = bd y := by simp only [bd]; ring
  have hi : Integrable fun y ↦ ρ (y - x₀) * p y := by
    refine hbd.mono' (by fun_prop) ?_
    filter_upwards [hg] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 _)]
    calc ρ (y - x₀) * |p y|
        ≤ (K * Real.exp (-(y - x₀) ^ 2 / 4)) * (B * (|y - x₀| + 1)) * 1 := by
          rw [mul_one]; gcongr
          · exact hρb y x₀ (by simp)
          · exact hgrow y hy
      _ ≤ (K * Real.exp (-(y - x₀) ^ 2 / 4)) * (B * (|y - x₀| + 1)) * (|y - x₀| + 1) := by
          gcongr; linarith [abs_nonneg (y - x₀)]
      _ = bd y := by simp only [bd]; ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bd)
    (F := fun x y ↦ ρ (y - x) * p y) (F' := fun x y ↦ (y - x) * ρ (y - x) * p y)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x ↦ by fun_prop) hi (by fun_prop) hb hbd ?_).2
  refine ae_of_all _ fun y x _ ↦ ?_
  have h := (HasDerivAt.comp x (hasDerivAt_gaussianPDFReal_zero_one (y - x))
    ((hasDerivAt_id' x).const_sub y)).mul_const (p y)
  refine h.congr_deriv ?_
  ring

/-- A function with `|p y| ≤ A|y| + C` almost everywhere is integrable at `x + U`. -/
lemma integrable_comp_add_gaussianReal (hp : Measurable p) {A C : ℝ}
    (hg : ∀ᵐ y, |p y| ≤ A * |y| + C) (x : ℝ) :
    Integrable (fun u ↦ p (x + u)) γ := by
  refine Integrable.mono' (g := fun u ↦ |A| * |u| + (|A| * |x| + C))
    ((((memLp_id_gaussianReal 1).integrable le_rfl).abs.const_mul |A|).add (integrable_const _))
    (by fun_prop : Measurable fun u ↦ p (x + u)).aestronglyMeasurable ?_
  filter_upwards [ae_comp_add_gaussianReal one_ne_zero hg x] with u hu
  rw [Real.norm_eq_abs]
  calc |p (x + u)| ≤ A * |x + u| + C := hu
    _ ≤ |A| * (|x| + |u|) + C := by
        gcongr
        · exact le_abs_self A
        · exact abs_add_le x u
    _ = _ := by ring

end MathFinLib
