/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Boundary.Brownian
public import MathFin.Models.BlackScholes.American.LateMaturity.TailUsual

/-! # Hypertranscendence in physical time and stock units

For strike `K > 0`, rate `r > 0`, dividend yield `q ≥ 0` and volatility `σ > 0`, the exercise
boundary `B τ = brownianUsualExerciseBoundary K r q σ τ.toNNReal` of the Brownian American put
with the usual filtration is transferred from the canonical normalization to market units by a
linear change of time and a constant factor. Both `physicalLog = log (B / K)` and
`physicalStock = B`, viewed as complex-valued functions, are real analytic on `(0, ∞)` and satisfy
no polynomial differential equation with polynomial time coefficients on any open subinterval of
`(0, ∞)`. Hence a nonzero such differential polynomial has finitely many zeros on each compact
subset of `(0, ∞)`.

## Main results

* `LocallyHypertranscendental.scale`: local hypertranscendence is preserved by `g t = c f (a t)`
  with `a > 0`, `c ≠ 0`.
* `physical_hypertranscendence`: `physicalLog` and `physicalStock` are locally hypertranscendental.
* `physical_analytic`: both are real analytic on `(0, ∞)`.
* `LocallyHypertranscendental.finite_on_compact`: for an analytic, locally hypertranscendental
  function, a nonzero differential polynomial has finitely many zeros on a compact subset of
  `(0, ∞)`.
* `physical_finite_zeros`: the finite-zero statement for `physicalLog` and `physicalStock` with
  real iterated derivatives.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, hypertranscendence, algebraic differential equation, analytic
function, MSC 35R35, MSC 12H05, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Filter Set MeasureTheory Packet
open scoped Topology ContDiff
noncomputable section

open MvPolynomial
variable {a : ℝ} {c : ℂ} {f g : ℝ → ℂ} {m d : ℕ}

/-- The iterated derivatives of `x ↦ f (a x)` are `a ^ i` times those of `f` at `a t`. -/
theorem scaled_deriv (a : ℝ) (f : ℝ → ℂ) (i : ℕ) (t : ℝ) :
    iteratedDeriv i (fun x => f (a*x)) t = (a:ℂ)^i * iteratedDeriv i f (a*t) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',
      show deriv (fun x => f (a*x)) = fun x => (a:ℂ) * deriv f (a*x) by
        funext x; rw [deriv_comp_mul_left,Complex.real_smul],
      iteratedDeriv_const_mul_field,ih,pow_succ]
    ring

private def jetScaleFactor (a : ℝ) (c : ℂ) {m : ℕ} (i : Option (Fin m)) : ℂ :=
  match i with
  | none => (a : ℂ)⁻¹
  | some j => c * (a : ℂ) ^ j.val

private def rescaleJet (a : ℝ) (c : ℂ) :
    MvPolynomial (Option (Fin m)) ℂ →ₐ[ℂ] MvPolynomial (Option (Fin m)) ℂ :=
  aeval (fun i : Option (Fin m) => C (jetScaleFactor a c i) * X i)

private theorem rescaleJet_inv (ha : 0 < a) (hc : c ≠ 0) (P : MvPolynomial (Option (Fin m)) ℂ) :
    rescaleJet a⁻¹ c⁻¹ (rescaleJet a c P) = P := by
  unfold rescaleJet
  rw [comp_aeval_apply]
  refine Eq.trans ?_ (aeval_X_left_apply P)
  congr 2
  funext i
  rw [map_mul, aeval_X, aeval_C]
  change C (jetScaleFactor a c i) * (C (jetScaleFactor a⁻¹ c⁻¹ i) * X i) = X i
  rw [← mul_assoc, ← map_mul]
  suffices jetScaleFactor a c i * jetScaleFactor a⁻¹ c⁻¹ i = 1 by
    rw [this, map_one, one_mul]
  have h : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  cases i with
  | none => simp [jetScaleFactor, h]
  | some j =>
    simp only [jetScaleFactor, Complex.ofReal_inv, inv_pow, ← mul_inv]
    exact mul_inv_cancel₀ (mul_ne_zero hc (pow_ne_zero _ h))

private theorem scale_eval (ha : 0 < a) {t : ℝ}
    (he : g =ᶠ[𝓝 t] (fun x => c * f (a * x))) (P : MvPolynomial (Option (Fin m)) ℂ) :
    eval (differentialJet f (a * t)) (rescaleJet a c P) = eval (differentialJet g t) P := by
  rw [← aeval_eq_eval, ← aeval_eq_eval, rescaleJet, comp_aeval_apply]
  congr 2
  funext i
  rw [map_mul, aeval_X, aeval_C]
  change jetScaleFactor a c i * differentialJet f (a * t) i = differentialJet g t i
  cases i with
  | none =>
    simp [jetScaleFactor, differentialJet, Complex.ofReal_mul,
      Complex.ofReal_ne_zero.mpr ha.ne']
  | some j =>
    simp only [jetScaleFactor, differentialJet, Option.elim_some, he.iteratedDeriv_eq,
      iteratedDeriv_const_mul_field, scaled_deriv, mul_assoc]

/-- Positive time rescaling and nonzero output scaling preserve local hypertranscendence. -/
theorem LocallyHypertranscendental.scale (hf : LocallyHypertranscendental f)
    (ha : 0 < a) (hc : c ≠ 0) (he : ∀ t, 0 < t → g t = c * f (a * t)) :
    LocallyHypertranscendental g := by
  intro m Q hQ l b hl hb hz
  have hP : rescaleJet a c Q ≠ 0 := by
    intro he'
    apply hQ
    rw [← rescaleJet_inv ha hc Q, he', map_zero]
  apply hf (rescaleJet a c Q) hP (mul_nonneg ha.le hl) (mul_lt_mul_of_pos_left hb ha)
  intro u hu
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo l b, a * t = u :=
    ⟨u / a, ⟨(lt_div_iff₀ ha).mpr (by linarith [hu.1]),
      (div_lt_iff₀ ha).mpr (by linarith [hu.2])⟩, mul_div_cancel₀ _ ha.ne'⟩
  have hloc : g =ᶠ[𝓝 t] (fun x => c * f (a * x)) := by
    filter_upwards [lt_mem_nhds (hl.trans_lt ht.1)] with x hx using he x hx
  exact (scale_eval ha hloc Q).trans (hz t ht)

open Stopping Boundary Geometry

/-- For the Brownian American put with the usual filtration, in market units, with `K > 0`,
`r > 0`, `q ≥ 0`, `σ > 0`: both `log (B / K)` and `B` are locally hypertranscendental, where `B`
is the exercise boundary as a function of time to expiry. -/
theorem physical_hypertranscendence {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    LocallyHypertranscendental (fun τ => (physicalLog K r q σ τ : ℂ)) ∧
      LocallyHypertranscendental (fun τ => (physicalStock K r q σ τ : ℂ)) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  obtain ⟨hl,hs⟩ := maturityBoundaries_locallyHypertranscendental hk hh
  constructor
  · apply hl.scale ha one_ne_zero
    intro t ht
    rw [physicalLog,physical_log_normalization hK hr hq hσ ht,one_mul]
    rfl
  · apply hs.scale ha (Complex.ofReal_ne_zero.mpr hK.ne')
    intro t ht
    rw [physicalStock,physical_stock_normalization hK hr hq hσ ht,Complex.ofReal_mul]
    rfl

private theorem analytic_scale (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (ha : 0 < a) (he : ∀ t, 0 < t → g t = c*f (a*t)) :
    AnalyticOnNhd ℝ g (Ioi 0) := by
  intro t ht
  have hx : AnalyticAt ℝ (fun t => a*t) t := analyticAt_const.mul analyticAt_id
  have hu := (hf _ (mul_pos ha ht)).comp (f := fun t => a*t) hx
  apply ((analyticAt_const (v:=c)).mul hu).congr
  filter_upwards [lt_mem_nhds (show 0<t from ht)] with x h using (he x h).symm

/-- For `K > 0`, `r > 0`, `q ≥ 0`, `σ > 0`, both `log (B / K)` and `B` are real analytic on
`(0, ∞)`. -/
theorem physical_analytic {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    AnalyticOnNhd ℝ (fun τ => (physicalLog K r q σ τ : ℂ)) (Ioi 0) ∧
      AnalyticOnNhd ℝ (fun τ => (physicalStock K r q σ τ : ℂ)) (Ioi 0) := by
  have hk : 0 < normalizedRate r σ := by unfold normalizedRate; positivity
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  obtain ⟨hl,hs⟩ := maturityBoundaries_analyticOnNhd hk hh
  constructor
  · apply analytic_scale (c:=1) hl ha
    intro t ht
    rw [physicalLog,physical_log_normalization hK hr hq hσ ht,one_mul]
    rfl
  · apply analytic_scale (c:=(K:ℂ)) hs ha
    intro t ht
    rw [physicalStock,physical_stock_normalization hK hr hq hσ ht,Complex.ofReal_mul]
    rfl

private theorem real_jet (i : ℕ) (v : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv i (fun t => (v t:ℂ)) t = Complex.ofReal (iteratedDeriv i v t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,funext ih]
    by_cases hh : DifferentiableAt ℝ (iteratedDeriv i v) t
    · exact hh.hasDerivAt.ofReal_comp.deriv
    · have hn : ¬DifferentiableAt ℝ (fun t => Complex.ofReal (iteratedDeriv i v t)) t :=
        fun hd => hh ((Complex.differentiable_re _).comp t hd)
      rw [deriv_zero_of_not_differentiableAt hn,deriv_zero_of_not_differentiableAt hh,
        Complex.ofReal_zero]

/-- A differential polynomial of an analytic, locally hypertranscendental function
has finitely many zeros on each compact subset of positive times. -/
theorem LocallyHypertranscendental.finite_on_compact
    (hf : LocallyHypertranscendental f) (ha : AnalyticOnNhd ℝ f (Ioi 0))
    (P : MvPolynomial (Option (Fin m)) ℂ) (hn : P ≠ 0)
    {S : Set ℝ} (hs : IsCompact S) (hS : S ⊆ Ioi 0) :
    {t ∈ S | eval (differentialJet f t) P = 0}.Finite := by
  let Q := optionEquivLeft ℂ (Fin m) P
  have hanalytic : AnalyticOnNhd ℝ (fun t => eval (differentialJet f t) P) (Ioi 0) := by
    have heq := funext (fun t => eval_differentialJet f t P)
    rw [heq]
    exact analytic_odeValue ha Q.natDegree Q.coeff
  rcases hanalytic.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioi with h | h
  · exact (hf P hn (le_refl 0) zero_lt_one (fun _ ht => h ht.1)).elim
  · have hu : {x | eval (differentialJet f x) P ≠ 0} ∈ codiscreteWithin S :=
      Filter.codiscreteWithin_mono hS h
    exact (hs.finite_sdiff_of_mem_codiscreteWithin hu).subset fun _ hx =>
      ⟨hx.1, fun hne => hne hx.2⟩

/-- The finite-zero theorem for the physical boundary and its logarithm. -/
theorem physical_finite_zeros {K r q σ : ℝ} {n : ℕ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (P : MvPolynomial (Option (Fin (n + 1))) ℂ) (hP : P ≠ 0)
    {S : Set ℝ} (hs : IsCompact S) (hS : S ⊆ Ioi 0)
    (v : ℝ → ℝ) (hv : v = physicalLog K r q σ ∨ v = physicalStock K r q σ) :
    {τ ∈ S | eval (derivativeJet n v τ) P = 0}.Finite := by
  have hp := physical_hypertranscendence hK hr hq hσ
  have ha := physical_analytic hK hr hq hσ
  have hf : {τ ∈ S | eval (differentialJet (fun x => (v x : ℂ)) τ) P = 0}.Finite := by
    rcases hv with rfl | rfl
    · exact LocallyHypertranscendental.finite_on_compact hp.1 ha.1 P hP hs hS
    · exact LocallyHypertranscendental.finite_on_compact hp.2 ha.2 P hP hs hS
  have heq (τ : ℝ) : differentialJet (fun x => (v x : ℂ)) τ = derivativeJet n v τ := by
    funext i
    cases i <;> simp [differentialJet, derivativeJet, real_jet]
  simpa only [heq] using hf
end
end MathFin.BlackScholes.AmericanPut.Hyper
