/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.PartialDerivatives
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoFormulaTest
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.PathCovariation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Föllmer's Itô formula for one càdlàg path

Itô's formula needs no probability. Let `x` be a càdlàg path in `ι → ℝ` with a quadratic covariation
`q` along a sequence of grids whose steps tend to `0`. Then for a function `f (s, y)` of time and
space, once continuously differentiable in time and twice in space, the sums
`∑ ∂ᵢf (tₖ, x(tₖ)) (xᵢ(tₖ₊₁) - xᵢ(tₖ))` converge, and the limit takes the place of the integral
`∫ ∇f (s, x_{s-}) dx_s` in Itô's formula. The limit is taken along the given grids.

The increments of `f` in time are taken first, with the space variable at the right end of the cell.
They converge to `∫ ∂ₛf (s, x_s) ds`. The increment in space over a cell is the Taylor polynomial of
second order plus a remainder.

* The terms of first order are the sums above.
* The terms of second order are products of increments with weights `∂ᵢⱼf (tₖ, x(tₖ))`. They
  converge to the integral of `∂ᵢⱼf (s, x_{s-})` against the measure of `qᵢⱼ`.
* The remainders are small compared with the squared increments, except over the finitely many cells
  with a large jump. They converge to the sum of the remainders over the jumps.

The function may be given on an open set `D` only, if the path and its left limits stay in `D`. On a
bounded time interval they stay in a compact subset of `D`. Multiplied by a cutoff function `f` is
defined on the whole space, and near the path and its left limits nothing changes.

In the source the function depends on space alone and is given on the whole space, and the atoms of
the covariation are, by definition, the squared jumps of the path. Here this is assumed only for the
form with the continuous part of the covariation.

## Main definitions

* `taylorRemainder`: the remainder of Taylor's formula of second order.

## Main results

* `HasC12On.pd_eq`, `HasC12On.pd2_eq`: the named derivatives of a `C^{1,2}` function are its
  partial derivatives at fixed time.
* `HasC12On.of_contDiffOn`: a `C²` function of the state on an open set satisfies `HasC12On`.
* `HasCovariationAlong.ito_formula`: Föllmer's Itô formula in time and space, on an open set.
* `HasCovariationAlong.ito_formula_continuousPart`: the formula with the continuous part of the
  covariation and with the remainder of first order at the jumps.

## References

* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981], the theorem on page 144, formula (5)
  and Remark 1 on page 147

## Tags

Itô formula, pathwise Itô calculus, Föllmer integral, quadratic variation, càdlàg path, open set,
cutoff function, MSC 60H05, MSC 26A42
-/

@[expose] public section

open Filter Set Function MeasureTheory
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open scoped NNReal Topology ContDiff

namespace MathFinLib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The remainder of second order -/

section Remainder

/-- The remainder of Taylor's formula of second order at `u`, evaluated at `v`. -/
noncomputable def taylorRemainder (f : (ι → ℝ) → ℝ) (u v : ι → ℝ) : ℝ :=
  f v - f u - ∑ i, pd f i u * (v i - u i)
    - (1 / 2) * ∑ i, ∑ j, pd2 f i j u * ((v i - u i) * (v j - u j))

/-- The remainder in terms of the first and second Fréchet derivative. -/
theorem taylorRemainder_eq (f : (ι → ℝ) → ℝ) (u v : ι → ℝ) :
    taylorRemainder f u v = f (u + (v - u)) - f u - fderiv ℝ f u (v - u)
      - (1 / 2) * fderiv ℝ (fderiv ℝ f) u (v - u) (v - u) := by
  rw [taylorRemainder, fderiv_apply_eq_sum, fderiv2_apply_eq_sum, add_sub_cancel]
  simp only [pd, pd2, Pi.sub_apply, mul_comm]

variable {F : ℝ≥0 → (ι → ℝ) → ℝ}

/-- The remainder is small compared with the square of the distance, uniformly on bounded sets and
in a parameter from a bounded interval. -/
private lemma exists_abs_taylorRemainder_le (hF : ∀ s, ContDiff ℝ 2 (F s))
    (hF2 : ∀ i j, Continuous fun p : ℝ≥0 × (ι → ℝ) ↦ pd2 (F p.1) i j p.2) (t : ℝ≥0) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s ≤ t, ∀ u v : ι → ℝ, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖v - u‖ ≤ δ →
      |taylorRemainder (F s) u v| ≤ ε * ‖v - u‖ ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ) * Fintype.card ι + 1 with hN
  have hN0 : 0 < N := by positivity
  have hc : Continuous fun (p : ℝ≥0 × (ι → ℝ)) (k : ι × ι) ↦ pd2 (F p.1) k.1 k.2 p.2 :=
    continuous_pi fun k ↦ hF2 k.1 k.2
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).prod (isCompact_closedBall (0 : ι → ℝ) R)
      ).uniformContinuousOn_of_continuous hc.continuousOn) (ε / N) (by positivity)
  refine ⟨δ / 2, by positivity, fun s hs u v hu hv huv ↦ ?_⟩
  rw [taylorRemainder_eq]
  refine taylor_two_bound (hF s) u (v - u) fun θ hθ ↦ ?_
  have hw : u + θ • (v - u) ∈ Metric.closedBall (0 : ι → ℝ) R :=
    (convex_closedBall (0 : ι → ℝ) R).add_smul_sub_mem (by simpa using hu) (by simpa using hv) hθ
  have hd : dist (s, u + θ • (v - u)) (s, u) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    nlinarith [hθ.2, norm_nonneg (v - u)]
  have h1 := h _ ⟨⟨zero_le, hs⟩, hw⟩ (s, u) ⟨⟨zero_le, hs⟩, by simpa using hu⟩ hd
  refine (opNorm_bilinear_le_sum _).trans ?_
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, ε / N := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact ((dist_le_pi_dist _ _ (i, j)).trans_lt h1).le
    _ = (N - 1) * (ε / N) := by simp [hN]; ring
    _ ≤ N * (ε / N) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ _ hN0.ne'

/-- The remainder is continuous in a parameter and both points together. -/
private lemma continuous_taylorRemainder (hF0 : Continuous fun p : ℝ≥0 × (ι → ℝ) ↦ F p.1 p.2)
    (hF1 : ∀ i, Continuous fun p : ℝ≥0 × (ι → ℝ) ↦ pd (F p.1) i p.2)
    (hF2 : ∀ i j, Continuous fun p : ℝ≥0 × (ι → ℝ) ↦ pd2 (F p.1) i j p.2) :
    Continuous fun p : ℝ≥0 × (ι → ℝ) × (ι → ℝ) ↦ taylorRemainder (F p.1) p.2.1 p.2.2 := by
  have hu : Continuous fun p : ℝ≥0 × (ι → ℝ) × (ι → ℝ) ↦ (p.1, p.2.1) := by fun_prop
  have hv : Continuous fun p : ℝ≥0 × (ι → ℝ) × (ι → ℝ) ↦ (p.1, p.2.2) := by fun_prop
  have hd (i : ι) : Continuous fun p : ℝ≥0 × (ι → ℝ) × (ι → ℝ) ↦ p.2.2 i - p.2.1 i := by fun_prop
  exact (((hF0.comp hv).sub (hF0.comp hu)).sub (continuous_finsetSum _ fun i _ ↦
    ((hF1 i).comp hu).mul (hd i))).sub (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ ((hF2 i j).comp hu).mul ((hd i).mul (hd j))))

end Remainder

/-! ### Functions of time and space -/

section Class

/-- The first partial derivatives of a function in `C²(D)` are continuous on the open set `D`. -/
theorem continuousOn_pd {D : Set (ι → ℝ)} (hD : IsOpen D) {f : (ι → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (i : ι) :
    ContinuousOn (pd f i) D :=
  (hf.continuousOn_fderiv_of_isOpen hD (by norm_num)).clm_apply continuousOn_const

/-- The second partial derivatives of a function in `C²(D)` are continuous on the open set `D`. -/
theorem continuousOn_pd2 {D : Set (ι → ℝ)} (hD : IsOpen D) {f : (ι → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (i j : ι) :
    ContinuousOn (pd2 f i j) D :=
  (((hf.fderiv_of_isOpen hD (m := 1) one_add_one_eq_two.le).continuousOn_fderiv_of_isOpen hD
    le_rfl).clm_apply continuousOn_const).clm_apply continuousOn_const

/-- A function of the state that is `C²` on an open set, as a function of time and state. -/
theorem HasC12On.of_contDiffOn {f : (ι → ℝ) → ℝ} {V : Set (ι → ℝ)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ 2 f V) :
    HasC12On (fun p : ℝ × (ι → ℝ) ↦ f p.2) (fun _ ↦ 0) (fun i p ↦ pd f i p.2)
      (fun i k p ↦ pd2 f i k p.2) (Prod.snd ⁻¹' V) := by
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) V := hf.fderiv_of_isOpen hV one_add_one_eq_two.le
  have hs : ContinuousOn (Prod.snd : ℝ × (ι → ℝ) → ι → ℝ) (Prod.snd ⁻¹' V) :=
    continuous_snd.continuousOn
  -- the two orders of differentiation agree on `V`
  have hsymm {p : ℝ × (ι → ℝ)} (hp : p.2 ∈ V) (i k : ι) : pd2 f i k p.2 = pd2 f k i p.2 :=
    (hf.contDiffAt (hV.mem_nhds hp)).isSymmSndFDerivAt (by simp) _ _
  refine ⟨fun p _ ↦ ?_, fun i p hp ↦ ?_, fun i k p hp ↦ ?_, hf.continuousOn.comp hs fun _ h ↦ h,
    continuousOn_const,
    fun i ↦ (MathFinLib.continuousOn_pd hV hf i).comp hs fun _ h ↦ h,
    fun i k ↦ (MathFinLib.continuousOn_pd2 hV hf i k).comp hs fun _ h ↦ h⟩
  · simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (f p.2)
  · exact (((hf.contDiffAt (hV.mem_nhds hp)).differentiableAt two_ne_zero).hasFDerivAt.comp p
      hasFDerivAt_snd).hasLineDerivAt _
  · rw [hsymm hp]
    exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp p.2
      ((hf'.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt).comp p
        hasFDerivAt_snd).hasLineDerivAt (0, Pi.single k 1)

variable {I : Set ℝ} {D : Set (ι → ℝ)} {f f_t : ℝ × (ι → ℝ) → ℝ}
  {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}

/-- The partial derivative `pd` of the function at a fixed time is the named derivative `f_x`. -/
theorem HasC12On.pd_eq (h : HasC12On f f_t f_x f_xx (I ×ˢ D)) (hD : IsOpen D) {s : ℝ}
    (hs : s ∈ I) {y : ι → ℝ} (hy : y ∈ D) (i : ι) :
    pd (fun y ↦ f (s, y)) i y = f_x i (s, y) :=
  (h.contDiffOn_slice hD hs).2.1 i y hy

/-- The second partial derivative `pd2` of the function at a fixed time is the named derivative
`f_xx`, with the indices in either order. -/
theorem HasC12On.pd2_eq (h : HasC12On f f_t f_x f_xx (I ×ˢ D)) (hD : IsOpen D) {s : ℝ}
    (hs : s ∈ I) {y : ι → ℝ} (hy : y ∈ D) (i k : ι) :
    pd2 (fun y ↦ f (s, y)) i k y = f_xx i k (s, y) :=
  (h.contDiffOn_slice hD hs).2.2 i k y hy

theorem HasC12On.continuousOn_pd (h : HasC12On f f_t f_x f_xx (I ×ˢ D)) (hD : IsOpen D)
    (i : ι) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ pd (fun y ↦ f (p.1, y)) i p.2) (I ×ˢ D) :=
  (h.continuousOn_space i).congr fun _ hp ↦ h.pd_eq hD hp.1 hp.2 i

theorem HasC12On.continuousOn_pd2 (h : HasC12On f f_t f_x f_xx (I ×ˢ D)) (hD : IsOpen D)
    (i k : ι) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ pd2 (fun y ↦ f (p.1, y)) i k p.2) (I ×ˢ D) :=
  (h.continuousOn_space_space i k).congr fun _ hp ↦ h.pd2_eq hD hp.1 hp.2 i k

omit [Fintype ι] in
/-- At an interior time the named derivative `f_t` is the derivative in time. -/
theorem HasC12On.hasDerivAt_time (h : HasC12On f f_t f_x f_xx (I ×ˢ D)) (hD : IsOpen D) {s : ℝ}
    (hs : s ∈ interior I) {y : ι → ℝ} (hy : y ∈ D) :
    HasDerivAt (fun r ↦ f (r, y)) (f_t (s, y)) s := by
  have h1 := h.time (s, y) (by
    rw [interior_prod_eq, hD.interior_eq]
    exact ⟨hs, hy⟩)
  rw [HasLineDerivAt, ← sub_self s] at h1
  simpa using h1.comp_sub_const s s

/-- A function on `I × D` is of class `C^{1,2}` if at each time it is `C²` in the state, it has a
derivative in time, and these derivatives are continuous in both variables. -/
private lemma hasC12On_of_contDiffOn_slice (hD : IsOpen D) (hc : ContinuousOn f (I ×ˢ D))
    (ht : ∀ s ∈ interior I, ∀ y ∈ D, HasDerivAt (fun r ↦ f (r, y)) (f_t (s, y)) s)
    (hct : ContinuousOn f_t (I ×ˢ D)) (h2 : ∀ s ∈ I, ContDiffOn ℝ 2 (fun y ↦ f (s, y)) D)
    (hcx : ∀ i, ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ pd (fun y ↦ f (p.1, y)) i p.2) (I ×ˢ D))
    (hcxx : ∀ i k, ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ pd2 (fun y ↦ f (p.1, y)) i k p.2)
      (I ×ˢ D)) :
    HasC12On f f_t (fun i p ↦ pd (fun y ↦ f (p.1, y)) i p.2)
      (fun i k p ↦ pd2 (fun y ↦ f (p.1, y)) k i p.2) (I ×ˢ D) where
  time := by
    rintro ⟨s, y⟩ hp
    rw [interior_prod_eq, hD.interior_eq] at hp
    have h1 : HasDerivAt (fun r ↦ f (s + r, y)) (f_t (s, y)) 0 :=
      HasDerivAt.comp_const_add (f := fun r ↦ f (r, y)) s 0
        (by rw [add_zero]; exact ht s hp.1 y hp.2)
    simpa [HasLineDerivAt] using h1
  space := by
    rintro i ⟨s, y⟩ ⟨hs, hy⟩
    have h1 := (((h2 s hs).contDiffAt (hD.mem_nhds hy)).differentiableAt
      two_ne_zero).hasFDerivAt.hasLineDerivAt (Pi.single i (1 : ℝ))
    simpa [HasLineDerivAt, pd] using h1
  space_space := by
    rintro i k ⟨s, y⟩ ⟨hs, hy⟩
    have h1 := (h2 s hs).fderiv_of_isOpen hD (m := 1) one_add_one_eq_two.le
    have h3 := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp y
      ((h1.contDiffAt (hD.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt).hasLineDerivAt
        (Pi.single k (1 : ℝ))
    simpa [HasLineDerivAt, pd, pd2, Function.comp_def] using h3
  continuousOn := hc
  continuousOn_time := hct
  continuousOn_space := hcx
  continuousOn_space_space i k := hcxx k i

end Class

section Time

variable {E : Type*} {x : ℝ≥0 → E} {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {t : ℝ≥0}

/-- A function which is continuous on `[0, t] × D`, read at the time `min s t`, is continuous for
all times. -/
theorem continuousOn_clamp [TopologicalSpace E] {D : Set E} {f : ℝ × E → ℝ}
    (hf : ContinuousOn f (Icc 0 (t : ℝ) ×ˢ D)) :
    ContinuousOn (fun p : ℝ≥0 × E ↦ f ((min p.1 t : ℝ≥0), p.2)) (univ ×ˢ D) :=
  hf.comp (by fun_prop) fun p hp ↦
    ⟨⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩, hp.2⟩

/-- A function which is continuous on `[0, t] × E`, read at the time `min s t`, is continuous. -/
theorem continuous_clamp [TopologicalSpace E] {f : ℝ × E → ℝ}
    (hf : ContinuousOn f (Icc 0 (t : ℝ) ×ˢ univ)) :
    Continuous fun p : ℝ≥0 × E ↦ f ((min p.1 t : ℝ≥0), p.2) := by
  simpa [continuousOn_univ] using continuousOn_clamp hf

/-- **The increments in time.** Let `f (s, y)` have a time derivative `f_t` for `0 < s < t`, and let
both be continuous on `[0, t] × E`. Over each cell the space variable stays at the value of the
càdlàg path at the right end. The sums of the increments in time converge to the integral of
`f_t (s, x_s)` over `(0, t]`. -/
private lemma IsGridSequence.tendsto_sum_time [NormedAddCommGroup E] [ProperSpace E]
    (hg : IsGridSequence g n) (hx : IsCadlag x)
    {f f_t : ℝ × E → ℝ} (hf : ContinuousOn f (Icc 0 (t : ℝ) ×ˢ univ))
    (hf_t : ∀ s ∈ Ioo 0 (t : ℝ), ∀ y ∈ univ,
      HasDerivAt (fun r ↦ f (r, y)) (f_t (s, y)) s)
    (hf_tc : ContinuousOn f_t (Icc 0 (t : ℝ) ×ˢ univ)) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m),
      (f ((min (g m (k + 1)) t : ℝ≥0), x (min (g m (k + 1)) t))
        - f ((min (g m k) t : ℝ≥0), x (min (g m (k + 1)) t)))) atTop
      (𝓝 (∫ s in Ioc 0 t, f_t (s, x s) ∂timeMeasure)) := by
  borelize E
  set h : ℝ × E → ℝ := fun p ↦ f_t ((min p.1.toNNReal t : ℝ≥0), p.2) with hh
  have hhc : Continuous h := (continuous_clamp hf_tc).comp
    ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
  have hht {r : ℝ} (hr : r ∈ Icc 0 (t : ℝ)) (y : E) : h (r, y) = f_t (r, y) := by
    have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [hh, min_eq_left h1, Real.coe_toNNReal _ hr.1]
  obtain ⟨R, hR⟩ := exists_norm_le_and_norm_leftLim_le hx t
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := 0) (b := (t : ℝ))).prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hhc.continuousOn
  -- the integrand with the space variable at the right end of the cell
  set G : ℕ → ℝ → ℝ := fun m r ↦
    h (r, x (min (g m (cellIndex (g m) (n m) r.toNNReal + 1)) t)) with hG
  have hGm (m : ℕ) : Measurable (G m) := by
    refine hhc.measurable.comp (measurable_id.prodMk ?_)
    exact (measurable_from_nat (f := fun k ↦ x (min (g m (k + 1)) t))).comp
      ((monotone_cellIndex (g m) (n m)).measurable.comp measurable_real_toNNReal)
  have hGb (m : ℕ) {r : ℝ} (hr : r ∈ Icc 0 (t : ℝ)) : ‖G m r‖ ≤ C :=
    hC _ ⟨hr, by simpa using (hR _ (min_le_right _ t)).1⟩
  have hGi (m : ℕ) {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable (G m) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.2 hab)]
    refine Integrable.of_bound (hGm m).aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hGb m ⟨?_, ?_⟩)
    · exact a.coe_nonneg.trans hr.1.le
    · exact hr.2.trans (NNReal.coe_le_coe.2 hb)
  have hcell (m k : ℕ) (hk : k < n m) :
      f ((min (g m (k + 1)) t : ℝ≥0), x (min (g m (k + 1)) t))
        - f ((min (g m k) t : ℝ≥0), x (min (g m (k + 1)) t))
      = ∫ r in ((min (g m k) t : ℝ≥0) : ℝ)..((min (g m (k + 1)) t : ℝ≥0) : ℝ), G m r := by
    have hab : min (g m k) t ≤ min (g m (k + 1)) t := min_le_min_right t (hg.mono m k.le_succ)
    have hab' := NNReal.coe_le_coe.2 hab
    have hbt := NNReal.coe_le_coe.2 (min_le_right (g m (k + 1)) t)
    have hsub {r : ℝ} (hr : r ∈ Icc ((min (g m k) t : ℝ≥0) : ℝ) (min (g m (k + 1)) t : ℝ≥0)) :
        r ∈ Icc 0 (t : ℝ) := ⟨(NNReal.coe_nonneg _).trans hr.1, hr.2.trans hbt⟩
    set y := x (min (g m (k + 1)) t)
    have h1 : ContinuousOn (fun r : ℝ ↦ f_t (r, y))
        (Icc ((min (g m k) t : ℝ≥0) : ℝ) (min (g m (k + 1)) t : ℝ≥0)) :=
      hf_tc.comp (by fun_prop) fun r hr ↦ ⟨hsub hr, mem_univ _⟩
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab'
      (f := fun r ↦ f (r, y)) (f' := fun r ↦ f_t (r, y))
      (hf.comp (by fun_prop) fun r hr ↦ ⟨hsub hr, mem_univ _⟩)
      (fun r hr ↦ hf_t r ⟨(NNReal.coe_nonneg _).trans_lt hr.1, hr.2.trans_le hbt⟩ y (mem_univ y))
      (by rw [← uIcc_of_le hab'] at h1; exact h1.intervalIntegrable),
      intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le hab']
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
    have h2 : min (g m k) t < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hr.1
    have h3 : r.toNNReal ≤ min (g m (k + 1)) t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h4 : g m k < r.toNNReal := (min_lt_iff.1 h2).resolve_right
      (h3.trans (min_le_right _ _)).not_gt
    simp only [hG]
    rw [cellIndex_eq (hg.mono m) hk ⟨h4, h3.trans (min_le_left _ _)⟩, hht (hsub ⟨hr.1.le, hr.2⟩)]
  have hlim : Tendsto (fun m ↦ ∫ r in (0 : ℝ)..t, G m r) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, h (r, x r.toNNReal))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (.of_forall fun m ↦ (hGm m).aestronglyMeasurable)
      (.of_forall fun m ↦ .of_forall fun r hr ↦ ?_) intervalIntegrable_const
      (.of_forall fun r hr ↦ ?_)
    · rw [uIoc_of_le t.coe_nonneg] at hr
      exact hGb m ⟨hr.1.le, hr.2⟩
    · rw [uIoc_of_le t.coe_nonneg] at hr
      have h1 := (continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous r.toNNReal)).tendsto.comp
        (hg.tendsto_min_cell_right (Real.toNNReal_pos.2 hr.1) (Real.toNNReal_le_iff_le_coe.2 hr.2))
      exact (hhc.tendsto (r, x r.toNNReal)).comp (tendsto_const_nhds.prodMk_nhds h1)
  have he : ∫ s in Ioc 0 t, f_t (s, x s) ∂timeMeasure = ∫ r in (0 : ℝ)..t, h (r, x r.toNNReal) := by
    rw [ItoIntegralL2.timeMeasure_Ioc_eq_interval (g := fun s ↦ f_t (s, x s))]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [hht hr, Real.coe_toNNReal _ hr.1]
  rw [he]
  refine hlim.congr' ?_
  filter_upwards [hg.tendsto_last.eventually_ge_atTop t] with m hm
  rw [Finset.sum_congr rfl fun k hk ↦ hcell m k (Finset.mem_range.1 hk),
    intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k ↦ ((min (g m k) t : ℝ≥0) : ℝ)) fun k _ ↦
        hGi m (min_le_min_right t (hg.mono m k.le_succ)) (min_le_right _ _)]
  simp only [hg.zero, min_eq_left zero_le, min_eq_right hm, NNReal.coe_zero]

end Time

/-! ### The increments in space -/

section Space

variable {x : ℝ≥0 → ι → ℝ} {q : ι → ι → ℝ≥0 → ℝ} {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {t : ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
/-- A sum with left end points up to `t` uses the values of the integrand up to `t` only. -/
theorem pathLeftSum_congr {g : ℕ → ℝ≥0} (hg : Monotone g) {y z v : ℝ≥0 → ℝ}
    (h : ∀ s ≤ t, y s = z s) (n : ℕ) : pathLeftSum y v g n t = pathLeftSum z v g n t := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases le_total (g k) t with hk | hk
  · rw [h _ hk]
  · rw [min_eq_right hk, min_eq_right (hk.trans (hg k.le_succ)), sub_self, mul_zero, mul_zero]

omit [DecidableEq ι] in
/-- The sums of the squared increments of a path stay bounded, if they converge for each
coordinate. -/
private lemma exists_eventually_sum_sq_le {a : ι → ℝ}
    (h : ∀ i, Tendsto (fun m ↦ pathProductSum (x · i) (x · i) (g m) (n m) t) atTop (𝓝 (a i))) :
    ∃ C, ∀ᶠ m in atTop, ∑ k ∈ Finset.range (n m),
      ‖x (min (g m (k + 1)) t) - x (min (g m k) t)‖ ^ 2 ≤ C := by
  refine ⟨∑ i, a i + 1, ?_⟩
  filter_upwards [(tendsto_finsetSum Finset.univ fun i _ ↦ h i).eventually_le_const
    (lt_add_one (∑ i, a i))] with m hm
  refine (Finset.sum_le_sum fun k _ ↦ norm_sq_le_sum_sq _).trans ?_
  rw [Finset.sum_comm]
  simpa only [pathProductSum, cellProduct, Pi.sub_apply, ← pow_two] using hm

/-- **The increments in space.** Let the functions `F s` be twice continuously differentiable, with
derivatives continuous in time and space together. The increments of `F` over the cells, with the
time at the left end, are the sums `∑ ∂ᵢF Δxᵢ` plus a term that converges. Its limit is
`½ ∑ ∫ ∂ᵢⱼF (s, x_{s-}) dμᵢⱼ` plus the sum of the remainders over the jumps, for signed measures `μ`
with `μᵢⱼ (0, s] = qᵢⱼ(s)`. -/
private lemma IsGridSequence.summable_and_tendsto_sum_space (hg : IsGridSequence g n)
    (hx : IsCadlag x)
    {F : ℝ≥0 → (ι → ℝ) → ℝ} (hF : ∀ s, ContDiff ℝ 2 (F s))
    (hF0 : Continuous fun p : ℝ≥0 × (ι → ℝ) ↦ F p.1 p.2)
    (hF1 : ∀ i, Continuous fun p : ℝ≥0 × (ι → ℝ) ↦ pd (F p.1) i p.2)
    (hF2 : ∀ i j, Continuous fun p : ℝ≥0 × (ι → ℝ) ↦ pd2 (F p.1) i j p.2)
    (hq : ∀ i j, ∀ s ≤ t,
      Tendsto (fun m ↦ pathProductSum (x · i) (x · j) (g m) (n m) s) atTop (𝓝 (q i j s)))
    {μ : ι → ι → VectorMeasure ℝ≥0 ℝ} [∀ i j, IsFiniteMeasure (μ i j).variation]
    (hμ : ∀ i j, ∀ s ≤ t, μ i j (Ioc 0 s) = q i j s) :
    Summable (fun s : Ioc 0 t ↦ taylorRemainder (F s) (leftLim x s) (x s)) ∧
      Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m), (F (min (g m k) t) (x (min (g m (k + 1)) t))
          - F (min (g m k) t) (x (min (g m k) t)))
        - ∑ i, pathLeftSum (fun s ↦ pd (F s) i (x s)) (x · i) (g m) (n m) t) atTop
        (𝓝 ((1 / 2) * ∑ i, ∑ j, ∫ᵛ s in Ioc 0 t, pd2 (F s) i j (leftLim x s) ∂•μ i j
          + ∑' s : Ioc 0 t, taylorRemainder (F s) (leftLim x s) (x s))) := by
  obtain ⟨C, hC⟩ := exists_eventually_sum_sq_le fun i ↦ hq i i t le_rfl
  obtain ⟨hsum, hrem⟩ := hg.summable_and_tendsto_sum_remainder hx
    (ρ := fun s ↦ taylorRemainder (F s)) (continuous_taylorRemainder hF0 hF1 hF2)
    (fun R ε hε ↦ exists_abs_taylorRemainder_le hF hF2 t R hε) hC
  refine ⟨hsum, ?_⟩
  have h2 (i j : ι) : Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m),
      pd2 (F (g m k)) i j (x (g m k)) * cellProduct (x · i) (x · j) (g m) t k) atTop
      (𝓝 (∫ᵛ s in Ioc 0 t, pd2 (F s) i j (leftLim x s) ∂•μ i j)) := by
    obtain ⟨hz, hzl⟩ := isCadlag_comp_prodMk hx (hF2 i j)
    have hb : ∀ᶠ m in atTop, ∑ k ∈ Finset.range (n m),
        |cellProduct (x · i) (x · j) (g m) t k| ≤ (q i i t + q j j t) / 2 + 1 := by
      filter_upwards [(((hq i i t le_rfl).add (hq j j t le_rfl)).div_const 2).eventually_le_const
        (lt_add_one _)] with m hm
      refine (Finset.sum_le_sum fun k _ ↦ abs_cellProduct_le _ _ _ _ _).trans ?_
      rwa [← Finset.sum_div, Finset.sum_add_distrib]
    simpa only [hzl] using hg.tendsto_sum_mul_cellProduct (isCadlag_coord hx i)
      (isCadlag_coord hx j) hz (hq i j) hb (hμ i j)
  refine (((tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
    h2 i j).const_mul (1 / 2)).add hrem).congr fun m ↦ ?_
  have hterm (k : ℕ) : F (min (g m k) t) (x (min (g m (k + 1)) t))
      - F (min (g m k) t) (x (min (g m k) t))
      = ∑ i, pd (F (g m k)) i (x (g m k)) * (x (min (g m (k + 1)) t) i - x (min (g m k) t) i)
        + (1 / 2) * ∑ i, ∑ j, pd2 (F (g m k)) i j (x (g m k))
          * cellProduct (x · i) (x · j) (g m) t k
        + taylorRemainder (F (min (g m k) t)) (x (min (g m k) t)) (x (min (g m (k + 1)) t)) := by
    rcases le_total (g m k) t with hk | hk
    · simp only [taylorRemainder, cellProduct, min_eq_left hk]
      ring
    · simp [taylorRemainder, cellProduct, hk, hk.trans (hg.mono m k.le_succ)]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [pathLeftSum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (n m)), ← Finset.mul_sum]
  have h3 : ∑ k ∈ Finset.range (n m), ∑ i, ∑ j, pd2 (F (g m k)) i j (x (g m k))
        * cellProduct (x · i) (x · j) (g m) t k
      = ∑ i, ∑ j, ∑ k ∈ Finset.range (n m), pd2 (F (g m k)) i j (x (g m k))
        * cellProduct (x · i) (x · j) (g m) t k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [h3]
  ring

end Space

/-! ### The cut-off -/

section Cutoff

variable {D K : Set (ι → ℝ)} {t : ℝ≥0}
  {f f_t : ℝ × (ι → ℝ) → ℝ} {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
/-- A twice continuously differentiable function with support in the open set `D` which is `1` near
the compact set `K`. -/
theorem exists_contDiff_cutoff (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D) :
    ∃ χ : (ι → ℝ) → ℝ, ContDiff ℝ 2 χ ∧ tsupport χ ⊆ D ∧ ∀ y ∈ K, χ =ᶠ[𝓝 y] fun _ ↦ 1 := by
  obtain ⟨K₂, h2, h2K, h2D⟩ := exists_compact_between hK hD hKD
  obtain ⟨K₁, h1, h1K, h1D⟩ := exists_compact_between hK isOpen_interior h2K
  obtain ⟨χ, h3, -, h4, h5⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (isOpen_interior (s := K₂)) h1.isClosed h1D
  refine ⟨χ, h3, ?_, fun y hy ↦ ?_⟩
  · rw [tsupport, h4]
    exact (closure_minimal interior_subset h2.isClosed).trans h2D
  · filter_upwards [mem_interior_iff_mem_nhds.1 (h1K hy)] with v hv using (h5 v).1 hv

omit [Fintype ι] [DecidableEq ι] in
/-- A continuous function with support in the open set `D` times a function which is continuous for
the space variable in `D`. -/
theorem continuousOn_mul_of_tsupport (hD : IsOpen D) {u : (ι → ℝ) → ℝ} (hu : Continuous u)
    (huD : tsupport u ⊆ D) {w : ℝ × (ι → ℝ) → ℝ} {S : Set ℝ} (hw : ContinuousOn w (S ×ˢ D)) :
    ContinuousOn (fun p ↦ u p.2 * w p) (S ×ˢ univ) := by
  rintro ⟨s, y⟩ ⟨hs, -⟩
  by_cases hy : y ∈ tsupport u
  · have h1 : ContinuousWithinAt w (S ×ˢ D) (s, y) := hw _ ⟨hs, huD hy⟩
    have h2 : S ×ˢ D ∈ 𝓝[S ×ˢ univ] (s, y) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod self_mem_nhdsWithin (hD.mem_nhds (huD hy))
    exact (hu.comp continuous_snd).continuousWithinAt.mul (h1.mono_of_mem_nhdsWithin h2)
  · have h1 : u =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
    have h2 : (fun p : ℝ × (ι → ℝ) ↦ u p.2 * w p) =ᶠ[𝓝[S ×ˢ univ] (s, y)] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually h1)] with p hp
      rw [show u p.2 = 0 from hp, zero_mul]
    exact continuousWithinAt_const.congr_of_eventuallyEq h2
      (by rw [show u y = 0 from h1.self_of_nhds, zero_mul])

section Product

variable {χ h : (ι → ℝ) → ℝ} {y : ι → ℝ}

omit [Fintype ι] in
private lemma pd_mul [Finite ι] (hχ : DifferentiableAt ℝ χ y) (hh : DifferentiableAt ℝ h y)
    (i : ι) : pd (fun v ↦ χ v * h v) i y = χ y * pd h i y + pd χ i y * h y := by
  have := Fintype.ofFinite ι
  rw [pd, fderiv_fun_mul hχ hh]
  simp only [pd, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma pd2_mul (hχ : ContDiffAt ℝ 2 χ y) (hh : ContDiffAt ℝ 2 h y) (i j : ι) :
    pd2 (fun v ↦ χ v * h v) i j y
      = χ y * pd2 h i j y + pd χ i y * pd h j y + pd χ j y * pd h i y + pd2 χ i j y * h y := by
  have hd {u : (ι → ℝ) → ℝ} (hu : ContDiffAt ℝ 2 u y) : ∀ᶠ v in 𝓝 y, DifferentiableAt ℝ u v :=
    (hu.eventually (by simp)).mono fun v hv ↦ hv.differentiableAt two_ne_zero
  have h1 : fderiv ℝ (fun v ↦ χ v * h v) =ᶠ[𝓝 y] χ • fderiv ℝ h + h • fderiv ℝ χ := by
    filter_upwards [hd hχ, hd hh] with v h1 h2 using fderiv_fun_mul h1 h2
  have h2 {u : (ι → ℝ) → ℝ} (hu : ContDiffAt ℝ 2 u y) : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
  have h3 := ((hd hχ).self_of_nhds.hasFDerivAt.smul (h2 hh).hasFDerivAt).add
    ((hd hh).self_of_nhds.hasFDerivAt.smul (h2 hχ).hasFDerivAt)
  rw [pd2, h1.fderiv_eq, h3.fderiv]
  simp only [pd, pd2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
private lemma pd_eq_zero (h0 : h =ᶠ[𝓝 y] 0) (i : ι) : pd h i y = 0 := by
  rw [pd, h0.fderiv_eq]
  simp

omit [Fintype ι] in
private lemma pd2_eq_zero (h0 : h =ᶠ[𝓝 y] 0) (i j : ι) : pd2 h i j y = 0 := by
  rw [pd2, h0.fderiv.fderiv_eq]
  simp

end Product

/-- **The cut-off.** A smooth function with support in the open set `D` times a function which is
once continuously differentiable in time and twice in space for the space variable in `D`. -/
private lemma hasC12On_cutoff (hf : HasC12On f f_t f_x f_xx (Icc 0 (t : ℝ) ×ˢ D))
    (hD : IsOpen D) {χ : (ι → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (hχD : tsupport χ ⊆ D) :
    ∃ (f_x' : ι → ℝ × (ι → ℝ) → ℝ) (f_xx' : ι → ι → ℝ × (ι → ℝ) → ℝ),
      HasC12On (fun p ↦ χ p.2 * f p) (fun p ↦ χ p.2 * f_t p) f_x' f_xx'
        (Icc 0 (t : ℝ) ×ˢ univ) := by
  have hpd (i : ι) : Continuous (pd χ i) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpd2 (i j : ι) : Continuous (pd2 χ i j) := (((hχ.fderiv_right (m := 1)
    one_add_one_eq_two.le).continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
      continuous_const
  -- the derivatives of `χ` vanish where `χ` vanishes near the point
  have hsub {u : (ι → ℝ) → ℝ} (hu : ∀ y, χ =ᶠ[𝓝 y] 0 → u y = 0) : tsupport u ⊆ D := by
    refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport χ)).trans hχD
    by_contra h
    exact hy (hu y (notMem_tsupport_iff_eventuallyEq.1 h))
  have hpdD (i : ι) : tsupport (pd χ i) ⊆ D := hsub fun y hy ↦ pd_eq_zero hy i
  have hpd2D (i j : ι) : tsupport (pd2 χ i j) ⊆ D := hsub fun y hy ↦ pd2_eq_zero hy i j
  have hz {y : ι → ℝ} (hy : y ∉ D) : χ =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (hχD h)
  have hzm {y : ι → ℝ} (hy : y ∉ D) (h : (ι → ℝ) → ℝ) : (fun v ↦ χ v * h v) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hz hy] with v hv
    simp [hv]
  have hat {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) {y : ι → ℝ} (hy : y ∈ D) :
      ContDiffAt ℝ 2 (fun y ↦ f (s, y)) y :=
    (hf.contDiffOn_slice hD hs).1.contDiffAt (hD.mem_nhds hy)
  refine ⟨_, _, hasC12On_of_contDiffOn_slice isOpen_univ
    (continuousOn_mul_of_tsupport hD hχ.continuous hχD hf.continuousOn) (fun s hs y _ ↦ ?_)
    (continuousOn_mul_of_tsupport hD hχ.continuous hχD hf.continuousOn_time) (fun s hs ↦ ?_)
    (fun i ↦ ?_) fun i j ↦ ?_⟩
  · by_cases hy : y ∈ D
    · exact (hf.hasDerivAt_time hD hs hy).const_mul (χ y)
    · simpa [(hz hy).self_of_nhds] using hasDerivAt_const s (0 : ℝ)
  · refine contDiffOn_univ.2 (contDiff_iff_contDiffAt.2 fun y ↦ ?_)
    by_cases hy : y ∈ D
    · exact hχ.contDiffAt.mul (hat hs hy)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzm hy _)
  · refine ((continuousOn_mul_of_tsupport hD hχ.continuous hχD (hf.continuousOn_pd hD i)).add
      (continuousOn_mul_of_tsupport hD (hpd i) (hpdD i) hf.continuousOn)).congr ?_
    rintro ⟨s, y⟩ ⟨hs, -⟩
    by_cases hy : y ∈ D
    · exact pd_mul (hχ.contDiffAt.differentiableAt two_ne_zero)
        ((hat hs hy).differentiableAt two_ne_zero) i
    · simp [pd_eq_zero (hzm hy _), pd_eq_zero (hz hy), (hz hy).self_of_nhds]
  · refine ((((continuousOn_mul_of_tsupport hD hχ.continuous hχD (hf.continuousOn_pd2 hD i j)).add
      (continuousOn_mul_of_tsupport hD (hpd i) (hpdD i) (hf.continuousOn_pd hD j))).add
      (continuousOn_mul_of_tsupport hD (hpd j) (hpdD j) (hf.continuousOn_pd hD i))).add
      (continuousOn_mul_of_tsupport hD (hpd2 i j) (hpd2D i j) hf.continuousOn)).congr ?_
    rintro ⟨s, y⟩ ⟨hs, -⟩
    by_cases hy : y ∈ D
    · exact pd2_mul hχ.contDiffAt (hat hs hy) i j
    · simp [pd2_eq_zero (hzm hy _), pd2_eq_zero (hz hy), pd_eq_zero (hz hy), (hz hy).self_of_nhds]

end Cutoff

/-! ### The formula -/

section Formula

variable {x : ℝ≥0 → ι → ℝ} {q : ι → ι → ℝ≥0 → ℝ}
  {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {t T : ℝ≥0} {f f_t : ℝ × (ι → ℝ) → ℝ} {D : Set (ι → ℝ)}
  {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}

/-- A path in `D` up to the time `t` has a cut-off of `f` which is of class `C^{1,2}` on the whole
space and agrees with `f` near the path and its left limits up to `t`. -/
private lemma exists_hasC12On_eventuallyEq (hx : IsCadlag x) (hD : IsOpen D)
    (hxD : ∀ s ≤ t, x s ∈ D ∧ leftLim x s ∈ D)
    (hf : HasC12On f f_t f_x f_xx (Icc 0 (t : ℝ) ×ˢ D)) :
    ∃ (f' f_t' : ℝ × (ι → ℝ) → ℝ) (f_x' : ι → ℝ × (ι → ℝ) → ℝ)
      (f_xx' : ι → ι → ℝ × (ι → ℝ) → ℝ),
      HasC12On f' f_t' f_x' f_xx' (Icc 0 (t : ℝ) ×ˢ univ) ∧ (∀ s ≤ t, ∀ r,
      f_t' (r, x s) = f_t (r, x s) ∧ (fun y ↦ f' (r, y)) =ᶠ[𝓝 (x s)] (fun y ↦ f (r, y)) ∧
        (fun y ↦ f' (r, y)) =ᶠ[𝓝 (leftLim x s)] (fun y ↦ f (r, y))) := by
  obtain ⟨K, hK, hKD, hxK⟩ := exists_isCompact_subset_of_isCadlag hx hD hxD
  obtain ⟨χ, hχ, hχD, hχ1⟩ := exists_contDiff_cutoff hK hD hKD
  have h1 {y : ι → ℝ} (hy : y ∈ K) (r : ℝ) :
      (fun v ↦ χ v * f (r, v)) =ᶠ[𝓝 y] fun v ↦ f (r, v) := by
    filter_upwards [hχ1 y hy] with v hv
    rw [hv, one_mul]
  obtain ⟨f_x', f_xx', hf'⟩ := hasC12On_cutoff hf hD hχ hχD
  refine ⟨_, _, _, _, hf', fun s hs r ↦ ⟨?_, h1 (hxK s hs).1 r, h1 (hxK s hs).2 r⟩⟩
  simp only [(hχ1 _ (hxK s hs).1).self_of_nhds, one_mul]

/-- The formula for a function on the whole space. -/
private lemma HasCovariationAlong.ito_formula_univ (h : HasCovariationAlong g n T x q)
    (hg : IsGridSequence g n) (hx : IsCadlag x) (ht : t ≤ T)
    (hf : HasC12On f f_t f_x f_xx (Icc 0 (t : ℝ) ×ˢ univ)) :
    Summable (fun s : Ioc 0 t ↦
        taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s)) ∧
      Tendsto (fun m ↦ ∑ i, pathLeftSum (fun s ↦ pd (fun y ↦ f (s, y)) i (x s)) (x · i)
          (g m) (n m) t) atTop
        (𝓝 (f (t, x t) - f (0, x 0) - ∫ s in Ioc 0 t, f_t (s, x s) ∂timeMeasure
          - (1 / 2) * ∑ i, ∑ j, ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i j (leftLim x s)
              ∂•(h.boundedVariationOn hg hx i j).vectorMeasure
          - ∑' s : Ioc 0 t, taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s))) := by
  set μ : ι → ι → VectorMeasure ℝ≥0 ℝ := fun i j ↦ (h.boundedVariationOn hg hx i j).vectorMeasure
  have hμ (i j : ι) (s : ℝ≥0) (hs : s ≤ t) : μ i j (Ioc 0 s) = q i j s :=
    h.vectorMeasure_Ioc hg hx i j (hs.trans ht)
  -- the same function with the time stopped at `t`
  set F : ℝ≥0 → (ι → ℝ) → ℝ := fun s y ↦ f ((min s t : ℝ≥0), y) with hF
  have hFf {s : ℝ≥0} (hs : s ≤ t) : F s = fun y ↦ f (s, y) := by simp only [hF, min_eq_left hs]
  obtain ⟨h1, h2⟩ := hg.summable_and_tendsto_sum_space hx (F := F)
    (fun s ↦ contDiffOn_univ.1
      (hf.contDiffOn_slice isOpen_univ
        ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩).1)
    (continuous_clamp hf.continuousOn)
    (fun i ↦ continuous_clamp (hf.continuousOn_pd isOpen_univ i))
    (fun i j ↦ continuous_clamp (hf.continuousOn_pd2 isOpen_univ i j))
    (fun i j s hs ↦ h.tendsto i j s (hs.trans ht)) hμ
  have hJ (s : Ioc 0 t) : taylorRemainder (F s) (leftLim x s) (x s)
      = taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s) := by rw [hFf s.2.2]
  have hI (i j : ι) : ∫ᵛ s in Ioc 0 t, pd2 (F s) i j (leftLim x s) ∂•μ i j
      = ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i j (leftLim x s) ∂•μ i j :=
    VectorMeasure.setIntegral_congr_fun fun s hs ↦ by simp only [hFf hs.2]
  simp only [hJ, hI] at h1 h2
  refine ⟨h1, ?_⟩
  have h3 := hg.tendsto_sum_time hx hf.continuousOn
    (fun s hs y hy ↦ hf.hasDerivAt_time isOpen_univ (by rwa [interior_Icc]) hy)
    hf.continuousOn_time
  have h4 := (h3.const_sub (f (t, x t) - f (0, x 0))).sub h2
  rw [← sub_sub] at h4
  refine h4.congr' ?_
  filter_upwards [hg.tendsto_last.eventually_ge_atTop t] with m hm
  have h5 := Finset.sum_range_sub (fun k ↦ f ((min (g m k) t : ℝ≥0), x (min (g m k) t))) (n m)
  simp only [hg.zero, min_eq_left zero_le, min_eq_right hm, NNReal.coe_zero] at h5
  have h6 (i : ι) : pathLeftSum (fun s ↦ pd (F s) i (x s)) (x · i) (g m) (n m) t
      = pathLeftSum (fun s ↦ pd (fun y ↦ f (s, y)) i (x s)) (x · i) (g m) (n m) t :=
    pathLeftSum_congr (hg.mono m) (fun s hs ↦ by rw [hFf hs]) _
  have h7 : ∑ k ∈ Finset.range (n m), (F (min (g m k) t) (x (min (g m (k + 1)) t))
        - F (min (g m k) t) (x (min (g m k) t)))
      = f (t, x t) - f (0, x 0) - ∑ k ∈ Finset.range (n m),
        (f ((min (g m (k + 1)) t : ℝ≥0), x (min (g m (k + 1)) t))
          - f ((min (g m k) t : ℝ≥0), x (min (g m (k + 1)) t))) := by
    rw [← h5, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hFf (min_le_right (g m k) t)]
    ring
  simp only [h6, h7]
  ring

namespace HasCovariationAlong

variable (h : HasCovariationAlong g n T x q) (hg : IsGridSequence g n) (hx : IsCadlag x)

/-- `HasCovariationAlong.ito_formula` with the derivatives in space written as `pd` and `pd2` of the
function at fixed time. -/
private lemma ito_formula_pd (ht : t ≤ T) (hD : IsOpen D)
    (hxD : ∀ s ≤ t, x s ∈ D ∧ leftLim x s ∈ D)
    (hf : HasC12On f f_t f_x f_xx (Icc 0 (t : ℝ) ×ˢ D)) :
    Summable (fun s : Ioc 0 t ↦
        taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s)) ∧
      Tendsto (fun m ↦ ∑ i, pathLeftSum (fun s ↦ pd (fun y ↦ f (s, y)) i (x s)) (x · i)
          (g m) (n m) t) atTop
        (𝓝 (f (t, x t) - f (0, x 0) - ∫ s in Ioc 0 t, f_t (s, x s) ∂timeMeasure
          - (1 / 2) * ∑ i, ∑ j, ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i j (leftLim x s)
              ∂•(h.boundedVariationOn hg hx i j).vectorMeasure
          - ∑' s : Ioc 0 t, taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s))) := by
  obtain ⟨f', f_t', f_x', f_xx', hf', he⟩ := exists_hasC12On_eventuallyEq hx hD hxD hf
  obtain ⟨h1, h2⟩ := h.ito_formula_univ hg hx ht hf'
  have hR (s : Ioc 0 t) : taylorRemainder (fun y ↦ f' ((s : ℝ≥0), y)) (leftLim x s) (x s)
      = taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s) := by
    obtain ⟨-, h3, h4⟩ := he s s.2.2 (s : ℝ≥0)
    simp only [taylorRemainder, pd, pd2, h4.fderiv_eq, h4.fderiv.fderiv_eq]
    have h5 : f' ((s : ℝ≥0), x s) = f ((s : ℝ≥0), x s) := h3.self_of_nhds
    have h6 : f' ((s : ℝ≥0), leftLim x s) = f ((s : ℝ≥0), leftLim x s) := h4.self_of_nhds
    rw [h5, h6]
  refine ⟨h1.congr hR, ?_⟩
  refine Eq.mp (congrArg (fun a ↦ Tendsto _ atTop (𝓝 a)) ?_) (h2.congr fun m ↦
    Finset.sum_congr rfl fun i _ ↦ pathLeftSum_congr (hg.mono m) (fun s hs ↦ by
      simp only [pd, (he s hs s).2.1.fderiv_eq]) _)
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (he t le_rfl t).2.1.self_of_nhds (he 0 zero_le 0).2.1.self_of_nhds)
    (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (he s hs.2 s).1))
    (congrArg (1 / 2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_))) (tsum_congr hR)
  simp only [pd2, (he s hs.2 s).2.2.fderiv.fderiv_eq]

/-- **Föllmer's Itô formula in time and space on an open set.** Let `x` be a càdlàg path with the
covariation `q` along the grids. Let `x` and its left limits stay in the open set `D` up to the time
`t ≤ T`, and let `f (s, y)` be of class `C^{1,2}` on `[0, t] × D`: once continuously
differentiable in `s` and twice in `y` (`HasC12On`). Then
`f (t, x_t) - f (0, x_0) = ∫₀ᵗ ∂ₛf (s, x_s) ds + lim ∑ ∂ᵢf (tₖ, x(tₖ)) Δxᵢ`
`+ ½ ∑ ∫_{(0,t]} ∂ᵢⱼf (s, x_{s-}) dqᵢⱼ + ∑_{0 < s ≤ t} R_s`,
where `R_s` is the remainder of Taylor's formula of second order for the step from `x_{s-}` to
`x_s` at the time `s`. The sum of the remainders converges absolutely, and the limit exists. -/
theorem ito_formula (ht : t ≤ T) (hD : IsOpen D)
    (hxD : ∀ s ≤ t, x s ∈ D ∧ leftLim x s ∈ D)
    (hf : HasC12On f f_t f_x f_xx (Icc 0 (t : ℝ) ×ˢ D)) :
    Summable (fun s : Ioc 0 t ↦
        taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s)) ∧
      Tendsto (fun m ↦ ∑ i, pathLeftSum (fun s ↦ f_x i (s, x s)) (x · i) (g m) (n m) t) atTop
        (𝓝 (f (t, x t) - f (0, x 0) - ∫ s in Ioc 0 t, f_t (s, x s) ∂timeMeasure
          - (1 / 2) * ∑ i, ∑ j, ∫ᵛ s in Ioc 0 t, f_xx i j (s, leftLim x s)
              ∂•(h.boundedVariationOn hg hx i j).vectorMeasure
          - ∑' s : Ioc 0 t, taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s))) := by
  obtain ⟨h1, h2⟩ := h.ito_formula_pd hg hx ht hD hxD hf
  have hmem {s : ℝ≥0} (hs : s ≤ t) : (s : ℝ) ∈ Icc 0 (t : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hs⟩
  have hI (i j : ι) : ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i j (leftLim x s)
        ∂•(h.boundedVariationOn hg hx i j).vectorMeasure
      = ∫ᵛ s in Ioc 0 t, f_xx i j (s, leftLim x s)
        ∂•(h.boundedVariationOn hg hx i j).vectorMeasure :=
    VectorMeasure.setIntegral_congr_fun fun s hs ↦
      hf.pd2_eq hD (hmem hs.2) (hxD s hs.2).2 i j
  simp only [hI] at h2
  exact ⟨h1, h2.congr fun m ↦ Finset.sum_congr rfl fun i _ ↦
    pathLeftSum_congr (hg.mono m) (fun s hs ↦ hf.pd_eq hD (hmem hs) (hxD s hs).1 i) _⟩

/-- **Föllmer's Itô formula with the continuous part of the covariation**, in time and space on an
open set. The hypotheses are those of `HasCovariationAlong.ito_formula`, and the diagonal of the
covariation jumps by the squares of the jumps of `x`. Then
`f (t, x_t) - f (0, x_0) = ∫₀ᵗ ∂ₛf (s, x_s) ds + lim ∑ ∂ᵢf (tₖ, x(tₖ)) Δxᵢ`
`+ ½ ∑ ∫_{(0,t]} ∂ᵢⱼf (s, x_{s-}) dqᶜᵢⱼ`
`+ ∑_{0 < s ≤ t} [f (s, x_s) - f (s, x_{s-}) - ∑ ∂ᵢf (s, x_{s-}) Δxᵢ]`,
where `qᶜ` is the continuous part. The sum over the jumps converges absolutely. -/
theorem ito_formula_continuousPart
    (hj : ∀ i, ∀ s ∈ Ioc 0 T, q i i s - leftLim (q i i) s = (x s i - leftLim x s i) ^ 2)
    (ht : t ≤ T) (hD : IsOpen D) (hxD : ∀ s ≤ t, x s ∈ D ∧ leftLim x s ∈ D)
    (hf : HasC12On f f_t f_x f_xx (Icc 0 (t : ℝ) ×ˢ D)) :
    Summable (fun s : Ioc 0 t ↦ f ((s : ℝ≥0), x s) - f ((s : ℝ≥0), leftLim x s)
        - ∑ i, f_x i ((s : ℝ≥0), leftLim x s) * (x s i - leftLim x s i)) ∧
      Tendsto (fun m ↦ ∑ i, pathLeftSum (fun s ↦ f_x i (s, x s)) (x · i) (g m) (n m) t) atTop
        (𝓝 (f (t, x t) - f (0, x 0) - ∫ s in Ioc 0 t, f_t (s, x s) ∂timeMeasure
          - (1 / 2) * ∑ i, ∑ j, ∫ᵛ s in Ioc 0 t, f_xx i j (s, leftLim x s)
              ∂•(h.boundedVariationOn_continuousCovariation hg hx hj i j).vectorMeasure
          - ∑' s : Ioc 0 t, (f ((s : ℝ≥0), x s) - f ((s : ℝ≥0), leftLim x s)
              - ∑ i, f_x i ((s : ℝ≥0), leftLim x s) * (x s i - leftLim x s i)))) := by
  have hmem {s : ℝ≥0} (hs : s ≤ t) : (s : ℝ) ∈ Icc 0 (t : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hs⟩
  obtain ⟨h1, h2⟩ := h.ito_formula_pd hg hx ht hD hxD hf
  obtain ⟨f', f_t', f_x', f_xx', hf', he⟩ := exists_hasC12On_eventuallyEq hx hD hxD hf
  -- the second derivatives along the path, with the time stopped at `t`
  set z : ι → ι → ℝ≥0 → ℝ := fun i j s ↦ pd2 (fun y ↦ f' ((min s t : ℝ≥0), y)) i j (x s)
  have hz (i j : ι) : IsCadlag (z i j) ∧ ∀ s, leftLim (z i j) s = _ :=
    isCadlag_comp_prodMk hx (continuous_clamp (hf'.continuousOn_pd2 isOpen_univ i j))
  have hzl (i j : ι) {s : ℝ≥0} (hs : s ∈ Ioc 0 t) :
      leftLim (z i j) s = pd2 (fun y ↦ f (s, y)) i j (leftLim x s) := by
    rw [(hz i j).2, min_eq_left hs.2]
    simp only [pd2, (he s hs.2 s).2.2.fderiv.fderiv_eq]
  have hI (i j : ι) (μ : VectorMeasure ℝ≥0 ℝ) : ∫ᵛ s in Ioc 0 t, leftLim (z i j) s ∂•μ
      = ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i j (leftLim x s) ∂•μ :=
    VectorMeasure.setIntegral_congr_fun fun s hs ↦ hzl i j hs
  have h3 (i j : ι) := h.hasSum_leftLim_mul_jump hg hx hj (hz i j).1 i j ht
  simp only [hI] at h3
  have h4 := (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
    hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ h3 i j).mul_left (1 / 2)
  have h5 := h1.hasSum.add h4
  have h6 (s : Ioc 0 t) : f ((s : ℝ≥0), x s) - f ((s : ℝ≥0), leftLim x s)
        - ∑ i, pd (fun y ↦ f ((s : ℝ≥0), y)) i (leftLim x s) * (x s i - leftLim x s i)
      = taylorRemainder (fun y ↦ f ((s : ℝ≥0), y)) (leftLim x s) (x s)
        + 1 / 2 * ∑ i, ∑ j, leftLim (z i j) s
          * ((x s i - leftLim x s i) * (x s j - leftLim x s j)) := by
    simp only [taylorRemainder, hzl _ _ s.2]
    ring
  have h7 := h5.congr_fun h6
  have hx1 (s : Ioc 0 t) (i : ι) : pd (fun y ↦ f ((s : ℝ≥0), y)) i (leftLim x s)
      = f_x i ((s : ℝ≥0), leftLim x s) := hf.pd_eq hD (hmem s.2.2) (hxD s s.2.2).2 i
  have hxx (i j : ι) : ∫ᵛ s in Ioc 0 t, pd2 (fun y ↦ f (s, y)) i j (leftLim x s)
        ∂•(h.boundedVariationOn_continuousCovariation hg hx hj i j).vectorMeasure
      = ∫ᵛ s in Ioc 0 t, f_xx i j (s, leftLim x s)
        ∂•(h.boundedVariationOn_continuousCovariation hg hx hj i j).vectorMeasure :=
    VectorMeasure.setIntegral_congr_fun fun s hs ↦
      hf.pd2_eq hD (hmem hs.2) (hxD s hs.2).2 i j
  have h8 : Tendsto (fun m ↦ ∑ i, pathLeftSum (fun s ↦ f_x i (s, x s)) (x · i) (g m) (n m) t)
      atTop _ := h2.congr fun m ↦ Finset.sum_congr rfl fun i _ ↦
    pathLeftSum_congr (hg.mono m) (fun s hs ↦ hf.pd_eq hD (hmem hs) (hxD s hs).1 i) _
  simp only [← hx1, ← hxx]
  refine ⟨h7.summable, ?_⟩
  rw [h7.tsum_eq]
  convert h8 using 2
  simp only [Finset.sum_sub_distrib]
  ring

end HasCovariationAlong

end Formula

end MathFinLib
