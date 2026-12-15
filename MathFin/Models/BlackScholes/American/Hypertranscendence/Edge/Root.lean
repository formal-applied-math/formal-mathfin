/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Edge.Data
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Cancelling two terms in a square-root germ

The frequency `2π i y` lies on the imaginary axis. If `w` is its principal square root,
differentiating a term `w^(n+2) D(w)` in `y` leaves `w^n E(w)` with analytic `E`. For positive `n`
the same derivative formula holds at the origin by taking the difference quotient. Applied with
the linear and cubic terms removed, this shows that the trace of an analytic germ `A` along the
imaginary axis, minus `b w + c w³` with `b = A'(0)`, is `C²` at `y = 0`.

## Main results

* `edge_root_cancel`: for `A` analytic at `0` there are `b = A'(0)` and `c` such that
  `y ↦ A (√(2π i y)) - b √(2π i y) - c (√(2π i y))³` is `C²` at `0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

square-root singularity, Fourier transform, analytic germ, American put, MSC 44A10, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Filter Set
open scoped Topology
noncomputable section

private def root (y : ℝ) : ℂ := Complex.sqrt (edgeFreq y)

private theorem root_sq (y : ℝ) : root y ^ 2 = edgeFreq y := by
  simp only [root, Complex.sqrt, Complex.cpow_ofNat_inv_pow]

private theorem root_zero : root 0 = 0 := by simp [root, edgeFreq]

private theorem freq_linear (y : ℝ) : edgeFreq y = (y : ℂ) * edgeFreq 1 := by
  simp only [edgeFreq, Complex.ofReal_one]
  ring

private theorem freq_deriv (y : ℝ) : HasDerivAt edgeFreq (edgeFreq 1) y := by
  simpa only [← freq_linear, one_mul] using
    ((hasDerivAt_id' (y : ℂ)).mul_const (edgeFreq 1)).comp_ofReal

private theorem root_cont (y : ℝ) : ContinuousAt root y := by
  apply (Complex.continuousAt_sqrt (z := edgeFreq y) _).comp (freq_deriv y).continuousAt
  left
  simp [edgeFreq]

private theorem root_tendsto : Tendsto root (𝓝 0) (𝓝 0) := by
  simpa only [root_zero] using (root_cont 0).tendsto

private theorem root_deriv {y : ℝ} (hy : y ≠ 0) :
    ∃ e : ℂ, HasDerivAt root e y ∧ 2 * root y * e = edgeFreq 1 := by
  have hz : edgeFreq y ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp [edgeFreq, Real.pi_ne_zero, hy]
  have hd : HasDerivAt root _ y := (Complex.hasDerivAt_sqrt hz).comp y (freq_deriv y)
  refine ⟨_, hd, ?_⟩
  have hs := hd.fun_pow 2
  simp only [root_sq, Nat.cast_ofNat, show 2-1 = (1:ℕ) by decide, pow_one] at hs
  exact hs.unique (freq_deriv y)

private def nextCoeff (n : ℕ) (D : ℂ → ℂ) (w : ℂ) : ℂ :=
  edgeFreq 1 / 2 * (((n+2 : ℕ) : ℂ) * D w + w * deriv D w)

private theorem nextCoeff_analytic (n : ℕ) {D : ℂ → ℂ} (hd : AnalyticAt ℂ D 0) :
    AnalyticAt ℂ (nextCoeff n D) 0 :=
  analyticAt_const.mul ((analyticAt_const.mul hd).add (analyticAt_id.mul hd.deriv))

private theorem remainder_deriv {n : ℕ} (hn : 0 < n) {D : ℂ → ℂ}
    (hd : AnalyticAt ℂ D 0) :
    ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun t => root t ^ (n+2) * D (root t))
      (root y ^ n * nextCoeff n D (root y)) y := by
  filter_upwards [root_tendsto.eventually hd.eventually_analyticAt] with y hy
  by_cases hz : y = 0
  · subst y
    rw [root_zero, zero_pow hn.ne', zero_mul, hasDerivAt_iff_tendsto_slope]
    have hl : Tendsto (fun t => root t ^ n * edgeFreq 1 * D (root t)) (𝓝[≠] 0) (𝓝 0) := by
      have hu := ((root_tendsto.pow n).mul (tendsto_const_nhds (x := edgeFreq 1))).mul
        (hd.continuousAt.tendsto.comp root_tendsto)
      simpa only [Function.comp_apply, zero_pow hn.ne', zero_mul] using
        hu.mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [slope_def_module, sub_zero, root_zero, zero_pow (by omega : n+2 ≠ 0), zero_mul,
      sub_zero, Complex.real_smul, Complex.ofReal_inv, pow_add, root_sq, freq_linear t]
    field_simp
  · obtain ⟨e, he, heq⟩ := root_deriv hz
    have hc := hy.differentiableAt.hasDerivAt.comp y he
    convert! (he.fun_pow (n+2)).fun_mul hc using 1
    simp only [nextCoeff, ← heq, Function.comp_apply, show n + 2 - 1 = n + 1 by omega,
      pow_succ]
    ring

private theorem remainder_regular (j : ℕ) {D : ℂ → ℂ} (hd : AnalyticAt ℂ D 0) :
    ContDiffAt ℝ j (fun y => root y ^ (2*j+1) * D (root y)) 0 := by
  induction j generalizing D with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨{y | AnalyticAt ℂ D (root y)},
      root_tendsto.eventually hd.eventually_analyticAt, ?_⟩
    intro y hy
    have ht : AnalyticAt ℂ D (root y) := hy
    exact (((root_cont y).pow _).mul (ht.continuousAt.comp (root_cont y))).continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt, show 2*(j+1)+1 = 2*j+1+2 by omega]
    let n := 2*j+1
    let G := fun y => root y ^ n * nextCoeff n D (root y)
    refine ⟨fun y => (1 : ℝ →L[ℝ] ℝ).smulRight (G y), ?_,
      contDiffAt_const.smulRight (ih (nextCoeff_analytic n hd))⟩
    have hs := remainder_deriv (show 0 < n by unfold n; omega) hd
    exact ⟨_, hs, fun _ hy => hy.hasFDerivAt⟩

private theorem factor_once {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ ∀ w : ℂ, A w = A 0 + w * D w := by
  obtain ⟨p,hp⟩ := hA
  refine ⟨dslope A 0, ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩, ?_⟩
  intro w
  have he := sub_smul_dslope A 0 w
  rw [sub_zero, smul_eq_mul] at he
  rw [he, add_sub_cancel]

/-- After removing the linear and cubic powers of the principal square root, with linear
coefficient `A'(0)`, the imaginary-axis trace of an analytic germ `A` is `C²` at the real
frequency `0`. -/
theorem edge_root_cancel {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) :
    ∃ b c : ℂ, b = deriv A 0 ∧
      ContDiffAt ℝ 2 (fun y : ℝ => A (Complex.sqrt (edgeFreq y)) -
        b * Complex.sqrt (edgeFreq y) - c * Complex.sqrt (edgeFreq y)^3) 0 := by
  obtain ⟨B,hB,h₁⟩ := factor_once hA
  obtain ⟨C,hC,h₂⟩ := factor_once hB
  obtain ⟨D,hD,h₃⟩ := factor_once hC
  obtain ⟨E,hE,h₄⟩ := factor_once hD
  obtain ⟨G,hG,h₅⟩ := factor_once hE
  refine ⟨B 0,D 0,?_,?_⟩
  · have ht := (((hasDerivAt_id' (0:ℂ)).mul hB.differentiableAt.hasDerivAt).const_add
        (A 0)).deriv
    rw [funext h₁]
    simpa only [Pi.mul_apply,one_mul,zero_mul,add_zero] using ht.symm
  have hf : ContDiffAt ℝ 2 edgeFreq 0 := by
    have hc : ContDiffAt ℝ 2 (fun y : ℝ => (y : ℂ)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt
    exact ((contDiffAt_const.mul hc).mul contDiffAt_const)
  have hp : ContDiffAt ℝ 2 (fun y => A 0 + C 0 * edgeFreq y + E 0 * edgeFreq y ^ 2) 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul hf)).add (contDiffAt_const.mul (hf.pow 2))
  have hr : ContDiffAt ℝ 2 (fun y => root y ^ 5 * G (root y)) 0 := remainder_regular 2 hG
  apply (hp.add hr).congr_of_eventuallyEq
  filter_upwards with y
  change A (root y) - B 0 * root y - D 0 * root y ^ 3 =
    A 0 + C 0 * edgeFreq y + E 0 * edgeFreq y ^ 2 + root y ^ 5 * G (root y)
  rw [h₁ (root y), h₂ (root y), h₃ (root y), h₄ (root y), h₅ (root y), ← root_sq y]
  ring

end
end MathFin.BlackScholes.AmericanPut.Hyper
