/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Contract
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Picard
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Actual
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Old
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.New

/-! # Holomorphic continuation along the positive real ray

Under `D.Model Q`, the normalized wall velocity `D.actual T`, as a function of the time offset
`re w`, agrees on the positive real axis with a holomorphic function on `zone D.ρ T δ`. The
function satisfies a weighted bound there. For each `a > 0` one pair of constants `M`, `δ` serves
every maturity `T ≥ a`. The continuation is the fixed point of the weighted Picard iteration for
the operator `D.phi Q T`.

## Main results

* `Data.regime`: under `D.Model Q` and `a > 0`, constants exist that satisfy `Data.Regime`.
* `Data.on_axis`: on the real points of a radial set, `D.actual T` is a `Candidate`.
* `Data.extension`: for `a > 0` there are `M, δ > 0` such that for every `T ≥ a` some `U` is
  complex differentiable on `zone D.ρ T δ`, satisfies `Bounded (zone D.ρ T δ) M U`, and equals
  `D.actual T t` at each real `t` in the zone.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

holomorphic continuation, Picard iteration, free boundary, exercise boundary, MSC 35R35,
MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

namespace Data
variable {D : Data} {Q : ℂ → ℂ} {E : Set ℂ} {a b B C H M δ T : ℝ}

theorem regime (hm : D.Model Q) (ha : 0 < a) :
    ∃ b B C H M δ, D.Regime Q a b B C H M δ := by
  have shrink (b B C H M : ℝ) (hb : 0 < b) :
      ∃ δ : ℝ, 0 < δ ∧ 2*δ*M ≤ 1 ∧ 2*δ*M ≤ b ∧
        2*H*B*M^2*δ ≤ 1 ∧ ((2*C+6*H*B*M)*B+(C+1)*2*B)*δ ≤ 1/2 := by
    have h (F : ℝ → ℝ) (hc : Continuous F) (h0 : F 0 = 0) (x : ℝ) (hx : 0 < x) :
        ∀ᶠ d in 𝓝[>] (0:ℝ), F d ≤ x :=
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
        (ge_mem_nhds (h0.trans_lt hx))
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin,
      h (fun d => 2*d*M) (by fun_prop) (by ring) 1 one_pos,
      h (fun d => 2*d*M) (by fun_prop) (by ring) b hb,
      h (fun d => 2*H*B*M^2*d) (by fun_prop) (by ring) 1 one_pos,
      h (fun d => ((2*C+6*H*B*M)*B+(C+1)*2*B)*d) (by fun_prop) (by ring) (1/2) (by norm_num)]
      with d hd h₁ h₂ h₃ h₄ using ⟨hd,h₁,h₂,h₃,h₄⟩
  obtain ⟨b,B,hb,hB,hq⟩ := charts hm ha
  obtain ⟨C,hC,hp⟩ := old_bound hm ha
  obtain ⟨K,hK,hreal⟩ := V_bound hm ha
  let M := max K ((C+1)*B)
  have hM : 0 < M := hK.trans_le (le_max_left _ _)
  obtain ⟨H,hH,hn⟩ := new_bound (show 0 < 2*M by positivity)
  obtain ⟨δ,hδ,h₁,h₂,h₃,h₄⟩ := shrink b B C H M hb
  refine ⟨b,B,C,H,M,δ,ha,hB,hC,hH,hM,hδ,hq,hp,hn,h₁,h₂,le_max_right _ _,h₃,h₄,?_⟩
  exact fun T ht t hu => (hreal T ht t hu).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (shape_pos hu).le)

theorem on_axis (hm : D.Model Q) (R : Regime D Q a b B C H M δ)
    (ht : a ≤ T) (he : Radial E) :
    Candidate (E ∩ range Complex.ofReal) D.ρ T M (D.actual T) := by
  have hT := R.range ht
  have hx {w : ℂ} (hw : w ∈ E ∩ range Complex.ofReal) : 0 < T+w.re := add_pos hT (he.pos hw.1)
  have hc : Continuous (fun w : ℂ => T+w.re) := by fun_prop
  constructor
  · intro w hw
    exact ((V_cont hm (hx hw)).comp (f := fun u : ℂ => T+u.re)
      hc.continuousAt).ofReal.mono_left nhdsWithin_le_nhds
  · rintro w ⟨hw,t,rfl⟩
    have hp : 0 < t := he.pos hw
    rw [actual, Complex.ofReal_re, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hp.le]
    exact R.data T ht t hp.le
  · have h : ContinuousOn (fun w : ℂ => ((D.F T - D.F (T+w.re) : ℝ) : ℂ))
        (E ∩ range Complex.ofReal) := by
      intro w hw
      exact ((continuousAt_const (y := D.F T)).sub
        ((D.cont (hx hw)).comp (f := fun u : ℂ => T+u.re)
          hc.continuousAt)).ofReal.mono_left nhdsWithin_le_nhds
    apply h.congr
    rintro w ⟨hw,t,rfl⟩
    exact travel_actual hm hT (show 0 < t from he.pos hw)

/-- For a fixed lower bound `a` on `T` a single pair of constants `M`, `δ` works for every
`T ≥ a`. The domain `zone D.ρ T δ` is a bounded part of the right half-plane near the origin,
and the whole right half-plane once `exp (-ρ T) < δ`. -/
theorem extension (hm : D.Model Q) (ha : 0 < a) :
    ∃ M δ, 0 < M ∧ 0 < δ ∧ ∀ T, a ≤ T →
      ∃ U : ℂ → ℂ, Smooth (zone D.ρ T δ) U ∧ Bounded (zone D.ρ T δ) M U ∧
        ∀ t : ℝ, (t:ℂ) ∈ zone D.ρ T δ → U t = D.actual T t := by
  obtain ⟨b,B,C,H,M,δ,R⟩ := regime hm ha
  refine ⟨M,δ,R.ball,R.width,?_⟩
  intro T ht
  let E := zone D.ρ T δ
  let S := E ∩ range Complex.ofReal
  have he := zone_radial D.ρ T δ
  have ho := zone_open D.ρ T δ
  have hs : S ⊆ E := inter_subset_left
  have hs' : Radial S := by
    refine ⟨fun {_} hw => he.pos (hs hw),?_⟩
    rintro _ ⟨hw,t,rfl⟩ s hs
    exact ⟨he.seg hw s hs, s*t, Complex.ofReal_mul _ _⟩
  have hreal := on_axis hm R ht he
  have h := picard (P := D.phi Q T) ho hs R.ball hreal.bound
  have hc {U : ℂ → ℂ} (hu : Smooth E U) (hb : Bounded E M U) :
      Candidate E D.ρ T M U := Candidate.of_hol ho he hu hb
  suffices hl : ∃ U, Smooth E U ∧ Bounded E M U ∧ EqOn U (D.actual T) S by
    obtain ⟨U,hU,hb,heq⟩ := hl
    exact ⟨U,hU,hb,fun t hx => heq ⟨hx,t,rfl⟩⟩
  apply h
  · intro U hu hb
    exact ⟨R.smooth_phi ht ho he (Subset.refl _) hu hb,
      R.self_map ht he (Subset.refl _) (hc hu hb)⟩
  · intro U W hu hw h₁ h₂ r hr hd
    exact R.contract ht he (Subset.refl _) (hc hu h₁) (hc hw h₂) hr hd
  · intro U hu hb r hr hd w hw
    have H := R.contract ht hs' hs ((hc hu hb).restrict hs) hreal hr hd hw
    rcases hw with ⟨hw,t,rfl⟩
    have hp : 0 < t := he.pos hw
    rw [Pi.sub_apply,phi_actual hm (R.range ht) hp] at H
    exact H

end Data
end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
