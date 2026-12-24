/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.ReflectedOUGaussian
public import MathFinLib.Probability.Brownian.Reflected.BrownianDrawup

/-!
# The reflected Ornstein–Uhlenbeck process has the half-normal law

The Ornstein–Uhlenbeck equation `dX = -ν X dt + G dB` reflected at `0` by the Skorokhod map and
started at `0`, solved path by path on a horizon `[0, H]` (`ReflectedODE`, with the driver
`d_t = G (B_t - B_0)` of a Brownian motion `B`), has at each time `t ≤ H` the half-normal law of
`|N(0, G² (1 - e^{-2νt}) / (2ν))|`.

The proof. The integrating factor turns the solution into `e^{-νt} Γ(M)_t`, with `M` the pathwise
integral process (`ReflectedOUPath`). `M` read at the inverse of its quadratic-variation clock is a
Brownian motion `β` (`ReflectedOUGaussian`), and `Γ(M)_t = Γ(β)_{τ(t)}` for the clock `τ`
(`Skorokhod.reflection_comp`). The reflection of a Brownian path at a fixed time has the law of
`|β_{τ(t)}|` (`BrownianReversal.reflectedEndpoint_hasLaw`, by time reversal and the reflection
principle). Scaling by `e^{-νt}` and `e^{-2νt} τ(t) = G² (1 - e^{-2νt}) / (2ν)` finish.

## Main definitions

* `MathFinLib.ReflectedOU.drive`: the driver `G (B_t - B_0)` of a Brownian motion.
* `MathFinLib.ReflectedOU.reflectedOUSolution`: the unique solution of the reflected equation on a
  horizon, for a continuous driver path.

## Main results

* `MathFinLib.ReflectedOU.reflectedOU_hasLaw`: for `ν, G > 0`, any path-by-path solution of the
  reflected equation on `[0, H]` driven by `G (B - B_0)` has, at each `t ≤ H`, the law
  `(gaussianReal 0 v).map abs` of `|N(0, v)|`, `v = G² (1 - e^{-2νt}) / (2ν)`.
* `MathFinLib.ReflectedOU.reflectedOUSolution_hasLaw`: the same for `reflectedOUSolution`.

## Source

The reduction through the integrating factor, the deterministic clock and the reflection at the
clocked time is Anoop R. Menon's, from MindFormal (commit `f21542b`,
`MindFormal/Tools/ReflectedOU/TimeChange.lean`, `Endpoint.lean`, Apache-2.0). Changes in this
port: the time change is `Skorokhod.reflection_comp`, stated for the end of any horizon `t ≤ H`;
the Skorokhod problem, the Picard contraction and the Wiener-integral identification are the
library's (`Skorokhod`, `ReflectedODE`, `WienerByParts`); the law is the pushforward of the
Gaussian by the absolute value, so no half-normal definition is needed.

Scope: the reflection is at the zero floor, the driver is one-dimensional additive noise, and the
law is that of the solution on a finite horizon at one time. This is not an instance of a
Lipschitz-diffusion reflected SDE theorem; the equation is solved pathwise.

## References

* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/ReflectedOU/Endpoint.lean`
* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.8, §3.5
* [A. V. Skorokhod, *Stochastic equations for diffusion processes in a bounded
  region*][Skorokhod1961]
* [P.-L. Lions, A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][LionsSznitman1984]

## Tags

reflected Ornstein–Uhlenbeck process, Skorokhod problem, half-normal law, time change,
integrating factor, MSC 60J60, MSC 60G15, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.ReflectedOU

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFinLib.Skorokhod MathFinLib.BrownianReversal MathFinLib.WienerByParts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The driver `G (B_t - B_0)` of the reflected Ornstein–Uhlenbeck equation. -/
def drive (G : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := G * (B t ω - B 0 ω)

omit [IsProbabilityMeasure μ] in
theorem drive_continuous (G : ℝ) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (ω : Ω) :
    Continuous fun t ↦ drive G B t ω :=
  continuous_const.mul ((hBc ω).sub continuous_const)

omit [IsProbabilityMeasure μ] in
/-- The lift of the sampled driver is the sampled integral process. -/
theorem lift_samplePath (ν G : ℝ) (hBc : ∀ ω, Continuous fun s ↦ B s ω) {H : ℝ≥0} (ω : Ω)
    (s : HorizonTime (H : ℝ)) :
    lift H.coe_nonneg ν (samplePath (drive_continuous G hBc) H ω) s =
      expWienerIntegral ν G B ⟨s, s.2.1⟩ ω := by
  change Real.exp (ν * s) * (G * (B ⟨s, s.2.1⟩ ω - B 0 ω)) - _ = _
  unfold expWienerIntegral
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le s.2.1] at hr
  have hrH : r ∈ Icc (0 : ℝ) (H : ℝ) := ⟨hr.1, hr.2.trans s.2.2⟩
  change ν * Real.exp (ν * r) * (samplePath (drive_continuous G hBc) H ω).IccExtend
    H.coe_nonneg r = _
  have hv : (samplePath (drive_continuous G hBc) H ω).IccExtend H.coe_nonneg r =
      samplePath (drive_continuous G hBc) H ω ⟨r, hrH⟩ :=
    Set.IccExtend_val H.coe_nonneg (samplePath (drive_continuous G hBc) H ω) ⟨r, hrH⟩
  rw [hv]
  have he : (⟨r, hr.1⟩ : ℝ≥0) = r.toNNReal := (Real.toNNReal_of_nonneg hr.1).symm
  simp only [samplePath, drive, ContinuousMap.coe_mk, he]

theorem clock_mono {ν G : ℝ} (hν : 0 < ν) {a b : ℝ} (hab : a ≤ b) : clock ν G a ≤ clock ν G b := by
  unfold clock
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (by positivity))) 1) (sq_nonneg G))
    (by positivity)

omit [IsProbabilityMeasure μ] in
theorem clockBrownian_continuous {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G)
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) (ω : Ω) :
    Continuous fun s ↦ clockBrownian hν hG B s ω :=
  (continuous_expWienerIntegral ν G (hBc ω)).comp (inverseClock_continuous hν hG)

omit [IsProbabilityMeasure μ] in
/-- **The reflected Ornstein–Uhlenbeck value, pathwise.** A solution of the reflected equation on
`[0, H]` with the driver `G (B - B_0)` has at `t ≤ H` the value `e^{-νt}` times the reflection of
the clocked Brownian motion at the clocked time `τ(t)`. -/
theorem solution_apply_eq {ν : ℝ≥0} (hν : (0 : ℝ) < ν) {G : ℝ} (hG : 0 < G)
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {H t : ℝ≥0} (htH : t ≤ H) (ω : Ω)
    (x : C(HorizonTime (H : ℝ), ℝ))
    (hx : scalarPicard H.coe_nonneg (ouDrift ν) (ouDrift_lipschitz ν).continuous 0
      (samplePath (drive_continuous G hBc) H ω) x = x) :
    x ⟨t, t.coe_nonneg, htH⟩ = Real.exp (-(ν : ℝ) * t) *
      reflectedEndpoint (clockBrownian_continuous hν hG hBc) (clockNN hν G t) ω := by
  set w := samplePath (drive_continuous G hBc) H ω
  have hw : w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    change G * (B 0 ω - B 0 ω) = 0
    ring
  have hxe := eq_decay_reflection_lift H.coe_nonneg ν w x hw hx
  have h1 : x ⟨t, t.coe_nonneg, htH⟩ = Real.exp (-(ν : ℝ) * t) *
      reflection (lift H.coe_nonneg ν w) ⟨t, t.coe_nonneg, htH⟩ := by
    rw [hxe]
    rfl
  rw [h1]
  congr 1
  let K : ℝ≥0 := clockNN hν G t
  let c : HorizonTime (H : ℝ) → HorizonTime (K : ℝ) := fun s ↦
    ⟨clock ν G (min (s : ℝ) t), clock_nonneg hν (le_min s.2.1 t.coe_nonneg),
      clock_mono hν (min_le_right _ _)⟩
  refine reflection_comp (lift H.coe_nonneg ν w)
    (samplePath (clockBrownian_continuous hν hG hBc) K ω) ⟨t, t.coe_nonneg, htH⟩
    ⟨K, K.coe_nonneg, le_rfl⟩ c (fun s hs ↦ ?_) (fun s _ ↦ clock_mono hν (min_le_right _ _))
    (fun r hr ↦ ?_) (Subtype.ext (by simp only [c, min_self]; rfl))
  · have hs' : (s : ℝ) ≤ t := hs
    rw [lift_samplePath ν G hBc ω s, expWienerIntegral_clock hν hG B ⟨s, s.2.1⟩ ω]
    have he : (clockNN hν G ⟨s, s.2.1⟩ : ℝ≥0) =
        ⟨clock ν G (min (s : ℝ) t), clock_nonneg hν (le_min s.2.1 t.coe_nonneg)⟩ :=
      NNReal.eq (by
        change clock ν G ((⟨s, s.2.1⟩ : ℝ≥0) : ℝ) = clock ν G (min (s : ℝ) t)
        rw [min_eq_left hs'])
    exact congrArg (fun r ↦ clockBrownian hν hG B r ω) he
  · let ρ : ℝ≥0 := ⟨r, r.2.1⟩
    let σ := inverseClock hν hG ρ
    have hσ : σ ≤ t := by
      refine (clockNN_strictMono hν hG).le_iff_le.mp ?_
      rw [clock_inverse hν hG ρ]
      exact NNReal.coe_le_coe.mp hr
    refine ⟨⟨σ, σ.coe_nonneg, NNReal.coe_le_coe.2 (hσ.trans htH)⟩, NNReal.coe_le_coe.2 hσ,
      Subtype.ext ?_⟩
    change clock ν G (min (σ : ℝ) t) = r
    rw [min_eq_left (NNReal.coe_le_coe.2 hσ)]
    exact congrArg NNReal.toReal (clock_inverse hν hG ρ)

/-- **The reflected Ornstein–Uhlenbeck process has the half-normal law.** For `ν, G > 0` and a
Brownian motion `B` with continuous paths and measurable sections, any path-by-path solution `x ω`
of the reflected equation `x = Γ(-ν ∫ x + G (B - B_0))` on a horizon `[0, H]`, started at `0`,
has at each time `t ≤ H` the law of `|N(0, G² (1 - e^{-2νt}) / (2ν))|`. -/
theorem reflectedOU_hasLaw (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {ν : ℝ≥0} (hν : (0 : ℝ) < ν) {G : ℝ} (hG : 0 < G)
    {H t : ℝ≥0} (htH : t ≤ H) (x : Ω → C(HorizonTime (H : ℝ), ℝ))
    (hx : ∀ ω, scalarPicard H.coe_nonneg (ouDrift ν) (ouDrift_lipschitz ν).continuous 0
      (samplePath (drive_continuous G hBc) H ω) (x ω) = x ω) :
    HasLaw (fun ω ↦ x ω ⟨t, t.coe_nonneg, htH⟩)
      ((gaussianReal 0 (ouVariance ν G t).toNNReal).map abs) μ := by
  have hBr := clockBrownian_isBrownian hB hBm hBc hν hG
  have hE := reflectedEndpoint_hasLaw hBr
    (fun s ↦ measurable_expWienerIntegral (fun u _ ↦ hBm u) hBc ν G)
    (clockBrownian_continuous hν hG hBc)
    (clockNN hν G t)
  set d := Real.exp (-(ν : ℝ) * t) with hd
  have hd0 : 0 < d := Real.exp_pos _
  have hfun : (fun ω ↦ x ω ⟨t, t.coe_nonneg, htH⟩) = fun ω ↦ d *
      reflectedEndpoint (clockBrownian_continuous hν hG hBc) (clockNN hν G t) ω :=
    funext fun ω ↦ solution_apply_eq hν hG hBc htH ω (x ω) (hx ω)
  have hv : (NNReal.mk (d ^ 2) (sq_nonneg d) * clockNN hν G t) =
      (ouVariance ν G t).toNNReal := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (ouVariance_nonneg hν t.coe_nonneg), NNReal.coe_mul, NNReal.coe_mk]
    exact exp_neg_sq_mul_clock
  have hlaw : (((gaussianReal 0 (clockNN hν G t)).map abs).map fun z ↦ d * z) =
      (gaussianReal 0 (ouVariance ν G t).toNNReal).map abs := by
    rw [Measure.map_map (by fun_prop) continuous_abs.measurable]
    have hf : (fun z : ℝ ↦ d * z) ∘ abs = abs ∘ (fun z ↦ d * z) := by
      funext z
      simp only [Function.comp_apply, abs_mul, abs_of_pos hd0]
    rw [hf, ← Measure.map_map continuous_abs.measurable (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, hv]
  rw [hfun, ← hlaw]
  exact (hasLaw_map (by fun_prop : AEMeasurable (fun z : ℝ ↦ d * z) _)).comp hE

/-- The unique solution of the reflected Ornstein–Uhlenbeck equation on `[0, H]` for a continuous
driver path `w`: the fixed point of the scalar reflected Picard map with drift `z ↦ -ν z` and
start `0`. -/
def reflectedOUSolution (ν : ℝ≥0) {H : ℝ} (hH : 0 ≤ H) (w : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, ℝ) :=
  Classical.choose (existsUnique_scalarPicard_fixed hH (ouDrift_lipschitz ν) 0 w).exists

theorem reflectedOUSolution_fixed (ν : ℝ≥0) {H : ℝ} (hH : 0 ≤ H) (w : C(HorizonTime H, ℝ)) :
    scalarPicard hH (ouDrift ν) (ouDrift_lipschitz ν).continuous 0 w
      (reflectedOUSolution ν hH w) = reflectedOUSolution ν hH w :=
  Classical.choose_spec (existsUnique_scalarPicard_fixed hH (ouDrift_lipschitz ν) 0 w).exists

/-- **The half-normal law of the reflected Ornstein–Uhlenbeck solution.** The unique path-by-path
solution of `x = Γ(-ν ∫ x + G (B - B_0))` on `[0, H]` has, at each `t ≤ H`, the law of
`|N(0, G² (1 - e^{-2νt}) / (2ν))|`. -/
theorem reflectedOUSolution_hasLaw (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {ν : ℝ≥0} (hν : (0 : ℝ) < ν) {G : ℝ} (hG : 0 < G)
    {H t : ℝ≥0} (htH : t ≤ H) :
    HasLaw (fun ω ↦ reflectedOUSolution ν H.coe_nonneg (samplePath (drive_continuous G hBc) H ω)
        ⟨t, t.coe_nonneg, htH⟩)
      ((gaussianReal 0 (ouVariance ν G t).toNNReal).map abs) μ :=
  reflectedOU_hasLaw hB hBm hBc hν hG htH _ fun _ ↦ reflectedOUSolution_fixed ν _ _

end MathFinLib.ReflectedOU
