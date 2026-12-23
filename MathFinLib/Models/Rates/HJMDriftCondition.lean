/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJM
public import MathFinLib.Models.Rates.VasicekBondPrice

/-!
# The deterministic core of the HJM drift condition

The Heath–Jarrow–Morton drift condition `α(t,T) = σ(t,T) · ∫_t^T σ(t,u) du` is, for each
fixed time `t` and scenario `ω`, an identity between two functions of the maturity `T`. Its
integrated form `α*(t,T) = ½ σ*(t,T)²` (the vanishing of the drift of the discounted bond,
step 4 of `docs/hjm-program.md`) is equivalent to it by the fundamental theorem of calculus:
differentiating in `T` gives the pointwise form (the derivative of `½σ*²` is `σσ*`), and integrating
from `t` to `T` gives the converse, since `σ*(t,t) = 0`
(`timeIntegral_eq_half_sq_iff`, `HJMModel.starDrift_eq_half_sq_iff`, step 5).

Everything here is about the coefficients at one `(t, ω)`. That the discounted bond is a local
martingale exactly when `α* = ½σ*²` is
`HJMModel.IsRegular.isLocalMartingale_discountedBond_iff`. The two consequences below are the
Ho–Lee and Vasicek
volatility structures read through the pointwise condition: constant volatility gives
`α(t,T) = σ²(T − t)`, and the exponentially decaying volatility `σ e^{-κ(T-t)}` has the integrated
volatility `σ · B(T − t)`, the library's Vasicek affine coefficient `vasicekBondB`.

## Main definitions

* `HJMModel.discountedBondDrift`: the coefficient `½σ*² − α*`.

## Main results

* `timeIntegral_eq_half_sq_iff`: for functions continuous on `[t, ∞)`,
  `∫_t^T a = ½ (∫_t^T s)²` for all `T ≥ t` iff `a(T) = s(T) ∫_t^T s` for all `T ≥ t`;
  `timeIntegral_eq_half_sq_iff_Icc` is the same for maturities up to a bound.
* `HJMModel.starDrift_eq_half_sq_iff`: the integrated and the pointwise drift condition of an HJM
  model, at one `(t, ω)`.
* `HJMModel.discountedBondDrift`, `HJMModel.discountedBondDrift_eq_zero_iff`: the coefficient
  `½σ*² − α*` and its vanishing iff the pointwise condition holds.
* `HJMModel.starVol_of_const`, `HJMModel.drift_of_const_vol`: constant volatility (Ho–Lee).
* `HJMModel.starVol_of_exp_vol`, `HJMModel.drift_of_exp_vol`: exponential volatility (Vasicek,
  Hull–White with constant coefficients).

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1

## Tags

Heath–Jarrow–Morton, drift condition, forward rate volatility, Ho–Lee, Vasicek, Hull–White,
fundamental theorem of calculus, JEL E43, MSC 91G30
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2

/-- The same for a function on `ℝ≥0`: `∫_{(a,b]} f = ∫_a^b f(max x a)`, the clamp making the
integrand defined and continuous on all of `ℝ` when `f` is continuous on `[a, ∞)`. -/
theorem setIntegral_timeMeasure_Ioc_eq_clamp {a b : ℝ≥0} (hab : a ≤ b) (f : ℝ≥0 → ℝ) :
    ∫ u in Ioc a b, f u ∂timeMeasure = ∫ x in (a : ℝ)..(b : ℝ), f (max x a).toNNReal := by
  rw [← ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  simp [max_eq_left (NNReal.coe_le_coe.2 hu.1.le)]

/-- **The integrated and the pointwise drift condition agree on a bounded range.** For
continuous `a, s : ℝ → ℝ` and `t < b`, `∫_t^T a = ½ (∫_t^T s)²` for all `T ∈ [t, b]` iff
`a(T) = s(T) ∫_t^T s` for all `T ∈ [t, b]`. Differentiate in `T` for one direction (the
derivative of `½ S²` is `S s`) and use that both sides vanish at `T = t` for the other. -/
theorem integral_eq_half_sq_iff_Icc {t b : ℝ} (htb : t < b) {a s : ℝ → ℝ} (ha : Continuous a)
    (hs : Continuous s) :
    (∀ T ∈ Icc t b, ∫ x in t..T, a x = (∫ x in t..T, s x) ^ 2 / 2) ↔
      ∀ T ∈ Icc t b, a T = s T * ∫ x in t..T, s x := by
  have hF (T : ℝ) : HasDerivAt (fun T ↦ ∫ x in t..T, a x) (a T) T :=
    (ha.integral_hasStrictDerivAt t T).hasDerivAt
  have hG (T : ℝ) :
      HasDerivAt (fun T ↦ (∫ x in t..T, s x) ^ 2 / 2) (s T * ∫ x in t..T, s x) T :=
    (((hs.integral_hasStrictDerivAt t T).hasDerivAt.pow 2).div_const 2).congr_deriv (by ring)
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · have hG' : HasDerivWithinAt (fun T ↦ ∫ x in t..T, a x) (s T * ∫ x in t..T, s x) (Icc t b)
        T := (hG T).hasDerivWithinAt.congr (fun y hy ↦ h y hy) (h T hT)
    exact (uniqueDiffOn_Icc htb T hT).eq_deriv _ (hF T).hasDerivWithinAt hG'
  · have hD (x : ℝ) : HasDerivAt (fun T ↦ (∫ y in t..T, a y) - (∫ y in t..T, s y) ^ 2 / 2)
        (a x - s x * ∫ y in t..x, s y) x := (hF x).sub (hG x)
    have key := constant_of_has_deriv_right_zero (a := t) (b := T)
      (f := fun T ↦ (∫ y in t..T, a y) - (∫ y in t..T, s y) ^ 2 / 2)
      (fun x _ ↦ (hD x).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        simpa [h x ⟨hx.1, hx.2.le.trans hT.2⟩] using (hD x).hasDerivWithinAt (s := Ici x))
      T ⟨hT.1, le_rfl⟩
    simpa [sub_eq_zero] using key

/-- **The integrated and the pointwise drift condition agree** (deterministic core). For functions
`a, s : ℝ → ℝ` that are continuous, `∫_t^T a = ½ (∫_t^T s)²` for all `T ≥ t` iff
`a(T) = s(T) ∫_t^T s` for all `T ≥ t`. -/
theorem integral_eq_half_sq_iff {t : ℝ} {a s : ℝ → ℝ} (ha : Continuous a) (hs : Continuous s) :
    (∀ T, t ≤ T → ∫ x in t..T, a x = (∫ x in t..T, s x) ^ 2 / 2) ↔
      ∀ T, t ≤ T → a T = s T * ∫ x in t..T, s x :=
  have htb (T : ℝ) (hT : t ≤ T) : t < T + 1 := hT.trans_lt (lt_add_one T)
  ⟨fun h T hT ↦ (integral_eq_half_sq_iff_Icc (htb T hT) ha hs).1 (fun u hu ↦ h u hu.1) T
      ⟨hT, (lt_add_one T).le⟩,
    fun h T hT ↦ (integral_eq_half_sq_iff_Icc (htb T hT) ha hs).2 (fun u hu ↦ h u hu.1) T
      ⟨hT, (lt_add_one T).le⟩⟩

/-- A function on `ℝ≥0` continuous on `[t, ∞)`, extended to a continuous function on `ℝ` by
clamping the argument at `t`. -/
private noncomputable def clampFn (t : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ → ℝ := fun x ↦ f (max x t).toNNReal

private lemma continuous_clampFn {t : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Ici t)) :
    Continuous (clampFn t f) :=
  hf.comp_continuous (continuous_real_toNNReal.comp (continuous_id.max continuous_const)) fun x ↦
    mem_Ici.2 (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (t.coe_nonneg.trans (le_max_right _ _))]
      exact le_max_right _ _)

private lemma clampFn_coe {t T : ℝ≥0} (hT : t ≤ T) (f : ℝ≥0 → ℝ) :
    clampFn t f T = f T := by
  simp [clampFn, max_eq_left (NNReal.coe_le_coe.2 hT)]

/-- A time integral `T ↦ ∫_{(t,T]} a` is continuous in its upper end on `[t, ∞)` when `a` is
continuous there. -/
theorem continuousOn_timeIntegral_Ioc {t : ℝ≥0} {a : ℝ≥0 → ℝ} (ha : ContinuousOn a (Ici t)) :
    ContinuousOn (fun T ↦ ∫ u in Ioc t T, a u ∂timeMeasure) (Ici t) := by
  have hc := continuous_clampFn ha
  refine (((intervalIntegral.continuous_primitive (μ := volume)
    (fun _ _ ↦ hc.intervalIntegrable _ _) (t : ℝ)).comp
    NNReal.continuous_coe).continuousOn).congr fun T hT ↦ ?_
  exact setIntegral_timeMeasure_Ioc_eq_clamp hT a

/-- **The integrated and the pointwise drift condition agree up to a maturity `H`**, for time
integrals over `(t, T]`: for `t < H` and `a, s : ℝ≥0 → ℝ` continuous on `[t, ∞)`,
`∫_{(t,T]} a = ½ (∫_{(t,T]} s)²` for all `T ∈ [t, H]` iff `a(T) = s(T) ∫_{(t,T]} s` for all
`T ∈ [t, H]`. -/
theorem timeIntegral_eq_half_sq_iff_Icc {t H : ℝ≥0} (htH : t < H) {a s : ℝ≥0 → ℝ}
    (ha : ContinuousOn a (Ici t)) (hs : ContinuousOn s (Ici t)) :
    (∀ T ∈ Icc t H,
        ∫ u in Ioc t T, a u ∂timeMeasure = (∫ u in Ioc t T, s u ∂timeMeasure) ^ 2 / 2) ↔
      ∀ T ∈ Icc t H, a T = s T * ∫ u in Ioc t T, s u ∂timeMeasure := by
  have e1 : (∀ T ∈ Icc t H,
        ∫ u in Ioc t T, a u ∂timeMeasure = (∫ u in Ioc t T, s u ∂timeMeasure) ^ 2 / 2) ↔
      ∀ T ∈ Icc t H, ∫ x in (t : ℝ)..(T : ℝ), clampFn t a x =
        (∫ x in (t : ℝ)..(T : ℝ), clampFn t s x) ^ 2 / 2 :=
    forall₂_congr fun T hT ↦ by
      rw [setIntegral_timeMeasure_Ioc_eq_clamp hT.1 a, setIntegral_timeMeasure_Ioc_eq_clamp hT.1 s]
      rfl
  have e2 : (∀ T ∈ Icc t H, a T = s T * ∫ u in Ioc t T, s u ∂timeMeasure) ↔
      ∀ T ∈ Icc t H, clampFn t a T = clampFn t s T * ∫ x in (t : ℝ)..(T : ℝ), clampFn t s x :=
    forall₂_congr fun T hT ↦ by
      rw [setIntegral_timeMeasure_Ioc_eq_clamp hT.1 s, clampFn_coe hT.1, clampFn_coe hT.1]
      rfl
  have hIcc (P : ℝ → Prop) : (∀ x ∈ Icc (t : ℝ) H, P x) ↔ ∀ T ∈ Icc t H, P T :=
    ⟨fun h T hT ↦ h T ⟨NNReal.coe_le_coe.2 hT.1, NNReal.coe_le_coe.2 hT.2⟩, fun h x hx ↦ by
      lift x to ℝ≥0 using t.coe_nonneg.trans hx.1
      exact h x ⟨NNReal.coe_le_coe.1 hx.1, NNReal.coe_le_coe.1 hx.2⟩⟩
  rw [e1, e2]
  exact (hIcc fun x ↦ ∫ y in (t : ℝ)..x, clampFn t a y =
      (∫ y in (t : ℝ)..x, clampFn t s y) ^ 2 / 2).symm.trans
    ((integral_eq_half_sq_iff_Icc (NNReal.coe_lt_coe.2 htH) (continuous_clampFn ha)
      (continuous_clampFn hs)).trans
      (hIcc fun x ↦ clampFn t a x = clampFn t s x * ∫ y in (t : ℝ)..x, clampFn t s y))

/-- **The integrated and the pointwise drift condition agree**, for time integrals over `(t, T]`:
for `a, s : ℝ≥0 → ℝ` continuous on `[t, ∞)`, `∫_{(t,T]} a = ½ (∫_{(t,T]} s)²` for all `T ≥ t` iff
`a(T) = s(T) ∫_{(t,T]} s` for all `T ≥ t`. -/
theorem timeIntegral_eq_half_sq_iff {t : ℝ≥0} {a s : ℝ≥0 → ℝ} (ha : ContinuousOn a (Ici t))
    (hs : ContinuousOn s (Ici t)) :
    (∀ T, t ≤ T → ∫ u in Ioc t T, a u ∂timeMeasure = (∫ u in Ioc t T, s u ∂timeMeasure) ^ 2 / 2) ↔
      ∀ T, t ≤ T → a T = s T * ∫ u in Ioc t T, s u ∂timeMeasure :=
  have htH (T : ℝ≥0) (hT : t ≤ T) : t < T + 1 := hT.trans_lt (lt_add_one T)
  ⟨fun h T hT ↦ (timeIntegral_eq_half_sq_iff_Icc (htH T hT) ha hs).1 (fun u hu ↦ h u hu.1) T
      ⟨hT, (lt_add_one T).le⟩,
    fun h T hT ↦ (timeIntegral_eq_half_sq_iff_Icc (htH T hT) ha hs).2 (fun u hu ↦ h u hu.1) T
      ⟨hT, (lt_add_one T).le⟩⟩

namespace HJMModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBmeas : ∀ t, Measurable (B t)} {H : ℝ≥0}
  (M : HJMModel μ hB hBmeas H)

/-- **The HJM drift condition, integrated and pointwise, at one `(t, ω)`.** If the drift and the
volatility are continuous in the maturity on `[t, ∞)`, then `α*(t,T) = ½ σ*(t,T)²` for all
`T ≥ t` (the vanishing drift of the discounted bond) iff `α(t,T) = σ(t,T) σ*(t,T)` for all
`T ≥ t`. -/
theorem starDrift_eq_half_sq_iff {t : ℝ≥0} {ω : Ω}
    (hα : ContinuousOn (fun u ↦ M.drift t u ω) (Ici t))
    (hσ : ContinuousOn (fun u ↦ M.vol t u ω) (Ici t)) :
    (∀ T, t ≤ T → M.starDrift t T ω = M.starVol t T ω ^ 2 / 2) ↔
      ∀ T, t ≤ T → M.drift t T ω = M.vol t T ω * M.starVol t T ω :=
  timeIntegral_eq_half_sq_iff hα hσ

/-- **The drift coefficient of the discounted bond** `½ σ*(t,T)² − α*(t,T)`: the coefficient of
`dt` in `dZ/Z = (½σ*² − α*) dt − σ* dB` for `Z = P/B`
(`HJMModel.IsRegular.discountedBond_dynamics`). -/
noncomputable def discountedBondDrift (t T : ℝ≥0) (ω : Ω) : ℝ :=
  M.starVol t T ω ^ 2 / 2 - M.starDrift t T ω

/-- **Vanishing drift of the discounted bond is the pointwise HJM drift condition.** For drift and
volatility continuous in the maturity on `[t, ∞)`, the coefficient `½σ*² − α*` vanishes for all
`T ≥ t` iff `α(t,T) = σ(t,T) σ*(t,T)` for all `T ≥ t`. -/
theorem discountedBondDrift_eq_zero_iff {t : ℝ≥0} {ω : Ω}
    (hα : ContinuousOn (fun u ↦ M.drift t u ω) (Ici t))
    (hσ : ContinuousOn (fun u ↦ M.vol t u ω) (Ici t)) :
    (∀ T, t ≤ T → M.discountedBondDrift t T ω = 0) ↔
      ∀ T, t ≤ T → M.drift t T ω = M.vol t T ω * M.starVol t T ω := by
  rw [← M.starDrift_eq_half_sq_iff hα hσ]
  exact forall₂_congr fun T _ ↦ by rw [discountedBondDrift, sub_eq_zero, eq_comm]

/-- **Constant volatility**: if `σ(t,u) = σ` on `(t, T]` then `σ*(t,T) = σ (T - t)`. -/
theorem starVol_of_const {t T : ℝ≥0} (ht : t ≤ T) {ω : Ω} {σ : ℝ}
    (h : ∀ u ∈ Ioc t T, M.vol t u ω = σ) : M.starVol t T ω = σ * ((T : ℝ) - t) := by
  rw [starVol, setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ σ) h, setIntegral_const,
    Measure.real_def, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 ht)), smul_eq_mul, mul_comm]

/-- **Ho–Lee volatility.** With constant forward-rate volatility `σ(t,u) = σ` (`u ≥ t`) and a
drift continuous in the maturity, the integrated drift condition forces `α(t,T) = σ² (T - t)`. -/
theorem drift_of_const_vol {t : ℝ≥0} {ω : Ω} {σ : ℝ} (hσ : ∀ u, t ≤ u → M.vol t u ω = σ)
    (hα : ContinuousOn (fun u ↦ M.drift t u ω) (Ici t))
    (hcond : ∀ T, t ≤ T → M.starDrift t T ω = M.starVol t T ω ^ 2 / 2) {T : ℝ≥0} (hT : t ≤ T) :
    M.drift t T ω = σ ^ 2 * ((T : ℝ) - t) := by
  have hσc : ContinuousOn (fun u ↦ M.vol t u ω) (Ici t) :=
    continuousOn_const.congr fun u hu ↦ hσ u hu
  rw [(M.starDrift_eq_half_sq_iff hα hσc).1 hcond T hT, hσ T hT,
    M.starVol_of_const hT fun u hu ↦ hσ u hu.1.le]
  ring

/-- **Exponentially decaying volatility** `σ(t,u) = σ e^{-κ(u-t)}`, `κ ≠ 0`: the integrated
volatility is `σ(t,T) = σ · B(T - t)` with `B` the library's Vasicek affine coefficient
`vasicekBondB`. -/
theorem starVol_of_exp_vol {t T : ℝ≥0} (ht : t ≤ T) {ω : Ω} {σ κ : ℝ} (hκ : κ ≠ 0)
    (h : ∀ u ∈ Ioc t T, M.vol t u ω = σ * Real.exp (-(κ * ((u : ℝ) - t)))) :
    M.starVol t T ω = σ * vasicekBondB κ ((T : ℝ) - t) := by
  rw [starVol, setIntegral_congr_fun measurableSet_Ioc h,
    ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral ht
      (fun x ↦ σ * Real.exp (-(κ * (x - t))))]
  have hd (x : ℝ) : HasDerivAt (fun x ↦ -(σ / κ) * Real.exp (-(κ * (x - t))))
      (σ * Real.exp (-(κ * (x - t)))) x := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(κ * (x - (t : ℝ)))) (-κ) x := by
      simpa [neg_mul] using ((hasDerivAt_id x).sub_const (t : ℝ)).const_mul (-κ)
    exact (h1.exp.const_mul (-(σ / κ))).congr_deriv (by field_simp)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦ σ * Real.exp (-(κ * (x - t)))).intervalIntegrable _ _)]
  simp only [vasicekBondB, sub_self, mul_zero, neg_zero, Real.exp_zero]
  field_simp
  ring

/-- **Vasicek / Hull–White volatility.** With `σ(t,u) = σ e^{-κ(u-t)}` (`u ≥ t`, `κ ≠ 0`) and a
drift continuous in the maturity, the integrated drift condition forces
`α(t,T) = σ² e^{-κ(T-t)} B(T - t)`, `B = vasicekBondB κ`. -/
theorem drift_of_exp_vol {t : ℝ≥0} {ω : Ω} {σ κ : ℝ} (hκ : κ ≠ 0)
    (hσ : ∀ u, t ≤ u → M.vol t u ω = σ * Real.exp (-(κ * ((u : ℝ) - t))))
    (hα : ContinuousOn (fun u ↦ M.drift t u ω) (Ici t))
    (hcond : ∀ T, t ≤ T → M.starDrift t T ω = M.starVol t T ω ^ 2 / 2) {T : ℝ≥0} (hT : t ≤ T) :
    M.drift t T ω = σ ^ 2 * Real.exp (-(κ * ((T : ℝ) - t))) * vasicekBondB κ ((T : ℝ) - t) := by
  have hσc : ContinuousOn (fun u ↦ M.vol t u ω) (Ici t) :=
    (by fun_prop : Continuous fun u : ℝ≥0 ↦ σ * Real.exp (-(κ * ((u : ℝ) - t)))).continuousOn.congr
      fun u hu ↦ hσ u hu
  rw [(M.starDrift_eq_half_sq_iff hα hσc).1 hcond T hT, hσ T hT,
    M.starVol_of_exp_vol hT hκ fun u hu ↦ hσ u hu.1.le]
  ring

end HJMModel

end HJM
end MathFinLib
