/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Core
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Regular
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Pulse
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.AnalyticBase

/-! # Heat flux as the density of the crossed layers

At an exterior point displaced by a positive distance from the wall,
subtract the regular part of the ray kernel. Integrating the resulting
pulse in time before the displacement goes to zero identifies the
continuous flux without assuming a derivative of the wall.

## Main results

* `Data.J_cont`: under `D.Lip`, `D.J` is continuous at every `t > 0`.
* `Data.jump`: under `D.Exterior` and `D.Lip`, for `0 < a < b`,
  `∫ t in (a, b), D.J t = ∫ y in (F b, F a), mass y`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat flux, layer density, free boundary, heat kernel, MSC 35R35, MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable (D : Data) {e t a b : ℝ}

/-- The regular remainder on the exterior side, including its boundary value. -/
private def edge (e t : ℝ) : ℝ :=
  D.M * ray (D.L - D.F t + e) t - ∫ y in Ioo 0 D.L, D.regular e t y

private theorem edge_zero : D.edge 0 = D.J := by
  funext t
  have hz (u : ℝ) : ray 0 u = 0 := by simp [ray]
  simp only [edge, regular, add_zero, hz, sub_zero, J]

private theorem edge_cont (hl : D.Lip) (he : 0 ≤ e) (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ => D.edge p.1 p.2) (e,t) := by
  have hd : 0 < D.L - D.F t + e := add_pos_of_pos_of_nonneg (sub_pos.mpr (D.lt ht)) he
  have hc : ContinuousAt (fun p : ℝ × ℝ => (D.L - D.F p.2 + p.1, p.2)) (e,t) :=
    ((continuousAt_const.sub ((D.cont ht).comp continuousAt_snd)).add continuousAt_fst).prodMk
      continuousAt_snd
  have hr := (ray_cont (u := t) hd).comp (x := (e,t))
    (f := fun p : ℝ × ℝ => (D.L - D.F p.2 + p.1, p.2)) hc
  exact ((continuousAt_const (y := D.M)).mul hr).sub ((D.regular_cont hl).continuousAt
    (continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds ht)))

/-- Positive-time continuity of the flux from the Lipschitz bound on the wall. -/
theorem J_cont (hl : D.Lip) {t : ℝ} (ht : 0 < t) : ContinuousAt D.J t := by
  rw [← D.edge_zero]
  exact (D.edge_cont hl le_rfl ht).comp
    (f := fun u : ℝ => ((0:ℝ),u)) (by fun_prop)

private theorem pulse_layer_int (he : 0 < e) (t : ℝ) :
    IntegrableOn (fun y => ray e (t-D.τ y) * D.mass y) (Ioo 0 D.L) := by
  obtain ⟨C,_,hc⟩ := ray_bound he
  have hm : Measurable (fun y => ray e (t-D.τ y)) :=
    ray_measurable.comp (measurable_const.prodMk (measurable_const.sub D.meas))
  exact D.int.bdd_mul (c := C) hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hc e le_rfl _)

private theorem edge_eq_pulse (he : D.Exterior) (hl : D.Lip) (he' : 0 < e) (ht : 0 < t) :
    D.edge e t = ∫ y in Ioo 0 D.L, ray e (t-D.τ y) * D.mass y := by
  have hx : D.F t - e < D.F t := sub_lt_self _ he'
  unfold edge
  rw [sub_eq_iff_eq_add, ← integral_add (D.pulse_layer_int he' t) (D.regular_int hl e ht),
    show D.L - D.F t + e = D.L - (D.F t - e) by ring, he ht hx]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y _
  dsimp only [regular]
  rw [show y - (D.F t - e) = y - D.F t + e by ring]
  ring

private theorem edge_tendsto (hl : D.Lip) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun e => ∫ t in Ioo a b, D.edge e t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioo a b, D.J t)) := by
  -- Clamp only outside the range of integration to use a continuous parameter integral.
  let W := fun e t : ℝ => D.edge (max e 0) (max t a)
  have hc : Continuous W.uncurry := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (D.edge_cont hl (le_max_right p.1 0) (ha.trans_le (le_max_right p.2 a))).comp
      (f := fun z : ℝ × ℝ => (max z.1 0, max z.2 a)) (by fun_prop)
  have h := continuous_parametric_integral_of_continuous (f := W) (μ := volume)
    hc (isCompact_Icc (a := a) (b := b))
  have heq (e : ℝ) (he : 0 ≤ e) :
      (∫ t in Icc a b, W e t) = ∫ t in Ioo a b, D.edge e t := by
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact congrArg₂ D.edge (max_eq_left he) (max_eq_left ht.1.le)
  rw [← D.edge_zero, ← heq 0 le_rfl]
  apply (h.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact heq e (le_of_lt he)

/-- Integrating the flux from one positive time to another gives exactly
the mass of the layers traversed by the wall. -/
theorem jump (he : D.Exterior) (hl : D.Lip) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t in Ioo a b, D.J t) = ∫ y in Ioo (D.F b) (D.F a), D.mass y := by
  apply tendsto_nhds_unique (D.edge_tendsto hl ha b)
  apply (D.pulse ha hab).congr'
  filter_upwards [self_mem_nhdsWithin] with e he'
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact (D.edge_eq_pulse he hl he' (ha.trans ht.1)).symm

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
