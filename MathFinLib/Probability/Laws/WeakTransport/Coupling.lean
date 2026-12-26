/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.SemianalyticIntegral
public import MathFinLib.Probability.Laws.WeakTransport.Duality
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Weak optimal transport for couplings, and Kantorovich's duality

A transport plan from `μ` to `ν` is the same thing as a coupling of `μ` and `ν`, described by the
conditional laws of the target. This gives existence and duality for weak optimal transport with
costs in `(-∞, ∞]`, and, for a cost linear in the conditional law, the classical duality of
Kantorovich.

## Main definitions

* `transportCost`: the least value of `∫ c dπ` over the couplings of two measures.
* `IsTransportPlan.kernel`: the Markov kernel of a transport plan.

## Main results

* `IsTransportPlan.compProd_kernel`, `exists_isTransportPlan_compProd_eq`: plans and couplings.
* `isLeast_erealIntegral_isTransportPlan`: existence and duality for weak optimal transport.
* `isLeast_lintegral_coupling`: existence and duality for couplings.
* `exists_lintegral_eq_transportCost`: an optimal coupling exists.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019]. The proofs here are different.
* [C. Villani, *Optimal Transport: Old and New*][Villani2009], Theorem 5.10, for the classical
  duality.

## Tags

weak optimal transport, coupling, Kantorovich duality, MSC 49Q22, MSC 60B10
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

/-- The least value of `∫ c dπ` over the couplings `π` of `μ` and `ν`. -/
noncomputable def transportCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X → Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : π.fst = μ ∧ π.snd = ν), ∫⁻ z, c z.1 z.2 ∂π

/-- Every coupling bounds the transport cost. -/
theorem transportCost_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X → Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)} (h₁ : π.fst = μ)
    (h₂ : π.snd = ν) : transportCost c μ ν ≤ ∫⁻ z, c z.1 z.2 ∂π :=
  iInf₂_le π ⟨h₁, h₂⟩

/-- Exchanging the two marginals transposes the cost. -/
theorem transportCost_comm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X → Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    transportCost c μ ν = transportCost (fun y x ↦ c x y) ν μ := by
  refine le_antisymm (le_iInf₂ fun π ⟨h₁, h₂⟩ ↦ ?_) (le_iInf₂ fun π ⟨h₁, h₂⟩ ↦ ?_)
  all_goals
    refine (transportCost_le (π := π.map MeasurableEquiv.prodComm) ?_ ?_).trans_eq
      (lintegral_map_equiv _ _)
  exacts [Measure.fst_map_swap.trans h₂, Measure.snd_map_swap.trans h₁,
    Measure.fst_map_swap.trans h₂, Measure.snd_map_swap.trans h₁]

/-- The product coupling bounds the distance of two laws by their first moments. -/
theorem transportCost_edist_le_add {Y : Type*} [PseudoEMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (y₀ : Y) :
    transportCost edist μ ν ≤ ∫⁻ y, edist y₀ y ∂μ + ∫⁻ y, edist y₀ y ∂ν := by
  have hm : Measurable fun y ↦ edist y₀ y := (continuous_const.edist continuous_id).measurable
  refine (transportCost_le (π := μ.prod ν) Measure.fst_prod Measure.snd_prod).trans ?_
  refine (lintegral_mono fun z : Y × Y ↦ edist_triangle_left z.1 z.2 y₀).trans_eq ?_
  rw [lintegral_add_left (f := fun z : Y × Y ↦ edist y₀ z.1) (hm.comp measurable_fst),
    ← lintegral_map hm measurable_fst, ← lintegral_map hm measurable_snd, ← Measure.fst,
    ← Measure.snd, Measure.fst_prod, Measure.snd_prod]

variable {X : Type*} [MeasurableSpace X] {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {w : C(Y, ℝ)} {μ : Measure X} [IsProbabilityMeasure μ]

/-- The integral of a real constant plus a nonnegative function, under a probability measure. -/
theorem erealIntegral_const_add_coe_ennreal (m : ℝ) {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    erealIntegral μ (fun x ↦ (m : EReal) + (g x : EReal)) =
      (m : EReal) + ((∫⁻ x, g x ∂μ : ℝ≥0∞) : EReal) := by
  by_cases h : ∫⁻ x, g x ∂μ = ∞
  · have hneg : ∫⁻ x, (-((m : EReal) + (g x : EReal))).toENNReal ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (-m) ∂μ) (by simp)
        (lintegral_mono fun x ↦ ?_)
      refine (EReal.toENNReal_le_toENNReal (y := ((-m : ℝ) : EReal)) ?_).trans_eq
        (EReal.toENNReal_of_ne_top (EReal.coe_ne_top _))
      rw [EReal.coe_neg, EReal.neg_le_neg_iff]
      exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
    have hpos : ∫⁻ x, ((m : EReal) + (g x : EReal)).toENNReal ∂μ = ∞ := by
      have hle : ∀ x, g x ≤ ((m : EReal) + (g x : EReal)).toENNReal + ENNReal.ofReal (-m) := by
        intro x
        induction g x using ENNReal.recTopCoe with
        | top => simp
        | coe t =>
          rw [show ((t : ℝ≥0∞) : EReal) = ((t : ℝ) : EReal) from rfl, ← EReal.coe_add,
            EReal.toENNReal_of_ne_top
            (EReal.coe_ne_top _), EReal.toReal_coe, ← ENNReal.ofReal_coe_nnreal]
          exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_add_le
      have := (lintegral_mono (μ := μ) hle).trans_eq (lintegral_add_right _ measurable_const)
      rw [h, top_le_iff, ENNReal.add_eq_top] at this
      exact this.resolve_right (by simp)
    rw [erealIntegral, hpos, h, EReal.coe_ennreal_top, EReal.coe_add_top,
      ← EReal.coe_ennreal_toReal hneg, EReal.top_sub_coe]
  · have hfin := ae_lt_top' hg h
    have hi : Integrable (fun x ↦ (g x).toReal) μ := integrable_toReal_of_lintegral_ne_top hg h
    have hae : (fun x ↦ (m : EReal) + (g x : EReal)) =ᵐ[μ]
        fun x ↦ ((m + (g x).toReal : ℝ) : EReal) := hfin.mono fun x hx ↦ by
      simp only [EReal.coe_add, EReal.coe_ennreal_toReal hx.ne]
    have hi' : Integrable (fun x ↦ m + (g x).toReal) μ := (integrable_const m).add hi
    rw [erealIntegral_congr hae, erealIntegral_coe hi', integral_add (integrable_const m) hi,
      integral_toReal hg hfin, EReal.coe_add, EReal.coe_ennreal_toReal h]
    simp

omit [PolishSpace Y] [BorelSpace Y] in
/-- The Markov kernel of a measurable choice of laws. -/
def IsTransportPlan.kernel {ν : WeightedLaw w} {q : X → WeightedLaw w}
    (hq : IsTransportPlan μ ν q) : Kernel X Y where
  toFun x := (q x).toMeasure
  measurable' := WeightedLaw.measurable_toMeasure.comp hq.measurable

omit [PolishSpace Y] [BorelSpace Y] in
/-- The kernel of a transport plan is Markov. -/
instance {ν : WeightedLaw w} {q : X → WeightedLaw w} (hq : IsTransportPlan μ ν q) :
    IsMarkovKernel hq.kernel :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (q x).toMeasure)⟩

omit [PolishSpace Y] [BorelSpace Y] in
/-- The joint law of a transport plan is a coupling. -/
theorem IsTransportPlan.compProd_kernel {ν : WeightedLaw w} {q : X → WeightedLaw w}
    (hq : IsTransportPlan μ ν q) :
    (μ ⊗ₘ hq.kernel).fst = μ ∧ (μ ⊗ₘ hq.kernel).snd = ν.toMeasure := by
  exact ⟨Measure.fst_compProd _ _, (Measure.snd_compProd _ _).trans hq.bind_eq⟩

/-- Two transport plans with the same joint law agree almost everywhere. -/
theorem IsTransportPlan.ae_eq_of_compProd_eq {ν ν' : WeightedLaw w} {q q' : X → WeightedLaw w}
    (hq : IsTransportPlan μ ν q) (hq' : IsTransportPlan μ ν' q')
    (h : μ ⊗ₘ hq.kernel = μ ⊗ₘ hq'.kernel) : q =ᵐ[μ] q' :=
  (Kernel.ae_eq_of_compProd_eq h).mono fun _ hx ↦ WeightedLaw.ext hx

/-- **Every coupling is a transport plan**: the conditional laws of the target can be chosen with a
finite weighted moment at every point of the source. -/
theorem exists_isTransportPlan_compProd_eq {ν : WeightedLaw w} {π : Measure (X × Y)}
    (h₁ : π.fst = μ) (h₂ : π.snd = ν.toMeasure) :
    ∃ (q : X → WeightedLaw w) (hq : IsTransportPlan μ ν q), μ ⊗ₘ hq.kernel = π := by
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν.toMeasure
  set κ := π.condKernel
  have hπ : μ ⊗ₘ κ = π := h₁ ▸ π.disintegrate κ
  have hν : μ.bind κ = ν.toMeasure := by
    rw [← h₂, ← hπ]
    exact (Measure.snd_compProd _ _).symm
  have hw : Measurable fun y ↦ ‖w y‖ₑ := w.continuous.eNorm.measurable
  set s : Set X := {x | ∫⁻ y, ‖w y‖ₑ ∂κ x < ∞}
  have hs : MeasurableSet s := measurableSet_lt hw.lintegral_kernel measurable_const
  have hae : ∀ᵐ x ∂μ, x ∈ s := by
    refine ae_lt_top hw.lintegral_kernel ?_
    rw [← Measure.lintegral_bind κ.measurable.aemeasurable hw.aemeasurable, hν]
    exact ν.2.2.ne
  classical
  set m : X → Measure Y := fun x ↦ if x ∈ s then κ x else ν.toMeasure with hm
  have hmm : Measurable m := Measurable.ite hs κ.measurable measurable_const
  have hmp : ∀ x, IsProbabilityMeasure (m x) := fun x ↦ by
    simp only [hm]; split_ifs <;> infer_instance
  have hmi : ∀ x, Integrable w (m x) := fun x ↦ by
    simp only [hm]
    split_ifs with hx
    exacts [⟨w.continuous.aestronglyMeasurable, hx⟩, ν.2]
  let q : X → WeightedLaw w := fun x ↦ ⟨⟨m x, hmp x⟩, hmi x⟩
  have hqm : Measurable q := (hmm.subtype_mk (h := hmp)).subtype_mk (h := hmi)
  have hmκ : m =ᵐ[μ] κ := hae.mono fun x hx ↦ ite_eq_left hx
  have hq : IsTransportPlan μ ν q :=
    ⟨hqm, (Measure.bind_congr_right hmκ).trans hν⟩
  exact ⟨q, hq, (Measure.compProd_congr (κ := hq.kernel) (η := κ) hmκ).trans hπ⟩

omit [PolishSpace Y] [BorelSpace Y] in
/-- A cost that is a constant plus `C'` and is convex in the law has `C'` convex. -/
private theorem isConvex_of_eq_const_add {C : WeightedLaw w → EReal} {C' : WeightedLaw w → ℝ≥0∞}
    {ℓ : ℝ} (hCC' : ∀ p, C p = (ℓ : EReal) + (C' p : EReal))
    (hC : ∀ (p q r : WeightedLaw w) (a b : ℝ≥0), a + b = 1 →
      r.toMeasure = a • p.toMeasure + b • q.toMeasure →
        C r ≤ ((a : ℝ) : EReal) * C p + ((b : ℝ) : EReal) * C q) :
    WeightedLaw.IsConvex C' := fun p q r a b hab hr ↦ by
  have h := hC p q r a b hab hr
  have hd : ∀ (c : ℝ≥0) (u : ℝ≥0∞), ((c : ℝ) : EReal) * ((ℓ : EReal) + u) =
      ((c * ℓ : ℝ) : EReal) + ((c * u : ℝ≥0∞) : EReal) := fun c u ↦ by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 c.coe_nonneg)
      (EReal.coe_ne_top _), ← EReal.coe_mul, EReal.coe_ennreal_mul]
    rfl
  have hℓab : (a : ℝ) * ℓ + b * ℓ = ℓ := by
    rw [← add_mul, ← NNReal.coe_add, hab, NNReal.coe_one, one_mul]
  rw [hCC' r, hCC' p, hCC' q, hd, hd, add_add_add_comm, ← EReal.coe_add, hℓab,
    ← EReal.coe_ennreal_add] at h
  have h' := add_le_add_left h ((-ℓ : ℝ) : EReal)
  rw [add_comm (ℓ : EReal), add_comm (ℓ : EReal), EReal.coe_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg, EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at h'
  exact EReal.coe_ennreal_le_coe_ennreal_iff.1 h'

omit [PolishSpace Y] [BorelSpace Y] [MeasurableSpace X] in
/-- Adding `m` to the test function and `ℓ` to the cost shifts the transform by `m + ℓ`. -/
private theorem iInf_integral_add_eq {C : X → WeightedLaw w → EReal}
    {C' : X → WeightedLaw w → ℝ≥0∞} {ℓ m : ℝ} (hCC' : ∀ x p, C x p = (ℓ : EReal) + (C' x p : EReal))
    {ψ φ : C(Y, ℝ)} (hψ : ∀ y, ψ y = φ y + m) (h0 : ∀ y, 0 ≤ φ y)
    (hφi : ∀ p : WeightedLaw w, Integrable φ p.toMeasure) (x : X) :
    ⨅ p : WeightedLaw w, ((∫ y, ψ y ∂p.toMeasure : ℝ) : EReal) + C x p =
      ((m + ℓ : ℝ) : EReal) + (costTransform C' φ x : EReal) := by
  have hc : Continuous fun v : ℝ≥0∞ ↦ ((m + ℓ : ℝ) : EReal) + (v : EReal) :=
    continuous_iff_continuousAt.2 fun v ↦
      (EReal.continuousAt_add (p := (((m + ℓ : ℝ) : EReal), (v : EReal)))
        (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).comp
        (f := fun v : ℝ≥0∞ ↦ (((m + ℓ : ℝ) : EReal), (v : EReal)))
        (continuousAt_const.prodMk continuous_coe_ennreal_ereal.continuousAt)
  rw [costTransform, Monotone.map_iInf_of_continuousAt
    (f := fun v : ℝ≥0∞ ↦ ((m + ℓ : ℝ) : EReal) + (v : EReal)) hc.continuousAt
    (fun _ _ h ↦ add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.2 h) _)
    (by simp [-EReal.coe_add])]
  refine iInf_congr fun p ↦ ?_
  have hψi : ∫ y, ψ y ∂p.toMeasure = ∫ y, φ y ∂p.toMeasure + m := by
    simp only [hψ]
    rw [integral_add (hφi p) (integrable_const _)]
    simp
  rw [Function.comp_apply, ← ofReal_integral_eq_lintegral_ofReal (hφi p) (ae_of_all _ h0),
    EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg h0), hψi, hCC',
    EReal.coe_add, EReal.coe_add]
  ac_rfl

/-- **Existence and duality for weak optimal transport.** Let the cost `C x p`, with values in
`(-∞, ∞]`, be bounded below, jointly measurable, and lower semicontinuous and convex in the law `p`.
Among the transport plans from `μ` to `ν` one has the least cost `∫ C x (q x) dμ`, and this cost is
the supremum of `∫ R_ψ dμ - ∫ ψ dν` over the continuous `ψ` that are bounded below and grow at most
like the weight, where `R_ψ x` is the infimum of `∫ ψ dp + C x p` over the laws `p`. -/
theorem isLeast_erealIntegral_isTransportPlan (hw : ∀ y, 1 ≤ w y) {C : X → WeightedLaw w → EReal}
    (hCm : Measurable (Function.uncurry C)) (hC : ∀ x, LowerSemicontinuous (C x)) {ℓ : ℝ}
    (hℓ : ∀ x p, (ℓ : EReal) ≤ C x p)
    (hCc : ∀ x (p q r : WeightedLaw w) (a b : ℝ≥0), a + b = 1 →
      r.toMeasure = a • p.toMeasure + b • q.toMeasure →
        C x r ≤ ((a : ℝ) : EReal) * C x p + ((b : ℝ) : EReal) * C x q)
    (ν : WeightedLaw w) :
    IsLeast ((fun q ↦ erealIntegral μ fun x ↦ C x (q x)) '' {q | IsTransportPlan μ ν q})
      (⨆ (ψ : C(Y, ℝ)) (_ : (∃ m, ∀ y, m ≤ ψ y) ∧ ∃ a, ∀ y, ψ y ≤ a * w y),
        erealIntegral μ (fun x ↦ ⨅ p : WeightedLaw w, ((∫ y, ψ y ∂p.toMeasure : ℝ) : EReal) + C x p)
          - ((∫ y, ψ y ∂ν.toMeasure : ℝ) : EReal)) := by
  set g : EReal → ℝ≥0∞ := fun z ↦ (z + ((-ℓ : ℝ) : EReal)).toENNReal
  have hg : Continuous g := by
    refine EReal.continuous_toENNReal.comp (continuous_iff_continuousAt.2 fun z ↦ ?_)
    exact (EReal.continuousAt_add (p := (z, ((-ℓ : ℝ) : EReal))) (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _))).comp (f := fun z : EReal ↦ (z, ((-ℓ : ℝ) : EReal)))
      (continuousAt_id.prodMk continuousAt_const)
  have hgm : Monotone g := fun _ _ h ↦ EReal.toENNReal_le_toENNReal (add_le_add_left h _)
  set C' : X → WeightedLaw w → ℝ≥0∞ := fun x p ↦ g (C x p)
  have hC'm : Measurable (Function.uncurry C') := hg.measurable.comp hCm
  have hC' : ∀ x, LowerSemicontinuous (C' x) := fun x ↦ hg.comp_lowerSemicontinuous (hC x) hgm
  have hCC' : ∀ x p, C x p = (ℓ : EReal) + (C' x p : EReal) := fun x p ↦ by
    have h0 : 0 ≤ C x p + ((-ℓ : ℝ) : EReal) := by
      have := add_le_add_left (hℓ x p) ((-ℓ : ℝ) : EReal)
      rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at this
    rw [EReal.coe_toENNReal h0, add_comm (C x p), ← add_assoc, ← EReal.coe_add, add_neg_cancel,
      EReal.coe_zero, zero_add]
  have hC'c : ∀ x, WeightedLaw.IsConvex (C' x) := fun x ↦ isConvex_of_eq_const_add (hCC' x) (hCc x)
  have hval : ∀ q, IsTransportPlan μ ν q → erealIntegral μ (fun x ↦ C x (q x)) =
      (ℓ : EReal) + ((∫⁻ x, C' x (q x) ∂μ : ℝ≥0∞) : EReal) := fun q hq ↦ by
    simp only [hCC']
    exact erealIntegral_const_add_coe_ennreal ℓ
      (hC'm.comp (measurable_id.prodMk hq.measurable)).aemeasurable
  obtain ⟨q₀, hq₀, hmin⟩ := exists_isTransportPlan_lintegral_eq (μ := μ) hw hC'm hC' hC'c ν
  have hR : ∀ (ψ φ : C(Y, ℝ)) (m : ℝ), (∀ y, ψ y = φ y + m) → (∀ y, 0 ≤ φ y) →
      (∃ b, ∀ y, φ y ≤ b * w y) →
      erealIntegral μ (fun x ↦ ⨅ p : WeightedLaw w, ((∫ y, ψ y ∂p.toMeasure : ℝ) : EReal) + C x p)
          - ((∫ y, ψ y ∂ν.toMeasure : ℝ) : EReal) =
        (ℓ : EReal) + (((∫⁻ x, costTransform C' φ x ∂μ : ℝ≥0∞) : EReal) -
          ((∫ y, φ y ∂ν.toMeasure : ℝ) : EReal)) := by
    rintro ψ φ m hψ h0 ⟨b, hb⟩
    have hφi (p : WeightedLaw w) : Integrable φ p.toMeasure :=
      WeightedLaw.integrable_of_abs_le (a := b) (fun y ↦ by rw [abs_of_nonneg (h0 y)]; exact hb y) p
    have hψi (p : WeightedLaw w) : ∫ y, ψ y ∂p.toMeasure = ∫ y, φ y ∂p.toMeasure + m := by
      simp only [hψ]
      rw [integral_add (hφi p) (integrable_const _)]
      simp
    have hRx := funext fun x ↦ iInf_integral_add_eq hCC' hψ h0 hφi x
    rw [hRx, erealIntegral_const_add_coe_ennreal _ (aemeasurable_costTransform hC'm φ), hψi]
    generalize ∫⁻ x, costTransform C' φ x ∂μ = T
    induction T using ENNReal.recTopCoe with
    | top => simp [-EReal.coe_add]
    | coe t =>
      rw [show ((t : ℝ≥0∞) : EReal) = ((t : ℝ) : EReal) from rfl]
      norm_cast
      ring
  have hV := weakTransportCost_eq_iSup (μ := μ) hw hC'm hC' hC'c ν
  have himg : IsLeast ((fun q ↦ erealIntegral μ fun x ↦ C x (q x)) '' {q | IsTransportPlan μ ν q})
      ((ℓ : EReal) + (weakTransportCost μ C' ν : EReal)) := by
    refine ⟨⟨q₀, hq₀, (hval q₀ hq₀).trans (by rw [hmin])⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.2 (weakTransportCost_le hq)) _)
      |>.trans_eq (hval q hq).symm
  convert himg using 1
  refine le_antisymm (iSup₂_le fun ψ ⟨⟨m, hm⟩, a, ha⟩ ↦ ?_) ?_
  · let φ : C(Y, ℝ) := ψ - .const Y m
    have h0 : ∀ y, 0 ≤ φ y := fun y ↦ sub_nonneg.2 (hm y)
    have hb : ∀ y, φ y ≤ (a + |m|) * w y := fun y ↦ by
      have h1 := le_mul_of_one_le_right (abs_nonneg m) (hw y)
      have h2 := neg_le_abs m
      change ψ y - m ≤ _
      linarith [ha y]
    rw [hR ψ φ m (fun y ↦ (sub_add_cancel _ _).symm) h0 ⟨_, hb⟩, hV]
    exact add_le_add_right (le_iSup₂_of_le (f := fun (φ : C(Y, ℝ))
      (_ : (∀ y, 0 ≤ φ y) ∧ ∃ a, ∀ y, φ y ≤ a * w y) ↦
        ((∫⁻ x, costTransform C' φ x ∂μ : ℝ≥0∞) : EReal) -
          ((∫ y, φ y ∂ν.toMeasure : ℝ) : EReal)) φ ⟨h0, _, hb⟩ le_rfl) _
  · rw [hV, add_comm]
    refine EReal.add_le_of_le_sub (iSup₂_le fun φ ⟨h0, a, ha⟩ ↦ ?_)
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), add_comm,
      ← hR φ φ 0 (fun _ ↦ (add_zero _).symm) h0 ⟨a, ha⟩]
    exact le_iSup₂_of_le φ ⟨⟨0, h0⟩, a, ha⟩ le_rfl

/-- **Kantorovich's duality.** Let `c ≥ 0` be jointly measurable and lower semicontinuous in the
target. The least value of `∫ c dπ` over the couplings of `μ` and `ν` is attained, and it is the
supremum of `∫ inf_y (c x y + ψ y) dμ - ∫ ψ dν` over the bounded continuous `ψ ≥ 0`. -/
theorem isLeast_lintegral_coupling {c : X → Y → ℝ≥0∞} (hcm : Measurable (Function.uncurry c))
    (hc : ∀ x, LowerSemicontinuous (c x)) (ν : ProbabilityMeasure Y) :
    IsLeast ((fun π : Measure (X × Y) ↦ ((∫⁻ z, c z.1 z.2 ∂π : ℝ≥0∞) : EReal)) ''
        {π | π.fst = μ ∧ π.snd = ν})
      (⨆ (ψ : Y →ᵇ ℝ) (_ : ∀ y, 0 ≤ ψ y),
        ((∫⁻ x, ⨅ y, (c x y + ENNReal.ofReal (ψ y)) ∂μ : ℝ≥0∞) : EReal) -
          ((∫ y, ψ y ∂(ν : Measure Y) : ℝ) : EReal)) := by
  let w : C(Y, ℝ) := .const Y 1
  let ν' : WeightedLaw w := ⟨ν, integrable_const 1⟩
  set C : X → WeightedLaw w → ℝ≥0∞ := fun x p ↦ ∫⁻ y, c x y ∂p.toMeasure
  have hCm : Measurable (Function.uncurry C) :=
    (hcm.lintegral_probabilityMeasure (Y := Y)).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hC : ∀ x, LowerSemicontinuous (C x) := fun x ↦
    (lowerSemicontinuous_lintegral_probabilityMeasure (hc x)).comp WeightedLaw.continuous_val
  have hCc : ∀ x, WeightedLaw.IsConvex (C x) := fun x p q r a b _ hr ↦ by
    simp only [C, hr, lintegral_add_measure, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, le_refl]
  have hT : ∀ (ψ : Y → ℝ), Continuous ψ → ∀ x,
      costTransform C ψ x = ⨅ y, (c x y + ENNReal.ofReal (ψ y)) := fun ψ hψ x ↦ by
    have hcx : Measurable (c x) := (hc x).measurable
    have hψm : Measurable fun y ↦ ENNReal.ofReal (ψ y) := by fun_prop
    refine le_antisymm (le_iInf fun y ↦ ?_) (le_iInf fun p ↦ ?_)
    · refine iInf_le_of_le ⟨⟨Measure.dirac y, inferInstance⟩,
        (integrable_const (1 : ℝ) : Integrable w (Measure.dirac y))⟩ ?_
      change ∫⁻ z, ENNReal.ofReal (ψ z) ∂Measure.dirac y + ∫⁻ z, c x z ∂Measure.dirac y ≤ _
      rw [lintegral_dirac, lintegral_dirac, add_comm]
    · rw [add_comm, ← lintegral_add_left hcx]
      calc ⨅ y, (c x y + ENNReal.ofReal (ψ y))
          = ∫⁻ _, ⨅ y, (c x y + ENNReal.ofReal (ψ y)) ∂p.toMeasure := by simp
        _ ≤ _ := lintegral_mono fun z ↦ iInf_le _ z
  have hπ : ∀ q (hq : IsTransportPlan μ ν' q),
      ∫⁻ z, c z.1 z.2 ∂(μ ⊗ₘ hq.kernel) = ∫⁻ x, C x (q x) ∂μ :=
    fun _ _ ↦ Measure.lintegral_compProd hcm
  have hsup : (⨆ (ψ : Y →ᵇ ℝ) (_ : ∀ y, 0 ≤ ψ y),
        ((∫⁻ x, ⨅ y, (c x y + ENNReal.ofReal (ψ y)) ∂μ : ℝ≥0∞) : EReal) -
          ((∫ y, ψ y ∂(ν : Measure Y) : ℝ) : EReal)) =
      (weakTransportCost μ C ν' : EReal) := by
    rw [weakTransportCost_eq_iSup (fun _ ↦ le_rfl) hCm hC hCc ν']
    refine le_antisymm (iSup₂_le fun ψ h0 ↦ ?_) (iSup₂_le fun ψ ⟨h0, a, ha⟩ ↦ ?_)
    · have ha : ∀ y, ψ y ≤ ‖ψ‖ * w y := fun y ↦ by
        simpa [w] using (le_abs_self _).trans (ψ.norm_coe_le_norm y)
      refine le_iSup₂_of_le ψ.toContinuousMap ⟨h0, _, ha⟩ (le_of_eq ?_)
      simp only [hT _ ψ.toContinuousMap.continuous]
      rfl
    · let φ : Y →ᵇ ℝ := .ofNormedAddCommGroup ψ ψ.continuous a fun y ↦ by
        rw [Real.norm_of_nonneg (h0 y)]
        simpa [w] using ha y
      refine le_iSup₂_of_le φ h0 (le_of_eq ?_)
      simp only [hT _ ψ.continuous]
      rfl
  rw [hsup]
  obtain ⟨q₀, hq₀, hmin⟩ := exists_isTransportPlan_lintegral_eq (μ := μ) (w := w)
    (fun _ ↦ le_rfl) hCm hC hCc ν'
  refine ⟨⟨μ ⊗ₘ hq₀.kernel, hq₀.compProd_kernel, by simp only [hπ, hmin]⟩, ?_⟩
  rintro _ ⟨π, ⟨h₁, h₂⟩, rfl⟩
  obtain ⟨q, hq, rfl⟩ := exists_isTransportPlan_compProd_eq (ν := ν') h₁ h₂
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 ((weakTransportCost_le hq).trans_eq (hπ q hq).symm)

/-- The duality of `isLeast_lintegral_coupling` for the transport cost. -/
theorem coe_transportCost_eq_iSup {c : X → Y → ℝ≥0∞} (hcm : Measurable (Function.uncurry c))
    (hc : ∀ x, LowerSemicontinuous (c x)) (ν : Measure Y) [IsProbabilityMeasure ν] :
    (transportCost c μ ν : EReal) = ⨆ (ψ : Y →ᵇ ℝ) (_ : ∀ y, 0 ≤ ψ y),
      ((∫⁻ x, ⨅ y, (c x y + ENNReal.ofReal (ψ y)) ∂μ : ℝ≥0∞) : EReal) -
        ((∫ y, ψ y ∂ν : ℝ) : EReal) := by
  obtain ⟨⟨π, ⟨h₁, h₂⟩, hπ⟩, hle⟩ :=
    isLeast_lintegral_coupling (μ := μ) hcm hc ⟨ν, inferInstance⟩
  refine Eq.trans ?_ hπ
  rw [EReal.coe_ennreal_eq_coe_ennreal_iff]
  refine le_antisymm (transportCost_le h₁ h₂) (le_iInf₂ fun π' h' ↦ ?_)
  have := hle ⟨π', h', rfl⟩
  exact EReal.coe_ennreal_le_coe_ennreal_iff.1 (this.trans_eq' hπ.symm)

/-- **An optimal coupling exists** for a measurable cost that is lower semicontinuous in the
target. -/
theorem exists_lintegral_eq_transportCost {c : X → Y → ℝ≥0∞}
    (hcm : Measurable (Function.uncurry c)) (hc : ∀ x, LowerSemicontinuous (c x))
    {ν : Measure Y} [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × Y), π.fst = μ ∧ π.snd = ν ∧ ∫⁻ z, c z.1 z.2 ∂π = transportCost c μ ν := by
  obtain ⟨⟨π, ⟨h₁, h₂⟩, hπ⟩, -⟩ :=
    isLeast_lintegral_coupling (μ := μ) hcm hc ⟨ν, inferInstance⟩
  refine ⟨π, h₁, h₂, ?_⟩
  rw [← EReal.coe_ennreal_eq_coe_ennreal_iff, coe_transportCost_eq_iSup hcm hc]
  exact hπ

/-- Gluing two couplings along their common marginal is the composition of the conditional
laws. -/
theorem glue_eq_compProd {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (π₁ π₂ : Measure (X × X)) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h : π₁.snd = π₂.fst) :
    ((π₁.map Prod.swap).condKernel ×ₖ π₂.condKernel) ∘ₘ π₂.fst
      = π₁.fst ⊗ₘ (π₂.condKernel ∘ₖ π₁.condKernel) := by
  set κ := (π₁.map Prod.swap).condKernel
  have hκ : π₂.fst ⊗ₘ κ = π₁.map Prod.swap := by
    have := (π₁.map Prod.swap).disintegrate (π₁.map Prod.swap).condKernel
    rwa [Measure.fst_map_swap, h] at this
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hm : Measurable fun y ↦ π₂.condKernel y t := π₂.condKernel.measurable_coe ht
  have hF : Measurable fun w : X × X ↦ s.indicator 1 w.2 * π₂.condKernel w.1 t :=
    ((measurable_one.indicator hs).comp measurable_snd).mul (hm.comp measurable_fst)
  calc ((κ ×ₖ π₂.condKernel) ∘ₘ π₂.fst) (s ×ˢ t)
      = ∫⁻ y, κ y s * π₂.condKernel y t ∂π₂.fst := by
        rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
        simp_rw [Kernel.prod_apply_prod]
    _ = ∫⁻ w, s.indicator 1 w.2 * π₂.condKernel w.1 t ∂π₂.fst ⊗ₘ κ := by
        rw [Measure.lintegral_compProd hF]
        refine lintegral_congr fun y ↦ ?_
        change _ = ∫⁻ x, s.indicator 1 x * π₂.condKernel y t ∂κ y
        rw [lintegral_mul_const _ (measurable_one.indicator hs), lintegral_indicator_one hs]
    _ = ∫⁻ z, s.indicator 1 z.1 * π₂.condKernel z.2 t ∂π₁.fst ⊗ₘ π₁.condKernel := by
        rw [hκ, lintegral_map hF measurable_swap, π₁.disintegrate π₁.condKernel]
        rfl
    _ = ∫⁻ x in s, (π₂.condKernel ∘ₖ π₁.condKernel) x t ∂π₁.fst := by
        rw [Measure.lintegral_compProd (by exact hF.comp measurable_swap),
          ← lintegral_indicator hs]
        refine lintegral_congr fun x ↦ ?_
        change ∫⁻ y, s.indicator 1 x * π₂.condKernel y t ∂π₁.condKernel x = _
        rw [lintegral_const_mul _ hm]
        by_cases hx : x ∈ s <;> simp [hx, Kernel.comp_apply' _ _ _ ht]
    _ = (π₁.fst ⊗ₘ (π₂.condKernel ∘ₖ π₁.condKernel)) (s ×ˢ t) :=
        (Measure.compProd_apply_prod hs ht).symm

end MathFinLib
