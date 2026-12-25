/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.Copula

/-!
# Sklar's theorem

**Sklar's theorem** (McNeil–Frey–Embrechts, *Quantitative Risk Management*, 2015, Theorem 7.3) says
that a joint distribution function is its copula evaluated at its marginal distribution functions,
`F(x) = C(F₁(x₁), …, F_d(x_d))`, and that the copula is unique when the margins are continuous.
The converse builds a joint law from any copula and any margins.

Both directions are the one-dimensional transforms of `Probability/Laws/Quantile.lean`, applied
coordinate by coordinate.

* **Existence (continuous margins).** The *copula of a random vector* `X` is the joint law of its
  probability-integral transforms `Uᵢ = Fᵢ(Xᵢ)` (`copulaOf`). Each `Uᵢ` is uniform
  (`hasLaw_cdf`), so this law is a copula (`isCopula_copulaOf`). The events `{Xᵢ ≤ xᵢ}` and
  `{Fᵢ(Xᵢ) ≤ Fᵢ(xᵢ)}` are nested and have the same probability `Fᵢ(xᵢ)`, so they agree almost
  surely. That gives the Sklar identity `P(X ≤ x) = C(F(x))` (`measureReal_le_eq_copulaOf`).
* **Converse (arbitrary margins).** Under any copula `C`, the vector of quantiles
  `(quantile μᵢ (vᵢ))ᵢ` has margins `μᵢ` (the quantile transform) and joint distribution function
  `x ↦ C(F₁(x₁), …, F_d(x_d))` (`measureReal_quantile_le_eq`). This needs no continuity, only the
  Galois connection `quantile μᵢ p ≤ x ↔ p ≤ Fᵢ(x)`.
* **Uniqueness (continuous margins).** A copula satisfying the Sklar identity is `copulaOf X`
  (`eq_copulaOf_of_measureReal_le`). By the converse its quantile vector has the joint distribution
  function of `X`, hence the law of `X` (`ext_of_measure_Iic_pi`). Pushing forward along the
  margins returns the copula, because `Fᵢ ∘ quantile μᵢ` is the identity on `(0, 1)` when `Fᵢ` is
  continuous.
* **Invariance.** Strictly increasing transformations of the coordinates leave the copula
  unchanged (`copulaOf_comp_strictMono`, MFE Proposition 7.7). The probability-integral transform
  of `Tᵢ(Xᵢ)` at `Tᵢ(y)` is that of `Xᵢ` at `y`.

* **Existence (arbitrary margins).** For general margins the probability-integral transform is not
  uniform: it jumps over the atoms of `Fᵢ`. The *distributional transform*
  `Uᵢ = (1 - Vᵢ) Fᵢ(Xᵢ-) + Vᵢ Fᵢ(Xᵢ)`, with an independent uniform `Vᵢ` filling each jump, is
  (`hasLaw_distributionalTransform`). On the product of the law of `X` with `d` independent
  uniforms, the law of `U` is a copula, `quantile μᵢ (Uᵢ) = Xᵢ` almost surely, and the Galois
  connection turns `{X ≤ x}` into `{U ≤ F(x)}` (`exists_isCopula_measureReal_le_eq`).

Uniqueness holds only for continuous margins, and in general only on the product of the ranges of
the `Fᵢ`; that is not formalized here.

## Main definitions

* `copulaOf`: the copula of a random vector `X` under `P`, the joint law of its
  probability-integral transforms `Uᵢ = Fᵢ(Xᵢ)`.

## Main results

* `isCopula_copulaOf`, `measureReal_le_eq_copulaOf`: Sklar's theorem, existence (continuous
  margins), with the explicit copula `copulaOf`.
* `exists_isCopula_measureReal_le_eq`: **Sklar's theorem, existence for arbitrary margins**.
* `distributionalTransform`, `hasLaw_distributionalTransform`: the randomized transform, and its
  uniformity.
* `eq_copulaOf_of_measureReal_le`: Sklar's theorem, uniqueness (continuous margins).
* `hasLaw_quantile_coord`, `measureReal_quantile_le_eq`: the converse of Sklar's theorem.
* `copulaOf_comp_strictMono`: the copula is invariant under strictly increasing transformations.
* `copulaOf_eq_copulaOf_map`: the copula of a random vector depends only on its law.

## References

* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques and
  Tools*][McNeilFreyEmbrechts], Proposition 7.7; Theorem 7.3
* [*QRM Exercise Book*][QRMExerciseBook], Ex. 7.2
* [Sklar (1959)][Sklar1959]

## Tags

Sklar's theorem, copula, marginal distributions, probability integral transform,
dependence structure, copula invariance, MSC 62H05, MSC 60E05, MSC 91G70
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : Ω → ι → ℝ}

/-- The **copula of a random vector** `X`: the joint law of its probability-integral transforms
`Uᵢ = Fᵢ(Xᵢ)`, where `Fᵢ` is the CDF of the `i`-th coordinate. For continuous margins it is the
unique copula of Sklar's theorem. -/
noncomputable def copulaOf (X : Ω → ι → ℝ) (P : Measure Ω) : Measure (ι → ℝ) :=
  P.map fun ω i ↦ cdf (P.map fun ω ↦ X ω i) (X ω i)

omit [Fintype ι] in
/-- The probability-integral transform of a random vector is measurable. -/
lemma aemeasurable_cdf_coord [Finite ι] (hX : AEMeasurable X P) :
    AEMeasurable (fun ω i ↦ cdf (P.map fun ω ↦ X ω i) (X ω i)) P :=
  aemeasurable_pi_iff.2 fun i ↦ (monotone_cdf _).measurable.comp_aemeasurable (hX.eval i)

omit [Fintype ι] in
/-- The copula of a random vector depends only on its law. -/
theorem copulaOf_eq_copulaOf_map (hX : AEMeasurable X P) :
    copulaOf X P = copulaOf (fun x : ι → ℝ ↦ x) (P.map X) := by
  have hi (i : ι) : (P.map X).map (fun x ↦ x i) = P.map fun ω ↦ X ω i :=
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX
  have hF : Measurable fun (x : ι → ℝ) i ↦ cdf (P.map fun ω ↦ X ω i) (x i) :=
    .of_eval fun i ↦ (monotone_cdf _).measurable.comp (measurable_pi_apply i)
  simp only [copulaOf, hi]
  exact (AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hX).symm

variable [IsProbabilityMeasure P]

omit [Fintype ι] in
/-- **Sklar's theorem, existence of the copula** (continuous margins): the joint law of the
probability-integral transforms of `X` is a copula. -/
theorem isCopula_copulaOf [Finite ι] (hX : AEMeasurable X P)
    (hF : ∀ i, Continuous (cdf (P.map fun ω ↦ X ω i))) : IsCopula (copulaOf X P) where
  isProbabilityMeasure :=
    inferInstanceAs (IsProbabilityMeasure
      (P.map fun ω i ↦ cdf (P.map fun ω ↦ X ω i) (X ω i)))
  map_eval i := by
    rw [copulaOf, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (aemeasurable_cdf_coord hX)]
    exact (hasLaw_cdf ⟨hX.eval i, rfl⟩ (hF i)).map_eq

/-- For a real random variable `Y` with continuous CDF `F`, the events `{Y ≤ y}` and
`{F(Y) ≤ F(y)}` agree almost surely. They are nested and both have probability `F(y)`. -/
lemma ae_eq_le_iff_cdf_le {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hF : Continuous (cdf (P.map Y))) (y : ℝ) :
    {ω | Y ω ≤ y} =ᵐ[P] {ω | cdf (P.map Y) (Y ω) ≤ cdf (P.map Y) y} := by
  have hU := hasLaw_cdf (μ := P.map Y) ⟨hY, rfl⟩ hF
  refine ae_eq_of_subset_of_measure_ge (fun ω hω ↦ monotone_cdf _ hω)
    (le_of_eq ?_) (hY.nullMeasurable measurableSet_Iic) (measure_ne_top _ _)
  rw [show {ω | cdf (P.map Y) (Y ω) ≤ cdf (P.map Y) y} =
      (fun ω ↦ cdf (P.map Y) (Y ω)) ⁻¹' Iic (cdf (P.map Y) y) from rfl,
    ← Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Iic, hU.map_eq,
    ← ofReal_measureReal, uniformIoo_real_Iic (cdf_nonneg _ y) (cdf_le_one _ y), ofReal_cdf,
    Measure.map_apply_of_aemeasurable hY measurableSet_Iic]
  rfl

omit [Fintype ι] in
/-- **Sklar's theorem, the identity** (continuous margins): the joint distribution function of `X`
is its copula evaluated at the marginal distribution functions,
`P(X ≤ x) = C(F₁(x₁), …, F_d(x_d))`. -/
theorem measureReal_le_eq_copulaOf [Finite ι] (hX : AEMeasurable X P)
    (hF : ∀ i, Continuous (cdf (P.map fun ω ↦ X ω i))) (x : ι → ℝ) :
    P.real {ω | X ω ≤ x} =
      (copulaOf X P).real (Iic fun i ↦ cdf (P.map fun ω ↦ X ω i) (x i)) := by
  rw [copulaOf, map_measureReal_apply_of_aemeasurable (aemeasurable_cdf_coord hX)
    measurableSet_Iic]
  refine measureReal_congr ?_
  filter_upwards [ae_all_iff.2 fun i ↦ ae_eq_le_iff_cdf_le (hX.eval i) (hF i) (x i)] with ω hω
  exact forall_congr' hω

/-! ### The converse: a joint law from a copula and margins -/

section Converse

variable {C : Measure (ι → ℝ)} (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
/-- **The converse of Sklar's theorem, margins**: under a copula `C`, the quantile transform of the
`i`-th coordinate has law `μᵢ`. -/
theorem hasLaw_quantile_coord (hC : IsCopula C) (i : ι) :
    HasLaw (fun v : ι → ℝ ↦ quantile (μ i) (v i)) (μ i) C :=
  (hasLaw_quantile (μ i)).comp (hC.hasLaw_eval i)

omit [Fintype ι] in
/-- The vector of coordinatewise quantile transforms is measurable under a copula. -/
lemma aemeasurable_quantile_coord [Finite ι] (hC : IsCopula C) :
    AEMeasurable (fun v : ι → ℝ ↦ fun i ↦ quantile (μ i) (v i)) C :=
  aemeasurable_pi_iff.2 fun i ↦ (hasLaw_quantile_coord μ hC i).aemeasurable

omit [∀ i, IsProbabilityMeasure (μ i)] [Fintype ι] in
/-- **The converse of Sklar's theorem, joint law**: under a copula `C`, the vector of quantiles
`(quantile μᵢ (vᵢ))ᵢ` has joint distribution function `x ↦ C(F₁(x₁), …, F_d(x_d))`. No continuity
of the margins is needed. -/
theorem measureReal_quantile_le_eq [Finite ι] (hC : IsCopula C) (x : ι → ℝ) :
    C.real {v | (fun i ↦ quantile (μ i) (v i)) ≤ x} = C.real (Iic fun i ↦ cdf (μ i) (x i)) := by
  refine measureReal_congr ?_
  filter_upwards [hC.ae_mem_Ioo] with v hv
  simp only [eq_iff_iff, Pi.le_def]
  exact forall_congr' fun i ↦ quantile_le_iff (hv i)

end Converse

/-! ### Uniqueness -/

omit [Fintype ι] in
/-- **Sklar's theorem, uniqueness** (continuous margins): a copula whose value at the marginal
distribution functions is the joint distribution function of `X` is the copula of `X`. -/
theorem eq_copulaOf_of_measureReal_le [Finite ι] (hX : AEMeasurable X P)
    (hF : ∀ i, Continuous (cdf (P.map fun ω ↦ X ω i))) {C : Measure (ι → ℝ)} (hC : IsCopula C)
    (hCX : ∀ x, P.real {ω | X ω ≤ x} =
      C.real (Iic fun i ↦ cdf (P.map fun ω ↦ X ω i) (x i))) :
    C = copulaOf X P := by
  set μ : ι → Measure ℝ := fun i ↦ P.map fun ω ↦ X ω i
  have : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦ inferInstance
  have := hC.isProbabilityMeasure
  set q : (ι → ℝ) → ι → ℝ := fun v i ↦ quantile (μ i) (v i)
  set F : (ι → ℝ) → ι → ℝ := fun y i ↦ cdf (μ i) (y i)
  have hq : AEMeasurable q C := aemeasurable_quantile_coord μ hC
  have hFmeas : Measurable F := .of_eval fun i ↦
    (monotone_cdf (μ i)).measurable.comp (measurable_pi_apply i)
  -- the quantile vector of `C` has the law of `X`
  have hlaw : C.map q = P.map X := by
    refine ext_of_measure_Iic_pi fun x ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hq measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hX measurableSet_Iic, ← ofReal_measureReal,
      ← ofReal_measureReal]
    congr 1
    exact (measureReal_quantile_le_eq μ hC x).trans (hCX x).symm
  -- pushing the law of `X` forward along the margins returns `C`
  have hFq : (fun v ↦ F (q v)) =ᵐ[C] id := by
    filter_upwards [hC.ae_mem_Ioo] with v hv
    exact funext fun i ↦ cdf_quantile (hF i) (hv i)
  calc C = C.map (fun v ↦ F (q v)) := by rw [Measure.map_congr hFq, Measure.map_id]
    _ = (C.map q).map F := (AEMeasurable.map_map_of_aemeasurable hFmeas.aemeasurable hq).symm
    _ = (P.map X).map F := by rw [hlaw]
    _ = copulaOf X P := AEMeasurable.map_map_of_aemeasurable hFmeas.aemeasurable hX

/-! ### Invariance under increasing transformations -/

omit [Fintype ι] in
/-- **The copula is invariant under strictly increasing transformations of the margins**
(McNeil–Frey–Embrechts, Proposition 7.7): transforming each coordinate by a strictly increasing
map leaves the copula of the vector unchanged. The probability-integral transform of `Tᵢ(Xᵢ)` at
`Tᵢ(y)` equals that of `Xᵢ` at `y`. -/
theorem copulaOf_comp_strictMono (hX : AEMeasurable X P)
    {T : ι → ℝ → ℝ} (hT : ∀ i, StrictMono (T i)) :
    copulaOf (fun ω i ↦ T i (X ω i)) P = copulaOf X P := by
  have hcdf (i : ι) (y : ℝ) :
      cdf (P.map fun ω ↦ T i (X ω i)) (T i y) = cdf (P.map fun ω ↦ X ω i) y := by
    have hTi : AEMeasurable (fun ω ↦ T i (X ω i)) P :=
      (hT i).monotone.measurable.comp_aemeasurable (hX.eval i)
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply_of_aemeasurable hTi measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable (hX.eval i) measurableSet_Iic]
    congr 1
    ext ω
    exact (hT i).le_iff_le
  simp only [copulaOf, hcdf]

/-! ### Sklar's theorem for arbitrary margins -/

section General

/-- The **distributional transform** of a law `μ` on `ℝ` at the point `y`, randomized by
`v ∈ [0, 1]`: the point `(1 - v) F(y-) + v F(y)` of the jump `[F(y-), F(y)]` of the CDF `F` of `μ`
at `y`, where `F(y-) = μ(-∞, y)`. For continuous `F` it is `F(y)`, the probability-integral
transform; in general it carries an independent uniform `v` into the atom, which is what makes the
transformed variable uniform. -/
noncomputable def distributionalTransform (μ : Measure ℝ) (y v : ℝ) : ℝ :=
  (1 - v) * μ.real (Iio y) + v * cdf μ y

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The mass strictly below `y` is at most the CDF at `y`. -/
lemma measureReal_Iio_le_cdf (y : ℝ) : μ.real (Iio y) ≤ cdf μ y := by
  rw [cdf_eq_real]
  exact measureReal_mono Iio_subset_Iic_self

/-- The CDF is the mass strictly below `y` plus the atom at `y`. -/
lemma cdf_eq_measureReal_Iio_add (y : ℝ) : cdf μ y = μ.real (Iio y) + μ.real {y} := by
  rw [cdf_eq_real, ← Iio_union_right,
    measureReal_union (Set.disjoint_singleton_right.2 (by simp)) (measurableSet_singleton y)]

/-- The mass strictly below `y` is monotone in `y`. -/
lemma monotone_measureReal_Iio : Monotone fun y ↦ μ.real (Iio y) :=
  fun _ _ h ↦ measureReal_mono (Iio_subset_Iio h)

variable (μ) in
/-- The distributional transform is jointly measurable. -/
lemma measurable_distributionalTransform :
    Measurable fun p : ℝ × ℝ ↦ distributionalTransform μ p.1 p.2 :=
  ((measurable_const.sub measurable_snd).mul
    ((monotone_measureReal_Iio (μ := μ)).measurable.comp measurable_fst)).add
    (measurable_snd.mul ((monotone_cdf μ).measurable.comp measurable_fst))

/-- For `v ∈ [0, 1]` the distributional transform lies in the jump `[F(y-), F(y)]`. -/
lemma distributionalTransform_mem_Icc (y : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    μ.real (Iio y) ≤ distributionalTransform μ y v ∧ distributionalTransform μ y v ≤ cdf μ y := by
  have h := measureReal_Iio_le_cdf (μ := μ) y
  unfold distributionalTransform
  constructor <;>
    nlinarith [mul_nonneg hv.1 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 h)]

/-- For `v ∈ (0, 1)`, the distributional transform exceeds `u` as soon as the jump does not lie
below it: `u ≤ F(y-)` and `u < F(y)`. -/
lemma lt_distributionalTransform {u y v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hA : u ≤ μ.real (Iio y)) (hF : u < cdf μ y) : u < distributionalTransform μ y v := by
  have h := measureReal_Iio_le_cdf (μ := μ) y
  unfold distributionalTransform
  rcases h.lt_or_eq with h | h
  · nlinarith [mul_pos hv.1 (sub_pos.2 h)]
  · rw [h]
    linarith

/-- Beyond the `α`-quantile, the CDF is almost surely above its value there: a law gives no mass to
the flat stretch of its CDF to the right of a quantile. Under the quantile transform such a point
would be `quantile μ w` for a level `w` above `cdf μ (quantile μ α)`, where the CDF exceeds `w`. -/
lemma measure_Ioi_cdf_le_cdf_quantile (α : ℝ) :
    μ {y | quantile μ α < y ∧ cdf μ y ≤ cdf μ (quantile μ α)} = 0 := by
  have hmeas : MeasurableSet {y | quantile μ α < y ∧ cdf μ y ≤ cdf μ (quantile μ α)} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le (monotone_cdf μ).measurable measurable_const)
  have h := (hasLaw_quantile μ).measure_eq
    (p := fun y ↦ quantile μ α < y ∧ cdf μ y ≤ cdf μ (quantile μ α)) hmeas
  rw [← h, Measure.restrict_apply' measurableSet_Ioo]
  refine measure_mono_null (t := ∅) (fun w hw ↦ ?_) measure_empty
  obtain ⟨⟨h1, h2⟩, hw01⟩ := hw
  exfalso
  have h4 : ¬ quantile μ w ≤ quantile μ α := not_le.2 h1
  rw [quantile_le_iff hw01] at h4
  have h3 := le_cdf_quantile (μ := μ) hw01
  linarith [not_le.1 h4]

/-- **The distributional transform is uniform**, the key step of Sklar's theorem for arbitrary
margins: if `Y ∼ μ` and `V` is uniform on `(0, 1)` and independent of `Y`, then
`(1 - V) F(Y-) + V F(Y)` is uniform on `(0, 1)`, whether or not `F` has jumps. The mass at level
`u` is computed on the slices `{Y < q}`, `{Y = q}`, `{Y > q}` around the `u`-quantile `q`: the
slice below lies entirely under `u`, the slice above entirely over it (up to the null flat
stretch of `F`), and on the atom at `q` the uniform `V` fills exactly the missing mass
`u - F(q-)`. -/
theorem measureReal_prod_distributionalTransform_le {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).real
      {p | distributionalTransform μ p.1 p.2 ≤ u} = u := by
  set ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  set q := quantile μ u
  have hν_ae : ∀ᵐ v ∂ν, v ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hS : MeasurableSet {p : ℝ × ℝ | distributionalTransform μ p.1 p.2 ≤ u} :=
    measurableSet_le (measurable_distributionalTransform μ) measurable_const
  have hSy (y : ℝ) : MeasurableSet {v | distributionalTransform μ y v ≤ u} :=
    measurableSet_le ((measurable_distributionalTransform μ).comp
      (measurable_const.prodMk measurable_id)) measurable_const
  have hA : μ.real (Iio q) ≤ u :=
    ENNReal.toReal_le_of_le_ofReal hu.1.le (measure_Iio_quantile_le hu)
  have hB : u ≤ cdf μ q := le_cdf_quantile hu
  -- the slice over `y < q` has full mass
  have hlt (y : ℝ) (hy : y < q) : ν {v | distributionalTransform μ y v ≤ u} = 1 :=
    (prob_compl_eq_zero_iff (hSy y)).1 <| measure_eq_zero_iff_ae_notMem.2 <| by
      filter_upwards [hν_ae] with v hv
      exact not_not.2 (((distributionalTransform_mem_Icc y (Ioo_subset_Icc_self hv)).2).trans
        ((lt_quantile_iff hu).1 hy).le)
  -- the slice over `y > q` is null, off the flat stretch of the CDF
  have hgt (y : ℝ) (hy : q < y) (hy' : cdf μ q < cdf μ y) :
      ν {v | distributionalTransform μ y v ≤ u} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 <| by
      filter_upwards [hν_ae] with v hv
      refine not_le.2 (lt_distributionalTransform hv ?_ (hB.trans_lt hy'))
      exact hB.trans ((cdf_eq_real μ q).le.trans (measureReal_mono (Iic_subset_Iio.2 hy)))
  -- the slice over the atom `q`: the uniform `v` fills the missing mass
  have hφq : (ν {v | distributionalTransform μ q v ≤ u}).toReal * μ.real {q} =
      u - μ.real (Iio q) := by
    have hm := cdf_eq_measureReal_Iio_add (μ := μ) q
    rcases (measureReal_nonneg (μ := μ) (s := {q})).eq_or_lt with hm0 | hm0
    · rw [← hm0, mul_zero]
      linarith
    · set t := (u - μ.real (Iio q)) / μ.real {q} with ht
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hA) hm0.le
      have ht1 : t ≤ 1 := (div_le_one hm0).2 (by linarith)
      have hslice : ν {v | distributionalTransform μ q v ≤ u} = ENNReal.ofReal t := by
        rw [← uniformIoo_Iic ht0 ht1]
        refine measure_congr (Filter.eventuallyEq_set.2 ?_)
        filter_upwards [hν_ae] with v hv
        have hdt : distributionalTransform μ q v = μ.real (Iio q) + v * μ.real {q} := by
          unfold distributionalTransform
          rw [hm]
          ring
        show distributionalTransform μ q v ≤ u ↔ v ≤ t
        rw [hdt, ht, le_div_iff₀ hm0]
        constructor <;> intro h <;> linarith
      rw [hslice, ENNReal.toReal_ofReal ht0, ht, div_mul_cancel₀ _ hm0.ne']
  rw [measureReal_def, Measure.prod_apply hS]
  have hφae : (fun y ↦ ν (Prod.mk y ⁻¹' {p : ℝ × ℝ | distributionalTransform μ p.1 p.2 ≤ u})) =ᵐ[μ]
      fun y ↦ (Iio q).indicator 1 y +
        ({q} : Set ℝ).indicator (fun _ ↦ ν {v | distributionalTransform μ q v ≤ u}) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_Ioi_cdf_le_cdf_quantile (μ := μ) u)]
      with y hy
    rcases lt_trichotomy y q with h | h | h
    · show ν {v | distributionalTransform μ y v ≤ u} = _
      simp [hlt y h, h, h.ne]
    · subst h
      show ν {v | distributionalTransform μ q v ≤ u} = _
      simp
    · have hc : cdf μ q < cdf μ y := lt_of_not_ge fun hc ↦ hy ⟨h, hc⟩
      show ν {v | distributionalTransform μ y v ≤ u} = _
      simp [hgt y h hc, h.not_gt, h.ne']
  rw [lintegral_congr_ae hφae, lintegral_add_left (measurable_one.indicator measurableSet_Iio),
    lintegral_indicator_one measurableSet_Iio,
    lintegral_indicator_const (measurableSet_singleton q)]
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_ne_top _ _)), ENNReal.toReal_mul]
  simp only [measureReal_def] at hφq
  linarith

/-- **The distributional transform is uniform**: the law of `(1 - V) F(Y-) + V F(Y)`, for
`Y ∼ μ` and `V` an independent uniform on `(0, 1)`, is the uniform law on `(0, 1)`. -/
theorem hasLaw_distributionalTransform :
    HasLaw (fun p : ℝ × ℝ ↦ distributionalTransform μ p.1 p.2) (volume.restrict (Ioo (0 : ℝ) 1))
      (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))) where
  aemeasurable := (measurable_distributionalTransform μ).aemeasurable
  map_eq := by
    set ρ := μ.prod (volume.restrict (Ioo (0 : ℝ) 1))
    have hK (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
        (ρ.map fun p : ℝ × ℝ ↦ distributionalTransform μ p.1 p.2).real (Iic u) = u := by
      rw [map_measureReal_apply (measurable_distributionalTransform μ) measurableSet_Iic]
      exact measureReal_prod_distributionalTransform_le hu
    have hmono : Monotone fun u ↦
        (ρ.map fun p : ℝ × ℝ ↦ distributionalTransform μ p.1 p.2).real (Iic u) :=
      fun a b hab ↦ measureReal_mono (Iic_subset_Iic.2 hab)
    refine Measure.ext_of_Iic _ _ fun u ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def]
    rcases le_or_gt u 0 with hu0 | hu0
    · -- no mass at or below `0`
      have hQ : (volume.restrict (Ioo (0 : ℝ) 1)).real (Iic u) = 0 := by
        rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
          show Iic u ∩ Ioo (0 : ℝ) 1 = ∅ from eq_empty_of_forall_notMem fun w hw ↦
            (hu0.trans_lt hw.2.1).not_ge hw.1, measure_empty, ENNReal.toReal_zero]
      rw [hQ]
      refine le_antisymm (le_of_forall_pos_le_add fun e he ↦ ?_) measureReal_nonneg
      have h1 : (ρ.map fun p : ℝ × ℝ ↦ distributionalTransform μ p.1 p.2).real (Iic u) ≤
          min (e / 2) (1 / 2) := by
        have := hK (min (e / 2) (1 / 2)) ⟨lt_min (by linarith) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num)⟩
        rw [← this]
        exact hmono (hu0.trans (lt_min (by linarith) (by norm_num)).le)
      linarith [min_le_left (e / 2) (1 / 2)]
    · rcases lt_or_ge u 1 with hu1 | hu1
      · rw [hK u ⟨hu0, hu1⟩, uniformIoo_real_Iic hu0.le hu1.le]
      · -- all the mass is at or below `1`
        have hQ : (volume.restrict (Ioo (0 : ℝ) 1)).real (Iic u) = 1 := by
          rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
            inter_eq_right.2
              ((Ioo_subset_Ioc_self.trans Ioc_subset_Iic_self).trans (Iic_subset_Iic.2 hu1))]
          simp
        rw [hQ]
        refine le_antisymm measureReal_le_one (le_of_forall_pos_le_add fun e he ↦ ?_)
        have hmin : 0 < min (e / 2) (1 / 2) := lt_min (half_pos he) (by norm_num)
        have hmin' : min (e / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        have h1 : 1 - min (e / 2) (1 / 2) ≤
            (ρ.map fun p : ℝ × ℝ ↦ distributionalTransform μ p.1 p.2).real (Iic u) := by
          have := hK (1 - min (e / 2) (1 / 2)) ⟨by linarith, by linarith⟩
          rw [← this]
          exact hmono (by linarith)
        linarith [min_le_left (e / 2) (1 / 2)]

end General

/-! ### Existence of the copula -/

section Existence

/-- If `A ≤ B` almost surely and `A`, `B` have the same law, then `A = B` almost surely. -/
lemma ae_eq_of_ae_le_of_map_eq {Ω' : Type*} {m' : MeasurableSpace Ω'} {Q : Measure Ω'}
    [IsFiniteMeasure Q] {A B : Ω' → ℝ} (hA : AEMeasurable A Q) (hB : AEMeasurable B Q)
    (hle : ∀ᵐ ω ∂Q, A ω ≤ B ω) (hmap : Q.map A = Q.map B) : A =ᵐ[Q] B := by
  have hr (r : ℚ) : ∀ᵐ ω ∂Q, (B ω ≤ r ↔ A ω ≤ r) := by
    have hsub : {ω | B ω ≤ r} ≤ᵐ[Q] {ω | A ω ≤ r} :=
      hle.mono fun ω h (hBω : B ω ≤ r) ↦ show A ω ≤ r from h.trans hBω
    have hge : Q {ω | A ω ≤ r} ≤ Q {ω | B ω ≤ r} := by
      have hA' : Q {ω | A ω ≤ r} = Q.map A (Iic (r : ℝ)) :=
        (Measure.map_apply_of_aemeasurable hA measurableSet_Iic).symm
      have hB' : Q {ω | B ω ≤ r} = Q.map B (Iic (r : ℝ)) :=
        (Measure.map_apply_of_aemeasurable hB measurableSet_Iic).symm
      rw [hA', hB', hmap]
    exact Filter.eventuallyEq_set.1 (ae_eq_of_ae_subset_of_measure_ge hsub hge
      (hB.nullMeasurableSet_preimage measurableSet_Iic) (measure_ne_top _ _))
  filter_upwards [ae_all_iff.2 hr, hle] with ω hω hAB
  refine le_antisymm hAB (le_of_not_gt fun h ↦ ?_)
  obtain ⟨r, hAr, hrB⟩ := exists_rat_btwn h
  exact absurd ((hω r).2 hAr.le) (not_le.2 hrB)

/-- **Sklar's theorem for arbitrary margins, existence of the copula.** For every random vector `X`
there is a copula `C` with `P(X ≤ x) = C(F₁(x₁), …, F_d(x_d))` for all `x`, where `Fᵢ` is the CDF of
the `i`-th coordinate. The margins may have atoms, in which case the copula is not unique.

The copula is the law of the *distributional transform* `Uᵢ = (1 - Vᵢ) Fᵢ(Xᵢ-) + Vᵢ Fᵢ(Xᵢ)` of the
coordinates, with `V` an independent vector of uniforms on `(0, 1)`, built on the product space.
Each `Uᵢ` is uniform (`hasLaw_distributionalTransform`), so its law is a copula. Moreover
`quantile μᵢ (Uᵢ) ≤ Xᵢ`, with the same law, so `quantile μᵢ (Uᵢ) = Xᵢ` almost surely, and the
Galois connection `quantile μᵢ u ≤ x ↔ u ≤ Fᵢ(x)` turns `{X ≤ x}` into `{U ≤ F(x)}`. -/
theorem exists_isCopula_measureReal_le_eq (hX : AEMeasurable X P) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧ ∀ x : ι → ℝ,
      P.real {ω | X ω ≤ x} = C.real (Iic fun i ↦ cdf (P.map fun ω ↦ X ω i) (x i)) := by
  set ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  set V : Measure (ι → ℝ) := Measure.pi fun _ ↦ ν
  set R : Measure ((ι → ℝ) × (ι → ℝ)) := (P.map X).prod V with hR
  set m : ι → Measure ℝ := fun i ↦ P.map fun ω ↦ X ω i
  set U : (ι → ℝ) × (ι → ℝ) → ι → ℝ :=
    fun s i ↦ distributionalTransform (m i) (s.1 i) (s.2 i)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_volume_restrict_Ioo_zero_one
  haveI : IsProbabilityMeasure V :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι ↦ ν))
  haveI : IsProbabilityMeasure R :=
    inferInstanceAs (IsProbabilityMeasure ((P.map X).prod V))
  haveI (i : ι) : IsProbabilityMeasure (m i) :=
    inferInstanceAs (IsProbabilityMeasure (P.map fun ω ↦ X ω i))
  have hpairm (i : ι) : Measurable fun s : (ι → ℝ) × (ι → ℝ) ↦ (s.1 i, s.2 i) := by fun_prop
  have hUm : Measurable U := Measurable.of_eval fun i ↦
    (measurable_distributionalTransform (m i)).comp (hpairm i)
  -- the `i`-th coordinate of the base point and of the randomization
  have hpair (i : ι) :
      HasLaw (fun s : (ι → ℝ) × (ι → ℝ) ↦ (s.1 i, s.2 i)) ((m i).prod ν) R :=
    { aemeasurable := (hpairm i).aemeasurable
      map_eq := by
        have h1 : (P.map X).map (fun y : ι → ℝ ↦ y i) = m i :=
          AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX
        have h2 : V.map (fun v : ι → ℝ ↦ v i) = ν :=
          (measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq
        rw [← h1, ← h2, Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i)]
        try rfl }
  have hfst (i : ι) : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (m i) ((m i).prod ν) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hlawU (i : ι) :
      HasLaw (fun s : (ι → ℝ) × (ι → ℝ) ↦ distributionalTransform (m i) (s.1 i) (s.2 i)) ν R :=
    (hasLaw_distributionalTransform (μ := m i)).comp (hpair i)
  have hC : IsCopula (R.map U) :=
    { isProbabilityMeasure := inferInstance
      map_eval := fun i ↦ by
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          hUm.aemeasurable]
        exact (hlawU i).map_eq }
  -- almost surely the distributional transform inverts to the base point
  have hae (i : ι) : ∀ᵐ s ∂R, U s i ∈ Ioo (0 : ℝ) 1 ∧ quantile (m i) (U s i) = s.1 i := by
    have hUi : ∀ᵐ s ∂R, U s i ∈ Ioo (0 : ℝ) 1 :=
      ae_of_ae_map (p := fun y ↦ y ∈ Ioo (0 : ℝ) 1) (hlawU i).aemeasurable (by
        rw [(hlawU i).map_eq]
        exact ae_restrict_mem measurableSet_Ioo)
    have hv : ∀ᵐ s ∂R, s.2 i ∈ Ioo (0 : ℝ) 1 :=
      ae_of_ae_map (p := fun p : ℝ × ℝ ↦ p.2 ∈ Ioo (0 : ℝ) 1) (hpair i).aemeasurable (by
        rw [(hpair i).map_eq]
        exact Measure.quasiMeasurePreserving_snd.ae
          (p := fun y ↦ y ∈ Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo))
    have hle : ∀ᵐ s ∂R, quantile (m i) (U s i) ≤ s.1 i := by
      filter_upwards [hUi, hv] with s h1 h2
      exact (quantile_le_iff h1).2
        (distributionalTransform_mem_Icc (μ := m i) (s.1 i) (Ioo_subset_Icc_self h2)).2
    have hmapA : R.map (fun s ↦ quantile (m i) (U s i)) = m i :=
      ((hasLaw_quantile (m i)).comp (hlawU i)).map_eq
    have hmapB : R.map (fun s : (ι → ℝ) × (ι → ℝ) ↦ s.1 i) = m i :=
      ((hfst i).comp (hpair i)).map_eq
    have := ae_eq_of_ae_le_of_map_eq
      (((hasLaw_quantile (m i)).comp (hlawU i)).aemeasurable)
      (((hfst i).comp (hpair i)).aemeasurable) hle (hmapA.trans hmapB.symm)
    filter_upwards [hUi, this] with s h1 h2
    exact ⟨h1, h2⟩
  have hae' : ∀ᵐ s ∂R, ∀ i, U s i ∈ Ioo (0 : ℝ) 1 ∧ quantile (m i) (U s i) = s.1 i :=
    ae_all_iff.2 hae
  refine ⟨R.map U, hC, fun x ↦ ?_⟩
  have h1 : R.map Prod.fst = P.map X := by
    rw [hR, Measure.map_fst_prod, measure_univ, one_smul]
  calc P.real {ω | X ω ≤ x} = (P.map X).real (Iic x) :=
        (map_measureReal_apply_of_aemeasurable hX measurableSet_Iic).symm
    _ = (R.map Prod.fst).real (Iic x) := by rw [h1]
    _ = R.real {s | s.1 ≤ x} := map_measureReal_apply measurable_fst measurableSet_Iic
    _ = R.real {s | U s ≤ fun i ↦ cdf (m i) (x i)} := by
        refine measureReal_congr (Filter.eventuallyEq_set.2 ?_)
        filter_upwards [hae'] with s hs
        simp only [mem_setOf_eq, Pi.le_def]
        refine forall_congr' fun i ↦ ?_
        rw [← (hs i).2]
        exact quantile_le_iff (hs i).1
    _ = (R.map U).real (Iic fun i ↦ cdf (m i) (x i)) :=
        (map_measureReal_apply hUm measurableSet_Iic).symm

end Existence

end MathFinLib
