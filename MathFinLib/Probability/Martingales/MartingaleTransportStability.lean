/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.MartingaleCouplingApproximation
public import MathFinLib.Probability.Laws.WeakTransport.Tightness
public import MathFinLib.Probability.Martingales.Kellerer.MartingaleLaws

/-!
# Stability of martingale optimal transport on the line

The least cost of a martingale coupling depends continuously on the two marginal laws: if
`μₖ → μ` and `νₖ → ν` weakly with first absolute moments, `μₖ ≤cx νₖ`, and the cost is continuous
with linear growth, then the values converge and every limit of optimal couplings is optimal.

The upper bound on the values comes from approximating an optimal coupling of `μ` and `ν` by
martingale couplings of `μₖ` and `νₖ`, the lower bound from tightness of the optimal couplings.
The statement fails in dimension two and higher.

The difference to [BackhoffPammer2022]: the cost here is signed with the two-sided bound
`|c z| ≤ K (1 + |z.1| + |z.2|)`, and only first moments are treated.

## Main definitions

* `martingaleTransportCost c μ ν`: the infimum of `∫ c dπ` over the martingale couplings.

## Main results

* `isLeast_martingaleTransportCost`: an optimal martingale coupling exists.
* `tendsto_martingaleTransportCost`: stability of the value.
* `integral_eq_martingaleTransportCost_of_tendsto`: limits of optimal couplings are optimal.
* `tendsto_martingaleTransportCost_of_tendstoUniformly`,
  `integral_eq_martingaleTransportCost_of_tendsto_of_tendstoUniformly`: the same with costs that
  converge uniformly.
* `martingaleTransportCost_eq_sInf_martingaleLaws`: the value over two-date martingale laws.
* `mem_martingaleLaws_iff_isMartingaleCoupling`: the two-date case of `martingaleLaws`.

## References

* [M. Beiglböck, B. Jourdain, W. Margheriti and G. Pammer, *Stability of the weak martingale
  optimal transport problem*][BeiglbockJourdainMargheritiPammer2023], Theorem 1.1
* [J. Backhoff-Veraguas and G. Pammer, *Stability of martingale optimal transport and weak optimal
  transport*][BackhoffPammer2022], Theorem 1.1 and Corollary 1.2, there also for higher moments
* [J. Wiesel, *Continuity of the martingale optimal transport problem on the real
  line*][Wiesel2023]
* [M. Beiglböck, B. Jourdain, W. Margheriti and G. Pammer, *Approximation of martingale
  couplings on the line in the adapted weak topology*][BeiglbockJourdainMargheritiPammer2022],
  Theorem 2.6
* [M. Brückerhoff and N. Juillet, *Instability of martingale optimal transport in dimension
  d ≥ 2*][BruckerhoffJuillet2022]

## Tags

martingale optimal transport, stability, convex order, weak convergence, MSC 49Q22, MSC 60G42,
MSC 60B10, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace MathFinLib

/-- The least value of `∫ c dπ` over the martingale couplings `π` of `μ` and `ν`. Without a
martingale coupling it is the junk value `0` (the usual convention is `+∞`), and it has no meaning
if `c` is not integrable under the couplings. -/
noncomputable def martingaleTransportCost (c : ℝ × ℝ → ℝ) (μ ν : Measure ℝ) : ℝ :=
  sInf ((fun π ↦ ∫ z, c z ∂π) '' {π | IsMartingaleCoupling μ ν π})

/-- Along weakly convergent martingale couplings whose marginals converge with first moments, the
integral of a continuous cost of linear growth converges. -/
theorem IsMartingaleCoupling.tendsto_integral {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    {πs : ι → ProbabilityMeasure (ℝ × ℝ)} {π : ProbabilityMeasure (ℝ × ℝ)}
    (hμs : ∀ i, Integrable id (μs i : Measure ℝ)) (hνs : ∀ i, Integrable id (νs i : Measure ℝ))
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    (hμa : Tendsto (fun i ↦ ∫ x, |x| ∂(μs i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
    (hνa : Tendsto (fun i ↦ ∫ x, |x| ∂(νs i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
    (h : ∀ i, IsMartingaleCoupling (μs i : Measure ℝ) (νs i) (πs i))
    (hl : IsMartingaleCoupling (μ : Measure ℝ) ν π)
    (hπ : Tendsto πs l (𝓝 π)) {c : ℝ × ℝ → ℝ} (hc : Continuous c) {K : ℝ}
    (hK : ∀ z, |c z| ≤ K * (1 + |z.1| + |z.2|)) :
    Tendsto (fun i ↦ ∫ z, c z ∂(πs i : Measure (ℝ × ℝ))) l
      (𝓝 (∫ z, c z ∂(π : Measure (ℝ × ℝ)))) :=
  ProbabilityMeasure.tendsto_integral_of_tendsto_marginals hμs hνs hμ hν hμa hνa
    (fun i ↦ (h i).fst) (fun i ↦ (h i).snd) hl.fst hl.snd hπ hc hK

/-- **An optimal martingale coupling exists** for a continuous cost of linear growth, between laws
with first moments in convex order. -/
theorem isLeast_martingaleTransportCost {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) (hcx : ConvexOrder μ ν)
    {c : ℝ × ℝ → ℝ} (hc : Continuous c) {K : ℝ} (hK : ∀ z, |c z| ≤ K * (1 + |z.1| + |z.2|)) :
    IsLeast ((fun π ↦ ∫ z, c z ∂π) '' {π | IsMartingaleCoupling μ ν π})
      (martingaleTransportCost c μ ν) := by
  set S := (fun π ↦ ∫ z, c z ∂π) '' {π | IsMartingaleCoupling μ ν π} with hS
  have hne : S.Nonempty := by
    obtain ⟨π, hπ⟩ := hcx.exists_isMartingaleCoupling hμ hν
    exact ⟨_, π, hπ, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨-(K * (1 + ∫ x, |x| ∂μ + ∫ y, |y| ∂ν)), ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    have := hπ.isProbabilityMeasure
    obtain ⟨hw, he⟩ := Measure.integrable_one_add_abs_add_abs hπ.fst hπ.snd hμ hν
    have hci : Integrable c π := (hw.const_mul K).mono' hc.aestronglyMeasurable (.of_forall hK)
    rw [← he, ← integral_const_mul, ← integral_neg]
    exact integral_mono (hw.const_mul K).neg hci fun z ↦ (abs_le.1 (hK z)).1
  refine ⟨?_, fun x hx ↦ csInf_le hbdd hx⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hne hbdd
  choose π hπ hπu using huS
  let p : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n ↦ ⟨π n, (hπ n).isProbabilityMeasure⟩
  let m : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  let n : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  obtain ⟨q, φ, hφ, hq, hqm⟩ := IsMartingaleCoupling.exists_tendsto_subseq (μs := fun _ ↦ m)
    (νs := fun _ ↦ n) (μ := m) (ν := n) (πs := p) (fun _ ↦ hμ) (fun _ ↦ hν) hμ hν
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hπ
  have h := IsMartingaleCoupling.tendsto_integral (μs := fun _ ↦ m) (νs := fun _ ↦ n) (μ := m)
    (ν := n) (πs := fun k ↦ p (φ k)) (fun _ ↦ hμ) (fun _ ↦ hν) hμ hν tendsto_const_nhds
    tendsto_const_nhds (fun k ↦ hπ (φ k)) hqm hq hc hK
  refine ⟨q, hqm, tendsto_nhds_unique h ?_⟩
  exact (hu.comp hφ.tendsto_atTop).congr fun k ↦ (hπu (φ k)).symm

/-- A measurable cost within `ε` of `c` in every point has an integral within `ε` of that of `c`,
and is integrable. -/
lemma _root_.MeasureTheory.norm_integral_sub_le_of_forall_abs_sub_le {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] {c c' : ℝ × ℝ → ℝ} (hc : Integrable c π) (hc' : Measurable c') {ε : ℝ}
    (h : ∀ z, |c' z - c z| ≤ ε) :
    Integrable c' π ∧ ‖∫ z, c' z ∂π - ∫ z, c z ∂π‖ ≤ ε := by
  have hd : Integrable (fun z ↦ c' z - c z) π :=
    .of_bound (hc'.aestronglyMeasurable.sub hc.1) ε (.of_forall h)
  have hi : Integrable c' π := (hd.add hc).congr (.of_forall fun z ↦ sub_add_cancel _ _)
  refine ⟨hi, ?_⟩
  rw [← integral_sub hi hc]
  exact (norm_integral_le_of_norm_le_const (.of_forall h)).trans_eq (by simp)

/-- The value moves by at most the uniform distance of the costs. -/
lemma abs_martingaleTransportCost_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) (hcx : ConvexOrder μ ν)
    {c c' : ℝ × ℝ → ℝ} (hc : Continuous c) {K : ℝ} (hK : ∀ z, |c z| ≤ K * (1 + |z.1| + |z.2|))
    (hc' : Measurable c') {ε : ℝ} (h : ∀ z, |c' z - c z| ≤ ε) :
    |martingaleTransportCost c' μ ν - martingaleTransportCost c μ ν| ≤ ε := by
  have hV := isLeast_martingaleTransportCost hμ hν hcx hc hK
  have key (π : Measure (ℝ × ℝ)) (hπ : IsMartingaleCoupling μ ν π) :
      |∫ z, c' z ∂π - ∫ z, c z ∂π| ≤ ε := by
    have := hπ.isProbabilityMeasure
    have hw := (Measure.integrable_one_add_abs_add_abs hπ.fst hπ.snd hμ hν).1
    exact (MeasureTheory.norm_integral_sub_le_of_forall_abs_sub_le
      ((hw.const_mul K).mono' hc.aestronglyMeasurable (.of_forall hK)) hc' h).2
  have hlow : martingaleTransportCost c μ ν - ε ∈
      lowerBounds ((fun π ↦ ∫ z, c' z ∂π) '' {π | IsMartingaleCoupling μ ν π}) := by
    rintro _ ⟨π, hπ, rfl⟩
    linarith [hV.2 ⟨π, hπ, rfl⟩, (abs_le.1 (key π hπ)).1]
  obtain ⟨π, hπ, he⟩ := hV.1
  have h1 : martingaleTransportCost c' μ ν ≤ ∫ z, c' z ∂π := csInf_le ⟨_, hlow⟩ ⟨π, hπ, rfl⟩
  have h2 : martingaleTransportCost c μ ν - ε ≤ martingaleTransportCost c' μ ν :=
    le_csInf ⟨_, π, hπ, rfl⟩ hlow
  dsimp only at he
  rw [abs_le]
  constructor <;> linarith [(abs_le.1 (key π hπ)).2]

section Stability

variable {μs νs : ℕ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
  (hμs : ∀ k, Integrable id (μs k : Measure ℝ)) (hνs : ∀ k, Integrable id (νs k : Measure ℝ))
  (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
  (hμt : Tendsto μs atTop (𝓝 μ)) (hνt : Tendsto νs atTop (𝓝 ν))
  (hμa : Tendsto (fun k ↦ ∫ x, |x| ∂(μs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))))
  (hνa : Tendsto (fun k ↦ ∫ x, |x| ∂(νs k : Measure ℝ)) atTop (𝓝 (∫ x, |x| ∂(ν : Measure ℝ))))
  (hcx : ∀ k, ConvexOrder (μs k : Measure ℝ) (νs k))
  {c : ℝ × ℝ → ℝ} (hc : Continuous c) {K : ℝ} (hK : ∀ z, |c z| ≤ K * (1 + |z.1| + |z.2|))

include hμs hνs hμ hν hμt hνt hμa hνa hcx hc hK in
/-- **Stability of martingale optimal transport on the line.** Let `μs k`, `νs k`, `μ`, `ν` have
first moments, `μs k → μ` and `νs k → ν` weakly with first absolute moments, `μs k ≤cx νs k`, and
`c` be continuous with linear growth. Then the values converge. This is Theorem 1.1 and
Corollary 1.2 of [BackhoffPammer2022], there also for higher moments. -/
theorem tendsto_martingaleTransportCost :
    Tendsto (fun k ↦ martingaleTransportCost c (μs k) (νs k)) atTop
      (𝓝 (martingaleTransportCost c μ ν)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmin (k : ℕ) := isLeast_martingaleTransportCost (hμs k) (hνs k) (hcx k) hc hK
  have h (k : ℕ) : ∃ π : ProbabilityMeasure (ℝ × ℝ),
      IsMartingaleCoupling (μs k : Measure ℝ) (νs k) π ∧
      ∫ z, c z ∂(π : Measure (ℝ × ℝ)) = martingaleTransportCost c (μs k) (νs k) := by
    obtain ⟨π, hπ, he⟩ := (hmin k).1
    exact ⟨⟨π, hπ.isProbabilityMeasure⟩, hπ, he⟩
  choose π hπ he using h
  obtain ⟨q, φ, hφ, hq, hqm⟩ := IsMartingaleCoupling.exists_tendsto_subseq
    (fun k ↦ hμs (ns k)) (fun k ↦ hνs (ns k)) hμ hν (hμt.comp hns) (hνt.comp hns)
    (hμa.comp hns) (hνa.comp hns) (fun k ↦ hπ (ns k))
  have hψ : Tendsto (fun k ↦ ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have h1 := IsMartingaleCoupling.tendsto_integral (fun k ↦ hμs (ns (φ k)))
    (fun k ↦ hνs (ns (φ k))) hμ hν (hμa.comp hψ) (hνa.comp hψ) (fun k ↦ hπ (ns (φ k))) hqm hq
    hc hK
  simp only [he] at h1
  have hlim := isLeast_martingaleTransportCost hμ hν
    (ConvexOrder.of_tendsto_probabilityMeasure hμs hνs hμ hν hμt hνt hμa hνa hcx) hc hK
  suffices ∫ z, c z ∂(q : Measure (ℝ × ℝ)) = martingaleTransportCost c μ ν from
    ⟨φ, this ▸ h1⟩
  refine le_antisymm ?_ (hlim.2 ⟨q, hqm, rfl⟩)
  obtain ⟨p, hp, hpe⟩ := hlim.1
  let p' : ProbabilityMeasure (ℝ × ℝ) := ⟨p, hp.isProbabilityMeasure⟩
  replace hp : IsMartingaleCoupling (μ : Measure ℝ) ν p' := hp
  obtain ⟨πa, hπa, hπat⟩ := IsMartingaleCoupling.exists_tendsto (π := p') hμs hνs hμ hν hμt hνt
    hμa hνa hcx hp
  have h2 := IsMartingaleCoupling.tendsto_integral (fun k ↦ hμs (ns (φ k)))
    (fun k ↦ hνs (ns (φ k))) hμ hν (hμa.comp hψ) (hνa.comp hψ) (fun k ↦ hπa (ns (φ k))) hp
    (hπat.comp hψ) hc hK
  refine (le_of_tendsto_of_tendsto' h1 h2 fun k ↦ ?_).trans_eq hpe
  exact (hmin _).2 ⟨_, hπa _, rfl⟩

include hμs hνs hμ hν hμt hνt hμa hνa hcx hc hK in
/-- **Stability with costs that vary.** As `tendsto_martingaleTransportCost`, for measurable costs
`cs k` that converge uniformly to the continuous cost `c` of linear growth. -/
theorem tendsto_martingaleTransportCost_of_tendstoUniformly {cs : ℕ → ℝ × ℝ → ℝ}
    (hcs : ∀ k, Measurable (cs k)) (hu : TendstoUniformly cs c atTop) :
    Tendsto (fun k ↦ martingaleTransportCost (cs k) (μs k) (νs k)) atTop
      (𝓝 (martingaleTransportCost c μ ν)) := by
  have h : Tendsto (fun k ↦ martingaleTransportCost (cs k) (μs k) (νs k) -
      martingaleTransportCost c (μs k) (νs k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hu (ε / 2) (half_pos hε)] with k hk
    rw [dist_zero_right, Real.norm_eq_abs]
    refine (abs_martingaleTransportCost_sub_le (hμs k) (hνs k) (hcx k) hc hK (hcs k)
      fun z ↦ ?_).trans_lt (half_lt_self hε)
    exact (abs_sub_comm _ _).trans_le (Real.dist_eq (c z) (cs k z) ▸ (hk z).le)
  simpa using h.add (tendsto_martingaleTransportCost hμs hνs hμ hν hμt hνt hμa hνa hcx hc hK)

include hμs hνs hμ hν hμt hνt hμa hνa hc hK in
/-- **Limits of optimal martingale couplings are optimal, for costs that vary.** Let `μs k`, `νs k`,
`μ`, `ν` have first moments, `μs k → μ` and `νs k → ν` weakly with first absolute moments, and the
measurable costs `cs k` converge uniformly to the continuous cost `c` of linear growth. If `πs k` is
an optimal martingale coupling for `cs k` and a subsequence of `πs` converges weakly to `π`, then
`π` is an optimal martingale coupling of `μ` and `ν` for `c`. -/
theorem integral_eq_martingaleTransportCost_of_tendsto_of_tendstoUniformly {cs : ℕ → ℝ × ℝ → ℝ}
    (hcs : ∀ k, Measurable (cs k)) (hu : TendstoUniformly cs c atTop)
    {πs : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (h : ∀ k, IsMartingaleCoupling (μs k : Measure ℝ) (νs k) (πs k))
    (hopt : ∀ k, ∫ z, cs k z ∂(πs k : Measure (ℝ × ℝ)) =
      martingaleTransportCost (cs k) (μs k) (νs k))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {π : ProbabilityMeasure (ℝ × ℝ)}
    (hπ : Tendsto (fun k ↦ πs (φ k)) atTop (𝓝 π)) :
    IsMartingaleCoupling (μ : Measure ℝ) ν π ∧
      ∫ z, c z ∂(π : Measure (ℝ × ℝ)) = martingaleTransportCost c μ ν := by
  have hcx (k : ℕ) : ConvexOrder (μs k : Measure ℝ) (νs k) := (h k).convexOrder (hμs k) (hνs k)
  have hl : IsMartingaleCoupling (μ : Measure ℝ) ν π := .of_tendsto (fun k ↦ hμs (φ k))
    (fun k ↦ hνs (φ k)) hμ hν (hμt.comp hφ) (hνt.comp hφ) (hμa.comp hφ) (hνa.comp hφ)
    (fun k ↦ h (φ k)) hπ
  have h1 := IsMartingaleCoupling.tendsto_integral (fun k ↦ hμs (φ k)) (fun k ↦ hνs (φ k)) hμ hν
    (hμa.comp hφ) (hνa.comp hφ) (fun k ↦ h (φ k)) hl hπ hc hK
  have h2 : Tendsto (fun k ↦ ∫ z, cs (φ k) z ∂(πs (φ k) : Measure (ℝ × ℝ)) -
      ∫ z, c z ∂(πs (φ k) : Measure (ℝ × ℝ))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hφ.eventually (Metric.tendstoUniformly_iff.1 hu (ε / 2) (half_pos hε))]
      with k hk
    have hw := (Measure.integrable_one_add_abs_add_abs (h (φ k)).fst (h (φ k)).snd (hμs _)
      (hνs _)).1
    have hci : Integrable c (πs (φ k) : Measure (ℝ × ℝ)) :=
      (hw.const_mul K).mono' hc.aestronglyMeasurable (.of_forall hK)
    rw [dist_zero_right]
    exact (MeasureTheory.norm_integral_sub_le_of_forall_abs_sub_le hci (hcs _) fun z ↦
      (abs_sub_comm _ _).trans_le (Real.dist_eq (c z) _ ▸ (hk z).le)).2.trans_lt (half_lt_self hε)
  have h3 := h2.add h1
  simp only [sub_add_cancel, zero_add, hopt] at h3
  exact ⟨hl, tendsto_nhds_unique h3 ((tendsto_martingaleTransportCost_of_tendstoUniformly hμs hνs
    hμ hν hμt hνt hμa hνa hcx hc hK hcs hu).comp hφ)⟩

include hμs hνs hμ hν hμt hνt hμa hνa hc hK in
/-- **Limits of optimal martingale couplings are optimal.** Let `μs k`, `νs k`, `μ`, `ν` have first
moments, `μs k → μ` and `νs k → ν` weakly with first absolute moments, and `c` be continuous with
linear growth. A weak limit of a subsequence of optimal martingale couplings `πs k` is an optimal
martingale coupling of `μ` and `ν`. -/
theorem integral_eq_martingaleTransportCost_of_tendsto {πs : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (h : ∀ k, IsMartingaleCoupling (μs k : Measure ℝ) (νs k) (πs k))
    (hopt : ∀ k, ∫ z, c z ∂(πs k : Measure (ℝ × ℝ)) = martingaleTransportCost c (μs k) (νs k))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {π : ProbabilityMeasure (ℝ × ℝ)}
    (hπ : Tendsto (fun k ↦ πs (φ k)) atTop (𝓝 π)) :
    IsMartingaleCoupling (μ : Measure ℝ) ν π ∧
      ∫ z, c z ∂(π : Measure (ℝ × ℝ)) = martingaleTransportCost c μ ν :=
  integral_eq_martingaleTransportCost_of_tendsto_of_tendstoUniformly hμs hνs hμ hν hμt hνt hμa hνa
    hc hK (cs := fun _ ↦ c) (fun _ ↦ hc.measurable) (fun _ hu ↦ .of_forall fun _ _ ↦
      refl_mem_uniformity hu) h hopt hφ hπ

end Stability

/-- **The two-date martingale laws are the martingale couplings.** -/
theorem mem_martingaleLaws_iff_isMartingaleCoupling {μ ν : ProbabilityMeasure ℝ}
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ))
    {P : ProcessLaw (Fin 2) ℝ} :
    P ∈ ProcessLaw.martingaleLaws ![μ, ν] ↔
      IsMartingaleCoupling (μ : Measure ℝ) ν (P.toMeasure.map fun ω ↦ (ω 0, ω 1)) := by
  have he : Measurable fun ω : Fin 2 → ℝ ↦ (ω 0, ω 1) := by fun_prop
  have hfst : (P.toMeasure.map fun ω ↦ (ω 0, ω 1)).fst = P.toMeasure.map fun ω ↦ ω 0 :=
    Measure.fst_map_prodMk (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hsnd : (P.toMeasure.map fun ω ↦ (ω 0, ω 1)).snd = P.toMeasure.map fun ω ↦ ω 1 :=
    Measure.snd_map_prodMk (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hm : P ∈ ProcessLaw.withMarginals ![μ, ν] ↔
      P.toMeasure.map (fun ω ↦ ω 0) = μ ∧ P.toMeasure.map (fun ω ↦ ω 1) = ν :=
    Fin.forall_fin_two.trans (and_congr Subtype.ext_iff Subtype.ext_iff)
  have hint : ∀ t, Integrable id (![μ, ν] t : Measure ℝ) := Fin.forall_fin_two.2 ⟨hμ, hν⟩
  have hmap (g : ℝ →ᵇ ℝ) : ∫ z, g z.1 * (z.2 - z.1) ∂(P.toMeasure.map fun ω ↦ (ω 0, ω 1)) =
      ∫ ω, g (ω 0) * (ω 1 - ω 0) ∂P.toMeasure :=
    integral_map he.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
  have hsub (hP : P ∈ ProcessLaw.withMarginals ![μ, ν]) (g : ℝ →ᵇ ℝ) :
      ∫ ω, g (ω 0) * (ω 1 - ω 0) ∂P.toMeasure =
        ∫ ω, g (ω 0) * ω 1 ∂P.toMeasure - ∫ ω, g (ω 0) * ω 0 ∂P.toMeasure := by
    have hi (t : Fin 2) : Integrable (fun ω : Fin 2 → ℝ ↦ ω t) P.toMeasure := by
      have h : Integrable id (P.toMeasure.map fun ω ↦ ω t) := by
        have : P.toMeasure.map (fun ω ↦ ω t) = ![μ, ν] t := congrArg Subtype.val (hP t)
        exact this ▸ hint t
      exact h.comp_measurable (measurable_pi_apply t)
    have hg (t : Fin 2) : Integrable (fun ω : Fin 2 → ℝ ↦ g (ω 0) * ω t) P.toMeasure :=
      (hi t).bdd_mul (c := ‖g‖) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun _ ↦ g.norm_coe_le_norm _)
    simp only [mul_sub]
    exact integral_sub (hg 1) (hg 0)
  rw [ProcessLaw.mem_martingaleLaws_iff hint]
  constructor
  · rintro ⟨hP, hfair⟩
    refine .of_integral_mul_sub (hfst.trans (hm.1 hP).1) (hsnd.trans (hm.1 hP).2) fun g ↦ ?_
    have h := hfair (show (0 : Fin 2) ≤ 1 by decide) {0} (by simp) (fun _ ↦ g) (.id ℝ ℝ)
    simp only [Finset.prod_singleton, ContinuousLinearMap.id_apply] at h
    rw [hmap, hsub hP, h, sub_self]
  · intro h
    have hP : P ∈ ProcessLaw.withMarginals ![μ, ν] :=
      hm.2 ⟨hfst.symm.trans h.fst, hsnd.symm.trans h.snd⟩
    refine ⟨hP, fun s t hst F hF g l ↦ ?_⟩
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rfl
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by fin_cases s <;> fin_cases t <;> simp_all
    have hF0 : F ⊆ {0} := fun i hi ↦ by
      have : i ≤ 0 := hF hi
      simpa using this
    obtain ⟨b, hb⟩ : ∃ b : ℝ →ᵇ ℝ, ∀ ω : Fin 2 → ℝ, ∏ i ∈ F, g i (ω i) = b (ω 0) := by
      rcases Finset.subset_singleton_iff.1 hF0 with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨g 0, by simp⟩
    have hl (x : ℝ) : l x = x * l 1 := by
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]
    have h0 := h.integral_mul_sub b
    rw [hmap, hsub hP, sub_eq_zero] at h0
    have hk (t : Fin 2) : ∫ ω, b (ω 0) * l (ω t) ∂P.toMeasure =
        (∫ ω, b (ω 0) * ω t ∂P.toMeasure) * l 1 := by
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hl, mul_assoc])
    simp only [hb]
    rw [hk, hk, h0]

/-- **The value is the least expected cost over the two-date martingale laws.** -/
theorem martingaleTransportCost_eq_sInf_martingaleLaws {μ ν : ProbabilityMeasure ℝ}
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ)) {c : ℝ × ℝ → ℝ}
    (hc : Measurable c) : martingaleTransportCost c μ ν =
      sInf ((fun P : ProcessLaw (Fin 2) ℝ ↦ ∫ ω, c (ω 0, ω 1) ∂P.toMeasure) ''
        ProcessLaw.martingaleLaws ![μ, ν]) := by
  have he : Measurable fun ω : Fin 2 → ℝ ↦ (ω 0, ω 1) := by fun_prop
  have hI (P : ProcessLaw (Fin 2) ℝ) : ∫ z, c z ∂(P.toMeasure.map fun ω ↦ (ω 0, ω 1)) =
      ∫ ω, c (ω 0, ω 1) ∂P.toMeasure := integral_map he.aemeasurable hc.aestronglyMeasurable
  refine congrArg sInf (Set.ext fun v ↦ ⟨?_, ?_⟩)
  · rintro ⟨π, hπ, rfl⟩
    have := hπ.isProbabilityMeasure
    have hg : Measurable fun z : ℝ × ℝ ↦ ![z.1, z.2] :=
      .of_eval (Fin.forall_fin_two.2 ⟨measurable_fst, measurable_snd⟩)
    have : IsProbabilityMeasure (π.map fun z ↦ ![z.1, z.2]) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 this
    let P : ProcessLaw (Fin 2) ℝ := ⟨π.map fun z ↦ ![z.1, z.2]⟩
    have hP : P.toMeasure.map (fun ω ↦ (ω 0, ω 1)) = π :=
      (Measure.map_map he hg).trans Measure.map_id
    refine ⟨P, (mem_martingaleLaws_iff_isMartingaleCoupling hμ hν).2 (hP.symm ▸ hπ), ?_⟩
    exact (hI P).symm.trans (by rw [hP])
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, (mem_martingaleLaws_iff_isMartingaleCoupling hμ hν).1 hP, hI P⟩

end MathFinLib
