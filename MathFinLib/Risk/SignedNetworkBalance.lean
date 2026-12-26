/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Portfolio.SingleIndexModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Balance of signed correlation networks

Join two assets when their returns are correlated and give the edge the sign of the correlation. The
network is **balanced** if every cycle has a positive product of signs, and **antibalanced** if it
is balanced after all signs are reversed. If all returns follow one factor, the network is balanced
(`isBalanced_correlationSigns_singleIndex`): the sign of an edge is the product of the signs of two
loadings, and along a cycle each loading appears twice.

Bartesaghi, Diaz-Diaz, Grassi and Uberti measure systemic risk by the balance of such networks. For
the matrix of signs `A` they study

`R(A) = (tr e^A · tr e^{-A}) / (tr e^{|A|} · tr e^{-|A|})`,

the ratio of the condition numbers of the signed and of the unsigned network. They prove that
`R(A) = 1` for a balanced or antibalanced network and conjecture the converse. The converse is
false.

**The argument.** On the product `G □ H` of two graphs put the signs of `A` on the edges of `G` and
those of `B` on the edges of `H`. The matrix is `A ⊗ 1 + 1 ⊗ B`, a sum of two commuting matrices, so
`tr e^{A ⊗ 1 + 1 ⊗ B} = tr e^A · tr e^B`, and the absolute values split in the same way. Hence `R`
is multiplicative (`conditioningRatio_prodAdjacency`). Let all signs be positive on `G` and negative
on `H`. Both ratios are one, so the ratio of the product is one. An odd cycle of `H` is a negative
cycle of the product, and an odd cycle of `G` becomes negative when the signs are reversed. The
product is neither balanced nor antibalanced (`conditioningRatio_eq_one_not_isBalanced`). Two
triangles give an example with nine vertices.

Every signed graph is the network of some square-integrable returns
(`exists_returns_of_isSignedAdjacency`), so the example is one of nine assets
(`exists_returns_conditioningRatio_eq_one_not_isBalanced`).

**Not covered.** The products are not complete graphs. Whether `R(A) = 1` forces balance or
antibalance when all pairs of assets are correlated, the case the authors checked numerically, is
not settled here. That the ratio is one for every balanced network is their theorem and is not
proved here; it is proved for all signs positive and for all signs negative.

## Main definitions

* `SignedGraph.IsSignedAdjacency`: the adjacency matrix of a signed graph.
* `SignedGraph.IsBalanced`: every cycle has a positive sign.
* `SignedGraph.conditioningRatio`: the ratio `R(A)`.
* `SignedGraph.correlationGraph`, `SignedGraph.correlationSigns`: the network of some returns.

## Main results

* `SignedGraph.isBalanced_correlationSigns_singleIndex`: in the single-index model the network is
  balanced.
* `SignedGraph.conditioningRatio_prodAdjacency`: the ratio is multiplicative.
* `SignedGraph.conditioningRatio_eq_one_not_isBalanced`: the counterexamples.
* `SignedGraph.exists_returns_of_isSignedAdjacency`: every signed graph is a correlation network.
* `SignedGraph.exists_returns_conditioningRatio_eq_one_not_isBalanced`: nine returns whose network
  has the ratio one and is neither balanced nor antibalanced.

## References

* [P. Bartesaghi, F. Diaz-Diaz, R. Grassi and P. Uberti, *Global balance and systemic risk in
  financial correlation networks*][BartesaghiEtAl2025], Proposition 1 and the conjecture after it
  (arXiv v2)
* [W. F. Sharpe, *A simplified model for portfolio analysis*][Sharpe1963]

## Tags

signed graph, structural balance, correlation network, systemic risk, matrix exponential, condition
number, single-index model, MSC 91G45, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Matrix MeasureTheory NormedSpace ProbabilityTheory
open scoped Kronecker

namespace SignedGraph

variable {V W : Type*}

/-! ### Signed graphs and balance -/

/-- `A` is the adjacency matrix of a signed graph on `G`: symmetric, `1` or `-1` on the edges and
`0` elsewhere. -/
structure IsSignedAdjacency (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop where
  isSymm : A.IsSymm
  sign_of_adj : ∀ i j, G.Adj i j → A i j = 1 ∨ A i j = -1
  eq_zero_of_not_adj : ∀ i j, ¬ G.Adj i j → A i j = 0

/-- The sign of a walk: the product of the signs of its edges. -/
def walkSign (A : Matrix V V ℝ) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d ↦ A d.fst d.snd).prod

/-- A signed graph is balanced if every cycle has a positive sign. It is antibalanced if it is
balanced for `-A`. -/
def IsBalanced (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → 0 < walkSign A p

/-! ### Correlation networks -/

/-- If the signs of the edges are those of `s i * s j` for one function `s` of the vertices, the
graph is balanced: along a cycle each factor appears twice. -/
theorem isBalanced_of_factor {G : SimpleGraph V} {A : Matrix V V ℝ} (s : V → ℝ)
    (h : ∀ i j, G.Adj i j → 0 < s i * A i j * s j) : IsBalanced G A := by
  have key {u v : V} (p : G.Walk u v) (hp : ¬ p.Nil) : 0 < s u * walkSign A p * s v := by
    induction p with
    | nil => simp at hp
    | @cons u v w huv p ih =>
      cases p with
      | nil => simpa [walkSign] using h _ _ huv
      | cons hvw q =>
        have h1 := h _ _ huv
        have h2 := ih (by simp)
        have hs : 0 < s v * s v := mul_self_pos.2 fun h0 ↦ by simp [h0] at h1
        refine pos_of_mul_pos_left (b := s v * s v) ?_ hs.le
        have : walkSign A (.cons huv (.cons hvw q)) = A u v * walkSign A (.cons hvw q) := by
          simp [walkSign]
        rw [this]
        nlinarith [mul_pos h1 h2]
  intro v p hp
  have hk := key p hp.not_nil
  have hs : 0 ≤ s v * s v := mul_self_nonneg _
  exact pos_of_mul_pos_left (b := s v * s v) (by linarith) hs

section Returns

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The correlation network of the returns `R`: two different assets are joined when their returns
have a nonzero covariance. -/
def correlationGraph (R : V → Ω → ℝ) (P : Measure Ω) : SimpleGraph V where
  Adj i j := i ≠ j ∧ cov[R i, R j; P] ≠ 0
  symm.symm i j h := ⟨h.1.symm, by rw [covariance_comm]; exact h.2⟩
  loopless.irrefl i h := h.1 rfl

/-- The matrix of signs of the correlation network: the sign of the covariance, and `0` on the
diagonal. -/
noncomputable def correlationSigns [DecidableEq V] (R : V → Ω → ℝ) (P : Measure Ω) :
    Matrix V V ℝ :=
  of fun i j ↦ if i = j then 0 else Real.sign cov[R i, R j; P]

/-- The signs of the correlations make a signed graph on the correlation network. -/
lemma isSignedAdjacency_correlationSigns [DecidableEq V] (R : V → Ω → ℝ) (P : Measure Ω) :
    IsSignedAdjacency (correlationGraph R P) (correlationSigns R P) where
  isSymm := by
    ext i j
    simp [correlationSigns, eq_comm (a := j), covariance_comm (R j)]
  sign_of_adj i j h := by
    simpa [correlationSigns, h.1, or_comm] using Real.sign_apply_eq_of_ne_zero _ h.2
  eq_zero_of_not_adj i j h := by
    by_cases hij : i = j
    · simp [correlationSigns, hij]
    · have : cov[R i, R j; P] = 0 := by_contra fun h' ↦ h ⟨hij, h'⟩
      simp [correlationSigns, this]

/-- **The correlation network of a one-factor market is balanced.** Let `Rᵢ = βᵢ R_M + εᵢ` with
shocks uncorrelated with the market return and with each other. Two returns are correlated with the
sign of `βᵢ βⱼ` (`covariance_singleIndex`), so every cycle has a positive product of signs. -/
theorem isBalanced_correlationSigns_singleIndex [DecidableEq V] {P : Measure Ω}
    [IsFiniteMeasure P] {RM : Ω → ℝ} {ε : V → Ω → ℝ} (β : V → ℝ) (hRM : MemLp RM 2 P)
    (hε : ∀ i, MemLp (ε i) 2 P) (hRMε : ∀ i, cov[RM, ε i; P] = 0)
    (hεε : ∀ i j, i ≠ j → cov[ε i, ε j; P] = 0) :
    IsBalanced (correlationGraph (fun i ↦ β i • RM + ε i) P)
      (correlationSigns (fun i ↦ β i • RM + ε i) P) := by
  refine isBalanced_of_factor β fun i j h ↦ ?_
  have hcov : cov[β i • RM + ε i, β j • RM + ε j; P] = β i * β j * √(Var[RM; P]) ^ 2 := by
    rw [covariance_singleIndex β _ hRM hε hRMε hεε (Real.sq_sqrt (variance_nonneg _ _)).symm,
      singleIndexKernel, ite_eq_right h.1, add_zero]
  have h0 : β i * β j * √(Var[RM; P]) ^ 2 ≠ 0 := hcov ▸ h.2
  rw [correlationSigns, of_apply, ite_eq_right h.1, hcov]
  have h1 : 0 < √(Var[RM; P]) ^ 2 := (sq_nonneg _).lt_of_ne' (right_ne_zero_of_mul h0)
  rcases (left_ne_zero_of_mul h0).lt_or_gt with h2 | h2
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h2 h1)]; linarith
  · rw [Real.sign_of_pos (mul_pos h2 h1)]; linarith

/-- A symmetric matrix with entries in `[-1, 1]` is positive semidefinite after its size is added on
the diagonal. -/
lemma posSemidef_add_card [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (h1 : ∀ i j, |A i j| ≤ 1) : ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) + A).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, hA.eq]; simp
  have h2 (i j : V) : -((x i ^ 2 + x j ^ 2) / 2) ≤ x i * (A i j * x j) := by
    have := abs_le.1 (h1 i j)
    nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h2 i j
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h3
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  simp only [dotProduct, mulVec, ← sq]
  linarith

/-- **Every signed graph is the correlation network of some returns.** For the adjacency matrix `A`
of a signed graph on `n` vertices, `n + A` is positive semidefinite, and the coordinates of a
Gaussian vector with this covariance matrix are the returns. -/
theorem exists_returns_of_isSignedAdjacency [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Matrix V V ℝ} (hA : IsSignedAdjacency G A) :
    ∃ (P : Measure (EuclideanSpace ℝ V)) (_ : IsProbabilityMeasure P)
      (R : V → EuclideanSpace ℝ V → ℝ), (∀ i, MemLp (R i) 2 P) ∧
      correlationGraph R P = G ∧ correlationSigns R P = A := by
  have h1 (i j : V) : |A i j| ≤ 1 := by
    by_cases h : G.Adj i j
    · rcases hA.sign_of_adj i j h with h | h <;> simp [h]
    · simp [hA.eq_zero_of_not_adj i j h]
  have hS := posSemidef_add_card hA.isSymm h1
  have hcov {i j : V} (hij : i ≠ j) :
      cov[fun x : EuclideanSpace ℝ V ↦ x i, fun x ↦ x j;
        multivariateGaussian 0 ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) + A)] = A i j := by
    rw [covariance_eval_multivariateGaussian hS]; simp [hij]
  refine ⟨multivariateGaussian 0 ((Fintype.card V : ℝ) • 1 + A), inferInstance,
    fun i x ↦ x i, fun i ↦ ?_, ?_, ?_⟩
  · exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hS (i := i))
  · ext i j
    by_cases hij : i = j
    · simp [hij]
    simp only [correlationGraph, hcov hij, hij, ne_eq, not_false_eq_true, true_and]
    by_cases h : G.Adj i j
    · rcases hA.sign_of_adj i j h with h' | h' <;> simp [h, h']
    · simp [h, hA.eq_zero_of_not_adj i j h]
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [correlationSigns, hA.eq_zero_of_not_adj i i (G.loopless.irrefl i)]
    simp only [correlationSigns, of_apply, hij, ite_false, hcov hij]
    by_cases h : G.Adj i j
    · rcases hA.sign_of_adj i j h with h' | h' <;> simp [h', Real.sign_neg]
    · simp [hA.eq_zero_of_not_adj i j h]

end Returns

/-! ### The conditioning ratio and products of signed graphs -/

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The conditioning ratio `R(A) = (tr e^A · tr e^{-A}) / (tr e^{|A|} · tr e^{-|A|})`: the condition
number of `e^A` in the trace norm over the one of `e^{|A|}`, with `|A|` the entrywise absolute
value. -/
noncomputable def conditioningRatio (A : Matrix V V ℝ) : ℝ :=
  (trace (exp A) * trace (exp (-A))) / (trace (exp (A.map abs)) * trace (exp (-A.map abs)))

/-- The matrix `A ⊗ 1 + 1 ⊗ B` of the product of two signed graphs: the signs of `A` on the edges
that move the first vertex, those of `B` on the edges that move the second. -/
def prodAdjacency (A : Matrix V V ℝ) (B : Matrix W W ℝ) : Matrix (V × W) (V × W) ℝ :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

omit [Fintype V] [Fintype W] in
lemma prodAdjacency_apply (A : Matrix V V ℝ) (B : Matrix W W ℝ) (x y : V × W) :
    prodAdjacency A B x y = (if x.2 = y.2 then A x.1 y.1 else 0) +
      if x.1 = y.1 then B x.2 y.2 else 0 := by
  simp [prodAdjacency, Matrix.one_apply]

lemma exp_kronecker_one (A : Matrix V V ℝ) :
    exp (A ⊗ₖ (1 : Matrix W W ℝ)) = exp A ⊗ₖ 1 := by
  let f : Matrix V V ℝ →+* Matrix (V × W) (V × W) ℝ :=
    { toFun M := M ⊗ₖ 1
      map_one' := one_kronecker_one
      map_mul' M N := by rw [← mul_kronecker_mul, mul_one]
      map_zero' := zero_kronecker _
      map_add' M N := add_kronecker _ _ _ }
  have hf : Continuous f := continuous_matrix fun _ _ ↦ by
    change Continuous fun M : Matrix V V ℝ ↦ M _ _ * _
    fun_prop
  open scoped Norms.Operator in exact (map_exp f hf A).symm

lemma exp_one_kronecker (B : Matrix W W ℝ) :
    exp ((1 : Matrix V V ℝ) ⊗ₖ B) = 1 ⊗ₖ exp B := by
  let f : Matrix W W ℝ →+* Matrix (V × W) (V × W) ℝ :=
    { toFun M := 1 ⊗ₖ M
      map_one' := one_kronecker_one
      map_mul' M N := by rw [← mul_kronecker_mul, mul_one]
      map_zero' := kronecker_zero _
      map_add' M N := kronecker_add _ _ _ }
  have hf : Continuous f := continuous_matrix fun _ _ ↦ by
    change Continuous fun M : Matrix W W ℝ ↦ _ * M _ _
    fun_prop
  open scoped Norms.Operator in exact (map_exp f hf B).symm

/-- The two parts of the product commute, so the trace of the exponential is a product. -/
theorem trace_exp_prodAdjacency (A : Matrix V V ℝ) (B : Matrix W W ℝ) :
    trace (exp (prodAdjacency A B)) = trace (exp A) * trace (exp B) := by
  have hc : Commute (A ⊗ₖ (1 : Matrix W W ℝ)) ((1 : Matrix V V ℝ) ⊗ₖ B) := by
    simp [Commute, SemiconjBy, ← mul_kronecker_mul]
  rw [prodAdjacency, exp_add_of_commute _ _ hc, exp_kronecker_one, exp_one_kronecker,
    ← mul_kronecker_mul, mul_one, one_mul, trace_kronecker]

omit [Fintype V] [Fintype W] in
lemma prodAdjacency_neg (A : Matrix V V ℝ) (B : Matrix W W ℝ) :
    prodAdjacency (-A) (-B) = -prodAdjacency A B := by
  ext x y
  simp only [prodAdjacency_apply, Matrix.neg_apply]
  split_ifs <;> ring

omit [Fintype V] [Fintype W] in
lemma prodAdjacency_map_abs {A : Matrix V V ℝ} {B : Matrix W W ℝ} (hA : ∀ i, A i i = 0)
    (hB : ∀ i, B i i = 0) :
    (prodAdjacency A B).map abs = prodAdjacency (A.map abs) (B.map abs) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [prodAdjacency_apply, *]

/-- **The conditioning ratio is multiplicative** on products of signed graphs. -/
theorem conditioningRatio_prodAdjacency {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : ∀ i, A i i = 0) (hB : ∀ i, B i i = 0) :
    conditioningRatio (prodAdjacency A B) = conditioningRatio A * conditioningRatio B := by
  simp only [conditioningRatio, prodAdjacency_map_abs hA hB, ← prodAdjacency_neg,
    trace_exp_prodAdjacency]
  rw [div_mul_div_comm]
  congr 1 <;> ring

omit [Fintype V] [DecidableEq V] in
lemma IsSignedAdjacency.apply_self {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : IsSignedAdjacency G A) (i : V) : A i i = 0 :=
  hA.eq_zero_of_not_adj i i (G.loopless.irrefl i)

omit [Fintype V] [Fintype W] in
lemma IsSignedAdjacency.prod {G : SimpleGraph V} {H : SimpleGraph W} {A : Matrix V V ℝ}
    {B : Matrix W W ℝ} (hA : IsSignedAdjacency G A) (hB : IsSignedAdjacency H B) :
    IsSignedAdjacency (G □ H) (prodAdjacency A B) where
  isSymm := by
    ext x y
    simp only [Matrix.transpose_apply, prodAdjacency_apply, eq_comm (a := y.1), eq_comm (a := y.2),
      hA.isSymm.apply, hB.isSymm.apply]
  sign_of_adj := by
    rintro ⟨i, k⟩ ⟨j, l⟩ (⟨h, rfl : k = l⟩ | ⟨h, rfl : i = j⟩)
    · simpa [prodAdjacency_apply, hB.apply_self] using hA.sign_of_adj i j h
    · simpa [prodAdjacency_apply, hA.apply_self] using hB.sign_of_adj k l h
  eq_zero_of_not_adj := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [SimpleGraph.boxProd_adj, not_or, not_and'] at h
    simp only [prodAdjacency_apply]
    rw [ite_eq_right_iff.2 fun e ↦ hA.eq_zero_of_not_adj i j (h.1 e),
      ite_eq_right_iff.2 fun e ↦ hB.eq_zero_of_not_adj k l (h.2 e), add_zero]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma walkSign_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (B : Matrix W W ℝ)
    {u v : V} (p : G.Walk u v) :
    walkSign B (p.map f) = walkSign (B.submatrix f f) p := by
  simp [walkSign, Function.comp_def]

omit [Fintype V] [Fintype W] in
lemma walkSign_boxProdLeft {G : SimpleGraph V} {H : SimpleGraph W} (A : Matrix V V ℝ)
    {B : Matrix W W ℝ} (hB : ∀ i, B i i = 0) {u v : V} (b : W) (p : G.Walk u v) :
    walkSign (prodAdjacency A B) (p.boxProdLeft H b) = walkSign A p := by
  have : (prodAdjacency A B).submatrix (G.boxProdLeft H b) (G.boxProdLeft H b) = A := by
    ext; simp [prodAdjacency_apply, hB]
  exact (walkSign_map (G.boxProdLeft H b).toHom _ p).trans (congrArg (walkSign · p) this)

omit [Fintype V] [Fintype W] in
lemma walkSign_boxProdRight {G : SimpleGraph V} {H : SimpleGraph W} {A : Matrix V V ℝ}
    (hA : ∀ i, A i i = 0) (B : Matrix W W ℝ) {u v : W} (a : V) (p : H.Walk u v) :
    walkSign (prodAdjacency A B) (p.boxProdRight G a) = walkSign B p := by
  have : (prodAdjacency A B).submatrix (G.boxProdRight H a) (G.boxProdRight H a) = B := by
    ext; simp [prodAdjacency_apply, hA]
  exact (walkSign_map (G.boxProdRight H a).toHom _ p).trans (congrArg (walkSign · p) this)

omit [Fintype V] [DecidableEq V] in
lemma walkSign_neg {G : SimpleGraph V} (A : Matrix V V ℝ) {u v : V} (p : G.Walk u v) :
    walkSign (-A) p = (-1) ^ p.length * walkSign A p := by
  induction p with
  | nil => simp [walkSign]
  | cons h p ih => simp_all [walkSign, pow_succ, mul_left_comm]

omit [Fintype V] [DecidableEq V] in
lemma walkSign_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) :
    walkSign (G.adjMatrix ℝ) p = 1 := by
  induction p with
  | nil => simp [walkSign]
  | cons h p ih => simp_all [walkSign]

omit [Fintype V] [DecidableEq V] in
lemma isSignedAdjacency_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSignedAdjacency G (G.adjMatrix ℝ) where
  isSymm := G.isSymm_adjMatrix
  sign_of_adj i j h := by simp [h]
  eq_zero_of_not_adj i j h := by simp [h]

omit [Fintype V] [DecidableEq V] in
lemma IsSignedAdjacency.neg {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : IsSignedAdjacency G A) :
    IsSignedAdjacency G (-A) where
  isSymm := hA.isSymm.neg
  sign_of_adj i j h := by have := hA.sign_of_adj i j h; simp only [Matrix.neg_apply]; grind
  eq_zero_of_not_adj i j h := by simp [hA.eq_zero_of_not_adj i j h]

lemma trace_exp_ne_zero [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm) : trace (exp A) ≠ 0 := by
  have h : exp A = exp ((1 / 2 : ℝ) • A) * (exp ((1 / 2 : ℝ) • A))ᴴ := by
    rw [← exp_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_smul, hA.eq,
      ← exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  rw [h, Ne, trace_mul_conjTranspose_self_eq_zero_iff]
  exact (Matrix.isUnit_exp _).ne_zero

/-- The ratio is one for a graph whose edges are all positive. -/
lemma conditioningRatio_adjMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    conditioningRatio (G.adjMatrix ℝ) = 1 := by
  have h : (G.adjMatrix ℝ).map abs = G.adjMatrix ℝ := by
    ext i j; by_cases hij : G.Adj i j <;> simp [hij]
  rw [conditioningRatio, h]
  exact div_self (mul_ne_zero (trace_exp_ne_zero G.isSymm_adjMatrix)
    (trace_exp_ne_zero G.isSymm_adjMatrix.neg))

lemma conditioningRatio_neg (A : Matrix V V ℝ) :
    conditioningRatio (-A) = conditioningRatio A := by
  have : (-A).map abs = A.map abs := by ext; simp
  simp only [conditioningRatio, this, neg_neg, mul_comm]

/-- **The ratio one does not force balance.** Take two graphs that each contain an odd cycle, with
all signs positive on the first and negative on the second. The signed graph on their product has
the ratio one and is neither balanced nor antibalanced. -/
theorem conditioningRatio_eq_one_not_isBalanced [Nonempty V] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ Odd p.length)
    (hH : ∃ (w : W) (p : H.Walk w w), p.IsCycle ∧ Odd p.length) :
    let A := prodAdjacency (G.adjMatrix ℝ) (-H.adjMatrix ℝ)
    IsSignedAdjacency (G □ H) A ∧ conditioningRatio A = 1 ∧
      ¬ IsBalanced (G □ H) A ∧ ¬ IsBalanced (G □ H) (-A) := by
  have hA := isSignedAdjacency_adjMatrix G
  have hB := (isSignedAdjacency_adjMatrix H).neg
  obtain ⟨v, p, hp, hpo⟩ := hG
  obtain ⟨w, q, hq, hqo⟩ := hH
  refine ⟨hA.prod hB, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [conditioningRatio_prodAdjacency hA.apply_self hB.apply_self, conditioningRatio_neg,
      conditioningRatio_adjMatrix, conditioningRatio_adjMatrix, one_mul]
  · have := h _ (q.boxProdRight G v) (hq.map (G.boxProdRight H v).injective)
    rw [walkSign_boxProdRight hA.apply_self, walkSign_neg, walkSign_adjMatrix, hqo.neg_one_pow]
      at this
    norm_num at this
  · have := h _ (p.boxProdLeft H w) (hp.map (G.boxProdLeft H w).injective)
    rw [walkSign_neg, walkSign_boxProdLeft _ hB.apply_self, walkSign_adjMatrix,
      show (p.boxProdLeft H w).length = p.length from p.length_map _, hpo.neg_one_pow] at this
    norm_num at this

/-- The triangle contains an odd cycle, itself. -/
lemma exists_isCycle_odd_triangle :
    ∃ (v : Fin 3) (p : (⊤ : SimpleGraph (Fin 3)).Walk v v), p.IsCycle ∧ Odd p.length := by
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  refine ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_, 1, rfl⟩
  simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]

/-- **A connected signed graph with the ratio one that is neither balanced nor antibalanced**: the
product of a positive and a negative triangle. -/
theorem exists_connected_not_isBalanced :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A : Matrix V V ℝ),
      G.Connected ∧ IsSignedAdjacency G A ∧ conditioningRatio A = 1 ∧
      ¬ IsBalanced G A ∧ ¬ IsBalanced G (-A) :=
  ⟨Fin 3 × Fin 3, inferInstance, inferInstance, _, _,
    SimpleGraph.connected_top.boxProd SimpleGraph.connected_top,
    conditioningRatio_eq_one_not_isBalanced exists_isCycle_odd_triangle exists_isCycle_odd_triangle⟩

/-- **Nine returns whose correlation network has the ratio one and is neither balanced nor
antibalanced.** The conjecture of Bartesaghi, Diaz-Diaz, Grassi and Uberti fails for a correlation
network of square-integrable returns in which some pairs are uncorrelated. -/
theorem exists_returns_conditioningRatio_eq_one_not_isBalanced :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 3 × Fin 3))) (_ : IsProbabilityMeasure P)
      (R : Fin 3 × Fin 3 → EuclideanSpace ℝ (Fin 3 × Fin 3) → ℝ), (∀ i, MemLp (R i) 2 P) ∧
      (correlationGraph R P).Connected ∧ conditioningRatio (correlationSigns R P) = 1 ∧
      ¬ IsBalanced (correlationGraph R P) (correlationSigns R P) ∧
      ¬ IsBalanced (correlationGraph R P) (-correlationSigns R P) := by
  obtain ⟨hA, h⟩ := conditioningRatio_eq_one_not_isBalanced exists_isCycle_odd_triangle
    exists_isCycle_odd_triangle
  obtain ⟨P, hP, R, hR, hG, hS⟩ := exists_returns_of_isSignedAdjacency hA
  refine ⟨P, hP, R, hR, ?_⟩
  rw [hG, hS]
  exact ⟨SimpleGraph.connected_top.boxProd SimpleGraph.connected_top, h⟩

end SignedGraph

end MathFinLib
