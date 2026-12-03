import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Marginals of a random matching between two layers. The completion uses
the rows and columns themselves as the two kinds of dummy vertices. -/
namespace LayerMatching
open Finset Matrix
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A permutation of the completed instance selects an actual matching in
the original rectangle by restricting its graph to the upper-left block. -/
abbrev selected (σ : Equiv.Perm (I ⊕ J)) (i : I) (j : J) : Prop :=
  σ (.inl i) = .inr j

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem endpoints_unique (σ : Equiv.Perm (I ⊕ J)) :
    (∀ i j k, selected σ i j → selected σ i k → j = k) ∧
    (∀ i k j, selected σ i j → selected σ k j → i = k) := by
  constructor
  · intro i j k h h'
    exact Sum.inr.inj (h.symm.trans h')
  · intro i k j h h'
    exact Sum.inl.inj (σ.injective (h.trans h'.symm))

private def completion (x : I → J → ℚ) : Matrix (I ⊕ J) (I ⊕ J) ℚ
  | .inl i, .inl k => if i = k then 1 - ∑ j, x i j else 0
  | .inl i, .inr j => x i j
  | .inr j, .inl i => x i j
  | .inr j, .inr k => if j = k then 1 - ∑ i, x i j else 0

/-- Rational finite law on actual matchings, including empty layers.
A zero-weight edge has zero marginal, hence no positive-mass outcome uses it. -/
theorem rectangular_marginals (x : I → J → ℚ) (pos : ∀ i j, 0 ≤ x i j)
    (row : ∀ i, ∑ j, x i j ≤ 1) (col : ∀ j, ∑ i, x i j ≤ 1) :
    ∃ mass : Equiv.Perm (I ⊕ J) → ℚ,
      (∀ σ, 0 ≤ mass σ) ∧ ∑ σ, mass σ = 1 ∧
      ∀ i j, (∑ σ, if selected σ i j then mass σ else 0) = x i j := by
  classical
  have full : completion x ∈ doublyStochastic ℚ (I ⊕ J) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩
    · rintro (i|j) (k|l) <;> dsimp only [completion]
      · split <;> first | exact sub_nonneg.mpr (row i) | rfl
      · exact pos _ _
      · exact pos _ _
      · split <;> first | exact sub_nonneg.mpr (col j) | rfl
    · rintro (i|j) <;> simp [Fintype.sum_sum_type, completion]
    · rintro (i|j) <;> simp [Fintype.sum_sum_type, completion]
  obtain ⟨p, hp, mass, decomp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic full
  refine ⟨p, hp, mass, ?_⟩
  intro i j
  have e := congrArg (fun M : Matrix (I ⊕ J) (I ⊕ J) ℚ => M (.inl i) (.inr j)) decomp
  simpa [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, selected, completion, mul_ite] using e

/-- The normalization used on each consecutive pair of layers. -/
def scaledEdge (g : I → J → ℚ) (i : I) (j : J) :=
  g i j / max 1 (max (∑ k, g i k) (∑ k, g k j))

theorem scaled_marginals (g : I → J → ℚ) (nn : ∀ i j, 0 ≤ g i j) :
    ∃ mass : Equiv.Perm (I ⊕ J) → ℚ,
      (∀ σ, 0 ≤ mass σ) ∧ ∑ σ, mass σ = 1 ∧
      ∀ i j, (∑ σ, if selected σ i j then mass σ else 0) = scaledEdge g i j := by
  classical
  let row i := max 1 (∑ j, g i j)
  let col j := max 1 (∑ i, g i j)
  have rpos i : 0 < row i := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have cpos j : 0 < col j := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  apply rectangular_marginals
  · intro i j
    exact div_nonneg (nn i j) (le_trans zero_le_one (le_max_left ..))
  · intro i
    calc ∑ j, scaledEdge g i j ≤ ∑ j, g i j / row i := by
           apply sum_le_sum
           intro j _
           exact div_le_div_of_nonneg_left (nn i j) (rpos i)
             (max_le_max_left 1 (le_max_left ..))
         _ ≤ 1 := by rw [← sum_div, div_le_one (rpos i)]; exact le_max_right ..
  · intro j
    calc ∑ i, scaledEdge g i j ≤ ∑ i, g i j / col j := by
           apply sum_le_sum
           intro i _
           exact div_le_div_of_nonneg_left (nn i j) (cpos j)
             (max_le_max_left 1 (le_max_right ..))
         _ ≤ 1 := by rw [← sum_div, div_le_one (cpos j)]; exact le_max_right ..

omit [DecidableEq I] [DecidableEq J] in
/-- The loss of one edge marginal is bounded by the two positive overloads.
This inequality does not require independent row and column load events. -/
theorem edge_loss (g : I → J → ℚ) (i : I) (j : J) (nn : 0 ≤ g i j) :
    g i j * (1 - max 0 ((∑ k, g i k)-1) - max 0 ((∑ k, g k j)-1)) ≤ scaledEdge g i j := by
  let a := ∑ k, g i k
  let b := ∑ k, g k j
  let z := max 1 (max a b)
  have hz : 1 ≤ z := le_max_left ..
  have ha : a-1 ≤ max 0 (a-1) := le_max_right ..
  have hb : b-1 ≤ max 0 (b-1) := le_max_right ..
  have ha0 : 0 ≤ max 0 (a-1) := le_max_left ..
  have hb0 : 0 ≤ max 0 (b-1) := le_max_left ..
  have cap : z-1 ≤ max 0 (a-1) + max 0 (b-1) := by
    change max 1 (max a b)-1 ≤ _
    rw [sub_le_iff_le_add, max_le_iff, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have reciprocal : 1 - max 0 (a-1) - max 0 (b-1) ≤ 1 / z := by
    apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hz)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg ha0 hb0)]
  change g i j * (1 - max 0 (a-1) - max 0 (b-1)) ≤ g i j / z
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left reciprocal nn

end LayerMatching

#print axioms LayerMatching.endpoints_unique
#print axioms LayerMatching.rectangular_marginals
#print axioms LayerMatching.scaled_marginals
#print axioms LayerMatching.edge_loss
