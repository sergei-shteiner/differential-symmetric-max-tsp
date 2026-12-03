import Mathlib.Analysis.Convex.Birkhoff

/-! A common optimality checker for the source algorithm's three weighted
selection problems: a perfect matching, a cycle cover (degree two) and a
perfect b-matching in the half-edge gadget. Edges have unit capacity and
individual names, so the same certificate also covers parallel edges. -/
namespace OrdinaryDual
open Finset
open scoped BigOperators
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

structure Ends (V E : Type*) where
  left : E → V
  right : E → V

def countIn {A : Type*} [DecidableEq A] (T : Finset A) (a : A) : Nat :=
  if a ∈ T then 1 else 0

def degreeAt (G : Ends V E) (i : V) (e : E) :=
  (if i=G.left e then 1 else 0 : Nat) + (if i=G.right e then 1 else 0)

def Feasible (G : Ends V E) (b : V → Nat) (X : Finset E) :=
  ∀ i, ∑ e ∈ X, degreeAt G i e = b i

structure Blossom (G : Ends V E) where
  vertices : Finset V
  boundaryEdges : Finset E
  crossing : ∀ e ∈ boundaryEdges,
    countIn vertices (G.left e) + countIn vertices (G.right e) = 1

def Blossom.coeff {G : Ends V E} (B : Blossom G) (e : E) :=
  countIn B.vertices (G.left e) * countIn B.vertices (G.right e) + countIn B.boundaryEdges e

def Blossom.limit {G : Ends V E} (B : Blossom G) (b : V → Nat) :=
  ((∑ i ∈ B.vertices, b i) + B.boundaryEdges.card) / 2

private theorem counting {A : Type*} [DecidableEq A] (T X : Finset A) :
    ∑ a ∈ X, countIn T a ≤ T.card := by
  calc _ = (X.filter (· ∈ T)).card := by simp [countIn,card_filter]
       _ ≤ _ := card_le_card (fun a h => (mem_filter.mp h).2)

omit [Fintype V] [Fintype E] in
/-- The odd-set inequalities also hold when the blossom contains marked
boundary edges. The floor is justified by integral selected edge counts. -/
theorem blossom_bound (G : Ends V E) (b : V → Nat) (X : Finset E) (feas : Feasible G b X)
    (B : Blossom G) : ∑ e ∈ X, B.coeff e ≤ B.limit b := by
  have point (e : E) : 2*B.coeff e ≤
      countIn B.vertices (G.left e) + countIn B.vertices (G.right e) + countIn B.boundaryEdges e := by
    by_cases h : e ∈ B.boundaryEdges
    · have cross := B.crossing e h
      by_cases hl : G.left e ∈ B.vertices <;> by_cases hr : G.right e ∈ B.vertices <;>
        simp [Blossom.coeff,countIn,h,hl,hr] at cross ⊢
    · by_cases hl : G.left e ∈ B.vertices <;> by_cases hr : G.right e ∈ B.vertices <;>
        simp [Blossom.coeff,countIn,h,hl,hr]
  have hits (e : E) : ∑ i ∈ B.vertices, degreeAt G i e =
      countIn B.vertices (G.left e) + countIn B.vertices (G.right e) := by
    simp [degreeAt,countIn,sum_add_distrib]
  have row : ∑ e ∈ X, (countIn B.vertices (G.left e) + countIn B.vertices (G.right e)) =
      ∑ i ∈ B.vertices, b i := by
    simp only [← hits]; rw [sum_comm]; exact sum_congr rfl (fun i _ => feas i)
  have tot := sum_le_sum (s := X) (fun e _ => point e)
  rw [← mul_sum, sum_add_distrib, row] at tot
  have cap := counting B.boundaryEdges X
  unfold Blossom.limit
  omega

omit [Fintype E] [DecidableEq E] in
private theorem vertex_charges (G : Ends V E) (b : V → Nat) (X : Finset E)
    (feas : Feasible G b X) (p : V → ℚ) :
    ∑ e ∈ X, (p (G.left e) + p (G.right e)) = ∑ i, p i*(b i : ℚ) := by
  have each (e : E) : ∑ i, p i * (degreeAt G i e : ℚ) = p (G.left e) + p (G.right e) := by
    simp [degreeAt,Nat.cast_ite,mul_add,mul_ite,sum_add_distrib]
  simp only [← each]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, ← Nat.cast_sum, feas]

/-- Every feasible binary selection is bounded by the dual objective. Vertex
prices are unrestricted. Upper-capacity and blossom prices are nonnegative. -/
theorem upper_bound {C : Type*} [Fintype C] (G : Ends V E) (b : V → Nat)
    (w : E → ℚ) (p : V → ℚ) (cap : E → ℚ) (B : C → Blossom G) (z : C → ℚ)
    (cap_nn : ∀ e, 0 ≤ cap e) (z_nn : ∀ c, 0 ≤ z c)
    (dual : ∀ e, w e ≤ (p (G.left e) + p (G.right e)) + cap e + ∑ c, z c*((B c).coeff e : ℚ))
    (X : Finset E) (feas : Feasible G b X) :
    ∑ e ∈ X, w e ≤ (∑ i, p i*(b i : ℚ)) + (∑ e, cap e) + ∑ c, z c*((B c).limit b : ℚ) := by
  have cap_bound : ∑ e ∈ X, cap e ≤ ∑ e, cap e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun e _ _ => cap_nn e)
  have cut_bound : (∑ e ∈ X, ∑ c, z c * ((B c).coeff e : ℚ)) ≤ ∑ c, z c*((B c).limit b : ℚ) := by
    rw [sum_comm]
    apply sum_le_sum
    intro c _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (z_nn c)
    exact_mod_cast blossom_bound G b X feas (B c)
  have h := sum_le_sum (s := X) (fun e _ => dual e)
  simp only [sum_add_distrib] at h
  have vs := vertex_charges G b X feas p
  rw [sum_add_distrib] at vs
  linarith

/-- An accepted tight witness is optimal among all feasible selections. -/
theorem certified_maximum {C : Type*} [Fintype C] (G : Ends V E) (b : V → Nat)
    (w : E → ℚ) (p : V → ℚ) (cap : E → ℚ) (B : C → Blossom G) (z : C → ℚ)
    (cap_nn : ∀ e, 0 ≤ cap e) (z_nn : ∀ c, 0 ≤ z c)
    (dual : ∀ e, w e ≤ (p (G.left e)+p (G.right e)) + cap e + ∑ c, z c*((B c).coeff e : ℚ))
    (chosen : Finset E) (valid : Feasible G b chosen)
    (tight : (∑ i, p i*(b i : ℚ)) + (∑ e, cap e) + ∑ c, z c*((B c).limit b : ℚ) ≤ ∑ e ∈ chosen, w e) :
    Feasible G b chosen ∧ ∀ X, Feasible G b X → ∑ e ∈ X, w e ≤ ∑ e ∈ chosen, w e :=
  ⟨valid, fun X hx => (upper_bound G b w p cap B z cap_nn z_nn dual X hx).trans tight⟩

end OrdinaryDual
#print axioms OrdinaryDual.blossom_bound
#print axioms OrdinaryDual.upper_bound
#print axioms OrdinaryDual.certified_maximum
