import OperationalFactorFromMatrix
import OperationalMatchingCompletion

/-! A deterministic transition from a stored binary matrix to the actual
sorted output of the degree-one factor query. The only input hypothesis
for the polynomial step bound is the finite matrix's size and word width. -/
namespace OperationalMatchingFromMatrix

open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix Fits)
open OrdinaryColors (Edge)
open OrdinaryInitialOptimization (edgeList)
open OrdinaryFactorCompletion (completeOne)
open OrdinaryFactorEdgeListBits (edgeListBits)
open OrdinaryFactorLocalComplexity (solve solve_spec)
open OrdinaryFallbackLocal (radius)
open OperationalFactorFromMatrix (selected)
open private total_weight from OrdinaryFactorLocalComplexity
open private oneList one_list from OrdinaryLargeFactorWork

inductive State (n : Nat) where
  | selecting (s : OperationalFactorFromMatrix.State n 1)
  | finishing (s : OperationalMatchingCompletion.State n)
  | done (es : List Edge)

def initial (n : Nat) : State n := .selecting (OperationalFactorFromMatrix.initial n 1)

def step {n : Nat} (m : Matrix) : State n → State n
  | .selecting (.done y) => .finishing (.start y.1,[])
  | .selecting s => .selecting (OperationalFactorFromMatrix.step radius m s)
  | .finishing (.result es,_) => .done es
  | .finishing s => .finishing (OperationalMatchingCompletion.step s)
  | .done es => .done es

private theorem selection_valid (n q : Nat) (m : Matrix) : (selected n q 1 m).1.Nodup := by
  let ts := (OrdinaryRoundedTableWork.prepare n (OrdinaryMatchingRounding.precision n) m).1
  let w := fun e => (OrdinaryRoundedTableWork.getUnary ts e).1
  exact (solve_spec q 1 w _ (total_weight w)).1.1

private theorem completion_value {n : Nat} (old : List (OrdinaryInitialOptimization.EdgeId n))
    (distinct : old.Nodup) :
    (edgeListBits (oneList old).1).1 = edgeList (completeOne old.toFinset) := by
  obtain ⟨un,eq,_⟩ := one_list old distinct
  rw [(OrdinaryFactorEdgeListBits.edge_list _ un).1,eq]

private theorem matrix_value (n : Nat) (m : Matrix) :
    (OrdinaryLargeFactorWork.factor n 1 m).1 =
      (edgeListBits (oneList (selected n radius 1 m).1).1).1 := rfl

private theorem combine (n : Nat) (m : Matrix) (cost : Nat)
    (y : OrdinaryFactorLocalSolver.State n) (distinct : y.1.Nodup)
    (trace : Within (OperationalFactorFromMatrix.step radius m) (OperationalFactorFromMatrix.initial n 1)
      (.done y) cost) :
    Within (step m) (initial n) (.done (edgeListBits (oneList y.1).1).1)
      (cost+OperationalMatchingCompletion.budget n+2) := by
  have left := Within.lift (outer:=step m) State.selecting
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) trace
  have right := Within.lift (outer:=step m) State.finishing
    (by intro ⟨c,k⟩; cases c <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingCompletion.complete y.1 distinct)
  have link := Within.single (step:=step m) (State.selecting (.done y))
  have out := Within.single (step:=step (n:=n) m) (State.finishing (.result (edgeList (completeOne y.1.toFinset)),[]))
  rw [completion_value y.1 distinct]
  exact (((left.seq link).seq right).seq out).mono (by omega)

theorem from_matrix (n B : Nat) (m : Matrix) (fit : Fits m n B) :
    Within (step m) (initial n) (.done (OrdinaryLargeFactorWork.factor n 1 m).1)
      (OperationalFactorFromMatrix.budget n radius B + OperationalMatchingCompletion.budget n+2) := by
  rw [matrix_value]
  exact combine n m _ _ (selection_valid n radius m) (OperationalFactorFromMatrix.from_matrix n radius 1 B m fit)

open Differential751Polynomial in
theorem polynomial : ∃ A k : Nat, ∀ n B (m : Matrix), Fits m n B →
    Within (step m) (initial n) (.done (OrdinaryLargeFactorWork.factor n 1 m).1) (A*(n+B+1)^k) := by
  obtain ⟨a,j,search⟩ := OperationalFactorFromMatrix.polynomial
  have first : Bounded (fun n B => a*(n+B+1)^j) := ⟨a,j,fun _ _ => le_rfl⟩
  obtain ⟨A,k,limit⟩ := add (add first OperationalMatchingCompletion.bounded) (constant 2)
  refine ⟨A,k,?_⟩
  intro n B m h
  rw [matrix_value]
  exact (combine n m _ _ (selection_valid n radius m) (search n 1 B m h)).mono (limit n B)

end OperationalMatchingFromMatrix

#print axioms OperationalMatchingFromMatrix.from_matrix
#print axioms OperationalMatchingFromMatrix.polynomial
