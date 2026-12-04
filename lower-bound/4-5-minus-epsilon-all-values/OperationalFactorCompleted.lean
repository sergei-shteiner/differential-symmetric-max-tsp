import OperationalTwoCompletion
import OperationalTwoSize
import OperationalMatchingFromMatrix

/-! From the signed binary matrix to the production factor edge list for
both supported requests (a matching or a two-factor). All submachines have
specified transitions. A common polynomial bounds time on every fitting
matrix, including sizes below the threshold of the production caller. -/
namespace OperationalFactorCompleted
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix Fits)
open OrdinaryColors (Edge)
open OrdinaryFallbackLocal (radius)
open OrdinaryFactorLocalComplexity (solve_spec wrap)
open OrdinaryFactorLocalInput (alphabet alphabet_spec)
open OrdinaryFactorEdgeListBits (edgeListBits)
open OperationalFactorFromMatrix (selected)
open private twoList from OrdinaryLargeFactorWork
open private total_weight wrap_spec from OrdinaryFactorLocalComplexity

inductive State (n : Nat) (m : Matrix) where
  | matching (s : OperationalMatchingFromMatrix.State n)
  | selecting (s : OperationalFactorFromMatrix.State n 2)
  | finishing (s : OperationalTwoCompletion.State n m)
  | done (es : List Edge)

def initial (n k : Nat) (m : Matrix) : State n m := match k with
  | 1 => .matching (OperationalMatchingFromMatrix.initial n)
  | _ => .selecting (OperationalFactorFromMatrix.initial n 2)

def step {n : Nat} (m : Matrix) : State n m → State n m
  | .matching (.done es) => .done es
  | .matching s => .matching (OperationalMatchingFromMatrix.step m s)
  | .selecting (.done y) => .finishing (OperationalTwoCompletion.start m y.1)
  | .selecting s => .selecting (OperationalFactorFromMatrix.step radius m s)
  | .finishing (.result es) => .done es
  | .finishing s => .finishing (OperationalTwoCompletion.step n m s)
  | .done es => .done es

def finishBudget (n B : Nat) := (n+OperationalTwoRows.factor+10)*(OperationalTwoSize.tariff n B+5*n^2+3)+
  2*OrdinaryFactorEdgeListBits.budget n+6

def budget (n B : Nat) := OperationalFactorFromMatrix.budget n radius B+OperationalMatchingCompletion.budget n+finishBudget n B+4

private theorem selection_valid (n q : Nat) (m : Matrix) :
    let y := selected n q 2 m
    y.1.Nodup ∧ OrdinaryFactorLocalSearch.Partial 2 y.1.toFinset := by
  let ts := (OrdinaryRoundedTableWork.prepare n (OrdinaryMatchingRounding.precision n) m).1
  let w := fun e => (OrdinaryRoundedTableWork.getUnary ts e).1
  have h := (solve_spec q 2 w _ (total_weight w)).1
  exact ⟨h.1,h.2.1⟩

private theorem matrix_value (n : Nat) (m : Matrix) : (OrdinaryLargeFactorWork.factor n 2 m).1 =
    (edgeListBits (twoList m (selected n radius 2 m).1).1).1 := rfl

private theorem two_stages {n B : Nat} (m : Matrix) (fit : Fits m n B) (y : OrdinaryFactorLocalSolver.State n)
    (ok : y.1.Nodup ∧ OrdinaryFactorLocalSearch.Partial 2 y.1.toFinset) (cost : Nat)
    (trace : Within (OperationalFactorFromMatrix.step radius m) (OperationalFactorFromMatrix.initial n 2) (.done y) cost) :
    Within (step m) (initial n 2 m) (.done (edgeListBits (twoList m y.1).1).1) (cost+finishBudget n B+2) := by
  obtain ⟨nd,cap⟩ := OperationalTwoSize.bounded_output m fit y.1 ok.1 ok.2
  have out := (OrdinaryFactorEdgeListBits.edge_list (twoList m y.1).1 nd).2
  have t := Within.lift (outer:=step m) State.selecting (by
    intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) trace
  have u := Within.lift (outer:=step m) State.finishing (by
    intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalTwoCompletion.stages m y.1)
  have z := ((t.seq (Within.single _)).seq u).seq (Within.single _)
  apply z.mono
  rw [wrap_spec]
  have len := Nat.mul_le_mul_left 5 (alphabet_spec n).2.2.1
  have room : (twoList m y.1).2+(5*(alphabet n).1.length+1)+2≤OperationalTwoSize.tariff n B+5*n^2+3 := by omega
  have stage := Nat.mul_le_mul_left (n+OperationalTwoRows.factor+10) room
  have last := Nat.mul_le_mul_left 2 out
  dsimp only [finishBudget]; omega

private theorem one_stages {n : Nat} (m : Matrix) (es : List Edge) (cost : Nat)
    (trace : Within (OperationalMatchingFromMatrix.step m) (OperationalMatchingFromMatrix.initial n) (.done es) cost) :
    Within (step m) (initial n 1 m) (.done es) (cost+1) := by
  have t := Within.lift (outer:=step m) State.matching (by
    intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) trace
  exact t.seq (Within.single _)

theorem from_matrix (n k B : Nat) (hk : k=1 ∨ k=2) (m : Matrix) (fit : Fits m n B) :
    Within (step m) (initial n k m) (.done (OrdinaryLargeFactorWork.factor n k m).1) (budget n B) := by
  rcases hk with rfl|rfl
  · apply (one_stages m _ _ (OperationalMatchingFromMatrix.from_matrix n B m fit)).mono
    unfold budget; omega
  · rw [matrix_value]
    apply (two_stages m fit _ (selection_valid n radius m) _ (OperationalFactorFromMatrix.from_matrix n radius 2 B m fit)).mono
    unfold budget; omega

open Differential751Polynomial in
theorem bounded : Bounded budget := by
  have source : Bounded (fun n B => OperationalFactorFromMatrix.budget n radius B) :=
    OperationalFactorFromMatrix.bounded
  have rows : Bounded (fun n B => finishBudget n B) := by
    apply add (add (multiply _ (add (add OperationalTwoSize.polynomial _) (constant 3))) (multiply (constant 2) OrdinaryLargeFactorPolynomial.edge_list)) (constant 6)
    · exact add (add firstVar (constant OperationalTwoRows.factor)) (constant 10)
    · exact multiply (constant 5) (power 2 firstVar)
  exact add (add (add source OperationalMatchingCompletion.bounded) rows) (constant 4)

theorem polynomial : ∃ A d : Nat, ∀ n k B (m : Matrix), (k=1 ∨ k=2) → Fits m n B →
    Within (step m) (initial n k m) (.done (OrdinaryLargeFactorWork.factor n k m).1) (A*(n+B+1)^d) := by
  obtain ⟨A,d,b⟩ := bounded
  exact ⟨A,d,fun n k B m hk fit => (from_matrix n k B hk m fit).mono (b n B)⟩
end OperationalFactorCompleted
#print axioms OperationalFactorCompleted.from_matrix
#print axioms OperationalFactorCompleted.polynomial
