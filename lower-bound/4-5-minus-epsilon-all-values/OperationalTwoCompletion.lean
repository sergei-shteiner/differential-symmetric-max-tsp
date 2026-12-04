import OperationalTwoDecode
import OperationalTwoCollect
import OperationalTwoRows
import OperationalMatchingEdgeOrder
import OperationalFactorAlphabet
import OrdinaryLargeFactorPolynomial

/-! Full completion for a partial degree-two factor. Decode its sorted edges,
complete the rows, recover the edge identifiers, and sort their endpoints.
Every phase is a concrete machine and produces the input to the next phase. -/
namespace OperationalTwoCompletion
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId edgeList)
open OrdinaryColors (Edge)
open OrdinaryTourBitWork (Matrix Fits weights)
open OrdinaryFactorCompletion (completeTwo)
open OrdinaryFactorLocalSearch (Partial)
open OrdinaryFactorEdgeListBits (edgeListBits)
open OrdinaryFactorLocalInput (alphabet alphabet_spec)
open OrdinaryFactorLocalComplexity (wrap)
open private wrap_spec from OrdinaryFactorLocalComplexity
open private reconstruct from OrdinaryFactorCompletionFull
open private twoList two_list from OrdinaryLargeFactorWork
abbrev Edges (n : Nat) := List (EdgeId n)
inductive State (n : Nat) (m : Matrix) where
  | order (s : OperationalMatchingEdgeOrder.State n)
  | decode (s : OperationalTwoDecode.State)
  | rows (s : OperationalTwoRows.State m)
  | alphabet (rs : List (List Nat)) (s : OperationalFactorAlphabet.State n)
  | collect (s : OperationalTwoCollect.State n)
  | sort (s : OperationalMatchingEdgeOrder.State n)
  | result (es : List Edge)

def start {n : Nat} (m : Matrix) (old : Edges n) : State n m := .order (.start old,[])
def step (n : Nat) (m : Matrix) : State n m → State n m
  | .order (.result es,[]) => .decode (OperationalTwoDecode.start n es)
  | .order s => .order (OperationalMatchingEdgeOrder.step s)
  | .decode (.result c,[]) => .rows (OperationalTwoRows.start m c)
  | .decode s => .decode (OperationalTwoDecode.step s)
  | .rows (.result rs) => .alphabet rs (.start,[])
  | .rows s => .rows (OperationalTwoRows.step m s)
  | .alphabet rs (.done ids _,[]) => .collect (OperationalTwoCollect.start rs ids)
  | .alphabet rs s => .alphabet rs (OperationalFactorAlphabet.step s)
  | .collect (.result ids,[]) => .sort (.start ids,[])
  | .collect s => .collect (OperationalTwoCollect.step s)
  | .sort (.result es,[]) => .result es
  | .sort s => .sort (OperationalMatchingEdgeOrder.step s)
  | .result es => .result es

private theorem combine (n es c rs ids opts reco out : Nat) :
    2*es+1+4*c+1+OperationalTwoRows.factor*rs+1+(n+3)*(ids+opts+2)+1+2*reco+1+2*out+1 ≤
      (n+OperationalTwoRows.factor+10)*(es+c+rs+(ids*(2*n+2)+reco+3)+5+opts+2)+2*out+6 := by
  let F := n+OperationalTwoRows.factor+10
  have a := Nat.mul_le_mul_right es (by dsimp [F]; omega : 2≤F)
  have b := Nat.mul_le_mul_right c (by dsimp [F]; omega : 4≤F)
  have d := Nat.mul_le_mul_right rs (by dsimp [F]; omega : OperationalTwoRows.factor≤F)
  have e := Nat.mul_le_mul_right (ids+opts+2) (by dsimp [F]; omega : n+3≤F)
  have f := Nat.mul_le_mul_right reco (by dsimp [F]; omega : 2≤F)
  have room := Nat.mul_le_mul_left F (show ids ≤ ids*(2*n+2) by exact Nat.le_mul_of_pos_right _ (by omega))
  change _ ≤ F*(es+c+rs+(ids*(2*n+2)+reco+3)+5+opts+2)+2*out+6
  simp only [Nat.mul_add] at e room ⊢
  omega

theorem stages {n : Nat} (m : Matrix) (old : Edges n) : Within (step n m) (start m old)
    (.result (edgeListBits (twoList m old).1).1)
    ((n+OperationalTwoRows.factor+10)*((twoList m old).2+(wrap (alphabet n).1).2+2)+
      2*(edgeListBits (twoList m old).1).2+6) := by
  let es := edgeListBits old
  let c := OrdinaryFactorDecodeBits.decodeBits n es.1
  let rs := OrdinaryFactorCompletionBits.rows m c.1
  let ids := alphabet n
  let found := reconstruct rs.1 ids.1
  have a := Within.lift (outer:=step n m) State.order (by
    rintro ⟨x,l⟩; cases x <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingEdgeOrder.run old)
  have b := Within.lift (outer:=step n m) State.decode (by
    rintro ⟨x,l⟩; cases x <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTwoDecode.run n es.1)
  have d := Within.lift (outer:=step n m) State.rows (by
    intro x; cases x <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalTwoRows.run m c.1)
  have e := Within.lift (outer:=step n m) (State.alphabet rs.1) (by
    rintro ⟨x,l⟩; cases x <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorAlphabet.setup n)
  have f := Within.lift (outer:=step n m) State.collect (by
    rintro ⟨x,l⟩; cases x <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTwoCollect.run rs.1 ids.1)
  have g := Within.lift (outer:=step n m) State.sort (by
    rintro ⟨x,l⟩; cases x <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingEdgeOrder.run found.1)
  have ab := (a.seq (Within.single _)).seq b
  have de := ((ab.seq (Within.single _)).seq d).seq (Within.single _)
  have ef := ((de.seq e).seq (Within.single _)).seq f
  have fg := ((ef.seq (Within.single _)).seq g).seq (Within.single _)
  apply fg.mono
  exact combine n es.2 c.2 rs.2 ids.2 (wrap ids.1).2 found.2 (edgeListBits found.1).2

def budget (n B : Nat) := (n+OperationalTwoRows.factor+10)*(OrdinaryFactorCompletionFull.twoBudget n B+5*n^2+3)+
  2*OrdinaryFactorEdgeListBits.budget n+6

theorem complete {n B : Nat} (large : 4≤n) (m : Matrix) (fit : Fits m n B) (old : Edges n)
    (distinct : old.Nodup) (degree : Partial 2 old.toFinset) :
    Within (step n m) (start m old) (.result (edgeList (completeTwo (weights m) old.toFinset))) (budget n B) := by
  obtain ⟨nd,eq,cap⟩ := two_list large m fit old distinct degree
  obtain ⟨lab,cost⟩ := OrdinaryFactorEdgeListBits.edge_list (twoList m old).1 nd
  have tr := stages m old
  rw [lab,eq] at tr
  apply tr.mono
  rw [wrap_spec]
  have w := Nat.mul_le_mul_left 5 (alphabet_spec n).2.2.1
  have sum : (twoList m old).2+(5*(alphabet n).1.length+1)+2 ≤ OrdinaryFactorCompletionFull.twoBudget n B+5*n^2+3 := by omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left (n+OperationalTwoRows.factor+10) sum)
    (Nat.mul_le_mul_left 2 cost)) _

set_option maxHeartbeats 1500000 in
theorem bounded : Differential751Polynomial.Bounded budget := by
  change Differential751Polynomial.Bounded (fun n B => budget n B)
  dsimp only [budget,OrdinaryFactorCompletionFull.twoBudget,OrdinaryFactorEdgeListBits.budget,
    OrdinaryFactorDecodeBits.insertBudget,OrdinaryFactorCompletionBits.rowsBudget,
    OrdinaryFactorCompletionBits.choiceBudget,OrdinaryFactorCompletionBits.rimBudget,
    OrdinaryCycleCutBitWork.cutBound,OrdinaryFactorCompletionFull.collectBudget]
  checked_poly
end OperationalTwoCompletion
#print axioms OperationalTwoCompletion.stages
#print axioms OperationalTwoCompletion.complete
#print axioms OperationalTwoCompletion.bounded
