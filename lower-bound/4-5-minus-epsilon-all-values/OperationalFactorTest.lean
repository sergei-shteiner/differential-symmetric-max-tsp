import OperationalFactorScoring
import OperationalFactorDegrees
import Operational751Dispatch

/-! Concrete candidate evaluator for a factor search on a rounded edge
table. Exchange construction, incidence counts, all price reads, unary
addition and the strict improvement test execute through small steps. -/
namespace OperationalFactorTest
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId)
open OrdinaryRoundedTableWork (Table getUnary)
open OrdinaryFactorLocalWork (applyMove vertices tally checkDegrees)
open OrdinaryFactorLocalSolver (test)
open Operational751Dispatch (Leaf Port)
abbrev Edges (n : Nat) := List (EdgeId n)
abbrev Factor (n : Nat) := OrdinaryFactorLocalSolver.State n
private abbrev weights {n : Nat} (ts : Table n) := fun e => (getUnary ts e).1

inductive State (n : Nat) where
  | move (old : Nat) (sub : OperationalFactorMoves.State n)
  | degrees (old : Nat) (out : Edges n) (sub : OperationalFactorDegrees.State n)
  | score (old : Nat) (out : Edges n) (sub : OperationalFactorScoring.State n)
  | compare (out : Edges n) (v : Nat) (sub : OperationalFactorScoring.State n)
  | done (result : Option (Factor n))

def start {n} (s : Factor n) (a d ids : Edges n) : State n := .move s.2 (.move s.1 a d ids,[])
def step {n : Nat} (cap : Nat) (ts : Table n) : State n → State n
  | .move old (.edges out,[]) => .degrees old out (.vertices cap out n,[])
  | .move old sub => .move old (OperationalFactorMoves.step sub)
  | .degrees old out (.flag ok,[]) =>
    if ok then .score old out (OperationalFactorScoring.start ts out) else .done none
  | .degrees old out sub => .degrees old out (OperationalFactorDegrees.step sub)
  | .score old out (.number z) => .compare out z (.lt old z)
  | .score old out sub => .score old out (OperationalFactorScoring.step sub)
  | .compare out z (.flag b) => .done (if b then some (out,z) else none)
  | .compare out z sub => .compare out z (OperationalFactorScoring.step sub)
  | .done z => .done z

/-- A polynomial in dimension, table length, alphabet length and the largest
rounded edge weight. These quantities have uniform polynomial bounds in the
production factor search. -/
def rate (n t m W : Nat) :=
  n+16+n*OperationalFactorDegrees.perVertex n m + m*(t*(8*n+11)+W+12) + m*W+16

private theorem score_bound {n : Nat} (ts : Table n) (W : Nat) (bound : ∀ e, weights ts e ≤ W)
    (out : Edges n) : (out.map (weights ts)).sum ≤ out.length*W := by
  induction out with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := bound e
    omega

theorem test_steps {n : Nat} (cap : Nat) (ts : Table n) (ids : Edges n)
    (W : Nat) (bound : ∀ e, (getUnary ts e).1 ≤ W) (s : Factor n) (a d : Edges n) :
    let z := test cap (weights ts) ids s a d
    Within (step cap ts) (start s a d ids) (.done z.1) (rate n ts.length ids.length W * z.2) := by
  let y := applyMove s.1 a d ids
  let out := y.1
  let cities := (vertices n n le_rfl).1
  let ok := (checkDegrees cap out cities).1
  let score := (out.map (weights ts)).sum
  let u := test cap (weights ts) ids s a d
  let R := rate n ts.length ids.length W
  let G := n*OperationalFactorDegrees.perVertex n ids.length
  let S := ids.length*(ts.length*(8*n+11)+W+12)
  let F := G+S+ids.length*W+16
  have move := Within.lift (outer:=step cap ts) (State.move s.2)
    (fun ⟨c,l⟩ => by
      cases c <;> try exact Or.inl rfl
      cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorMoves.move_steps s.1 a d ids [])
  have degrees := Within.lift (outer:=step cap ts) (State.degrees s.2 out)
    (fun ⟨c,l⟩ => by
      cases c <;> try exact Or.inl rfl
      cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorDegrees.vertices_steps cap out n le_rfl [])
  have scoreRun := Within.lift (outer:=step cap ts) (State.score s.2 out)
    (fun c => by cases c <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorScoring.score_steps ts out W bound)
  have compare := Within.lift (outer:=step cap ts) (State.compare out score)
    (fun c => by cases c <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorScoring.lt_steps (n:=n) s.2 score)
  have assembled := (move.seq (Within.single (step:=step cap ts) (.move s.2 (.edges out,[])))).seq degrees
  change Within _ (start s a d ids) (.degrees s.2 out (.flag ok,[])) _ at assembled
  have len : out.length ≤ ids.length := by
    change (applyMove s.1 a d ids).1.length ≤ ids.length
    rw [OrdinaryFactorLocalWork.move_value]; apply List.length_filter_le
  have degBound : n*OperationalFactorDegrees.perVertex n out.length ≤ G := by
    unfold G OperationalFactorDegrees.perVertex; gcongr
  have scBound : out.length*(ts.length*(8*n+11)+W+12) ≤ S := Nat.mul_le_mul_right _ len
  have valBound : score ≤ ids.length*W := (score_bound ts W bound out).trans (Nat.mul_le_mul_right _ len)
  have covered : y.2+1 ≤ u.2 := by
    dsimp only [u,y,test,OrdinaryFactorLocalWork.candidate]
    omega
  have total : (n+3)*y.2 + F ≤ R*u.2 := by
    have mul := Nat.mul_le_mul_right y.2 (show n+3 ≤ R by dsimp only [R,rate]; omega)
    have f : F ≤ R := by dsimp only [F,G,S,R,rate]; omega
    calc
      _ ≤ R*y.2+R := Nat.add_le_add mul f
      _ = R*(y.2+1) := by rw [Nat.mul_succ]
      _ ≤ _ := Nat.mul_le_mul_left _ covered
  have outEq : u.1 = (if ok && decide (s.2<score) then some (out,score) else none) := by
    simp only [u,test,OrdinaryFactorLocalWork.candidate,OrdinaryFactorLocalWork.tally_spec]
  change Within (step cap ts) (start s a d ids) (.done u.1) (R*u.2)
  rw [outEq]
  cases h : ok with
  | false =>
    rw [h] at assembled
    simp only [Bool.false_and,Bool.false_eq_true,if_false]
    apply (assembled.seq (Within.single (step:=step cap ts) (.degrees s.2 out (.flag false,[])))).mono
    apply Nat.le_trans _ total
    dsimp only [F,y] at *; omega
  | true =>
    rw [h] at assembled
    have v := (assembled.seq (Within.single (step:=step cap ts) (.degrees s.2 out (.flag true,[])))).seq scoreRun
    have b := (v.seq (Within.single (step:=step cap ts) (.score s.2 out (.number score)))).seq compare
    simp only [Bool.true_and]
    apply (b.seq (Within.single (step:=step cap ts) (.compare out score (.flag (decide (s.2<score)))))).mono
    apply Nat.le_trans _ total
    dsimp only [F,y] at *; omega

def leaf (n cap : Nat) (ts : Table n) (ids : Edges n) : Leaf (Factor n × Edges n × Edges n) (Option (Factor n)) where
  Memory := State n
  instruction
    | .inl (s,a,d) => .inl (start s a d ids)
    | .inr (.done result) => .inr result
    | .inr state => .inl (step cap ts state)

theorem call {n : Nat} (cap : Nat) (ts : Table n) (ids : Edges n) (W : Nat)
    (bound : ∀ e, (getUnary ts e).1 ≤ W) (s : Factor n) (a d : Edges n) :
    let z := test cap (weights ts) ids s a d
    (leaf n cap ts ids).Call (s,a,d) z.1 ((rate n ts.length ids.length W+2)*z.2) := by
  let t := test cap (weights ts) ids s a d
  let dev := leaf n cap ts ids
  have tr := Within.lift (outer:=dev.step) Port.work
    (fun c => by cases c <;> first | exact Or.inl rfl | exact Or.inr rfl) (test_steps cap ts ids W bound s a d)
  have h := ((Within.single (step:=dev.step) (.start (s,a,d))).seq tr).seq
    (Within.single (step:=dev.step) (.work (.done t.1)))
  apply h.mono
  have pos : 0 < t.2 := by dsimp only [t,test]; omega
  change 1 + rate n ts.length ids.length W * t.2 + 1 ≤ (rate n ts.length ids.length W+2)*t.2
  rw [Nat.add_mul]; omega
end OperationalFactorTest
#print axioms OperationalFactorTest.test_steps
#print axioms OperationalFactorTest.call
