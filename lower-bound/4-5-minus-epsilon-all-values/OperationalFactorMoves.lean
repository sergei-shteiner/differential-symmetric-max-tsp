import OperationalTrace
import OrdinaryLargeFactorWork

/-! The selected-edge exchange and rounded-table lookup used on each
candidate of a factor search. Edge equality compares both unary endpoints. -/
namespace OperationalFactorMoves
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId complete)
open OrdinaryFactorLocalWork (member applyMove)
open OrdinaryRoundedTableWork (unaryEq getUnary Table)
open private unaryKey unaryKey_spec from OrdinaryRoundedTableWork

abbrev Edges (n : Nat) := List (EdgeId n)

inductive Frame (n : Nat) where
  | second (a b : Nat)
  | both (first : Bool)
  | memberTail (e : EdgeId n) (tail : Edges n)
  | tableTail (e : EdgeId n) (v : Nat) (tail : Table n)
  | added (x a d : Edges n) (e : EdgeId n) (tail : Edges n)
  | removed (x a d : Edges n) (e : EdgeId n) (tail : Edges n) (add : Bool)
  | old (x a d : Edges n) (e : EdgeId n) (tail : Edges n) (add drop : Bool)
  | emit (e : EdgeId n) (keep : Bool)

inductive Control (n : Nat) where
  | unary (a b : Nat)
  | key (a b : EdgeId n)
  | member (e : EdgeId n) (bag : Edges n)
  | lookup (ts : Table n) (e : EdgeId n)
  | move (x a d ids : Edges n)
  | flag (b : Bool)
  | value (v : Nat)
  | edges (es : Edges n)
  | invalid

abbrev State (n : Nat) := Control n × List (Frame n)

def step {n : Nat} : State n → State n
  | (.unary 0 0,k) => (.flag true,k)
  | (.unary 0 (_+1),k) | (.unary (_+1) 0,k) => (.flag false,k)
  | (.unary (a+1) (b+1),k) => (.unary a b,k)
  | (.key e f,k) => (.unary ((complete n).left e).val ((complete n).left f).val,
      .second ((complete n).right e).val ((complete n).right f).val :: k)
  | (.flag a,.second x y :: k) => (.unary x y,.both a :: k)
  | (.flag b,.both a :: k) => (.flag (a && b),k)
  | (.member _ [],k) => (.flag false,k)
  | (.member e (f::fs),k) => (.key e f,.memberTail e fs :: k)
  | (.flag b,.memberTail e fs :: k) => if b then (.flag true,k) else (.member e fs,k)
  | (.lookup [] _,k) => (.value 0,k)
  | (.lookup ((f,v)::fs) e,k) => (.key f e,.tableTail e v fs :: k)
  | (.flag b,.tableTail e v fs :: k) => if b then (.value v,k) else (.lookup fs e,k)
  | (.move _ _ _ [],k) => (.edges [],k)
  | (.move x a d (e::es),k) => (.member e a,.added x a d e es :: k)
  | (.flag add,.added x a d e es :: k) => (.member e d,.removed x a d e es add :: k)
  | (.flag drop,.removed x a d e es add :: k) => (.member e x,.old x a d e es add drop :: k)
  | (.flag prev,.old x a d e es add drop :: k) => (.move x a d es,.emit e (add || (prev && !drop)) :: k)
  | (.edges out,.emit e keep :: k) => (.edges (if keep then e::out else out),k)
  | (.edges es,[]) => (.edges es,[])
  | (.value v,[]) => (.value v,[])
  | (.flag b,[]) => (.flag b,[])
  | _ => (.invalid,[])

private abbrev Run {n : Nat} (a b : Control n) (k : List (Frame n)) (u : Nat) :=
  Within step (a,k) (b,k) u
private abbrev next {n : Nat} (s : State n) := Within.single (step:=step) s
private theorem push {n : Nat} (s : State n) {b : State n} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

theorem unary_steps {n : Nat} (a b : Nat) (k : List (Frame n)) :
    Run (.unary a b) (.flag (unaryEq a b).1) k (unaryEq a b).2 := by
  induction a generalizing b with
  | zero => cases b <;> exact (next _).mono (by change 1≤2; decide)
  | succ a ih =>
    cases b with
    | zero => exact (next _).mono (by change 1≤2; decide)
    | succ b => exact (push (.unary (a+1) (b+1),k) (ih b)).mono (by simp only [unaryEq]; omega)

theorem key_steps {n : Nat} (e f : EdgeId n) (k : List (Frame n)) :
    Run (.key e f) (.flag (unaryKey e f).1) k (unaryKey e f).2 := by
  let a := unaryEq ((complete n).left e).val ((complete n).left f).val
  let b := unaryEq ((complete n).right e).val ((complete n).right f).val
  have x := push (.key e f,k) (unary_steps _ _
    (.second ((complete n).right e).val ((complete n).right f).val :: k))
  have y := push (.flag a.1,.second ((complete n).right e).val ((complete n).right f).val :: k)
    (unary_steps _ _ (.both a.1 :: k))
  apply ((x.seq y).seq (next (.flag b.1,.both a.1 :: k))).mono
  change (a.2+1)+(b.2+1)+1 ≤ a.2+b.2+3
  omega

theorem lookup_steps {n : Nat} (ts : Table n) (e : EdgeId n) (k : List (Frame n)) :
    Run (.lookup ts e) (.value (getUnary ts e).1) k (getUnary ts e).2 := by
  induction ts with
  | nil => exact next _
  | cons pair fs ih =>
    obtain ⟨f,v⟩ := pair
    have q := push (.lookup ((f,v)::fs) e,k) (key_steps f e (.tableTail e v fs :: k))
    cases h : (unaryKey f e).1 with
    | true =>
      rw [h] at q
      simp only [getUnary,h,if_true]
      exact (q.seq (next _)).mono (by omega)
    | false =>
      rw [h] at q
      simp only [getUnary,h,Bool.false_eq_true,if_false]
      exact (q.seq (push (.flag false,.tableTail e v fs :: k) ih)).mono (by omega)

theorem member_steps {n : Nat} (e : EdgeId n) (bag : Edges n) (k : List (Frame n)) :
    Run (.member e bag) (.flag (member e bag).1) k ((n+3)*(member e bag).2) := by
  induction bag with
  | nil => exact (next _).mono (by change 1 ≤ (n+3)*1; omega)
  | cons f fs ih =>
    have q := push (.member e (f::fs),k) (key_steps e f (.memberTail e fs :: k))
    have tar := (unaryKey_spec e f).2
    by_cases h : e=f
    · have eq := (unaryKey_spec e f).1.mpr h
      rw [eq] at q
      simp only [member,if_pos h]
      exact (q.seq (next _)).mono (by omega)
    · have eq := Bool.eq_false_iff.mpr (fun z => h ((unaryKey_spec e f).1.mp z))
      rw [eq] at q
      simp only [member,if_neg h,Nat.mul_add]
      exact (q.seq (push (.flag false,.memberTail e fs :: k) ih)).mono (by omega)

theorem move_steps {n : Nat} (x a d ids : Edges n) (k : List (Frame n)) :
    Run (.move x a d ids) (.edges (applyMove x a d ids).1) k ((n+3)*(applyMove x a d ids).2) := by
  induction ids generalizing k with
  | nil => exact (next _).mono (by change 1 ≤ (n+3)*1; omega)
  | cons e es ih =>
    let add := (member e a).1
    let drop := (member e d).1
    let old := (member e x).1
    let keep := add || (old && !drop)
    have h := push (.move x a d (e::es),k) (member_steps e a (.added x a d e es :: k))
    have j := h.seq (push (.flag add,.added x a d e es :: k) (member_steps e d (.removed x a d e es add :: k)))
    have l := j.seq (push (.flag drop,.removed x a d e es add :: k) (member_steps e x (.old x a d e es add drop :: k)))
    have z := l.seq (push (.flag old,.old x a d e es add drop :: k) (ih (.emit e keep :: k)))
    apply (z.seq (next (.edges (applyMove x a d es).1,.emit e keep :: k))).mono
    simp only [applyMove,Nat.mul_add]
    omega

end OperationalFactorMoves
#print axioms OperationalFactorMoves.move_steps
#print axioms OperationalFactorMoves.lookup_steps
