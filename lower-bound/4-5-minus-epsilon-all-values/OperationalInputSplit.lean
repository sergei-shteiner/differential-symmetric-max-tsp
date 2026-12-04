import OrdinaryRationalExactWork
import OperationalTrace

/-! Small-step implementation of the key/fraction split used by
`OrdinaryRationalExactWork.prepare`. The input is already a linked list of
serialized entries. Keys and fraction payloads are shared by reference.
One transition inspects a bounded number of outer constructors and creates
at most one list cell. Output in an accepting state is available directly.
Only the proof uses list reversal or mapping. -/
namespace OperationalInputSplit

open OrdinaryRationalExactWork (Input Key)
open RationalBitPreparation (Fraction)
open private splitInput split_spec from OrdinaryRationalExactWork

inductive State (n : Nat) where
  | read (rest stack : Input n)
  | push (entry : Key n × Fraction) (rest stack : Input n)
  | emit (stack : Input n) (keys : List (Key n)) (values : List Fraction)
  | key (entry : Key n × Fraction) (stack : Input n)
      (keys : List (Key n)) (values : List Fraction)
  | value (entryValue : Fraction) (stack : Input n)
      (keys : List (Key n)) (values : List Fraction)

/-- The five control labels have no user-supplied instructions or callbacks. -/
def step {n : Nat} : State n → Option (State n)
  | .read [] stack => some (.emit stack [] [])
  | .read (x :: xs) stack => some (.push x xs stack)
  | .push x xs stack => some (.read xs (x :: stack))
  | .emit [] _ _ => none
  | .emit (x :: xs) ks vs => some (.key x xs ks vs)
  | .key (k,v) xs ks vs => some (.value v xs (k :: ks) vs)
  | .value v xs ks vs => some (.emit xs ks (v :: vs))

/-- A trace counts only genuine transitions and cannot step past an accepting state. -/
inductive Steps {n : Nat} : State n → Nat → State n → Prop where
  | zero (s) : Steps s 0 s
  | next {s m t k} : step s = some m → Steps m k t → Steps s (k+1) t

private theorem chain {n : Nat} {s m t : State n} {a b : Nat}
    (first : Steps s a m) (last : Steps m b t) : Steps s (a+b) t := by
  induction first with
  | zero => simpa using last
  | next h _ ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.next h (ih last)

private theorem scan {n : Nat} (xs stack : Input n) :
    Steps (.read xs stack) (2*xs.length+1) (.emit (xs.reverse ++ stack) [] []) := by
  induction xs generalizing stack with
  | nil => exact Steps.next rfl (Steps.zero _)
  | cons x xs ih =>
    have t := Steps.next (s := State.read (x::xs) stack) rfl
      (Steps.next rfl (ih (x::stack)))
    simpa [List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc] using t

private theorem emit {n : Nat} (xs : Input n) (ks : List (Key n)) (vs : List Fraction) :
    Steps (.emit xs ks vs) (3*xs.length)
      (.emit [] ((xs.map Prod.fst).reverse ++ ks) ((xs.map Prod.snd).reverse ++ vs)) := by
  induction xs generalizing ks vs with
  | nil => exact Steps.zero _
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    have t := Steps.next (s := State.emit ((k,v)::xs) ks vs) rfl
      (Steps.next rfl (Steps.next rfl (ih (k::ks) (v::vs))))
    simpa [List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc] using t

/-- For every input, including empty, repeated and unsorted keys, the split
halts with the production outputs after exactly the production counter's
number of transitions. The production charge is used only in the statement. -/
theorem exact_steps {n : Nat} (data : Input n) :
    Steps (.read data []) (splitInput data).2
      (.emit [] (splitInput data).1.1 (splitInput data).1.2) ∧
    step (.emit [] (splitInput data).1.1 (splitInput data).1.2) = none := by
  rw [split_spec]
  refine ⟨?_,rfl⟩
  have t := chain (by simpa using scan data ([] : Input n)) (emit data.reverse [] [])
  simpa [List.map_reverse,show 2*data.length+1+3*data.length=5*data.length+1 by omega] using t

/-- Total transition for callers using the shared bounded-trace interface.
The only stationary case is the accepting control state. -/
def tick {n : Nat} (s : State n) : State n := (step s).getD s

private theorem bounded {n : Nat} {s t : State n} {k : Nat} (run : Steps s k t) :
    OperationalTrace.Within tick s t k := by
  induction run with
  | zero s => exact OperationalTrace.Within.refl s
  | next h _ ih => exact OperationalTrace.Within.enter (by simpa [tick,h] using ih)

theorem within_production {n : Nat} (data : Input n) :
    OperationalTrace.Within tick (.read data [])
      (.emit [] (splitInput data).1.1 (splitInput data).1.2) (splitInput data).2 :=
  bounded (exact_steps data).1

end OperationalInputSplit

#print axioms OperationalInputSplit.exact_steps
#print axioms OperationalInputSplit.within_production
