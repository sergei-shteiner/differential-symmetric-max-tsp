import RationalBitPreparation
import OperationalTrace

/-! A deterministic bit-list machine for addition. The scan consumes up
to one input cell per tape, applies a fixed full-adder circuit, and pushes
one bit. Output is reversed one cell per step. No transition traverses a
list or performs an operation on an unbounded integer. -/
namespace OperationalBitsAdd
open OperationalTrace (Within)
open RationalBitPreparation (Word add)
open private carry fullAdd from RationalBitPreparation

inductive State where
  | scan (xs ys : Word) (carry : Bool) (rev : Word)
  | emit (rev out : Word)
  | done (out : Word)

def start (xs ys : Word) (c : Bool) : State := .scan xs ys c []

private def push (x y c : Bool) (xs ys rev : Word) : State :=
  let d := xor x y
  .scan xs ys ((x && y) || (d && c)) (xor d c :: rev)

def step : State → State
  | .scan [] [] c rev => .emit rev (if c then [true] else [])
  | .scan (x::xs) [] c rev => push x false c xs [] rev
  | .scan [] (y::ys) c rev => push y false c [] ys rev
  | .scan (x::xs) (y::ys) c rev => push x y c xs ys rev
  | .emit (b::bs) out => .emit bs (b::out)
  | .emit [] out => .done out
  | .done out => .done out

/-- An enclosing program may dispatch immediately from a finished state.
Only transitions in the scan and emit phases need to agree. -/
structure Implements {σ : Type*} (next : σ → σ) (wrap : State → σ) : Prop where
  scan (xs ys : Word) (c : Bool) (rev : Word) :
    next (wrap (.scan xs ys c rev)) = wrap (step (.scan xs ys c rev))
  emit (rev out : Word) :
    next (wrap (.emit rev out)) = wrap (step (.emit rev out))

private theorem emitTrace {σ : Type*} {next : σ → σ} {wrap : State → σ}
    (h : Implements next wrap) (rev out : Word) :
    Within next (wrap (.emit rev out)) (wrap (.done (rev.reverse ++ out))) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.one (h.emit [] out)
  | cons b bs ih =>
    have t := (Within.one (h.emit (b::bs) out)).seq (ih (b::out))
    simpa [step,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem rightNil (xs : Word) (c : Bool) : add xs [] c = carry xs c := by
  cases xs <;> rfl

private theorem scanTrace {σ : Type*} {next : σ → σ} {wrap : State → σ}
    (h : Implements next wrap) (k : Nat) (xs ys : Word) (c : Bool) (rev : Word)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    Within next (wrap (.scan xs ys c rev)) (wrap (.done (rev.reverse ++ (add xs ys c).1)))
      (2*k+rev.length+2) := by
  have empty (m : Nat) (r : Word) (t : Bool) :
      Within next (wrap (.scan [] [] t r)) (wrap (.done (r.reverse ++ (add [] [] t).1)))
        (2*m+r.length+2) := by
    have u := (Within.one (h.scan [] [] t r)).seq (emitTrace h r (if t then [true] else []))
    exact u.mono (by omega)
  induction k generalizing xs ys c rev with
  | zero =>
    have x : xs=[] := by simpa using hx
    have y : ys=[] := by simpa using hy
    subst xs; subst ys; exact empty 0 rev c
  | succ k ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact empty _ rev c
      | cons y ys =>
        have u := (Within.one (h.scan [] (y::ys) c rev)).seq
          (ih [] ys (fullAdd y false c).2 ((fullAdd y false c).1::rev)
            (by simp) (by simpa using hy))
        simp [step,push,add,carry,fullAdd,List.append_assoc,Nat.mul_succ,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at u ⊢
        exact u.mono (by omega)
    | cons x xs =>
      cases ys with
      | nil =>
        have u := (Within.one (h.scan (x::xs) [] c rev)).seq
          (ih xs [] (fullAdd x false c).2 ((fullAdd x false c).1::rev)
            (by simpa using hx) (by simp))
        simp [step,push,rightNil,carry,fullAdd,List.append_assoc,Nat.mul_succ,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at u ⊢
        exact u.mono (by omega)
      | cons y ys =>
        have u := (Within.one (h.scan (x::xs) (y::ys) c rev)).seq
          (ih xs ys (fullAdd x y c).2 ((fullAdd x y c).1::rev)
            (by simpa using hx) (by simpa using hy))
        simp [step,push,add,fullAdd,List.append_assoc,Nat.mul_succ,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at u ⊢
        exact u.mono (by omega)

theorem lift_trace {σ : Type*} {next : σ → σ} {wrap : State → σ}
    (h : Implements next wrap) (xs ys : Word) (c : Bool) :
    Within next (wrap (start xs ys c)) (wrap (.done (add xs ys c).1))
      (2*max xs.length ys.length+2) := by
  simpa [start] using scanTrace h (max xs.length ys.length) xs ys c []
    (le_max_left ..) (le_max_right ..)

theorem trace (xs ys : Word) (c : Bool) :
    Within step (start xs ys c) (.done (add xs ys c).1) (2*max xs.length ys.length+2) :=
  lift_trace (wrap := id) ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩ xs ys c

private theorem carryCost (xs : Word) (c : Bool) :
    (carry xs c).2 = 12*xs.length+1 := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [carry,ih,List.length_cons]; omega

theorem addCost (xs ys : Word) (c : Bool) :
    (add xs ys c).2 = 12*max xs.length ys.length+1 := by
  induction xs generalizing ys c with
  | nil => simp [add,carryCost]
  | cons x xs ih =>
    cases ys with
    | nil => simp [rightNil,carryCost]
    | cons y ys => simp only [add,ih,List.length_cons]; omega

theorem metered (xs ys : Word) (c : Bool) :
    Within step (start xs ys c) (.done (add xs ys c).1) (2*(add xs ys c).2) := by
  exact (trace xs ys c).mono (by rw [addCost]; omega)

end OperationalBitsAdd
#print axioms OperationalBitsAdd.lift_trace
#print axioms OperationalBitsAdd.metered
