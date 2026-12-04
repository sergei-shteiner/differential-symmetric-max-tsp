import OperationalTrace
import CenterBitScaling

/-! Apply one residual cycle to a cell of a bipartite factor. City IDs
are unary naturals. Each comparison drops one successor per operand; a
matched forward or backward edge changes a signed unary counter by one.
The closing edge to the start is visited without copying the path. -/
namespace OperationalCenterCycleCell
open OperationalTrace (Within)
open CenterOptimal (Node jump hit toggle)
open CenterDistances (cost)
open CenterBitReaders (Cell occupancy)

structure Query (n : Nat) where
  i : Nat
  j : Nat
  first : Node (Fin n)

inductive Rest (n : Nat) where
  | next (atNode : Node (Fin n)) (path : List (Node (Fin n)))
  | finish

inductive State (n : Nat) where
  | walk (q : Query n) (u : Node (Fin n)) (xs : List (Node (Fin n))) (count : Int)
  | edge (q : Query n) (u v : Node (Fin n)) (k : Rest n) (count : Int)
  | first (q : Query n) (k : Rest n) (count : Int) (back : Bool) (a b c d : Nat)
  | second (q : Query n) (k : Rest n) (count : Int) (back : Bool) (c d : Nat)
  | resume (q : Query n) (k : Rest n) (count : Int)
  | done (count : Int)

private def bump : Bool → Int → Int
  | false, .ofNat a => .ofNat (a+1)
  | false, .negSucc 0 => 0
  | false, .negSucc (a+1) => .negSucc a
  | true, .ofNat 0 => -1
  | true, .ofNat (a+1) => .ofNat a
  | true, .negSucc a => .negSucc (a+1)

def step {n : Nat} : State n → State n
  | .walk q u [] z => .edge q u q.first .finish z
  | .walk q u (v::vs) z => .edge q u v (.next v vs) z
  | .edge q (.inl a) (.inr b) k z => .first q k z false q.i a.val q.j b.val
  | .edge q (.inr b) (.inl a) k z => .first q k z true q.i a.val q.j b.val
  | .edge q _ _ k z => .resume q k z
  | .first q k z back 0 0 c d => .second q k z back c d
  | .first q k z back (a+1) (b+1) c d => .first q k z back a b c d
  | .first q k z _ _ _ _ _ => .resume q k z
  | .second q k z back 0 0 => .resume q k (bump back z)
  | .second q k z back (c+1) (d+1) => .second q k z back c d
  | .second q k z _ _ _ => .resume q k z
  | .resume q (.next v vs) z => .walk q v vs z
  | .resume _ .finish z => .done z
  | .done z => .done z

def initial (b : Option Bool) : Int := match b with | some true => 1 | _ => 0
def label : Int → Option Bool
  | .ofNat 0 => some false
  | .ofNat 1 => some true
  | _ => none

private theorem bump_eq (b : Bool) (z : Int) : bump b z = z + (if b then -1 else 1) := by
  have ns (k : Nat) : Int.negSucc k = -((k+1:Nat):Int) := rfl
  cases b <;> cases z with
  | ofNat a => cases a <;> simp [bump,ns]
  | negSucc a => cases a <;> simp only [bump,ns,Nat.cast_add,Nat.cast_one] <;> simp <;> omega

theorem label_eq (z : Int) : label z = occupancy z := by
  cases z with
  | negSucc a => simp [label,occupancy]
  | ofNat a => cases a with
    | zero => rfl
    | succ a =>
      cases a with
      | zero => rfl
      | succ k =>
        change none = (if ((k+2:Nat):Int)=0 then some false else if ((k+2:Nat):Int)=1 then some true else none)
        rw [if_neg (by omega),if_neg (by omega)]

private theorem secondTrace {n} (q : Query n) (k : Rest n) (z : Int) (back : Bool) (c d : Nat) :
    Within step (.second q k z back c d) (.resume q k (if c=d then bump back z else z)) (c+1) := by
  induction c generalizing d with
  | zero => cases d <;> exact Within.single _
  | succ c ih =>
    cases d with
    | zero => exact (Within.single _).mono (by omega)
    | succ d =>
      have t := (Within.single (step := step) (.second q k z back (c+1) (d+1))).seq (ih d)
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem firstTrace {n} (q : Query n) (k : Rest n) (z : Int) (back : Bool) (a b c d : Nat) :
    Within step (.first q k z back a b c d)
      (.resume q k (if a=b ∧ c=d then bump back z else z)) (a+c+2) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      have t := (Within.single (step := step) (.first q k z back 0 0 c d)).seq (secondTrace q k z back c d)
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t
    | succ b => exact (Within.single _).mono (by omega)
  | succ a ih =>
    cases b with
    | zero => exact (Within.single _).mono (by omega)
    | succ b =>
      have t := (Within.single (step := step) (.first q k z back (a+1) (b+1) c d)).seq (ih b)
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem edgeTrace {n} (i j : Fin n) (s u v : Node (Fin n)) (k : Rest n) (z : Int) :
    let q : Query n := ⟨i.val,j.val,s⟩
    Within step (.edge q u v k z) (.resume q k (z+jump u v i j)) (2*n+3) := by
  let q : Query n := ⟨i.val,j.val,s⟩
  have pair (x y : Fin n) (back : Bool) :
      (if i.val=x.val ∧ j.val=y.val then bump back z else z) =
        z+(if back then -(hit i x*hit j y) else hit i x*hit j y) := by
    by_cases ix : i=x <;> by_cases jy : j=y <;> cases back <;>
      simp [Fin.val_inj,ix,jy,hit,bump_eq]
  have room : 1 + (i.val+j.val+2) ≤ 2*n+3 := by have := i.isLt; have := j.isLt; omega
  cases u <;> cases v
  case inl.inl | inr.inr =>
    simp only [jump,Int.add_zero]
    exact (Within.single _).mono (by omega)
  case inl.inr x y =>
    have t := (Within.single (step := step) (.edge q (.inl x) (.inr y) k z)).seq
      (firstTrace q k z false i.val x.val j.val y.val)
    rw [pair] at t
    exact t.mono room
  case inr.inl y x =>
    have t := (Within.single (step := step) (.edge q (.inr y) (.inl x) k z)).seq
      (firstTrace q k z true i.val x.val j.val y.val)
    rw [pair] at t
    exact t.mono room

theorem walk_steps {n} (i j : Fin n) (s u : Node (Fin n)) (xs : List (Node (Fin n))) (z : Int) :
    Within step (.walk ⟨i.val,j.val,s⟩ u xs z)
      (.done (z+cost (fun a b => jump a b i j) u (xs++[s]))) ((xs.length+1)*(2*n+5)) := by
  let q : Query n := ⟨i.val,j.val,s⟩
  induction xs generalizing u z with
  | nil =>
    have e := edgeTrace i j s u s .finish z
    have t := ((Within.single (step := step) (.walk q u [] z)).seq e).seq
      (Within.single (step := step) (.resume q .finish (z+jump u s i j)))
    simp only [List.nil_append,cost,Int.add_zero,List.length_nil,Nat.zero_add,Nat.one_mul] at t ⊢
    exact t.mono (by omega)
  | cons v vs ih =>
    have e := edgeTrace i j s u v (.next v vs) z
    have t := (((Within.single (step := step) (.walk q u (v::vs) z)).seq e).seq
      (Within.single (step := step) (.resume q (.next v vs) (z+jump u v i j)))).seq (ih v (z+jump u v i j))
    simp only [List.cons_append,cost,←Int.add_assoc,List.length_cons]
    exact t.mono (by nlinarith)

end OperationalCenterCycleCell
#print axioms OperationalCenterCycleCell.walk_steps
