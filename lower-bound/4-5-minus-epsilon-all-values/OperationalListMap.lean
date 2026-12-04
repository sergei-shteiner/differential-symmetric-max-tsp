import Operational751Dispatch
import OperationalAssignmentLists
import CenterBitScaling

/-! List maps with stepped element routines, and keyed position lookups. -/
namespace OperationalListMap
open Operational751Dispatch (Leaf Port)
open OperationalTrace (Within)
open CenterBitScaling (mapMeter)
open private entry from OrdinaryTourBitWork

inductive State {A B : Type} (p : Leaf A B) where
  | down (xs : List A) (rev : List B)
  | eval (xs : List A) (rev : List B) (s : p.Frame)
  | up (rev out : List B)
  | done (ys : List B)

def step {A B : Type} (p : Leaf A B) : State p → State p
  | .down [] rev => .up rev []
  | .down (a::as) rev => .eval as rev (.start a)
  | .eval xs rev (.returned b) => .down xs (b::rev)
  | .eval xs rev s => .eval xs rev (p.step s)
  | .up [] out => .done out
  | .up (b::bs) out => .up bs (b::out)
  | .done ys => .done ys

def leaf {A B : Type} (p : Leaf A B) : Leaf (List A) (List B) where
  Memory := State p
  instruction
    | .inl xs => .inl (.down xs [])
    | .inr (.done ys) => .inr ys
    | .inr s => .inl (step p s)

private theorem up (p : Leaf A B) (xs out : List B) :
    Within (step p) (.up xs out) (.done (xs.reverse++out)) (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Within.single (step:=step p) (.up (a::xs) out)).seq (ih (a::out))

private theorem down (p : Leaf A B) (f : A → B × Nat) (c : Nat)
    (pc : ∀ a,p.Call a (f a).1 (c*(f a).2)) (xs : List A) (rev : List B) :
    let t := mapMeter f xs
    Within (step p) (.down xs rev) (.done (rev.reverse++t.1)) ((c+3)*t.2+rev.length) := by
  induction xs generalizing rev with
  | nil =>
    apply ((Within.single (step:=step p) (.down [] rev)).seq (up p rev [])).mono
    simp only [mapMeter,Nat.mul_one]; omega
  | cons a xs ih =>
    have h := Within.lift (outer:=step p) (State.eval xs rev)
      (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (pc a)
    have fwd := ((Within.single (step:=step p) (.down (a::xs) rev)).seq h).seq
      (Within.single (step:=step p) (.eval xs rev (.returned (f a).1)))
    have t := fwd.seq (ih ((f a).1::rev))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at t
    apply t.mono; simp only [mapMeter,Nat.mul_add,Nat.add_mul]; omega

theorem call (p : Leaf A B) (f : A → B × Nat) (c : Nat)
    (pc : ∀ a,p.Call a (f a).1 (c*(f a).2)) (xs : List A) :
    (leaf p).Call xs (mapMeter f xs).1 ((c+5)*(mapMeter f xs).2) := by
  have d := down p f c pc xs []
  simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero] at d
  have tr := Within.lift (outer:=(leaf p).step) Port.work
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) d
  have t := ((Within.single (step:=(leaf p).step) (.start xs)).seq tr).seq (Within.single _)
  have pos : 0<(mapMeter f xs).2 := by cases xs <;> simp only [mapMeter] <;> omega
  apply t.mono; simp only [Nat.add_mul]; omega

def indexLeaf (d : A) (xs : List A) : Leaf Nat A where
  Memory := OperationalAssignmentLists.State A
  instruction
    | .inl i => .inl (.entry d xs i)
    | .inr (.item b) => .inr b
    | .inr s => .inl (OperationalAssignmentLists.step s)

theorem index_call (d : A) (xs : List A) (i : Nat) :
    (indexLeaf d xs).Call i (entry d xs i).1 (3*(entry d xs i).2) := by
  have h := Within.lift (outer:=(indexLeaf d xs).step) Port.work
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalAssignmentLists.entry_steps d xs i)
  have t := ((Within.single (step:=(indexLeaf d xs).step) (.start i)).seq h).seq (Within.single _)
  have pos : 0<(entry d xs i).2 := by cases xs <;> cases i <;> simp only [entry] <;> omega
  apply t.mono; omega

end OperationalListMap
#print axioms OperationalListMap.call
#print axioms OperationalListMap.index_call
