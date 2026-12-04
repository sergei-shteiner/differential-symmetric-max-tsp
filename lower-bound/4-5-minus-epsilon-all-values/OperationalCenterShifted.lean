import OperationalBitsAdd
import CenterBitTranslation

/-! Translate signed weights by the radius. Negative inputs use a
borrow circuit with two consecutive padding streams, so neither the
concatenation nor reversal of unbounded words is a single transition. -/
namespace OperationalCenterShifted
open OperationalTrace (Within)
open RationalBitPreparation (Word SignedWord)
open CenterBitTranslation (difference shifted)
open private subtractBits borrowCell from CenterBitTranslation

inductive State where
  | left (pad suffix a b : Word) (borrow : Bool) (rev : Word)
  | right (pad a b : Word) (borrow : Bool) (rev : Word)
  | emit (rev out : Word)
  | add (sub : OperationalBitsAdd.State)
  | done (w : Word)

def start (r : Word) (a : SignedWord) : State :=
  if a.1 then .left r a.2 r a.2 false [] else .add (OperationalBitsAdd.start r a.2 false)

def step : State → State
  | .left [] suffix a b c rev => .right suffix a b c rev
  | .left (_::pad) suffix a b c rev =>
    let d := borrowCell (a.headD false) (b.headD false) c
    .left pad suffix a.tail b.tail d.2 (d.1::rev)
  | .right [] _ _ _ rev => .emit rev []
  | .right (_::pad) a b c rev =>
    let d := borrowCell (a.headD false) (b.headD false) c
    .right pad a.tail b.tail d.2 (d.1::rev)
  | .emit [] out => .done out
  | .emit (z::zs) out => .emit zs (z::out)
  | .add (.done w) => .done w
  | .add sub => .add (OperationalBitsAdd.step sub)
  | .done w => .done w

private theorem emitTrace (r x : Word) :
    Within step (.emit r x) (.done (r.reverse++x)) (r.length+1) := by
  induction r generalizing x with
  | nil => exact Within.single _
  | cons a r ih =>
    have t := (Within.single (step := step) (.emit (a::r) x)).seq (ih (a::x))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private theorem rightTrace (pad a b : Word) (c : Bool) (rev : Word) :
    Within step (.right pad a b c rev) (.done (rev.reverse++(subtractBits pad a b c).1))
      (2*pad.length+rev.length+2) := by
  induction pad generalizing a b c rev with
  | nil =>
    have t := (Within.single (step := step) (.right [] a b c rev)).seq (emitTrace rev [])
    exact t.mono (by simp; omega)
  | cons x xs ih =>
    let d := borrowCell (a.headD false) (b.headD false) c
    have t := (Within.single (step := step) (.right (x::xs) a b c rev)).seq
      (ih a.tail b.tail d.2 (d.1::rev))
    simp only [subtractBits,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      List.drop_one] at t ⊢
    exact t.mono (by omega)

private theorem leftTrace (pad suffix a b : Word) (c : Bool) (rev : Word) :
    Within step (.left pad suffix a b c rev) (.done (rev.reverse++(subtractBits (pad++suffix) a b c).1))
      (2*(pad.length+suffix.length)+rev.length+3) := by
  induction pad generalizing a b c rev with
  | nil =>
    have t := (Within.single (step := step) (.left [] suffix a b c rev)).seq (rightTrace suffix a b c rev)
    exact t.mono (by simp; omega)
  | cons x xs ih =>
    let d := borrowCell (a.headD false) (b.headD false) c
    have t := (Within.single (step := step) (.left (x::xs) suffix a b c rev)).seq
      (ih a.tail b.tail d.2 (d.1::rev))
    simp only [List.cons_append,subtractBits,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,List.drop_one] at t ⊢
    exact t.mono (by omega)

private theorem subtractCharge (pad a b : Word) (c : Bool) :
    (subtractBits pad a b c).2.2 = 12*pad.length+1 := by
  induction pad generalizing a b c with
  | nil => rfl
  | cons v vs ih => simp only [subtractBits,ih,List.length_cons]; omega

theorem shifted_steps (r : Word) (a : SignedWord) :
    Within step (start r a) (.done (shifted r a).1) (3*(shifted r a).2) := by
  obtain ⟨neg,x⟩ := a
  cases neg with
  | false =>
    have add := Within.lift (outer := step) State.add
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalBitsAdd.metered r x false)
    have out := add.seq (Within.single (step := step) (.add (.done (RationalBitPreparation.add r x false).1)))
    apply out.mono
    simp [shifted,OperationalBitsAdd.addCost]; omega
  | true =>
    apply (leftTrace r x r x false []).mono
    simp [shifted,difference,subtractCharge]; omega
end OperationalCenterShifted
#print axioms OperationalCenterShifted.shifted_steps
