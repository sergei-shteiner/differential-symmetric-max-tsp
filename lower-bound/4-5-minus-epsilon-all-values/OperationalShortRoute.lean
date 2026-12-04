import OperationalListMap
import OperationalPathScore

/-! Materialize short-cycle templates on the input city labels and compare
their complete open-path weights in the production order. -/
namespace OperationalShortRoute
open Operational751Dispatch (Leaf)
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix bestBits)
open OrdinaryInternalRouteWork (Patterns shortRoute)
open private entry from OrdinaryTourBitWork
open private gather score from OrdinaryInternalRouteWork
open private counting from OperationalAssignmentLists
abbrev Cities := List Nat
abbrev Lib := List Patterns

private theorem gather_eq {A B : Type} (f : A → B × Nat) (xs : List A) :
    gather f xs=CenterBitScaling.mapMeter f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [gather,CenterBitScaling.mapMeter,ih]

def labels (cs : Cities) := OperationalListMap.leaf (OperationalListMap.indexLeaf 0 cs)
def material (cs : Cities) := OperationalListMap.leaf (labels cs)

theorem material_call (cs : Cities) (ps : Patterns) :
    let v := gather (fun seq => gather (entry 0 cs) seq) ps
    (material cs).Call ps v.1 (13*v.2) := by
  simp only [gather_eq]
  exact OperationalListMap.call _ _ 8
    (OperationalListMap.call _ _ 3 (OperationalListMap.index_call 0 cs)) ps

inductive State (m : Matrix) where
  | size (cs : Cities) (s : OperationalAssignmentLists.State Nat)
  | index (cs : Cities) (s : OperationalAssignmentLists.State Patterns)
  | label (cs : Cities) (s : (material cs).Frame)
  | choose (s : OperationalBest.State (OperationalPathScore.leaf m))
  | done (xs : Cities)

def step (lib : Lib) (m : Matrix) : State m → State m
  | .size cs (.size n) => .index cs (.entry [] lib n)
  | .size cs sub => .size cs (OperationalAssignmentLists.step sub)
  | .index cs (.item ps) => .label cs (.start ps)
  | .index cs sub => .index cs (OperationalAssignmentLists.step sub)
  | .label cs (.returned ps) => .choose (.descend cs ps [])
  | .label cs sub => .label cs ((material cs).step sub)
  | .choose (.done xs _) => .done xs
  | .choose sub => .choose (OperationalBest.step _ sub)
  | .done xs => .done xs

theorem short_steps (lib : Lib) (m : Matrix) (cs : Cities) :
    Within (step lib m) (.size cs (.length cs 0)) (.done (shortRoute lib m cs).1)
      (14*(shortRoute lib m cs).2) := by
  let ps := entry [] lib cs.length
  let v := gather (fun seq => gather (entry 0 cs) seq) ps.1
  let w := bestBits (score m) cs v.1
  have a := Within.lift (outer:=step lib m) (State.size cs)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (counting cs 0)
  simp only [Nat.zero_add] at a
  have b := Within.lift (outer:=step lib m) (State.index cs)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalAssignmentLists.entry_steps ([] : Patterns) lib cs.length)
  have c := Within.lift (outer:=step lib m) (State.label cs)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (material_call cs ps.1)
  have d := Within.lift (outer:=step lib m) State.choose
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalBest.winner _ _ 7 (OperationalPathScore.call m) cs v.1)
  have x := (a.seq (Within.single (step:=step lib m) (.size cs (.size cs.length)))).seq b
  have y := (x.seq (Within.single (step:=step lib m) (.index cs (.item ps.1)))).seq c
  have z := (y.seq (Within.single (step:=step lib m) (.label cs (.returned v.1)))).seq d
  apply (z.seq (Within.single (step:=step lib m) (.choose (.done w.item w.price)))).mono
  change _ ≤ 14*(cs.length+ps.2+v.2+w.work+3)
  change cs.length+1+1+ps.2+1+13*v.2+1+((7+5)*w.work+1)+1 ≤ _
  omega

end OperationalShortRoute
#print axioms OperationalShortRoute.material_call
#print axioms OperationalShortRoute.short_steps
