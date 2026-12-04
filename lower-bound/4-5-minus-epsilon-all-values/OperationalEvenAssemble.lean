import OperationalInternalTour
import OperationalCheckedTour

/-! Join the internal tour and the exterior candidate, preserving the
production tie-break and dependent permutation check. The table of short
templates is a fixed read-only parameter of this machine. -/
namespace OperationalEvenAssemble
open Operational751Dispatch (Leaf)
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix cycleBits bestBits)
open OrdinaryColors (Edge)
open TourAlgorithm (Tour)
open OrdinaryInternalRouteWork (Patterns internalTour)
open OrdinaryLargeEven (finish)
open private fixedLibrary assemble from OrdinaryLargeEven
abbrev Cities := List Nat
abbrev Rows := List Cities
abbrev Edges := List Edge
abbrev Args := Rows × Edges × Edges
abbrev Lib := List Patterns

inductive State (backend : Leaf Args Cities) (n : Nat) (m : Matrix) where
  | internal (ex : Args) (s : OperationalInternalTour.State m)
  | external (a : Cities) (s : backend.Frame)
  | choose (s : OperationalTourWinner.State)
  | validate (s : (OperationalCheckedTour.leaf n).Frame)
  | done (t : Tour (List.range n))

def initial (backend : Leaf Args Cities) (n : Nat) (m : Matrix) (args : Args) : State backend n m :=
  .internal args (.internal args.1,[])

def step {n : Nat} (lib : Lib) (m : Matrix) (backend : Leaf Args Cities) : State backend n m → State backend n m
  | .internal ex (.value a,[]) => .external a (.start ex)
  | .internal ex s => .internal ex (OperationalInternalTour.step 100 lib m s)
  | .external a (.returned b) => .choose (.best m b [a],[])
  | .external a s => .external a (backend.step s)
  | .choose (.won xs _,[]) => .validate (.start xs)
  | .choose s => .choose (OperationalTourWinner.step s)
  | .validate (.returned t) => .done t
  | .validate s => .validate ((OperationalCheckedTour.leaf n).step s)
  | .done t => .done t

theorem assemble_steps (lib : Lib) (hlib : lib=OrdinaryInternalRouteWork.patterns 100)
    (n : Nat) (m : Matrix) (rs : Rows) (mat ext : Edges) (backend : Leaf Args Cities) (u : Nat)
    (extCall : backend.Call (rs,mat,ext) (OrdinaryExteriorBitWork.raw m rs mat ext).1 u) :
    let f := finish n m rs mat ext
    Within (step lib m backend) (initial backend n m (rs,mat,ext)) (.done f.1) (14*f.2+u+6) := by
  let a := internalTour 100 lib m rs
  let b := OrdinaryExteriorBitWork.raw m rs mat ext
  let w := bestBits (cycleBits m) b.1 [a.1]
  let checker := OrdinaryFiniteMatrix.check n w.item
  let st := step (n:=n) lib m backend
  have int := Within.lift (outer:=st) (State.internal (rs,mat,ext)) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalInternalTour.internal_steps 100 lib m rs)
  have ex := Within.lift (outer:=st) (State.external a.1)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) extCall
  have win := Within.lift (outer:=st) State.choose (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalTourWinner.winner_steps m b.1 [a.1] [])
  have check := Within.lift (outer:=st) State.validate
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalCheckedTour.call n w.item)
  have x := (int.seq (Within.single (step:=st) (.internal (rs,mat,ext) (.value a.1,[])))).seq ex
  have y := (x.seq (Within.single (step:=st) (.external a.1 (.returned b.1)))).seq win
  have z := (y.seq (Within.single (step:=st) (.choose (.won w.item w.price,[])))).seq check
  have t := z.seq (Within.single (step:=st) (.validate (.returned checker.1)))
  have table : (fixedLibrary 100).val.1=lib := (fixedLibrary 100).property.1.trans hlib.symm
  simp only [finish,assemble,table,OrdinaryForestFinishWork.choose]
  apply t.mono
  change 14*a.2+1+u+1+8*w.work+1+(checker.2+2)+1 ≤
    14*((fixedLibrary 100).val.2+(a.2+b.2+w.work+checker.2+5))+u+6
  omega

end OperationalEvenAssemble
#print axioms OperationalEvenAssemble.assemble_steps
