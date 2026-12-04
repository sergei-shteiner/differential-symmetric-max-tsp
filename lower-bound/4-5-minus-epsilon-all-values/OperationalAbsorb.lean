import OperationalAbsorbSplit
import OperationalTravelMoves

/-! Join the proposed edges into two copies of the forest. Each attempt
uses the actual path lookup, reorientation, splice and fallback. -/
namespace OperationalAbsorb
open OperationalTrace (Within)
open OrdinaryColors (Edge Forest)
open OrdinaryTravelMoveBitWork (chooseBits)
open OrdinaryAbsorbBitWork (absorb)
open private Split.sides divide lift install from OrdinaryAbsorbBitWork
abbrev Edges := List Edge

inductive Frame where
  | join (e : Edge)
  | left (original : Forest) (right : Edges)
  | right (l : Forest)
inductive Control where
  | split (original : Forest) (s : OperationalAbsorbSplit.State)
  | lift (original : Forest) (es : Edges)
  | install (prev : Forest) (s : OperationalTravelMoves.State)
  | forest (f : Forest)
  | result (l r : Forest)
  | invalid
abbrev State := Control × List Frame

def start (f : Forest) (es : Edges) : State := (.split f (.divide f es,[]),[])
def step : State → State
  | (.split f (.split t,[]),k) => (.lift f (Split.sides t).left,.left f (Split.sides t).right :: k)
  | (.split f s,k) => (.split f (OperationalAbsorbSplit.step s),k)
  | (.lift f [],k) => (.forest f,k)
  | (.lift f (e::es),k) => (.lift f es,.join e :: k)
  | (.forest f,.join e :: k) => (.install f (.choose e.1 e.2 e.2 f,[]),k)
  | (.install f (.picked x,[]),k) => (.forest (x.elim f Prod.snd),k)
  | (.install f s,k) => (.install f (OperationalTravelMoves.step s),k)
  | (.forest l,.left f right :: k) => (.lift f right,.right l :: k)
  | (.forest r,.right l :: k) => (.result l r,k)
  | (.result l r,[]) => (.result l r,[])
  | _ => (.invalid,[])

private abbrev one (s : State) := Within.single (step:=step) s
private theorem lifting (f : Forest) (es : Edges) (k : List Frame) :
    Within step (.lift f es,k) (.forest (lift f es).1,k) (4*(lift f es).2) := by
  induction es generalizing k with
  | nil => exact (one _).mono (by change 1≤4; decide)
  | cons e es ih =>
    let tail := (lift f es).1
    have ch := Within.lift (outer:=step) (fun s => (Control.install tail s,k)) (fun ⟨s,l⟩ => by
      cases s <;> try exact Or.inl rfl
      cases l <;> first | exact Or.inr rfl | exact Or.inl rfl
                        | next x => cases x <;> exact Or.inr rfl) (OperationalTravelMoves.choice e.1 e.2 e.2 tail [])
    have x := ((one (.lift f (e::es),k)).seq (ih (.join e :: k))).seq (one (.forest tail,.join e :: k))
    have z := (x.seq ch).seq (one (.install tail (.picked (chooseBits e.1 e.2 e.2 tail).1,[]),k))
    apply z.mono; simp only [lift,install,tail]; omega

theorem absorb_steps (f : Forest) (es : Edges) :
    let a := absorb f es
    Within step (start f es) (.result a.1.1 a.1.2,[]) (4*a.2) := by
  let s := (divide f es).1
  let l := (lift f (Split.sides s).left).1
  let r := (lift f (Split.sides s).right).1
  have sp := Within.lift (outer:=step) (fun a => (Control.split f a,[])) (fun ⟨a,k⟩ => by
    cases a <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalAbsorbSplit.divide_steps f es [])
  have a := (sp.seq (one (.split f (.split s,[]),[]))).seq (lifting f (Split.sides s).left [.left f (Split.sides s).right])
  have b := (a.seq (one (.forest l,[.left f (Split.sides s).right]))).seq (lifting f (Split.sides s).right [.right l])
  apply (b.seq (one (.forest r,[.right l]))).mono
  simp only [absorb,s]; omega
end OperationalAbsorb
#print axioms OperationalAbsorb.absorb_steps
