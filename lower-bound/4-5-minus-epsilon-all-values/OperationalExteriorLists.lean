import OperationalPathData
import OperationalTourWinner
import OrdinaryExteriorBitWork

/-! Materialize paths and lists in the exterior candidate, then compare the
four resulting forests with the default row tour. -/
namespace OperationalExteriorLists
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix cycleBits bestBits)
open OrdinaryColors (Edge Forest)
open private matching flatten from OrdinaryExteriorBitWork
open private visit collect from OrdinaryForestFinishWork
open private appendCount from OrdinaryParityBitWork
abbrev Cities := List Nat
abbrev Forests := List Forest

inductive Frame where
  | path (e : Edge)
  | row (r : Cities)
  | forests (fs : Forests)
  | save (r : Cities)
  | choose (base : Cities)
inductive Control where
  | matching (es : List Edge)
  | forest (f : Forest)
  | flat (rs : List Cities)
  | collect (fs : Forests)
  | path (s : OperationalPathData.State)
  | pick (s : OperationalTourWinner.State)
  | rows (rs : List Cities)
  | cities (r : Cities)
  | invalid
abbrev State := Control × List Frame

def step (m : Matrix) : State → State
  | (.matching [],k) => (.forest [],k)
  | (.matching (e::es),k) => (.matching es,.path e :: k)
  | (.forest f,.path e :: k) => (.forest (.chain e.1 [] e.2::f),k)
  | (.flat [],k) => (.cities [],k)
  | (.flat (r::rs),k) => (.flat rs,.row r :: k)
  | (.cities t,.row r :: k) => (.path (.append r t,[]),k)
  | (.path (.cities xs,[]),k) => (.cities xs,k)
  | (.path s,k) => (.path (OperationalPathData.step s),k)
  | (.collect [],k) => (.rows [],k)
  | (.collect (f::fs),k) => (.path (.visit f,[]),.forests fs :: k)
  | (.cities r,.forests fs :: k) => (.collect fs,.save r :: k)
  | (.rows t,.save r :: k) => (.rows (r::t),k)
  | (.rows rs,.choose r :: k) => (.pick (.best m r rs,[]),k)
  | (.pick (.won xs _,[]),k) => (.cities xs,k)
  | (.pick s,k) => (.pick (OperationalTourWinner.step s),k)
  | (.cities xs,[]) => (.cities xs,[])
  | (.forest f,[]) => (.forest f,[])
  | _ => (.invalid,[])

private abbrev Run (m : Matrix) (a b : Control) (k : List Frame) (u : Nat) := Within (step m) (a,k) (b,k) u
private abbrev one (m : Matrix) (s : State) := Within.single (step:=step m) s
private theorem path {a b : OperationalPathData.State} {u : Nat} (m : Matrix) (k : List Frame)
    (h : Within OperationalPathData.step a b u) :
    Run m (.path a) (.path b) k u :=
  Within.lift (fun s => (Control.path s,k)) (fun ⟨s,l⟩ => by
    cases s <;> try exact Or.inl rfl
    cases l <;> first | exact Or.inr rfl | exact Or.inl rfl) h

theorem matching_steps (m : Matrix) (es : List Edge) (k : List Frame) :
    Run m (.matching es) (.forest (matching es).1) k (matching es).2 := by
  induction es generalizing k with
  | nil => exact one m _
  | cons e es ih =>
    apply (((one m (.matching (e::es),k)).seq (ih (.path e :: k))).seq (one m _)).mono
    simp only [matching]; omega

theorem flatten_steps (m : Matrix) (rs : List Cities) (k : List Frame) :
    Run m (.flat rs) (.cities (flatten rs).1) k (flatten rs).2 := by
  induction rs generalizing k with
  | nil => exact one m _
  | cons r rs ih =>
    let t := (flatten rs).1
    have a := ((one m (.flat (r::rs),k)).seq (ih (.row r :: k))).seq (one m (.cities t,.row r :: k))
    have z := (a.seq (path m k (OperationalPathData.append_steps r t []))).seq (one m _)
    apply z.mono; simp only [flatten,t]; omega

private theorem collected (m : Matrix) (fs : Forests) (k : List Frame) :
    Run m (.collect fs) (.rows (collect fs).1) k (2*(collect fs).2) := by
  induction fs generalizing k with
  | nil => exact (one m _).mono (by change 1≤2; decide)
  | cons f fs ih =>
    let r := (visit f).1
    have x := ((one m (.collect (f::fs),k)).seq (path m (.forests fs :: k) (OperationalPathData.visit_steps f []))).seq
      (one m (.path (.cities r,[]),.forests fs :: k))
    have z := ((x.seq (one m (.cities r,.forests fs :: k))).seq (ih (.save r :: k))).seq (one m _)
    apply z.mono; simp only [collect,r]; omega

def finishStart (r : Cities) (fs : Forests) : State := (.collect fs,[.choose r])

theorem finish_steps (m : Matrix) (r : Cities) (fs : Forests) :
    let t := OrdinaryForestFinishWork.finishBits m r fs
    Within (step m) (finishStart r fs) (.cities t.1,[]) (8*t.2) := by
  let ts := (collect fs).1
  let w := bestBits (cycleBits m) r ts
  have pick := Within.lift (outer:=step m) (fun s => (Control.pick s,[])) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalTourWinner.winner_steps m r ts [])
  have h := ((collected m fs [.choose r]).seq (one m (.rows ts,[.choose r]))).seq pick
  apply (h.seq (one m (.pick (.won w.item w.price,[]),[]))).mono
  simp only [OrdinaryForestFinishWork.finishBits,ts]; omega
end OperationalExteriorLists
#print axioms OperationalExteriorLists.matching_steps
#print axioms OperationalExteriorLists.flatten_steps
#print axioms OperationalExteriorLists.finish_steps
