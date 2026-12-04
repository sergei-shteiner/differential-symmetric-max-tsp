import OperationalTravelRow
import OperationalTravelResidual
import OperationalAssignmentCertified

/-! Traverse all rows, transfer chosen edges to the red forest, and
append each residual blue forest in the same order as the tour producer. -/
namespace OperationalTravel
open OperationalTrace (Within)
open OrdinaryColors (Forest)
open OrdinaryTransferMoves (Move)
open OrdinaryTransferGeometry (Forests)
open OrdinaryTravelBitWork (plan travelBits)
open OrdinaryTravelRowBitWork (rowBits)
open OrdinaryTravelResidualBitWork (residualBits)
open private appendCount from OrdinaryParityBitWork
abbrev Rows := List (List Nat)
abbrev Choices := List (Fin 5)
abbrev P := PathSplice.Path Nat

inductive Frame where
  | strategy (r : List Nat) (rs : Rows) (f : Forest)
  | split (r : List Nat) (rs : Rows)
  | travel (remaining : Rows) (red : Forest)
  | merge (bl : Forest)
  | finish (red : Forest)
inductive Control where
  | travel (f : Forest) (rs : Rows)
  | choose (s : OperationalAssignmentCertified.State)
  | row (s : OperationalTravelRow.State)
  | residual (links : List OrdinaryColors.Edge) (s : OperationalTravelResidual.State)
  | append (s : OperationalAssignmentLists.State P)
  | choice (i : Fin 5)
  | move (m : Move)
  | forest (f : Forest)
  | done (f : Forests)
  | invalid
abbrev State := Control × List Frame

def step (all : Rows) (keys : Choices) : State → State
  | (.travel f [],k) => (.done ⟨f,[]⟩,k)
  | (.travel f (r::rs),k) => (.choose (.plan r,[]),.strategy r rs f::k)
  | (.choose (.choice i,[]),k) => (.choice i,k)
  | (.choose s,k) => (.choose (OperationalAssignmentCertified.step all keys s),k)
  | (.choice i,.strategy r rs f::k) => (.row (.start f r i),.split r rs::k)
  | (.row (.done m),k) => (.move m,k)
  | (.row s,k) => (.row (OperationalTravelRow.step s),k)
  | (.move m,.split r rs::k) => (.residual m.links (.start r,[]),.travel rs m.out::k)
  | (.residual _ (.done f,[]),k) => (.forest f,k)
  | (.residual links s,k) => (.residual links (OperationalTravelResidual.step links s),k)
  | (.forest bl,.travel rs red::k) => (.travel red rs,.merge bl::k)
  | (.done t,.merge bl::k) => (.append (.app bl t.blue []),.finish t.red::k)
  | (.append (.list blue),k) => (.forest blue,k)
  | (.append s,k) => (.append (OperationalAssignmentLists.step s),k)
  | (.forest blue,.finish red::k) => (.done ⟨red,blue⟩,k)
  | (.done f,[]) => (.done f,[])
  | _ => (.invalid,[])

def initial (f : Forest) (rows : Rows) : State := (.travel f rows,[])

theorem run (all : Rows) (keys : Choices) (f : Forest) (rows : Rows) (k : List Frame) :
    Within (step all keys) (.travel f rows,k) (.done (travelBits (plan all keys) f rows).1,k)
      (5*(travelBits (plan all keys) f rows).2) := by
  induction rows generalizing f k with
  | nil => exact (Within.single _).mono (by decide : 1 ≤ 5*3)
  | cons r rs ih =>
    let i := (plan all keys r).1
    let m := (rowBits f r i).1
    let bl := (residualBits r m.links).1
    let t := (travelBits (plan all keys) m.out rs).1
    have one := Within.single (step:=step all keys)
    have p := Within.lift (outer:=step all keys) (fun s => (Control.choose s,.strategy r rs f::k))
      (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalAssignmentCertified.plan_steps all keys r [])
    have row := Within.lift (outer:=step all keys) (fun s => (Control.row s,.split r rs::k))
      (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalTravelRow.run f r i)
    have res := Within.lift (outer:=step all keys)
      (fun s => (Control.residual m.links s,.travel rs m.out::k))
      (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalTravelResidual.run m.links r [])
    have app := Within.lift (outer:=step all keys) (fun s => (Control.append s,.finish t.red::k))
      (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalAssignmentLists.append_steps bl t.blue)
    have a := ((((one (.travel f (r::rs),k)).seq p).seq (one _)).seq (one _)).seq row
    have b := (((((a.seq (one _)).seq (one _)).seq res).seq (one _)).seq (one _))
    have cont := (b.seq (ih m.out (.merge bl::k))).seq (one _)
    apply (((cont.seq app).seq (one _)).seq (one _)).mono
    simp only [travelBits,i,m,bl,t]; omega

theorem bounded (rows : Rows) (keys : Choices) (f : Forest) (n : Nat)
    (city : (PathSplice.cities f).length≤n) (rlen : rows.length≤n) (size : rows.flatten.length≤n)
    (labels : ∀ x∈rows.flatten,x≤n) (ks : keys.length≤n) :
    Within (step rows keys) (initial f rows) (.done (travelBits (plan rows keys) f rows).1,[])
      (5*OrdinaryTravelBitWork.workBound n) := by
  exact (run rows keys f rows []).mono (Nat.mul_le_mul_left 5
    (OrdinaryTravelBitWork.whole rows keys f n city rlen size labels ks).2)

end OperationalTravel
#print axioms OperationalTravel.run
#print axioms OperationalTravel.bounded
