import OrdinaryExteriorBitWork
import OperationalAssignmentRequest

/-! Read the chosen plan of a row and filter the exterior matching on
the actual equality of its two endpoint requests. -/
namespace OperationalAssignmentCertified
open OperationalTrace (Within)
open OrdinaryMaskBitWork (owner)
open OrdinaryRequestBitWork (requestBits)
open OrdinaryTravelBitWork (plan)
open OrdinaryExteriorBitWork (certifiedBits)
open private accepted from OrdinaryExteriorBitWork
open private entry from OrdinaryTourBitWork
abbrev Rows := List (List Nat)
abbrev Choices := List (Fin 5)
abbrev Edge := Nat × Nat

inductive Frame where
  | request (v : Nat)
  | compare (want : Fin 5)
  | first (e : Edge) (es : List Edge)
  | second (e : Edge) (es : List Edge) (a : Bool)
  | keep (e : Edge) (ok : Bool)

inductive Control where
  | plan (r : List Nat)
  | owner (s : OperationalMatrixReads.State)
  | entry (s : OperationalAssignmentLists.State (Fin 5))
  | accept (v : Nat)
  | request (s : OperationalAssignmentRequest.State)
  | scan (es : List Edge)
  | choice (i : Fin 5)
  | bit (b : Bool)
  | edges (es : List Edge)
  | invalid
abbrev State := Control × List Frame

def step (rs : Rows) (xs : Choices) : State → State
  | (.plan r,k) => (.owner (.owner (r.headD 0) rs,[]),k)
  | (.owner (.idx a,[]),k) => (.entry (.entry 0 xs a),k)
  | (.owner s,k) => (.owner (OperationalMatrixReads.step s),k)
  | (.entry (.item i),k) => (.choice i,k)
  | (.entry s,k) => (.entry (OperationalAssignmentLists.step s),k)
  | (.accept v,k) => (.plan [v],.request v::k)
  | (.choice prior,.request v::k) => (.request (.request rs v,[]),.compare prior::k)
  | (.request (.choice u,[]),k) => (.choice u,k)
  | (.request s,k) => (.request (OperationalAssignmentRequest.step s),k)
  | (.choice found,.compare want::k) => (.bit (decide (want=found)),k)
  | (.scan [],k) => (.edges [],k)
  | (.scan (e::es),k) => (.accept e.1,.first e es::k)
  | (.bit a,.first e es::k) => (.accept e.2,.second e es a::k)
  | (.bit b,.second e es a::k) => (.scan es,.keep e (a && b)::k)
  | (.edges tail,.keep e ok::k) => (.edges (if ok then e::tail else tail),k)
  | (.choice i,[]) => (.choice i,[])
  | (.edges es,[]) => (.edges es,[])
  | _ => (.invalid,[])

section
variable (rs : Rows) (xs : Choices)
local notation "next" => step rs xs
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within next (a,k) (b,k) u

theorem plan_steps (r : List Nat) (k : List Frame) :
    Run rs xs (.plan r) (.choice (plan rs xs r).1) k (plan rs xs r).2 := by
  let a := (owner (r.headD 0) rs).1
  have b := Within.lift (outer:=next) (fun s => (Control.owner s,k))
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatrixReads.owner_steps (r.headD 0) rs [])
  have l := Within.lift (outer:=next) (fun s => (Control.entry s,k))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentLists.entry_steps 0 xs a)
  have f := (Within.single (step:=next) (.plan r,k)).seq b
  apply (((f.seq (Within.single _)).seq l).seq (Within.single _)).mono
  simp only [plan,a]; omega

private theorem accepted_steps (v : Nat) (k : List Frame) :
    Run rs xs (.accept v) (.bit (accepted rs xs v).1) k (5*(accepted rs xs v).2) := by
  let u := (plan rs xs [v]).1
  have r := Within.lift (outer:=next) (fun s => (Control.request s,.compare u::k))
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentRequest.run rs v [])
  have p := (Within.single (step:=next) (.accept v,k)).seq (plan_steps rs xs [v] (.request v::k))
  apply ((((p.seq (Within.single _)).seq r).seq (Within.single _)).seq (Within.single _)).mono
  simp only [accepted]; omega

theorem certified_steps (es : List Edge) (k : List Frame) :
    Run rs xs (.scan es) (.edges (certifiedBits rs xs es).1) k (5*(certifiedBits rs xs es).2) := by
  induction es generalizing k with
  | nil => exact (Within.single _).mono (by decide : 1 ≤ 5*1)
  | cons e es ih =>
    let a := (accepted rs xs e.1).1
    let b := (accepted rs xs e.2).1
    let cut := Frame.keep e (a && b)
    have one := Within.single (step:=next)
    have l := (one (.scan (e::es),k)).seq (accepted_steps rs xs e.1 (.first e es::k))
    have r := (one (.bit a,.first e es::k)).seq (accepted_steps rs xs e.2 (.second e es a::k))
    have t := (one (.bit b,.second e es a::k)).seq (ih (cut::k))
    apply (((l.seq r).seq t).seq (one _)).mono
    simp only [certifiedBits]; omega
end
end OperationalAssignmentCertified
#print axioms OperationalAssignmentCertified.plan_steps
#print axioms OperationalAssignmentCertified.certified_steps
