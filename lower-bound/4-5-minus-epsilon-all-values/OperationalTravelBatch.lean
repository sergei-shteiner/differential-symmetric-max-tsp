import OperationalAssignmentRequest
import OrdinaryTravelRowBitWork

/-! Select the center indices for a five-way transfer, including its
fallback index. Read the center and both neighbors of every chosen
position from the stored row. -/
namespace OperationalTravelBatch
open OperationalTrace (Within)
open OrdinaryTransferMoves (Triple)
open private cityEq entry from OrdinaryTourBitWork
open private slot from OrdinaryRequestBitWork
open private slot_steps from OperationalAssignmentRequest
open private rangeFrom from OrdinaryRepairBitWork
open private selected getTriple triples makeBatch from OrdinaryTravelRowBitWork

inductive Frame where
  | cons (x : Nat)
  | filtering (k : Nat) (i : Fin 5) (j : Nat) (js : List Nat)
  | take (j : Nat) (yes : Bool)
  | left (r : List Nat) (k j : Nat)
  | middle (r : List Nat) (j b c : Nat)
  | right (r : List Nat) (c a : Nat)
  | endTriple (a b : Nat)
  | tail (r : List Nat) (k : Nat) (js : List Nat)
  | save (t : Triple)
  | select (r : List Nat) (k : Nat) (i : Fin 5)
  | tripleList (r : List Nat) (k : Nat)
inductive Control where
  | batch (r : List Nat) (k : Nat) (i : Fin 5)
  | range (start k : Nat)
  | select (k : Nat) (i : Fin 5) (js : List Nat)
  | slot (s : OperationalAssignmentRequest.State)
  | triple (r : List Nat) (k j : Nat)
  | eq (s : OperationalMatchingPredicates.State)
  | lookup (s : OperationalAssignmentLists.State Nat)
  | triples (r : List Nat) (k : Nat) (js : List Nat)
  | indices (js : List Nat)
  | choice (i : Fin 5)
  | flag (b : Bool)
  | city (x : Nat)
  | one (t : Triple)
  | result (ts : List Triple)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.batch r n i,k) => (.range 0 n,.select r n i::k)
  | (.range _ 0,k) => (.indices [],k)
  | (.range a (n+1),k) => (.range (a+1) n,.cons a::k)
  | (.indices js,.cons j::k) => (.indices (j::js),k)
  | (.indices js,.select r n i::k) => (.select n i js,.tripleList r n::k)
  | (.select _ _ [],k) => (.indices [],k)
  | (.select n i (j::js),k) => (.slot (.slot n j,[]),.filtering n i j js::k)
  | (.slot (.choice i,[]),k) => (.choice i,k)
  | (.slot s,k) => (.slot (OperationalAssignmentRequest.step s),k)
  | (.choice u,.filtering n i j js::k) => (.select n i js,.take j (decide (u=i))::k)
  | (.indices js,.take j yes::k) => (.indices (if yes then j::js else js),k)
  | (.indices js,.tripleList r n::k) => (.triples r n (if js.isEmpty then [0] else js),k)
  | (.triples _ _ [],k) => (.result [],k)
  | (.triples r n (j::js),k) => (.triple r n j,.tail r n js::k)
  | (.triple r n j,k) => (.eq (.expr (.eq (j+1) n),[]),.left r n j::k)
  | (.eq (.flag b,[]),k) => (.flag b,k)
  | (.eq s,k) => (.eq (OperationalMatchingPredicates.step s),k)
  | (.flag last,.left r n j::k) =>
    (.lookup (.entry 0 r j),.middle r j (if j=0 then n-1 else j-1) (if last then 0 else j+1)::k)
  | (.lookup (.item a),k) => (.city a,k)
  | (.lookup s,k) => (.lookup (OperationalAssignmentLists.step s),k)
  | (.city a,.middle r _ b c::k) => (.lookup (.entry 0 r b),.right r c a::k)
  | (.city b,.right r c a::k) => (.lookup (.entry 0 r c),.endTriple a b::k)
  | (.city c,.endTriple a b::k) => (.one ⟨a,b,c⟩,k)
  | (.one t,.tail r n js::k) => (.triples r n js,.save t::k)
  | (.result ts,.save t::k) => (.result (t::ts),k)
  | (.result ts,[]) => (.result ts,[])
  | _ => (.invalid,[])

private abbrev one (s : State) := Within.single (step:=step) s
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u

private theorem range_steps (a n : Nat) (k : List Frame) :
    Run (.range a n) (.indices (rangeFrom a n).1) k (rangeFrom a n).2 := by
  induction n generalizing a k with
  | zero => exact one _
  | succ n ih =>
    apply (((one (.range a (n+1),k)).seq (ih (a+1) (.cons a::k))).seq (one _)).mono
    change 1 + (rangeFrom (a+1) n).2+1 ≤ (rangeFrom (a+1) n).2+5; omega

private theorem select_steps (n : Nat) (i : Fin 5) (js : List Nat) (k : List Frame) :
    Run (.select n i js) (.indices (selected n i js).1) k (3*(selected n i js).2) := by
  induction js generalizing k with
  | nil => exact (one _).mono (by decide : 1 ≤ 3*1)
  | cons j js ih =>
    let f := Frame.filtering n i j js
    have s := Within.lift (outer:=step) (fun s => (Control.slot s,f::k))
      (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (slot_steps n j [])
    have p := ((one (.select n i (j::js),k)).seq s).seq (one _)
    let yes := decide ((slot n j).1=i)
    have t := ((p.seq (one _)).seq (ih (.take j yes::k))).seq (one _)
    by_cases h : (slot n j).1=i
    · simp only [selected,h,if_true]; simpa [step,yes,h] using t.mono
        (v:=3*((slot n j).2+(selected n i js).2+9)) (by omega)
    · simp only [selected,h,if_false]; simpa [step,yes,h] using t.mono
        (v:=3*((slot n j).2+(selected n i js).2+9)) (by omega)

private theorem read (r : List Nat) (a : Nat) (k : List Frame) :
    Run (.lookup (.entry 0 r a)) (.city (entry 0 r a).1) k ((entry 0 r a).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.lookup s,k))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentLists.entry_steps 0 r a)
  exact t.seq (one _)

private theorem triple_steps (r : List Nat) (n j : Nat) (k : List Frame) :
    Run (.triple r n j) (.one (getTriple r n j).1) k (2*(getTriple r n j).2) := by
  let b := if j=0 then n-1 else j-1
  let c := if (cityEq (j+1) n).1 then 0 else j+1
  let a := (entry 0 r j).1
  have t := Within.lift (outer:=step) (fun s => (Control.eq s,.left r n j::k))
    (by intro ⟨x,l⟩; cases x <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run (.eq (j+1) n) [])
  have front := (((one (.triple r n j,k)).seq t).seq (one _)).seq (one _)
  have l := (front.seq (read r j (.middle r j b c::k))).seq (one _)
  have mid := (l.seq (read r b (.right r c a::k))).seq (one _)
  apply ((mid.seq (read r c (.endTriple a (entry 0 r b).1::k))).seq (one _)).mono
  simp only [getTriple,b,c,OperationalMatchingPredicates.eval]; omega

private theorem triples_steps (r : List Nat) (n : Nat) (js : List Nat) (k : List Frame) :
    Run (.triples r n js) (.result (triples r n js).1) k (3*(triples r n js).2) := by
  induction js generalizing k with
  | nil => exact (one _).mono (by decide : 1 ≤ 3*1)
  | cons j js ih =>
    have u := (one (.triples r n (j::js),k)).seq (triple_steps r n j (.tail r n js::k))
    apply (((u.seq (one _)).seq (ih (.save (getTriple r n j).1::k))).seq (one _)).mono
    simp only [triples]; omega

theorem run (r : List Nat) (n : Nat) (i : Fin 5) (k : List Frame) :
    Run (.batch r n i) (.result (makeBatch r n i).1) k (3*(makeBatch r n i).2) := by
  let js := (rangeFrom 0 n).1
  let out := (selected n i js).1
  have t := (one (.batch r n i,k)).seq (range_steps 0 n (.select r n i::k))
  have p := (t.seq (one _)).seq (select_steps n i js (.tripleList r n::k))
  apply ((p.seq (one _)).seq (triples_steps r n (if out.isEmpty then [0] else out) k)).mono
  simp only [makeBatch,js,out]; omega

end OperationalTravelBatch
#print axioms OperationalTravelBatch.run
