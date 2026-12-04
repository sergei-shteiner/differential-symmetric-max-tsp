import OperationalAssignmentLists
import OperationalMatrixReads
import OperationalMatchingPredicates

/-! Recover the requested slot of a city. The machine locates its row and
position, counts the row length, and computes the remainder modulo three. -/
namespace OperationalAssignmentRequest
open OperationalTrace (Within)
open OrdinaryMaskBitWork (owner)
open OrdinaryRequestBitWork (requestBits)
open private position mod3 len slot row from OrdinaryRequestBitWork
open private cityEq entry from OrdinaryTourBitWork
abbrev Rows := List (List Nat)
private def nextResidue (u : Fin 3) : Fin 3 := if u.val=0 then 1 else if u.val=1 then 2 else 0
private def asChoice (u : Fin 3) : Fin 5 := ⟨u.val,by have := u.isLt; omega⟩

inductive Frame where
  | more (v : Nat) (xs : List Nat)
  | succPos
  | row (r : List Nat)
  | length (i : Nat)
  | atEnd (i : Nat)
  | succMod
  | choice
  | owner (rs : Rows) (v : Nat)
  | lookup (v : Nat)

inductive Control where
  | request (rs : Rows) (v : Nat)
  | owner (s : OperationalMatrixReads.State)
  | lookup (s : OperationalAssignmentLists.State (List Nat))
  | count (s : OperationalAssignmentLists.State Nat)
  | row (r : List Nat) (v : Nat)
  | position (xs : List Nat) (v : Nat)
  | eq (s : OperationalMatchingPredicates.State)
  | slot (k i : Nat)
  | mod3 (i : Nat)
  | bit (b : Bool)
  | pos (i : Option Nat)
  | idx (a : Nat)
  | foundRow (r : List Nat)
  | residue (t : Fin 3)
  | choice (i : Fin 5)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.request rs v,k) => (.owner (.owner v rs,[]),.owner rs v::k)
  | (.owner (.idx a,[]),k) => (.idx a,k)
  | (.owner s,k) => (.owner (OperationalMatrixReads.step s),k)
  | (.idx a,.owner rs v::k) => (.lookup (.entry [] rs a),.lookup v::k)
  | (.lookup (.item r),k) => (.foundRow r,k)
  | (.lookup s,k) => (.lookup (OperationalAssignmentLists.step s),k)
  | (.foundRow r,.lookup v::k) => (.row r v,k)
  | (.row r v,k) => (.position r v,.row r::k)
  | (.position [] _,k) => (.pos none,k)
  | (.position (a::as) v,k) => (.eq (.expr (.eq v a),[]),.more v as::k)
  | (.eq (.flag b,[]),k) => (.bit b,k)
  | (.eq s,k) => (.eq (OperationalMatchingPredicates.step s),k)
  | (.bit b,.more v xs::k) => if b then (.pos (some 0),k) else (.position xs v,.succPos::k)
  | (.pos z,.succPos::k) => (.pos (z.map Nat.succ),k)
  | (.pos none,.row _::k) => (.choice 0,k)
  | (.pos (some i),.row r::k) => (.count (.length r 0),.length i::k)
  | (.count (.size a),k) => (.idx a,k)
  | (.count s,k) => (.count (OperationalAssignmentLists.step s),k)
  | (.idx n,.length i::k) => (.slot n i,k)
  | (.slot _ 0,k) => (.choice 3,k)
  | (.slot n (i+1),k) => (.eq (.expr (.eq (i+2) n),[]),.atEnd (i+1)::k)
  | (.bit b,.atEnd i::k) => if b then (.choice 4,k) else (.mod3 i,.choice::k)
  | (.mod3 0,k) => (.residue 0,k)
  | (.mod3 (i+1),k) => (.mod3 i,.succMod::k)
  | (.residue u,.succMod::k) => (.residue (nextResidue u),k)
  | (.residue u,.choice::k) => (.choice (asChoice u),k)
  | (.choice u,[]) => (.choice u,[])
  | _ => (.invalid,[])

private abbrev one (s : State) := Within.single (step:=step) s
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u

private theorem eq_steps (a b : Nat) (k : List Frame) :
    Run (.eq (.expr (.eq a b),[])) (.bit (cityEq a b).1) k ((cityEq a b).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.eq s,k))
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run (.eq a b) [])
  exact t.seq (one _)

private theorem position_steps (v : Nat) (xs : List Nat) (k : List Frame) :
    Run (.position xs v) (.pos (position v xs).1) k (3*(position v xs).2) := by
  induction xs generalizing k with
  | nil => exact (one _).mono (by decide : 1 ≤ 3*1)
  | cons a xs ih =>
    have t := (one (.position (a::xs) v,k)).seq (eq_steps v a (.more v xs::k))
    cases z : (cityEq v a).1 with
    | true =>
      rw [z] at t
      simp only [position,z,if_true]
      exact (t.seq (one _)).mono (by omega)
    | false =>
      rw [z] at t
      simp only [position,z,Bool.false_eq_true,if_false]
      have g := ((t.seq (one _)).seq (ih (.succPos::k)))
      have back : step (.pos (position v xs).1,.succPos::k) =
          (.pos ((position v xs).1.map Nat.succ),k) := by
        cases h : (position v xs).1 <;> rfl
      exact (g.seq (Within.one back)).mono (by omega)

private theorem mod_steps (i : Nat) (k : List Frame) :
    Run (.mod3 i) (.residue (mod3 i).1) k (mod3 i).2 := by
  induction i generalizing k with
  | zero => exact one _
  | succ i ih =>
    apply (((one (.mod3 (i+1),k)).seq (ih (.succMod::k))).seq (one _)).mono
    change 1 + (mod3 i).2+1 ≤ (mod3 i).2+5; omega

private theorem slot_steps (n i : Nat) (k : List Frame) :
    Run (.slot n i) (.choice (slot n i).1) k (3*(slot n i).2) := by
  cases i with
  | zero => exact (one _).mono (by decide : 1 ≤ 3*2)
  | succ i =>
    have t := (one (.slot n (i+1),k)).seq (eq_steps (i+1+1) n (.atEnd (i+1)::k))
    cases z : (cityEq (i+1+1) n).1 with
    | true =>
      rw [z] at t
      simp only [slot,Nat.add_one_ne_zero,if_false,z,if_true]
      exact (t.seq (one _)).mono (by omega)
    | false =>
      rw [z] at t
      simp only [slot,Nat.add_one_ne_zero,if_false,z,Bool.false_eq_true]
      exact (((t.seq (one _)).seq (mod_steps (i+1) (.choice::k))).seq (one _)).mono (by omega)

private theorem row_steps (r : List Nat) (v : Nat) (k : List Frame) :
    Run (.row r v) (.choice (row r v).1) k (4*(row r v).2) := by
  have start := (one (.row r v,k)).seq (position_steps v r (.row r::k))
  cases z : (position v r).1 with
  | none => rw [z] at start; simp only [row,z]; exact (start.seq (one _)).mono (by omega)
  | some i =>
    rw [z] at start
    have l := Within.lift (outer:=step) (fun s => (Control.count s,.length i::k))
      (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalAssignmentLists.length_steps r)
    have t := ((((start.seq (one _)).seq l).seq (one _)).seq (one _)).seq (slot_steps (len r).1 i k)
    simp only [row,z]
    exact t.mono (by omega)

theorem run (rs : Rows) (v : Nat) (k : List Frame) :
    Run (.request rs v) (.choice (requestBits rs v).1) k (5*(requestBits rs v).2) := by
  let a := (owner v rs).1
  let r := (entry [] rs a).1
  have b := Within.lift (outer:=step) (fun s => (Control.owner s,.owner rs v::k))
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatrixReads.owner_steps v rs [])
  have l := Within.lift (outer:=step) (fun s => (Control.lookup s,.lookup v::k))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentLists.entry_steps [] rs a)
  have f := (((one (.request rs v,k)).seq b).seq (one _)).seq (one _)
  have t := (((f.seq l).seq (one _)).seq (one _)).seq (row_steps r v k)
  apply t.mono
  simp only [requestBits,r,a]; omega

end OperationalAssignmentRequest
#print axioms OperationalAssignmentRequest.run
